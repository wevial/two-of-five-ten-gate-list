#!/usr/bin/env bash
# reproduce.sh: check the certificate that the list of 10-gate circuits for 000011 ("at least 4 of 5", the mirror of
# "at least 2 of 5") is complete, and that it equals the Proving Ground's list. See README.md.
#
#   ./reproduce.sh fetch     download the pinned Lean toolchain (it ships CaDiCaL), python-sat, and the outside list
#   ./reproduce.sh quick     fetch if needed; build lratcheck; audit the certificate and its control; compare the
#                            two lists; evaluate the list; re-solve a seeded sample of leaves and re-check their proofs
#   ./reproduce.sh full      the same, then re-solve every one of the 4,302 leaves (about 21 CPU-hours)
#   ./reproduce.sh splices   fetch if needed; evaluate the four other 10-gate lists in data/; compare the two MOD3 lists;
#                            splice two gates into the lists toward 0000110, 0001001 and 1000010, with a control that
#                            must find splices (five jobs at once, about 16 min on four cores; uncertified lists, see README "Other lists")
#
# Options after the mode: --leaves N (quick: sample size, default 20), --seed S (default 1), --jobs N (default: cores - 1, at most one per 2 GB of memory).
# Needs: Linux on x86-64, bash, curl, python3 >= 3.10 with venv and pip, tar, zstd.
# Work files go to $TFL_WORK (default ./work), about 1.5 GB.
set -euo pipefail
cd "$(dirname "$0")"
ROOT=$PWD
WORK=${TFL_WORK:-$ROOT/work}

LEAN_VERSION=4.33.1
LEAN_ASSET=lean-4.33.1-linux.tar.zst
LEAN_SHA=890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235
PYSAT_VERSION=1.8.dev25
PG_COMMIT=d71b59ee3813c66a730c658c9d6323dfe851748c                 # colpg/proving-ground-results
PG_PATH=certificates/threshold-three-of-six/list_at_least_2_of_5.json
PG_SHA=9079e1a3bf9643d6b270c35a93e3dc934f830ec20e5df2c25d36493e2ef8e9bb
PGL_COMMIT=8a665f176072cf2417644fea507c0dd14c1af93e                # colpg/proving-ground-three-of-six: Tap/Rows/R00..R43.lean
PGL_SHA=12e556f0df48666a91a999a39ca42fd3ada246cb0d5c1259607996ea5f396b1d   # sha256 of the 44 files concatenated in name order
LIST_SHA=bbdf814df8b719f4                                           # first 16 hex of sha256, as the audit prints it

LEAN_DIR=$WORK/tools/lean-$LEAN_VERSION-linux
VENV=$WORK/venv
T0=$(date +%s)
step() { printf '\n== [%s, +%ds] %s\n' "$(date -u +%H:%M:%S)" "$(( $(date +%s) - T0 ))" "$*"; }
die() { echo "FAILED: $*" >&2; exit 1; }
download() {   # url sha256 dest
  if [ -f "$3" ] && [ "$(sha256sum "$3" | cut -d' ' -f1)" = "$2" ]; then return; fi
  curl -fsSL --retry 3 -o "$3.part" "$1"
  [ "$(sha256sum "$3.part" | cut -d' ' -f1)" = "$2" ] || die "sha256 of $1"
  mv "$3.part" "$3"
}

fetch() {
  [ "$(uname -s)/$(uname -m)" = Linux/x86_64 ] || die "tested on Linux x86-64 only (elsewhere: the Docker line in README.md)"
  mkdir -p "$WORK/dl" "$WORK/tools"
  step "fetch: Lean $LEAN_VERSION ($LEAN_ASSET; its bin/ has the CaDiCaL that made the proofs)"
  download "https://github.com/leanprover/lean4/releases/download/v$LEAN_VERSION/$LEAN_ASSET" "$LEAN_SHA" "$WORK/dl/$LEAN_ASSET"
  [ -x "$LEAN_DIR/bin/lake" ] || tar --zstd -xf "$WORK/dl/$LEAN_ASSET" -C "$WORK/tools"
  step "fetch: python-sat $PYSAT_VERSION into $VENV"
  [ -x "$VENV/bin/python3" ] || python3 -m venv "$VENV"
  "$VENV/bin/python3" -c "import pysat" 2>/dev/null || "$VENV/bin/pip" install -q "python-sat==$PYSAT_VERSION"
  step "fetch: the Proving Ground's list at $PG_COMMIT"
  download "https://raw.githubusercontent.com/colpg/proving-ground-results/$PG_COMMIT/$PG_PATH" "$PG_SHA" "$WORK/dl/list_at_least_2_of_5.json"
  step "fetch: the rows of the Proving Ground's Lean table (Tap/Rows) at $PGL_COMMIT"
  mkdir -p "$WORK/dl/pgrows/Tap/Rows"
  for i in $(seq -w 0 43); do
    f="$WORK/dl/pgrows/Tap/Rows/R$i.lean"
    [ -f "$f" ] || curl -fsSL --retry 3 -o "$f" "https://raw.githubusercontent.com/colpg/proving-ground-three-of-six/$PGL_COMMIT/Tap/Rows/R$i.lean"
  done
  [ "$(cat "$WORK"/dl/pgrows/Tap/Rows/R*.lean | sha256sum | cut -d' ' -f1)" = "$PGL_SHA" ] || die "sha256 of the Tap/Rows files"
}

checks() {
  local leaves=$1 seed=$2 jobs=$3 mode=$4
  step "build lratcheck (Lean core only)"
  (cd lean && PATH=$LEAN_DIR/bin:$PATH lake build lratcheck 2>&1 | tail -2)
  export LRATCHECK=$ROOT/lean/.lake/build/bin/lratcheck CADICAL=$LEAN_DIR/bin/cadical SEM=1
  "$CADICAL" --version | grep -q '^2\.1\.2' || die "expected CaDiCaL 2.1.2 from the Lean toolchain"
  local PY="$VENV/bin/python3 -B" A="000011 10 D,E,S $ROOT/data/list_000011_10_DES.jsonl 3 $ROOT/data/cert_000011_10_DES.jsonl"
  mkdir -p "$WORK/out"; cd circuits/sym6

  step "1. audit: every UNSAT line's formula rebuilt and matched to its sha256; the leaves cover the search"
  $PY lift6_audit.py $A | tee "$WORK/out/audit.out"
  grep -q "sha256 $LIST_SHA" "$WORK/out/audit.out" || die "the list file is not the one certified"
  grep -q '^AUDIT CLOSED' "$WORK/out/audit.out" || die "audit not closed"

  step "2. control: the same audit with every cube's last unit negated must match no line"
  CONTROL=1 $PY lift6_audit.py $A | tee "$WORK/out/audit_control.out"
  grep -q '4302 bad lines' "$WORK/out/audit_control.out" && grep -q '^AUDIT NOT closed' "$WORK/out/audit_control.out" || die "control"

  step "3. every listed circuit evaluated on all 32 inputs (no encoder); control: a wrong vector must match none"
  $PY lift6_evallist.py 000011 10 "$ROOT/data/list_000011_10_DES.jsonl" | tee "$WORK/out/evallist.out"
  grep -q '^EVAL PASSED' "$WORK/out/evallist.out" || die "evaluation of the list"

  step "4. the two lists: the Proving Ground's 13,836 circuits against this list"
  $PY lift6_xcheck_pg.py "$WORK/dl/list_at_least_2_of_5.json" "$ROOT/data/list_000011_10_DES.jsonl" | tee "$WORK/out/xcheck.out"
  grep -q 'SETS EQUAL: True' "$WORK/out/xcheck.out" && grep -q 'sets equal: False' "$WORK/out/xcheck.out" || die "list comparison"

  step "4b. the rows of their Lean table (Tap/Rows), read by their Lean definitions, against this list"
  $PY lift6_xcheck_pgrows.py "$WORK/dl/pgrows" "$ROOT/data/list_000011_10_DES.jsonl" | tee "$WORK/out/xcheck_rows.out"
  grep -q 'SETS EQUAL: True' "$WORK/out/xcheck_rows.out" && grep -q 'sets equal: False' "$WORK/out/xcheck_rows.out" || die "rows comparison"

  if [ "$mode" = full ]; then
    step "5. re-solve all 4,302 leaves with CaDiCaL and check every LRAT proof with lratcheck ($jobs jobs)"
    $PY lift6_recheck.py $A all "$jobs" | tee "$WORK/out/recheck_all.out"
  else
    step "5. re-solve $leaves leaves drawn with seed $seed and check their LRAT proofs with lratcheck ($jobs jobs)"
    $PY lift6_recheck.py $A "sample:$leaves:$seed" "$jobs" | tee "$WORK/out/recheck_sample.out"
  fi
  grep -q '^RECHECK PASSED' "$WORK/out"/recheck_*.out || die "recheck"
  step "PASSED ($mode). Outputs in $WORK/out"
}

need() { grep -qF -- "$2" "$1" || die "expected in $(basename "$1"): $2"; }
splices() {
  local PY="$VENV/bin/python3 -B" D=$ROOT/data O=$WORK/out
  export SEM=1
  mkdir -p "$O"; rm -f "$O"/splice_*.out "$O"/splices.out "$O"/mirror.out "$O"/evallist_*.out; cd circuits/sym6
  step "6. the four other lists: pinned hashes; every record evaluated on all 32 inputs; control: a wrong vector must match none"
  (cd "$D" && sha256sum -c --quiet) <<'SUMS' || die "a list file is not the published one"
b21135ec43cc025d68cd0ce0bb4cad8908880bb09085bbf7ff1657691b240611  list_000110_10_DES.jsonl
3afd9f3dd7a236d029052842ca2622a7c7d44f0fda543c8f389f204780c0b1ea  list_000010_10_DES.jsonl
aa2536dc2b72f641f34100d82e3695d9d172a6ed75ed45eba70bb530534d61c0  list_001001_10_mod3.jsonl
33c26d122db23e20d327054d7c78f349309835568877d570ca3c88f07bd7a5f5  list_100100_10_mod3.jsonl
SUMS
  local x f
  for x in "000110 list_000110_10_DES 128 119 72" "000010 list_000010_10_DES 51400 50426 26550" \
           "001001 list_001001_10_mod3 11599 11599 668" "100100 list_100100_10_mod3 11599 11599 668"; do
    set -- $x; f=$O/evallist_$1.out
    $PY lift6_evallist.py "$1" 10 "$D/$2.jsonl" | tee "$f"
    need "$f" "$2.jsonl: $3 records, $4 distinct models, $5 classes under canon"
    need "$f" "EVAL PASSED"
  done
  step "7. the two MOD3 lists: 100100's circuits with every input negated against 001001's"
  $PY lift6.py mirror 5 100100 "$D/list_100100_10_mod3.jsonl" "$D/list_001001_10_mod3.jsonl" | tee "$O/mirror.out"
  need "$O/mirror.out" "in both 668, only in the mirrored first 0, only in the second 0; sets equal: True ["
  need "$O/mirror.out" "control, one circuit of the first removed: only in the second 1; sets equal: False"
  step "8. five splice runs at once: four must compute nothing, the control 1001001 must be computed by 19,408"
  local pids=() t
  for t in "0000110 0 list_000011_10_DES" "0000110 1 list_000110_10_DES" "0001001 1 list_001001_10_mod3" \
           "1000010 1 list_000010_10_DES" "1001001 1 list_001001_10_mod3"; do
    set -- $t
    $PY lift6.py splice "$1" "$2" "$D/$3.jsonl" > "$O/splice_$1_$2_$3.out" 2>&1 & pids+=($!)
  done
  for t in "${pids[@]}"; do wait "$t" || die "a splice run failed"; done
  cat "$O"/splice_*.out | tee "$O/splices.out"
  need "$O/splice_0000110_0_list_000011_10_DES.out" "000011 at 10 gates -> 0000110 with x_v = 0: 38308 circuits, 108588384 splices tried, 0 compute the target ["
  need "$O/splice_0000110_1_list_000110_10_DES.out" "000110 at 10 gates -> 0000110 with x_v = 1: 119 circuits, 326214 splices tried, 0 compute the target ["
  need "$O/splice_0001001_1_list_001001_10_mod3.out" "001001 at 10 gates -> 0001001 with x_v = 1: 11599 circuits, 31656078 splices tried, 0 compute the target ["
  need "$O/splice_1000010_1_list_000010_10_DES.out" "000010 at 10 gates -> 1000010 with x_v = 1: 50426 circuits, 143361396 splices tried, 0 compute the target ["
  need "$O/splice_1001001_1_list_001001_10_mod3.out" "001001 at 10 gates -> 1001001 with x_v = 1: 11599 circuits, 31656078 splices tried, 19408 compute the target ["
  step "PASSED (splices). Outputs in $O"
}

MODE=${1:-quick}; shift || true
default_jobs() {   # cores - 1, within a cgroup CPU quota and at most one job per 2 GB of the memory limit
  local c m q p
  c=$(nproc); [ -r /sys/fs/cgroup/cpu.max ] && read -r q p < /sys/fs/cgroup/cpu.max && [ "$q" != max ] && c=$(( q / p < c ? q / p : c ))
  m=$(awk '/MemAvailable/ {print int($2 / 2097152)}' /proc/meminfo)
  [ -r /sys/fs/cgroup/memory.max ] && q=$(cat /sys/fs/cgroup/memory.max) && [ "$q" != max ] && m=$(( q / 2147483648 < m ? q / 2147483648 : m ))
  c=$(( c > 1 ? c - 1 : 1 )); [ "$m" -lt "$c" ] && c=$m; echo $(( c > 0 ? c : 1 ))
}
LEAVES=20 SEED=1 JOBS=$(default_jobs)
while [ $# -gt 0 ]; do case $1 in
  --leaves) LEAVES=$2; shift 2 ;; --seed) SEED=$2; shift 2 ;; --jobs) JOBS=$2; shift 2 ;;
  *) die "unknown option $1" ;; esac; done
case $MODE in
  fetch) fetch ;;
  quick|full) fetch; checks "$LEAVES" "$SEED" "$JOBS" "$MODE" ;;
  splices) fetch; splices ;;
  *) die "usage: ./reproduce.sh fetch|quick|full|splices [--leaves N] [--seed S] [--jobs N]" ;;
esac
