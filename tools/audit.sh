#!/usr/bin/env bash
set -euo pipefail

export PATH="$HOME/.elan/bin:$PATH"
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"

echo "=== 1. Checking for forbidden proof shortcuts ==="
for token in '\bsorry\b' '\badmit\b' '\bnative_decide\b' '^\s*axiom\b'; do
  if grep -rnE "$token" Talmud/ Talmud.lean; then
    echo "FAIL: Found forbidden token matching $token"
    exit 1
  fi
done
echo "PASS: Zero sorry, zero admit, zero native_decide, zero custom axioms."

echo "=== 2. Running full Lean 4 build (all 37 tractates + 14 semantic kernels) ==="
lake build

echo "=== 3. Checking axiom footprint of headline theorems ==="
lake env lean --stdin <<'EOF'
import Talmud
#print axioms Talmud.Bavli.all_tractates_consistent
#print axioms Talmud.Refs.total_verified_refs
#print axioms Talmud.Dialectics.total_teiku
#print axioms Talmud.Faults.total_faults
#print axioms Talmud.Semantics.Sugyot.BavaKamma2a.lo_harei_zeh_keharei_zeh
#print axioms Talmud.Semantics.Sugyot.Keritot14a.three_way_tannaitic_separation
#print axioms Talmud.Semantics.Sugyot.BeitDinLoophole.rambam_repeal_iff
#print axioms Talmud.Semantics.Sugyot.Gittin74a.hatarah_retroactive_vs_hafarah_prospective
#print axioms Talmud.Semantics.Sugyot.DayoAndRov.rTarfon_vs_chachamim_dayo
#print axioms Talmud.Semantics.Sugyot.HalakhaFoundations.taryag_partition
#print axioms Talmud.Semantics.Sugyot.HalakhaFoundations.exactly_thirty_nine_melachot
#print axioms Talmud.Semantics.Sugyot.HalakhaFoundations.plain_water_is_kosher_pareve
#print axioms Talmud.Semantics.Sugyot.HalakhaFoundations.water_blessing_depends_on_thirst
#print axioms Talmud.Semantics.Sugyot.HalakhaFoundations.sanhedrin_unanimous_guilty_acquits
#print axioms Talmud.Semantics.Sugyot.HalakhaFoundations.three_cardinal_sins_always_martyrdom
#print axioms Talmud.Semantics.Corpus.routed_amudim_partition
#print axioms Talmud.Semantics.Corpus.total_consensus_amudim
#print axioms Talmud.Semantics.Corpus.total_verified_layer2_theorems
EOF

echo "=== AUDIT PASSED ==="
