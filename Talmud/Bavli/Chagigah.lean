import Talmud.Kernel.Structure

/-! # Babylonian Talmud: Chagigah (חגיגה) -/

namespace Talmud.Bavli.Chagigah

def shape : TractateShape :=
  { tractate := .chagigah
  , amudSegCounts := [0, 0, 8, 8, 19, 14, 13, 12, 18, 24, 17, 15, 17, 10, 10, 18, 18, 17, 17, 17, 16, 24, 20, 15, 14, 14, 18, 10, 13, 16, 18, 19, 10, 11, 11, 12, 22, 6, 18, 11, 4, 4, 19, 20, 16, 10, 10, 14, 12, 18, 18, 11, 9]
  , firstAmud := 2
  , lastAmud := 52
  , nonEmptyAmudim := 51
  , totalSegments := 735
  , totalWords := 18635 }

def tree : NatTree := (.node 27 10 (.node 14 10 (.node 8 18 (.node 5 14 (.node 3 8 (.node 2 8 .leaf .leaf) (.node 4 19 .leaf .leaf)) (.node 7 12 (.node 6 13 .leaf .leaf) .leaf)) (.node 11 15 (.node 10 17 (.node 9 24 .leaf .leaf) .leaf) (.node 13 10 (.node 12 17 .leaf .leaf) .leaf))) (.node 21 24 (.node 18 17 (.node 16 18 (.node 15 18 .leaf .leaf) (.node 17 17 .leaf .leaf)) (.node 20 16 (.node 19 17 .leaf .leaf) .leaf)) (.node 24 14 (.node 23 15 (.node 22 20 .leaf .leaf) .leaf) (.node 26 18 (.node 25 14 .leaf .leaf) .leaf)))) (.node 40 4 (.node 34 11 (.node 31 19 (.node 29 16 (.node 28 13 .leaf .leaf) (.node 30 18 .leaf .leaf)) (.node 33 11 (.node 32 10 .leaf .leaf) .leaf)) (.node 37 6 (.node 36 22 (.node 35 12 .leaf .leaf) .leaf) (.node 39 11 (.node 38 18 .leaf .leaf) .leaf))) (.node 47 14 (.node 44 16 (.node 42 19 (.node 41 4 .leaf .leaf) (.node 43 20 .leaf .leaf)) (.node 46 10 (.node 45 10 .leaf .leaf) .leaf)) (.node 50 18 (.node 49 18 (.node 48 12 .leaf .leaf) .leaf) (.node 52 9 (.node 51 11 .leaf .leaf) .leaf)))))

theorem shape_consistent : shape.consistent = true := by decide +kernel

theorem gaps_exact : shape.gapsInSpan = [] := by decide +kernel

end Talmud.Bavli.Chagigah
