import Talmud.Kernel.Structure

/-! # Babylonian Talmud: Taanit (תענית) -/

namespace Talmud.Bavli.Taanit

def shape : TractateShape :=
  { tractate := .taanit
  , amudSegCounts := [0, 0, 13, 17, 14, 13, 16, 18, 14, 12, 13, 17, 18, 16, 18, 17, 14, 16, 19, 12, 18, 9, 12, 14, 13, 16, 14, 15, 12, 15, 17, 15, 15, 13, 13, 15, 15, 16, 16, 15, 16, 16, 17, 19, 18, 15, 18, 14, 20, 16, 14, 17, 12, 15, 18, 16, 18, 13, 15, 13, 10]
  , firstAmud := 2
  , lastAmud := 60
  , nonEmptyAmudim := 59
  , totalSegments := 895
  , totalWords := 26667 }

def tree : NatTree := (.node 31 15 (.node 16 14 (.node 9 12 (.node 5 13 (.node 3 17 (.node 2 13 .leaf .leaf) (.node 4 14 .leaf .leaf)) (.node 7 18 (.node 6 16 .leaf .leaf) (.node 8 14 .leaf .leaf))) (.node 13 16 (.node 11 17 (.node 10 13 .leaf .leaf) (.node 12 18 .leaf .leaf)) (.node 15 17 (.node 14 18 .leaf .leaf) .leaf))) (.node 24 13 (.node 20 18 (.node 18 19 (.node 17 16 .leaf .leaf) (.node 19 12 .leaf .leaf)) (.node 22 12 (.node 21 9 .leaf .leaf) (.node 23 14 .leaf .leaf))) (.node 28 12 (.node 26 14 (.node 25 16 .leaf .leaf) (.node 27 15 .leaf .leaf)) (.node 30 17 (.node 29 15 .leaf .leaf) .leaf)))) (.node 46 18 (.node 39 15 (.node 35 15 (.node 33 13 (.node 32 15 .leaf .leaf) (.node 34 13 .leaf .leaf)) (.node 37 16 (.node 36 15 .leaf .leaf) (.node 38 16 .leaf .leaf))) (.node 43 19 (.node 41 16 (.node 40 16 .leaf .leaf) (.node 42 17 .leaf .leaf)) (.node 45 15 (.node 44 18 .leaf .leaf) .leaf))) (.node 54 18 (.node 50 14 (.node 48 20 (.node 47 14 .leaf .leaf) (.node 49 16 .leaf .leaf)) (.node 52 12 (.node 51 17 .leaf .leaf) (.node 53 15 .leaf .leaf))) (.node 58 15 (.node 56 18 (.node 55 16 .leaf .leaf) (.node 57 13 .leaf .leaf)) (.node 60 10 (.node 59 13 .leaf .leaf) .leaf)))))

theorem shape_consistent : shape.consistent = true := by decide +kernel

theorem gaps_exact : shape.gapsInSpan = [] := by decide +kernel

end Talmud.Bavli.Taanit
