import Talmud.Kernel.Structure

/-! # Babylonian Talmud: Makkot (מכות) -/

namespace Talmud.Bavli.Makkot

def shape : TractateShape :=
  { tractate := .makkot
  , amudSegCounts := [0, 0, 7, 16, 15, 17, 12, 12, 20, 25, 10, 11, 14, 20, 17, 17, 12, 19, 24, 20, 21, 15, 22, 10, 14, 21, 12, 16, 16, 6, 18, 16, 18, 12, 5, 15, 10, 16, 15, 12, 16, 10, 16, 13, 20, 18, 33, 5]
  , firstAmud := 2
  , lastAmud := 47
  , nonEmptyAmudim := 46
  , totalSegments := 709
  , totalWords := 17580 }

def tree : NatTree := (.node 25 21 (.node 13 20 (.node 7 12 (.node 4 15 (.node 3 16 (.node 2 7 .leaf .leaf) .leaf) (.node 6 12 (.node 5 17 .leaf .leaf) .leaf)) (.node 10 10 (.node 9 25 (.node 8 20 .leaf .leaf) .leaf) (.node 12 14 (.node 11 11 .leaf .leaf) .leaf))) (.node 19 20 (.node 16 12 (.node 15 17 (.node 14 17 .leaf .leaf) .leaf) (.node 18 24 (.node 17 19 .leaf .leaf) .leaf)) (.node 22 22 (.node 21 15 (.node 20 21 .leaf .leaf) .leaf) (.node 24 14 (.node 23 10 .leaf .leaf) .leaf)))) (.node 37 16 (.node 31 16 (.node 28 16 (.node 27 16 (.node 26 12 .leaf .leaf) .leaf) (.node 30 18 (.node 29 6 .leaf .leaf) .leaf)) (.node 34 5 (.node 33 12 (.node 32 18 .leaf .leaf) .leaf) (.node 36 10 (.node 35 15 .leaf .leaf) .leaf))) (.node 43 13 (.node 40 16 (.node 39 12 (.node 38 15 .leaf .leaf) .leaf) (.node 42 16 (.node 41 10 .leaf .leaf) .leaf)) (.node 46 33 (.node 45 18 (.node 44 20 .leaf .leaf) .leaf) (.node 47 5 .leaf .leaf)))))

theorem shape_consistent : shape.consistent = true := by decide +kernel

theorem gaps_exact : shape.gapsInSpan = [] := by decide +kernel

end Talmud.Bavli.Makkot
