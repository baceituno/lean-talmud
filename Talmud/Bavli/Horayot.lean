import Talmud.Kernel.Structure

/-! # Babylonian Talmud: Horayot (הוריות) -/

namespace Talmud.Bavli.Horayot

def shape : TractateShape :=
  { tractate := .horayot
  , amudSegCounts := [0, 0, 20, 17, 22, 23, 21, 19, 18, 17, 14, 14, 15, 21, 22, 13, 14, 12, 21, 19, 20, 18, 20, 22, 24, 18, 7]
  , firstAmud := 2
  , lastAmud := 26
  , nonEmptyAmudim := 25
  , totalSegments := 451
  , totalWords := 12912 }

def tree : NatTree := (.node 14 22 (.node 8 18 (.node 5 23 (.node 3 17 (.node 2 20 .leaf .leaf) (.node 4 22 .leaf .leaf)) (.node 7 19 (.node 6 21 .leaf .leaf) .leaf)) (.node 11 14 (.node 10 14 (.node 9 17 .leaf .leaf) .leaf) (.node 13 21 (.node 12 15 .leaf .leaf) .leaf))) (.node 21 18 (.node 18 21 (.node 16 14 (.node 15 13 .leaf .leaf) (.node 17 12 .leaf .leaf)) (.node 20 20 (.node 19 19 .leaf .leaf) .leaf)) (.node 24 24 (.node 23 22 (.node 22 20 .leaf .leaf) .leaf) (.node 26 7 (.node 25 18 .leaf .leaf) .leaf))))

theorem shape_consistent : shape.consistent = true := by decide +kernel

theorem gaps_exact : shape.gapsInSpan = [] := by decide +kernel

end Talmud.Bavli.Horayot
