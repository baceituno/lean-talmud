import Talmud.Kernel.Structure

/-! # Babylonian Talmud: Tamid (תמיד) -/

namespace Talmud.Bavli.Tamid

def shape : TractateShape :=
  { tractate := .tamid
  , amudSegCounts := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 10, 10, 18, 18, 14, 10, 13, 10, 10, 15, 9, 15, 14, 12, 14, 12]
  , firstAmud := 49
  , lastAmud := 65
  , nonEmptyAmudim := 17
  , totalSegments := 207
  , totalWords := 5007 }

def tree : NatTree := (.node 57 10 (.node 53 18 (.node 51 10 (.node 50 10 (.node 49 3 .leaf .leaf) .leaf) (.node 52 18 .leaf .leaf)) (.node 55 10 (.node 54 14 .leaf .leaf) (.node 56 13 .leaf .leaf))) (.node 62 14 (.node 60 9 (.node 59 15 (.node 58 10 .leaf .leaf) .leaf) (.node 61 15 .leaf .leaf)) (.node 64 14 (.node 63 12 .leaf .leaf) (.node 65 12 .leaf .leaf))))

theorem shape_consistent : shape.consistent = true := by decide +kernel

theorem gaps_exact : shape.gapsInSpan = [] := by decide +kernel

end Talmud.Bavli.Tamid
