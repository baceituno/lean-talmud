import Talmud.Kernel.Structure

/-! # Babylonian Talmud: Meilah (מעילה) -/

namespace Talmud.Bavli.Meilah

def shape : TractateShape :=
  { tractate := .meilah
  , amudSegCounts := [0, 0, 14, 11, 9, 15, 10, 14, 15, 14, 19, 15, 12, 19, 6, 11, 19, 10, 9, 8, 17, 19, 15, 11, 13, 10, 13, 10, 13, 15, 7, 8, 15, 13, 14, 12, 11, 12, 13, 11, 16, 13, 4]
  , firstAmud := 2
  , lastAmud := 42
  , nonEmptyAmudim := 41
  , totalSegments := 515
  , totalWords := 8327 }

def tree : NatTree := (.node 22 15 (.node 12 12 (.node 7 14 (.node 4 9 (.node 3 11 (.node 2 14 .leaf .leaf) .leaf) (.node 6 10 (.node 5 15 .leaf .leaf) .leaf)) (.node 10 19 (.node 9 14 (.node 8 15 .leaf .leaf) .leaf) (.node 11 15 .leaf .leaf))) (.node 17 10 (.node 15 11 (.node 14 6 (.node 13 19 .leaf .leaf) .leaf) (.node 16 19 .leaf .leaf)) (.node 20 17 (.node 19 8 (.node 18 9 .leaf .leaf) .leaf) (.node 21 19 .leaf .leaf)))) (.node 33 13 (.node 28 13 (.node 25 10 (.node 24 13 (.node 23 11 .leaf .leaf) .leaf) (.node 27 10 (.node 26 13 .leaf .leaf) .leaf)) (.node 31 8 (.node 30 7 (.node 29 15 .leaf .leaf) .leaf) (.node 32 15 .leaf .leaf))) (.node 38 13 (.node 36 11 (.node 35 12 (.node 34 14 .leaf .leaf) .leaf) (.node 37 12 .leaf .leaf)) (.node 41 13 (.node 40 16 (.node 39 11 .leaf .leaf) .leaf) (.node 42 4 .leaf .leaf)))))

theorem shape_consistent : shape.consistent = true := by decide +kernel

theorem gaps_exact : shape.gapsInSpan = [] := by decide +kernel

end Talmud.Bavli.Meilah
