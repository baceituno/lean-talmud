import Talmud.Kernel.Structure

/-! # Babylonian Talmud: Megillah (מגילה) -/

namespace Talmud.Bavli.Megillah

def shape : TractateShape :=
  { tractate := .megillah
  , amudSegCounts := [0, 0, 24, 24, 21, 17, 11, 24, 19, 18, 19, 29, 21, 22, 18, 23, 16, 19, 11, 30, 24, 14, 19, 20, 24, 22, 22, 13, 22, 22, 24, 20, 17, 20, 30, 18, 22, 15, 13, 17, 18, 18, 25, 19, 14, 17, 17, 20, 19, 20, 17, 17, 26, 24, 25, 18, 20, 29, 25, 10, 19, 14, 18]
  , firstAmud := 2
  , lastAmud := 62
  , nonEmptyAmudim := 61
  , totalSegments := 1213
  , totalWords := 29026 }

def tree : NatTree := (.node 32 17 (.node 17 19 (.node 9 18 (.node 5 17 (.node 3 24 (.node 2 24 .leaf .leaf) (.node 4 21 .leaf .leaf)) (.node 7 24 (.node 6 11 .leaf .leaf) (.node 8 19 .leaf .leaf))) (.node 13 22 (.node 11 29 (.node 10 19 .leaf .leaf) (.node 12 21 .leaf .leaf)) (.node 15 23 (.node 14 18 .leaf .leaf) (.node 16 16 .leaf .leaf)))) (.node 25 22 (.node 21 14 (.node 19 30 (.node 18 11 .leaf .leaf) (.node 20 24 .leaf .leaf)) (.node 23 20 (.node 22 19 .leaf .leaf) (.node 24 24 .leaf .leaf))) (.node 29 22 (.node 27 13 (.node 26 22 .leaf .leaf) (.node 28 22 .leaf .leaf)) (.node 31 20 (.node 30 24 .leaf .leaf) .leaf)))) (.node 48 19 (.node 40 18 (.node 36 22 (.node 34 30 (.node 33 20 .leaf .leaf) (.node 35 18 .leaf .leaf)) (.node 38 13 (.node 37 15 .leaf .leaf) (.node 39 17 .leaf .leaf))) (.node 44 14 (.node 42 25 (.node 41 18 .leaf .leaf) (.node 43 19 .leaf .leaf)) (.node 46 17 (.node 45 17 .leaf .leaf) (.node 47 20 .leaf .leaf)))) (.node 56 20 (.node 52 26 (.node 50 17 (.node 49 20 .leaf .leaf) (.node 51 17 .leaf .leaf)) (.node 54 25 (.node 53 24 .leaf .leaf) (.node 55 18 .leaf .leaf))) (.node 60 19 (.node 58 25 (.node 57 29 .leaf .leaf) (.node 59 10 .leaf .leaf)) (.node 62 18 (.node 61 14 .leaf .leaf) .leaf)))))

theorem shape_consistent : shape.consistent = true := by decide +kernel

theorem gaps_exact : shape.gapsInSpan = [] := by decide +kernel

end Talmud.Bavli.Megillah
