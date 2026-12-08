import Talmud.Kernel.Structure

/-! # Babylonian Talmud: Shevuot (שבועות) -/

namespace Talmud.Bavli.Shevuot

def shape : TractateShape :=
  { tractate := .shevuot
  , amudSegCounts := [0, 0, 8, 12, 12, 14, 14, 12, 20, 10, 10, 18, 17, 14, 19, 10, 11, 12, 21, 11, 10, 12, 16, 12, 16, 16, 16, 18, 12, 17, 17, 10, 9, 13, 13, 18, 8, 16, 14, 13, 14, 17, 15, 17, 18, 20, 7, 24, 24, 22, 30, 20, 16, 19, 10, 12, 16, 16, 14, 15, 19, 15, 25, 15, 20, 19, 22, 25, 29, 27, 29, 19, 15, 20, 20, 27, 22, 21, 15, 22, 14, 15, 17, 20, 20, 11, 6, 12, 17, 14, 16, 11, 13, 13, 16, 19, 12, 16]
  , firstAmud := 2
  , lastAmud := 97
  , nonEmptyAmudim := 96
  , totalSegments := 1555
  , totalWords := 33226 }

def tree : NatTree := (.node 50 30 (.node 26 16 (.node 14 19 (.node 8 20 (.node 5 14 (.node 3 12 (.node 2 8 .leaf .leaf) (.node 4 12 .leaf .leaf)) (.node 7 12 (.node 6 14 .leaf .leaf) .leaf)) (.node 11 18 (.node 10 10 (.node 9 10 .leaf .leaf) .leaf) (.node 13 14 (.node 12 17 .leaf .leaf) .leaf))) (.node 20 10 (.node 17 12 (.node 16 11 (.node 15 10 .leaf .leaf) .leaf) (.node 19 11 (.node 18 21 .leaf .leaf) .leaf)) (.node 23 12 (.node 22 16 (.node 21 12 .leaf .leaf) .leaf) (.node 25 16 (.node 24 16 .leaf .leaf) .leaf)))) (.node 38 14 (.node 32 9 (.node 29 17 (.node 28 12 (.node 27 18 .leaf .leaf) .leaf) (.node 31 10 (.node 30 17 .leaf .leaf) .leaf)) (.node 35 18 (.node 34 13 (.node 33 13 .leaf .leaf) .leaf) (.node 37 16 (.node 36 8 .leaf .leaf) .leaf))) (.node 44 18 (.node 41 17 (.node 40 14 (.node 39 13 .leaf .leaf) .leaf) (.node 43 17 (.node 42 15 .leaf .leaf) .leaf)) (.node 47 24 (.node 46 7 (.node 45 20 .leaf .leaf) .leaf) (.node 49 22 (.node 48 24 .leaf .leaf) .leaf))))) (.node 74 20 (.node 62 25 (.node 56 16 (.node 53 19 (.node 52 16 (.node 51 20 .leaf .leaf) .leaf) (.node 55 12 (.node 54 10 .leaf .leaf) .leaf)) (.node 59 15 (.node 58 14 (.node 57 16 .leaf .leaf) .leaf) (.node 61 15 (.node 60 19 .leaf .leaf) .leaf))) (.node 68 29 (.node 65 19 (.node 64 20 (.node 63 15 .leaf .leaf) .leaf) (.node 67 25 (.node 66 22 .leaf .leaf) .leaf)) (.node 71 19 (.node 70 29 (.node 69 27 .leaf .leaf) .leaf) (.node 73 20 (.node 72 15 .leaf .leaf) .leaf)))) (.node 86 6 (.node 80 14 (.node 77 21 (.node 76 22 (.node 75 27 .leaf .leaf) .leaf) (.node 79 22 (.node 78 15 .leaf .leaf) .leaf)) (.node 83 20 (.node 82 17 (.node 81 15 .leaf .leaf) .leaf) (.node 85 11 (.node 84 20 .leaf .leaf) .leaf))) (.node 92 13 (.node 89 14 (.node 88 17 (.node 87 12 .leaf .leaf) .leaf) (.node 91 11 (.node 90 16 .leaf .leaf) .leaf)) (.node 95 19 (.node 94 16 (.node 93 13 .leaf .leaf) .leaf) (.node 97 16 (.node 96 12 .leaf .leaf) .leaf))))))

theorem shape_consistent : shape.consistent = true := by decide +kernel

theorem gaps_exact : shape.gapsInSpan = [] := by decide +kernel

end Talmud.Bavli.Shevuot
