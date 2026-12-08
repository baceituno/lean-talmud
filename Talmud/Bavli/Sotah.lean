import Talmud.Kernel.Structure

/-! # Babylonian Talmud: Sotah (סוטה) -/

namespace Talmud.Bavli.Sotah

def shape : TractateShape :=
  { tractate := .sotah
  , amudSegCounts := [0, 0, 13, 29, 24, 23, 21, 18, 21, 12, 19, 18, 22, 15, 14, 18, 15, 24, 23, 16, 21, 24, 23, 23, 17, 27, 16, 22, 13, 17, 13, 20, 25, 6, 13, 19, 15, 13, 17, 15, 17, 9, 13, 8, 9, 15, 15, 6, 22, 4, 16, 17, 10, 15, 22, 6, 17, 18, 14, 17, 20, 20, 13, 25, 16, 12, 11, 14, 23, 13, 14, 23, 11, 13, 15, 21, 6, 13, 16, 10, 25, 15, 16, 15, 13, 19, 13, 19, 26, 20, 23, 24, 20, 23, 22, 20, 19, 20]
  , firstAmud := 2
  , lastAmud := 97
  , nonEmptyAmudim := 96
  , totalSegments := 1635
  , totalWords := 39017 }

def tree : NatTree := (.node 50 16 (.node 26 16 (.node 14 14 (.node 8 21 (.node 5 23 (.node 3 29 (.node 2 13 .leaf .leaf) (.node 4 24 .leaf .leaf)) (.node 7 18 (.node 6 21 .leaf .leaf) .leaf)) (.node 11 18 (.node 10 19 (.node 9 12 .leaf .leaf) .leaf) (.node 13 15 (.node 12 22 .leaf .leaf) .leaf))) (.node 20 21 (.node 17 24 (.node 16 15 (.node 15 18 .leaf .leaf) .leaf) (.node 19 16 (.node 18 23 .leaf .leaf) .leaf)) (.node 23 23 (.node 22 23 (.node 21 24 .leaf .leaf) .leaf) (.node 25 27 (.node 24 17 .leaf .leaf) .leaf)))) (.node 38 17 (.node 32 25 (.node 29 17 (.node 28 13 (.node 27 22 .leaf .leaf) .leaf) (.node 31 20 (.node 30 13 .leaf .leaf) .leaf)) (.node 35 19 (.node 34 13 (.node 33 6 .leaf .leaf) .leaf) (.node 37 13 (.node 36 15 .leaf .leaf) .leaf))) (.node 44 9 (.node 41 9 (.node 40 17 (.node 39 15 .leaf .leaf) .leaf) (.node 43 8 (.node 42 13 .leaf .leaf) .leaf)) (.node 47 6 (.node 46 15 (.node 45 15 .leaf .leaf) .leaf) (.node 49 4 (.node 48 22 .leaf .leaf) .leaf))))) (.node 74 15 (.node 62 13 (.node 56 17 (.node 53 15 (.node 52 10 (.node 51 17 .leaf .leaf) .leaf) (.node 55 6 (.node 54 22 .leaf .leaf) .leaf)) (.node 59 17 (.node 58 14 (.node 57 18 .leaf .leaf) .leaf) (.node 61 20 (.node 60 20 .leaf .leaf) .leaf))) (.node 68 23 (.node 65 12 (.node 64 16 (.node 63 25 .leaf .leaf) .leaf) (.node 67 14 (.node 66 11 .leaf .leaf) .leaf)) (.node 71 23 (.node 70 14 (.node 69 13 .leaf .leaf) .leaf) (.node 73 13 (.node 72 11 .leaf .leaf) .leaf)))) (.node 86 13 (.node 80 25 (.node 77 13 (.node 76 6 (.node 75 21 .leaf .leaf) .leaf) (.node 79 10 (.node 78 16 .leaf .leaf) .leaf)) (.node 83 15 (.node 82 16 (.node 81 15 .leaf .leaf) .leaf) (.node 85 19 (.node 84 13 .leaf .leaf) .leaf))) (.node 92 20 (.node 89 20 (.node 88 26 (.node 87 19 .leaf .leaf) .leaf) (.node 91 24 (.node 90 23 .leaf .leaf) .leaf)) (.node 95 20 (.node 94 22 (.node 93 23 .leaf .leaf) .leaf) (.node 97 20 (.node 96 19 .leaf .leaf) .leaf))))))

theorem shape_consistent : shape.consistent = true := by decide +kernel

theorem gaps_exact : shape.gapsInSpan = [] := by decide +kernel

end Talmud.Bavli.Sotah
