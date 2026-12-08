import Talmud.Kernel.Structure

/-! # Babylonian Talmud: Beitzah (ביצה) -/

namespace Talmud.Bavli.Beitzah

def shape : TractateShape :=
  { tractate := .beitzah
  , amudSegCounts := [0, 0, 11, 15, 13, 18, 20, 13, 10, 13, 14, 12, 20, 24, 11, 20, 9, 14, 19, 15, 21, 16, 11, 19, 15, 15, 13, 16, 15, 21, 18, 13, 14, 16, 15, 12, 17, 16, 13, 14, 15, 17, 17, 16, 15, 13, 20, 10, 17, 16, 7, 20, 15, 13, 20, 16, 17, 10, 14, 14, 8, 11, 17, 15, 10, 12, 12, 6, 13, 15, 22, 18, 21, 19, 9, 12, 16, 11, 17, 4]
  , firstAmud := 2
  , lastAmud := 79
  , nonEmptyAmudim := 78
  , totalSegments := 1151
  , totalWords := 25680 }

def tree : NatTree := (.node 41 17 (.node 21 16 (.node 11 12 (.node 6 20 (.node 4 13 (.node 3 15 (.node 2 11 .leaf .leaf) .leaf) (.node 5 18 .leaf .leaf)) (.node 9 13 (.node 8 10 (.node 7 13 .leaf .leaf) .leaf) (.node 10 14 .leaf .leaf))) (.node 16 9 (.node 14 11 (.node 13 24 (.node 12 20 .leaf .leaf) .leaf) (.node 15 20 .leaf .leaf)) (.node 19 15 (.node 18 19 (.node 17 14 .leaf .leaf) .leaf) (.node 20 21 .leaf .leaf)))) (.node 31 13 (.node 26 13 (.node 24 15 (.node 23 19 (.node 22 11 .leaf .leaf) .leaf) (.node 25 15 .leaf .leaf)) (.node 29 21 (.node 28 15 (.node 27 16 .leaf .leaf) .leaf) (.node 30 18 .leaf .leaf))) (.node 36 17 (.node 34 15 (.node 33 16 (.node 32 14 .leaf .leaf) .leaf) (.node 35 12 .leaf .leaf)) (.node 39 14 (.node 38 13 (.node 37 16 .leaf .leaf) .leaf) (.node 40 15 .leaf .leaf))))) (.node 61 11 (.node 51 20 (.node 46 20 (.node 44 15 (.node 43 16 (.node 42 17 .leaf .leaf) .leaf) (.node 45 13 .leaf .leaf)) (.node 49 16 (.node 48 17 (.node 47 10 .leaf .leaf) .leaf) (.node 50 7 .leaf .leaf))) (.node 56 17 (.node 54 20 (.node 53 13 (.node 52 15 .leaf .leaf) .leaf) (.node 55 16 .leaf .leaf)) (.node 59 14 (.node 58 14 (.node 57 10 .leaf .leaf) .leaf) (.node 60 8 .leaf .leaf)))) (.node 71 18 (.node 66 12 (.node 64 10 (.node 63 15 (.node 62 17 .leaf .leaf) .leaf) (.node 65 12 .leaf .leaf)) (.node 69 15 (.node 68 13 (.node 67 6 .leaf .leaf) .leaf) (.node 70 22 .leaf .leaf))) (.node 76 16 (.node 74 9 (.node 73 19 (.node 72 21 .leaf .leaf) .leaf) (.node 75 12 .leaf .leaf)) (.node 78 17 (.node 77 11 .leaf .leaf) (.node 79 4 .leaf .leaf))))))

theorem shape_consistent : shape.consistent = true := by decide +kernel

theorem gaps_exact : shape.gapsInSpan = [] := by decide +kernel

end Talmud.Bavli.Beitzah
