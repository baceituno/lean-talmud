import Talmud.Kernel.Structure

/-! # Babylonian Talmud: Bekhorot (בכורות) -/

namespace Talmud.Bavli.Bekhorot

def shape : TractateShape :=
  { tractate := .bekhorot
  , amudSegCounts := [0, 0, 12, 22, 19, 15, 13, 24, 20, 29, 22, 24, 24, 20, 17, 21, 13, 23, 12, 33, 26, 11, 25, 27, 26, 14, 9, 19, 20, 13, 15, 13, 22, 8, 15, 19, 8, 13, 13, 9, 5, 10, 11, 3, 8, 13, 19, 8, 17, 18, 15, 21, 11, 7, 15, 17, 13, 15, 13, 18, 16, 20, 25, 11, 17, 21, 11, 18, 22, 16, 21, 22, 20, 21, 21, 19, 23, 16, 24, 18, 23, 10, 12, 18, 22, 18, 23, 18, 21, 19, 11, 14, 23, 16, 8, 19, 13, 12, 10, 11, 20, 12, 8, 18, 11, 17, 5, 15, 22, 10, 12, 21, 19, 11, 20, 12, 8, 17, 16, 21, 14]
  , firstAmud := 2
  , lastAmud := 120
  , nonEmptyAmudim := 119
  , totalSegments := 1957
  , totalWords := 41315 }

def tree : NatTree := (.node 61 20 (.node 31 13 (.node 16 13 (.node 9 29 (.node 5 15 (.node 3 22 (.node 2 12 .leaf .leaf) (.node 4 19 .leaf .leaf)) (.node 7 24 (.node 6 13 .leaf .leaf) (.node 8 20 .leaf .leaf))) (.node 13 20 (.node 11 24 (.node 10 22 .leaf .leaf) (.node 12 24 .leaf .leaf)) (.node 15 21 (.node 14 17 .leaf .leaf) .leaf))) (.node 24 26 (.node 20 26 (.node 18 12 (.node 17 23 .leaf .leaf) (.node 19 33 .leaf .leaf)) (.node 22 25 (.node 21 11 .leaf .leaf) (.node 23 27 .leaf .leaf))) (.node 28 20 (.node 26 9 (.node 25 14 .leaf .leaf) (.node 27 19 .leaf .leaf)) (.node 30 15 (.node 29 13 .leaf .leaf) .leaf)))) (.node 46 19 (.node 39 9 (.node 35 19 (.node 33 8 (.node 32 22 .leaf .leaf) (.node 34 15 .leaf .leaf)) (.node 37 13 (.node 36 8 .leaf .leaf) (.node 38 13 .leaf .leaf))) (.node 43 3 (.node 41 10 (.node 40 5 .leaf .leaf) (.node 42 11 .leaf .leaf)) (.node 45 13 (.node 44 8 .leaf .leaf) .leaf))) (.node 54 15 (.node 50 15 (.node 48 17 (.node 47 8 .leaf .leaf) (.node 49 18 .leaf .leaf)) (.node 52 11 (.node 51 21 .leaf .leaf) (.node 53 7 .leaf .leaf))) (.node 58 13 (.node 56 13 (.node 55 17 .leaf .leaf) (.node 57 15 .leaf .leaf)) (.node 60 16 (.node 59 18 .leaf .leaf) .leaf))))) (.node 91 14 (.node 76 23 (.node 69 16 (.node 65 21 (.node 63 11 (.node 62 25 .leaf .leaf) (.node 64 17 .leaf .leaf)) (.node 67 18 (.node 66 11 .leaf .leaf) (.node 68 22 .leaf .leaf))) (.node 73 21 (.node 71 22 (.node 70 21 .leaf .leaf) (.node 72 20 .leaf .leaf)) (.node 75 19 (.node 74 21 .leaf .leaf) .leaf))) (.node 84 22 (.node 80 23 (.node 78 24 (.node 77 16 .leaf .leaf) (.node 79 18 .leaf .leaf)) (.node 82 12 (.node 81 10 .leaf .leaf) (.node 83 18 .leaf .leaf))) (.node 88 21 (.node 86 23 (.node 85 18 .leaf .leaf) (.node 87 18 .leaf .leaf)) (.node 90 11 (.node 89 19 .leaf .leaf) .leaf)))) (.node 106 5 (.node 99 11 (.node 95 19 (.node 93 16 (.node 92 23 .leaf .leaf) (.node 94 8 .leaf .leaf)) (.node 97 12 (.node 96 13 .leaf .leaf) (.node 98 10 .leaf .leaf))) (.node 103 18 (.node 101 12 (.node 100 20 .leaf .leaf) (.node 102 8 .leaf .leaf)) (.node 105 17 (.node 104 11 .leaf .leaf) .leaf))) (.node 114 20 (.node 110 12 (.node 108 22 (.node 107 15 .leaf .leaf) (.node 109 10 .leaf .leaf)) (.node 112 19 (.node 111 21 .leaf .leaf) (.node 113 11 .leaf .leaf))) (.node 118 16 (.node 116 8 (.node 115 12 .leaf .leaf) (.node 117 17 .leaf .leaf)) (.node 120 14 (.node 119 21 .leaf .leaf) .leaf))))))

theorem shape_consistent : shape.consistent = true := by decide +kernel

theorem gaps_exact : shape.gapsInSpan = [] := by decide +kernel

end Talmud.Bavli.Bekhorot
