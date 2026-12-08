import Talmud.Kernel.Structure

/-! # Babylonian Talmud: Niddah (נדה) -/

namespace Talmud.Bavli.Niddah

def shape : TractateShape :=
  { tractate := .niddah
  , amudSegCounts := [0, 0, 6, 18, 22, 19, 16, 19, 16, 15, 13, 15, 11, 20, 17, 21, 20, 15, 7, 18, 15, 16, 13, 11, 25, 24, 16, 24, 23, 14, 21, 17, 23, 12, 16, 14, 25, 21, 26, 24, 19, 25, 14, 24, 25, 17, 19, 21, 27, 21, 21, 13, 17, 16, 18, 19, 25, 14, 21, 27, 25, 22, 15, 16, 24, 21, 14, 18, 14, 28, 17, 25, 19, 21, 19, 19, 17, 12, 19, 6, 12, 21, 20, 23, 20, 28, 18, 15, 24, 21, 24, 19, 18, 23, 21, 17, 10, 18, 15, 17, 20, 20, 25, 22, 19, 21, 13, 19, 17, 22, 23, 25, 17, 23, 18, 24, 17, 22, 23, 21, 21, 14, 12, 15, 17, 23, 15, 19, 12, 20, 26, 11, 9, 18, 15, 22, 22, 21, 10, 15, 19, 19, 18, 19, 16]
  , firstAmud := 2
  , lastAmud := 144
  , nonEmptyAmudim := 143
  , totalSegments := 2665
  , totalWords := 51636 }

def tree : NatTree := (.node 73 21 (.node 37 21 (.node 19 18 (.node 10 13 (.node 6 16 (.node 4 22 (.node 3 18 (.node 2 6 .leaf .leaf) .leaf) (.node 5 19 .leaf .leaf)) (.node 8 16 (.node 7 19 .leaf .leaf) (.node 9 15 .leaf .leaf))) (.node 15 21 (.node 13 20 (.node 12 11 (.node 11 15 .leaf .leaf) .leaf) (.node 14 17 .leaf .leaf)) (.node 17 15 (.node 16 20 .leaf .leaf) (.node 18 7 .leaf .leaf)))) (.node 28 23 (.node 24 25 (.node 22 13 (.node 21 16 (.node 20 15 .leaf .leaf) .leaf) (.node 23 11 .leaf .leaf)) (.node 26 16 (.node 25 24 .leaf .leaf) (.node 27 24 .leaf .leaf))) (.node 33 12 (.node 31 17 (.node 30 21 (.node 29 14 .leaf .leaf) .leaf) (.node 32 23 .leaf .leaf)) (.node 35 14 (.node 34 16 .leaf .leaf) (.node 36 25 .leaf .leaf))))) (.node 55 19 (.node 46 19 (.node 42 14 (.node 40 19 (.node 39 24 (.node 38 26 .leaf .leaf) .leaf) (.node 41 25 .leaf .leaf)) (.node 44 25 (.node 43 24 .leaf .leaf) (.node 45 17 .leaf .leaf))) (.node 51 13 (.node 49 21 (.node 48 27 (.node 47 21 .leaf .leaf) .leaf) (.node 50 21 .leaf .leaf)) (.node 53 16 (.node 52 17 .leaf .leaf) (.node 54 18 .leaf .leaf)))) (.node 64 24 (.node 60 25 (.node 58 21 (.node 57 14 (.node 56 25 .leaf .leaf) .leaf) (.node 59 27 .leaf .leaf)) (.node 62 15 (.node 61 22 .leaf .leaf) (.node 63 16 .leaf .leaf))) (.node 69 28 (.node 67 18 (.node 66 14 (.node 65 21 .leaf .leaf) .leaf) (.node 68 14 .leaf .leaf)) (.node 71 25 (.node 70 17 .leaf .leaf) (.node 72 19 .leaf .leaf)))))) (.node 109 22 (.node 91 19 (.node 82 20 (.node 78 19 (.node 76 17 (.node 75 19 (.node 74 19 .leaf .leaf) .leaf) (.node 77 12 .leaf .leaf)) (.node 80 12 (.node 79 6 .leaf .leaf) (.node 81 21 .leaf .leaf))) (.node 87 15 (.node 85 28 (.node 84 20 (.node 83 23 .leaf .leaf) .leaf) (.node 86 18 .leaf .leaf)) (.node 89 21 (.node 88 24 .leaf .leaf) (.node 90 24 .leaf .leaf)))) (.node 100 20 (.node 96 10 (.node 94 21 (.node 93 23 (.node 92 18 .leaf .leaf) .leaf) (.node 95 17 .leaf .leaf)) (.node 98 15 (.node 97 18 .leaf .leaf) (.node 99 17 .leaf .leaf))) (.node 105 21 (.node 103 22 (.node 102 25 (.node 101 20 .leaf .leaf) .leaf) (.node 104 19 .leaf .leaf)) (.node 107 19 (.node 106 13 .leaf .leaf) (.node 108 17 .leaf .leaf))))) (.node 127 19 (.node 118 23 (.node 114 18 (.node 112 17 (.node 111 25 (.node 110 23 .leaf .leaf) .leaf) (.node 113 23 .leaf .leaf)) (.node 116 17 (.node 115 24 .leaf .leaf) (.node 117 22 .leaf .leaf))) (.node 123 15 (.node 121 14 (.node 120 21 (.node 119 21 .leaf .leaf) .leaf) (.node 122 12 .leaf .leaf)) (.node 125 23 (.node 124 17 .leaf .leaf) (.node 126 15 .leaf .leaf)))) (.node 136 22 (.node 132 9 (.node 130 26 (.node 129 20 (.node 128 12 .leaf .leaf) .leaf) (.node 131 11 .leaf .leaf)) (.node 134 15 (.node 133 18 .leaf .leaf) (.node 135 22 .leaf .leaf))) (.node 141 19 (.node 139 15 (.node 138 10 (.node 137 21 .leaf .leaf) .leaf) (.node 140 19 .leaf .leaf)) (.node 143 19 (.node 142 18 .leaf .leaf) (.node 144 16 .leaf .leaf)))))))

theorem shape_consistent : shape.consistent = true := by decide +kernel

theorem gaps_exact : shape.gapsInSpan = [] := by decide +kernel

end Talmud.Bavli.Niddah
