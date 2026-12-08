import Talmud.Kernel.Structure

/-! # Babylonian Talmud: Nazir (נזיר) -/

namespace Talmud.Bavli.Nazir

def shape : TractateShape :=
  { tractate := .nazir
  , amudSegCounts := [0, 0, 14, 10, 12, 13, 15, 21, 19, 8, 7, 10, 14, 6, 11, 12, 6, 10, 8, 5, 9, 12, 9, 10, 10, 4, 6, 10, 7, 11, 8, 7, 10, 10, 10, 10, 10, 9, 7, 6, 12, 12, 6, 9, 20, 13, 11, 11, 7, 8, 6, 7, 3, 8, 12, 11, 16, 11, 8, 11, 11, 12, 14, 10, 2, 0, 10, 13, 9, 12, 5, 8, 16, 18, 11, 8, 9, 8, 15, 8, 8, 2, 14, 10, 11, 8, 20, 7, 15, 10, 6, 12, 9, 10, 10, 14, 4, 6, 13, 8, 12, 11, 8, 11, 9, 11, 10, 6, 9, 2, 9, 15, 8, 8, 12, 12, 7, 11, 10, 10, 12, 11, 12, 13, 10, 13, 10, 12, 11, 13, 12, 5]
  , firstAmud := 2
  , lastAmud := 131
  , nonEmptyAmudim := 129
  , totalSegments := 1299
  , totalWords := 28571 }

def tree : NatTree := (.node 67 13 (.node 34 10 (.node 18 8 (.node 10 7 (.node 6 15 (.node 4 12 (.node 3 10 (.node 2 14 .leaf .leaf) .leaf) (.node 5 13 .leaf .leaf)) (.node 8 19 (.node 7 21 .leaf .leaf) (.node 9 8 .leaf .leaf))) (.node 14 11 (.node 12 14 (.node 11 10 .leaf .leaf) (.node 13 6 .leaf .leaf)) (.node 16 6 (.node 15 12 .leaf .leaf) (.node 17 10 .leaf .leaf)))) (.node 26 6 (.node 22 9 (.node 20 9 (.node 19 5 .leaf .leaf) (.node 21 12 .leaf .leaf)) (.node 24 10 (.node 23 10 .leaf .leaf) (.node 25 4 .leaf .leaf))) (.node 30 8 (.node 28 7 (.node 27 10 .leaf .leaf) (.node 29 11 .leaf .leaf)) (.node 32 10 (.node 31 7 .leaf .leaf) (.node 33 10 .leaf .leaf))))) (.node 50 6 (.node 42 6 (.node 38 7 (.node 36 10 (.node 35 10 .leaf .leaf) (.node 37 9 .leaf .leaf)) (.node 40 12 (.node 39 6 .leaf .leaf) (.node 41 12 .leaf .leaf))) (.node 46 11 (.node 44 20 (.node 43 9 .leaf .leaf) (.node 45 13 .leaf .leaf)) (.node 48 7 (.node 47 11 .leaf .leaf) (.node 49 8 .leaf .leaf)))) (.node 58 8 (.node 54 12 (.node 52 3 (.node 51 7 .leaf .leaf) (.node 53 8 .leaf .leaf)) (.node 56 16 (.node 55 11 .leaf .leaf) (.node 57 11 .leaf .leaf))) (.node 62 14 (.node 60 11 (.node 59 11 .leaf .leaf) (.node 61 12 .leaf .leaf)) (.node 64 2 (.node 63 10 .leaf .leaf) (.node 66 10 .leaf .leaf)))))) (.node 100 12 (.node 84 11 (.node 76 9 (.node 72 16 (.node 70 5 (.node 69 12 (.node 68 9 .leaf .leaf) .leaf) (.node 71 8 .leaf .leaf)) (.node 74 11 (.node 73 18 .leaf .leaf) (.node 75 8 .leaf .leaf))) (.node 80 8 (.node 78 15 (.node 77 8 .leaf .leaf) (.node 79 8 .leaf .leaf)) (.node 82 14 (.node 81 2 .leaf .leaf) (.node 83 10 .leaf .leaf)))) (.node 92 9 (.node 88 15 (.node 86 20 (.node 85 8 .leaf .leaf) (.node 87 7 .leaf .leaf)) (.node 90 6 (.node 89 10 .leaf .leaf) (.node 91 12 .leaf .leaf))) (.node 96 4 (.node 94 10 (.node 93 10 .leaf .leaf) (.node 95 14 .leaf .leaf)) (.node 98 13 (.node 97 6 .leaf .leaf) (.node 99 8 .leaf .leaf))))) (.node 116 7 (.node 108 9 (.node 104 9 (.node 102 8 (.node 101 11 .leaf .leaf) (.node 103 11 .leaf .leaf)) (.node 106 10 (.node 105 11 .leaf .leaf) (.node 107 6 .leaf .leaf))) (.node 112 8 (.node 110 9 (.node 109 2 .leaf .leaf) (.node 111 15 .leaf .leaf)) (.node 114 12 (.node 113 8 .leaf .leaf) (.node 115 12 .leaf .leaf)))) (.node 124 10 (.node 120 12 (.node 118 10 (.node 117 11 .leaf .leaf) (.node 119 10 .leaf .leaf)) (.node 122 12 (.node 121 11 .leaf .leaf) (.node 123 13 .leaf .leaf))) (.node 128 11 (.node 126 10 (.node 125 13 .leaf .leaf) (.node 127 12 .leaf .leaf)) (.node 130 12 (.node 129 13 .leaf .leaf) (.node 131 5 .leaf .leaf)))))))

theorem shape_consistent : shape.consistent = true := by decide +kernel

theorem gaps_exact : shape.gapsInSpan = [65] := by decide +kernel

end Talmud.Bavli.Nazir
