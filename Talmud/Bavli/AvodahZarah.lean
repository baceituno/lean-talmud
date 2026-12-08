import Talmud.Kernel.Structure

/-! # Babylonian Talmud: Avodah Zarah (עבודה זרה) -/

namespace Talmud.Bavli.AvodahZarah

def shape : TractateShape :=
  { tractate := .avodahZarah
  , amudSegCounts := [0, 0, 8, 18, 13, 18, 19, 19, 22, 11, 16, 18, 11, 18, 18, 19, 9, 5, 15, 16, 14, 12, 12, 7, 16, 12, 12, 11, 11, 15, 16, 17, 17, 14, 16, 18, 19, 16, 12, 19, 14, 5, 11, 12, 10, 11, 20, 20, 18, 11, 17, 13, 19, 12, 16, 13, 15, 15, 16, 11, 13, 12, 11, 8, 15, 13, 8, 16, 15, 21, 11, 20, 14, 18, 14, 19, 19, 19, 14, 14, 13, 15, 22, 19, 18, 20, 19, 15, 6, 16, 21, 12, 22, 18, 15, 20, 19, 21, 12, 13, 23, 24, 25, 17, 16, 18, 12, 22, 12, 7, 7, 5, 14, 8, 7, 9, 11, 5, 8, 12, 8, 16, 7, 12, 12, 13, 16, 16, 16, 11, 12, 7, 7, 8, 13, 18, 13, 12, 13, 12, 7, 17, 16, 11, 13, 18, 11, 9, 13, 21, 18, 5]
  , firstAmud := 2
  , lastAmud := 151
  , nonEmptyAmudim := 150
  , totalSegments := 2131
  , totalWords := 51582 }

def tree : NatTree := (.node 77 19 (.node 39 19 (.node 20 14 (.node 11 18 (.node 6 19 (.node 4 13 (.node 3 18 (.node 2 8 .leaf .leaf) .leaf) (.node 5 18 .leaf .leaf)) (.node 9 11 (.node 8 22 (.node 7 19 .leaf .leaf) .leaf) (.node 10 16 .leaf .leaf))) (.node 16 9 (.node 14 18 (.node 13 18 (.node 12 11 .leaf .leaf) .leaf) (.node 15 19 .leaf .leaf)) (.node 18 15 (.node 17 5 .leaf .leaf) (.node 19 16 .leaf .leaf)))) (.node 30 16 (.node 25 12 (.node 23 7 (.node 22 12 (.node 21 12 .leaf .leaf) .leaf) (.node 24 16 .leaf .leaf)) (.node 28 11 (.node 27 11 (.node 26 12 .leaf .leaf) .leaf) (.node 29 15 .leaf .leaf))) (.node 35 18 (.node 33 14 (.node 32 17 (.node 31 17 .leaf .leaf) .leaf) (.node 34 16 .leaf .leaf)) (.node 37 16 (.node 36 19 .leaf .leaf) (.node 38 12 .leaf .leaf))))) (.node 58 16 (.node 49 11 (.node 44 10 (.node 42 11 (.node 41 5 (.node 40 14 .leaf .leaf) .leaf) (.node 43 12 .leaf .leaf)) (.node 47 20 (.node 46 20 (.node 45 11 .leaf .leaf) .leaf) (.node 48 18 .leaf .leaf))) (.node 54 16 (.node 52 19 (.node 51 13 (.node 50 17 .leaf .leaf) .leaf) (.node 53 12 .leaf .leaf)) (.node 56 15 (.node 55 13 .leaf .leaf) (.node 57 15 .leaf .leaf)))) (.node 68 15 (.node 63 8 (.node 61 12 (.node 60 13 (.node 59 11 .leaf .leaf) .leaf) (.node 62 11 .leaf .leaf)) (.node 66 8 (.node 65 13 (.node 64 15 .leaf .leaf) .leaf) (.node 67 16 .leaf .leaf))) (.node 73 18 (.node 71 20 (.node 70 11 (.node 69 21 .leaf .leaf) .leaf) (.node 72 14 .leaf .leaf)) (.node 75 19 (.node 74 14 .leaf .leaf) (.node 76 19 .leaf .leaf)))))) (.node 115 9 (.node 96 19 (.node 87 15 (.node 82 22 (.node 80 13 (.node 79 14 (.node 78 14 .leaf .leaf) .leaf) (.node 81 15 .leaf .leaf)) (.node 85 20 (.node 84 18 (.node 83 19 .leaf .leaf) .leaf) (.node 86 19 .leaf .leaf))) (.node 92 22 (.node 90 21 (.node 89 16 (.node 88 6 .leaf .leaf) .leaf) (.node 91 12 .leaf .leaf)) (.node 94 15 (.node 93 18 .leaf .leaf) (.node 95 20 .leaf .leaf)))) (.node 106 12 (.node 101 24 (.node 99 13 (.node 98 12 (.node 97 21 .leaf .leaf) .leaf) (.node 100 23 .leaf .leaf)) (.node 104 16 (.node 103 17 (.node 102 25 .leaf .leaf) .leaf) (.node 105 18 .leaf .leaf))) (.node 111 5 (.node 109 7 (.node 108 12 (.node 107 22 .leaf .leaf) .leaf) (.node 110 7 .leaf .leaf)) (.node 113 8 (.node 112 14 .leaf .leaf) (.node 114 7 .leaf .leaf))))) (.node 134 13 (.node 125 13 (.node 120 8 (.node 118 8 (.node 117 5 (.node 116 11 .leaf .leaf) .leaf) (.node 119 12 .leaf .leaf)) (.node 123 12 (.node 122 7 (.node 121 16 .leaf .leaf) .leaf) (.node 124 12 .leaf .leaf))) (.node 130 12 (.node 128 16 (.node 127 16 (.node 126 16 .leaf .leaf) .leaf) (.node 129 11 .leaf .leaf)) (.node 132 7 (.node 131 7 .leaf .leaf) (.node 133 8 .leaf .leaf)))) (.node 143 11 (.node 139 12 (.node 137 12 (.node 136 13 (.node 135 18 .leaf .leaf) .leaf) (.node 138 13 .leaf .leaf)) (.node 141 17 (.node 140 7 .leaf .leaf) (.node 142 16 .leaf .leaf))) (.node 148 13 (.node 146 11 (.node 145 18 (.node 144 13 .leaf .leaf) .leaf) (.node 147 9 .leaf .leaf)) (.node 150 18 (.node 149 21 .leaf .leaf) (.node 151 5 .leaf .leaf)))))))

theorem shape_consistent : shape.consistent = true := by decide +kernel

theorem gaps_exact : shape.gapsInSpan = [] := by decide +kernel

end Talmud.Bavli.AvodahZarah
