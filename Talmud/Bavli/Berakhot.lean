import Talmud.Kernel.Structure

/-! # Babylonian Talmud: Berakhot (ברכות) -/

namespace Talmud.Bavli.Berakhot

def shape : TractateShape :=
  { tractate := .berakhot
  , amudSegCounts := [0, 0, 14, 19, 15, 32, 19, 28, 24, 27, 25, 37, 36, 28, 30, 23, 29, 31, 32, 41, 27, 23, 28, 28, 37, 29, 21, 25, 26, 30, 23, 25, 17, 17, 14, 17, 23, 17, 10, 22, 17, 19, 25, 19, 21, 23, 23, 22, 27, 25, 21, 15, 17, 22, 19, 24, 27, 18, 19, 25, 28, 27, 33, 31, 37, 31, 15, 32, 21, 23, 24, 20, 15, 13, 16, 15, 14, 11, 15, 25, 12, 8, 10, 14, 19, 20, 17, 25, 16, 24, 14, 15, 16, 21, 10, 13, 22, 18, 24, 15, 22, 25, 19, 34, 34, 33, 16, 23, 17, 21, 19, 21, 22, 22, 17, 15, 15, 17, 30, 13, 29, 16, 22, 25, 27, 24, 15]
  , firstAmud := 2
  , lastAmud := 126
  , nonEmptyAmudim := 125
  , totalSegments := 2749
  , totalWords := 71041 }

def tree : NatTree := (.node 64 37 (.node 33 17 (.node 17 31 (.node 9 27 (.node 5 32 (.node 3 19 (.node 2 14 .leaf .leaf) (.node 4 15 .leaf .leaf)) (.node 7 28 (.node 6 19 .leaf .leaf) (.node 8 24 .leaf .leaf))) (.node 13 28 (.node 11 37 (.node 10 25 .leaf .leaf) (.node 12 36 .leaf .leaf)) (.node 15 23 (.node 14 30 .leaf .leaf) (.node 16 29 .leaf .leaf)))) (.node 25 29 (.node 21 23 (.node 19 41 (.node 18 32 .leaf .leaf) (.node 20 27 .leaf .leaf)) (.node 23 28 (.node 22 28 .leaf .leaf) (.node 24 37 .leaf .leaf))) (.node 29 30 (.node 27 25 (.node 26 21 .leaf .leaf) (.node 28 26 .leaf .leaf)) (.node 31 25 (.node 30 23 .leaf .leaf) (.node 32 17 .leaf .leaf))))) (.node 49 25 (.node 41 19 (.node 37 17 (.node 35 17 (.node 34 14 .leaf .leaf) (.node 36 23 .leaf .leaf)) (.node 39 22 (.node 38 10 .leaf .leaf) (.node 40 17 .leaf .leaf))) (.node 45 23 (.node 43 19 (.node 42 25 .leaf .leaf) (.node 44 21 .leaf .leaf)) (.node 47 22 (.node 46 23 .leaf .leaf) (.node 48 27 .leaf .leaf)))) (.node 57 18 (.node 53 22 (.node 51 15 (.node 50 21 .leaf .leaf) (.node 52 17 .leaf .leaf)) (.node 55 24 (.node 54 19 .leaf .leaf) (.node 56 27 .leaf .leaf))) (.node 61 27 (.node 59 25 (.node 58 19 .leaf .leaf) (.node 60 28 .leaf .leaf)) (.node 63 31 (.node 62 33 .leaf .leaf) .leaf))))) (.node 96 22 (.node 80 12 (.node 72 15 (.node 68 21 (.node 66 15 (.node 65 31 .leaf .leaf) (.node 67 32 .leaf .leaf)) (.node 70 24 (.node 69 23 .leaf .leaf) (.node 71 20 .leaf .leaf))) (.node 76 14 (.node 74 16 (.node 73 13 .leaf .leaf) (.node 75 15 .leaf .leaf)) (.node 78 15 (.node 77 11 .leaf .leaf) (.node 79 25 .leaf .leaf)))) (.node 88 16 (.node 84 19 (.node 82 10 (.node 81 8 .leaf .leaf) (.node 83 14 .leaf .leaf)) (.node 86 17 (.node 85 20 .leaf .leaf) (.node 87 25 .leaf .leaf))) (.node 92 16 (.node 90 14 (.node 89 24 .leaf .leaf) (.node 91 15 .leaf .leaf)) (.node 94 10 (.node 93 21 .leaf .leaf) (.node 95 13 .leaf .leaf))))) (.node 112 22 (.node 104 34 (.node 100 22 (.node 98 24 (.node 97 18 .leaf .leaf) (.node 99 15 .leaf .leaf)) (.node 102 19 (.node 101 25 .leaf .leaf) (.node 103 34 .leaf .leaf))) (.node 108 17 (.node 106 16 (.node 105 33 .leaf .leaf) (.node 107 23 .leaf .leaf)) (.node 110 19 (.node 109 21 .leaf .leaf) (.node 111 21 .leaf .leaf)))) (.node 120 29 (.node 116 15 (.node 114 17 (.node 113 22 .leaf .leaf) (.node 115 15 .leaf .leaf)) (.node 118 30 (.node 117 17 .leaf .leaf) (.node 119 13 .leaf .leaf))) (.node 124 27 (.node 122 22 (.node 121 16 .leaf .leaf) (.node 123 25 .leaf .leaf)) (.node 126 15 (.node 125 24 .leaf .leaf) .leaf))))))

theorem shape_consistent : shape.consistent = true := by decide +kernel

theorem gaps_exact : shape.gapsInSpan = [] := by decide +kernel

end Talmud.Bavli.Berakhot
