import Talmud.Kernel.Structure

/-! # Babylonian Talmud: Sukkah (סוכה) -/

namespace Talmud.Bavli.Sukkah

def shape : TractateShape :=
  { tractate := .sukkah
  , amudSegCounts := [0, 0, 14, 19, 14, 13, 15, 17, 13, 15, 12, 17, 19, 21, 10, 10, 13, 13, 15, 14, 15, 16, 14, 7, 14, 12, 16, 15, 15, 5, 11, 13, 11, 14, 16, 4, 16, 14, 11, 14, 7, 13, 10, 10, 11, 5, 11, 15, 11, 10, 15, 10, 14, 14, 13, 10, 15, 7, 8, 5, 18, 15, 14, 22, 17, 17, 14, 9, 13, 15, 10, 11, 9, 10, 10, 8, 6, 7, 9, 12, 11, 14, 12, 10, 13, 15, 11, 10, 7, 13, 13, 14, 12, 11, 9, 12, 4, 14, 6, 8, 17, 13, 13, 17, 13, 13, 11, 13, 11, 16, 19, 9]
  , firstAmud := 2
  , lastAmud := 111
  , nonEmptyAmudim := 110
  , totalSegments := 1361
  , totalWords := 32865 }

def tree : NatTree := (.node 57 7 (.node 29 5 (.node 15 10 (.node 8 13 (.node 5 13 (.node 3 19 (.node 2 14 .leaf .leaf) (.node 4 14 .leaf .leaf)) (.node 7 17 (.node 6 15 .leaf .leaf) .leaf)) (.node 12 19 (.node 10 12 (.node 9 15 .leaf .leaf) (.node 11 17 .leaf .leaf)) (.node 14 10 (.node 13 21 .leaf .leaf) .leaf))) (.node 22 14 (.node 19 14 (.node 17 13 (.node 16 13 .leaf .leaf) (.node 18 15 .leaf .leaf)) (.node 21 16 (.node 20 15 .leaf .leaf) .leaf)) (.node 26 16 (.node 24 14 (.node 23 7 .leaf .leaf) (.node 25 12 .leaf .leaf)) (.node 28 15 (.node 27 15 .leaf .leaf) .leaf)))) (.node 43 10 (.node 36 16 (.node 33 14 (.node 31 13 (.node 30 11 .leaf .leaf) (.node 32 11 .leaf .leaf)) (.node 35 4 (.node 34 16 .leaf .leaf) .leaf)) (.node 40 7 (.node 38 11 (.node 37 14 .leaf .leaf) (.node 39 14 .leaf .leaf)) (.node 42 10 (.node 41 13 .leaf .leaf) .leaf))) (.node 50 15 (.node 47 15 (.node 45 5 (.node 44 11 .leaf .leaf) (.node 46 11 .leaf .leaf)) (.node 49 10 (.node 48 11 .leaf .leaf) .leaf)) (.node 54 13 (.node 52 14 (.node 51 10 .leaf .leaf) (.node 53 14 .leaf .leaf)) (.node 56 15 (.node 55 10 .leaf .leaf) .leaf))))) (.node 85 15 (.node 71 11 (.node 64 17 (.node 61 15 (.node 59 5 (.node 58 8 .leaf .leaf) (.node 60 18 .leaf .leaf)) (.node 63 22 (.node 62 14 .leaf .leaf) .leaf)) (.node 68 13 (.node 66 14 (.node 65 17 .leaf .leaf) (.node 67 9 .leaf .leaf)) (.node 70 10 (.node 69 15 .leaf .leaf) .leaf))) (.node 78 9 (.node 75 8 (.node 73 10 (.node 72 9 .leaf .leaf) (.node 74 10 .leaf .leaf)) (.node 77 7 (.node 76 6 .leaf .leaf) .leaf)) (.node 82 12 (.node 80 11 (.node 79 12 .leaf .leaf) (.node 81 14 .leaf .leaf)) (.node 84 13 (.node 83 10 .leaf .leaf) .leaf)))) (.node 99 8 (.node 92 12 (.node 89 13 (.node 87 10 (.node 86 11 .leaf .leaf) (.node 88 7 .leaf .leaf)) (.node 91 14 (.node 90 13 .leaf .leaf) .leaf)) (.node 96 4 (.node 94 9 (.node 93 11 .leaf .leaf) (.node 95 12 .leaf .leaf)) (.node 98 6 (.node 97 14 .leaf .leaf) .leaf))) (.node 106 11 (.node 103 17 (.node 101 13 (.node 100 17 .leaf .leaf) (.node 102 13 .leaf .leaf)) (.node 105 13 (.node 104 13 .leaf .leaf) .leaf)) (.node 109 16 (.node 108 11 (.node 107 13 .leaf .leaf) .leaf) (.node 111 9 (.node 110 19 .leaf .leaf) .leaf))))))

theorem shape_consistent : shape.consistent = true := by decide +kernel

theorem gaps_exact : shape.gapsInSpan = [] := by decide +kernel

end Talmud.Bavli.Sukkah
