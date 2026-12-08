import Talmud.Kernel.Structure

/-! # Babylonian Talmud: Rosh Hashanah (ראש השנה) -/

namespace Talmud.Bavli.RoshHashanah

def shape : TractateShape :=
  { tractate := .roshHashanah
  , amudSegCounts := [0, 0, 8, 13, 16, 12, 15, 16, 9, 16, 19, 18, 21, 17, 17, 12, 8, 13, 7, 10, 18, 7, 10, 13, 16, 12, 11, 11, 14, 12, 17, 15, 16, 19, 17, 17, 7, 16, 21, 14, 10, 13, 14, 16, 14, 14, 20, 14, 16, 19, 21, 12, 18, 17, 18, 25, 18, 16, 24, 15, 19, 17, 23, 26, 9, 14, 24, 16, 13]
  , firstAmud := 2
  , lastAmud := 68
  , nonEmptyAmudim := 67
  , totalSegments := 1025
  , totalWords := 23747 }

def tree : NatTree := (.node 35 17 (.node 18 7 (.node 10 19 (.node 6 15 (.node 4 16 (.node 3 13 (.node 2 8 .leaf .leaf) .leaf) (.node 5 12 .leaf .leaf)) (.node 8 9 (.node 7 16 .leaf .leaf) (.node 9 16 .leaf .leaf))) (.node 14 17 (.node 12 21 (.node 11 18 .leaf .leaf) (.node 13 17 .leaf .leaf)) (.node 16 8 (.node 15 12 .leaf .leaf) (.node 17 13 .leaf .leaf)))) (.node 27 11 (.node 23 13 (.node 21 7 (.node 20 18 (.node 19 10 .leaf .leaf) .leaf) (.node 22 10 .leaf .leaf)) (.node 25 12 (.node 24 16 .leaf .leaf) (.node 26 11 .leaf .leaf))) (.node 31 15 (.node 29 12 (.node 28 14 .leaf .leaf) (.node 30 17 .leaf .leaf)) (.node 33 19 (.node 32 16 .leaf .leaf) (.node 34 17 .leaf .leaf))))) (.node 52 18 (.node 44 14 (.node 40 10 (.node 38 21 (.node 37 16 (.node 36 7 .leaf .leaf) .leaf) (.node 39 14 .leaf .leaf)) (.node 42 14 (.node 41 13 .leaf .leaf) (.node 43 16 .leaf .leaf))) (.node 48 16 (.node 46 20 (.node 45 14 .leaf .leaf) (.node 47 14 .leaf .leaf)) (.node 50 21 (.node 49 19 .leaf .leaf) (.node 51 12 .leaf .leaf)))) (.node 61 17 (.node 57 16 (.node 55 25 (.node 54 18 (.node 53 17 .leaf .leaf) .leaf) (.node 56 18 .leaf .leaf)) (.node 59 15 (.node 58 24 .leaf .leaf) (.node 60 19 .leaf .leaf))) (.node 65 14 (.node 63 26 (.node 62 23 .leaf .leaf) (.node 64 9 .leaf .leaf)) (.node 67 16 (.node 66 24 .leaf .leaf) (.node 68 13 .leaf .leaf))))))

theorem shape_consistent : shape.consistent = true := by decide +kernel

theorem gaps_exact : shape.gapsInSpan = [] := by decide +kernel

end Talmud.Bavli.RoshHashanah
