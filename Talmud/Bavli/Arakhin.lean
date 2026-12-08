import Talmud.Kernel.Structure

/-! # Babylonian Talmud: Arakhin (ערכין) -/

namespace Talmud.Bavli.Arakhin

def shape : TractateShape :=
  { tractate := .arakhin
  , amudSegCounts := [0, 0, 17, 18, 17, 17, 20, 28, 21, 20, 16, 18, 21, 24, 14, 17, 6, 16, 14, 18, 20, 23, 16, 11, 11, 21, 20, 25, 21, 27, 23, 24, 20, 17, 18, 15, 14, 19, 32, 10, 15, 17, 27, 13, 15, 15, 18, 12, 17, 22, 16, 21, 17, 21, 17, 14, 24, 13, 20, 23, 13, 19, 13, 18, 21, 24, 9]
  , firstAmud := 2
  , lastAmud := 66
  , nonEmptyAmudim := 65
  , totalSegments := 1183
  , totalWords := 24929 }

def tree : NatTree := (.node 34 18 (.node 18 14 (.node 10 16 (.node 6 20 (.node 4 17 (.node 3 18 (.node 2 17 .leaf .leaf) .leaf) (.node 5 17 .leaf .leaf)) (.node 8 21 (.node 7 28 .leaf .leaf) (.node 9 20 .leaf .leaf))) (.node 14 14 (.node 12 21 (.node 11 18 .leaf .leaf) (.node 13 24 .leaf .leaf)) (.node 16 6 (.node 15 17 .leaf .leaf) (.node 17 16 .leaf .leaf)))) (.node 26 20 (.node 22 16 (.node 20 20 (.node 19 18 .leaf .leaf) (.node 21 23 .leaf .leaf)) (.node 24 11 (.node 23 11 .leaf .leaf) (.node 25 21 .leaf .leaf))) (.node 30 23 (.node 28 21 (.node 27 25 .leaf .leaf) (.node 29 27 .leaf .leaf)) (.node 32 20 (.node 31 24 .leaf .leaf) (.node 33 17 .leaf .leaf))))) (.node 51 21 (.node 43 13 (.node 39 10 (.node 37 19 (.node 36 14 (.node 35 15 .leaf .leaf) .leaf) (.node 38 32 .leaf .leaf)) (.node 41 17 (.node 40 15 .leaf .leaf) (.node 42 27 .leaf .leaf))) (.node 47 12 (.node 45 15 (.node 44 15 .leaf .leaf) (.node 46 18 .leaf .leaf)) (.node 49 22 (.node 48 17 .leaf .leaf) (.node 50 16 .leaf .leaf)))) (.node 59 23 (.node 55 14 (.node 53 21 (.node 52 17 .leaf .leaf) (.node 54 17 .leaf .leaf)) (.node 57 13 (.node 56 24 .leaf .leaf) (.node 58 20 .leaf .leaf))) (.node 63 18 (.node 61 19 (.node 60 13 .leaf .leaf) (.node 62 13 .leaf .leaf)) (.node 65 24 (.node 64 21 .leaf .leaf) (.node 66 9 .leaf .leaf))))))

theorem shape_consistent : shape.consistent = true := by decide +kernel

theorem gaps_exact : shape.gapsInSpan = [] := by decide +kernel

end Talmud.Bavli.Arakhin
