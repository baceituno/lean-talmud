import Talmud.Kernel.Structure

/-! # Babylonian Talmud: Temurah (תמורה) -/

namespace Talmud.Bavli.Temurah

def shape : TractateShape :=
  { tractate := .temurah
  , amudSegCounts := [0, 0, 11, 12, 19, 20, 9, 14, 17, 25, 15, 23, 17, 16, 17, 14, 21, 19, 13, 17, 15, 19, 14, 13, 17, 17, 24, 22, 9, 20, 24, 8, 22, 21, 19, 20, 11, 16, 19, 19, 22, 15, 18, 24, 12, 16, 30, 10, 20, 18, 15, 11, 19, 19, 21, 22, 19, 27, 14, 27, 14, 21, 12, 18, 20, 17, 21]
  , firstAmud := 2
  , lastAmud := 66
  , nonEmptyAmudim := 65
  , totalSegments := 1150
  , totalWords := 23660 }

def tree : NatTree := (.node 34 19 (.node 18 13 (.node 10 15 (.node 6 9 (.node 4 19 (.node 3 12 (.node 2 11 .leaf .leaf) .leaf) (.node 5 20 .leaf .leaf)) (.node 8 17 (.node 7 14 .leaf .leaf) (.node 9 25 .leaf .leaf))) (.node 14 17 (.node 12 17 (.node 11 23 .leaf .leaf) (.node 13 16 .leaf .leaf)) (.node 16 21 (.node 15 14 .leaf .leaf) (.node 17 19 .leaf .leaf)))) (.node 26 24 (.node 22 14 (.node 20 15 (.node 19 17 .leaf .leaf) (.node 21 19 .leaf .leaf)) (.node 24 17 (.node 23 13 .leaf .leaf) (.node 25 17 .leaf .leaf))) (.node 30 24 (.node 28 9 (.node 27 22 .leaf .leaf) (.node 29 20 .leaf .leaf)) (.node 32 22 (.node 31 8 .leaf .leaf) (.node 33 21 .leaf .leaf))))) (.node 51 11 (.node 43 24 (.node 39 19 (.node 37 16 (.node 36 11 (.node 35 20 .leaf .leaf) .leaf) (.node 38 19 .leaf .leaf)) (.node 41 15 (.node 40 22 .leaf .leaf) (.node 42 18 .leaf .leaf))) (.node 47 10 (.node 45 16 (.node 44 12 .leaf .leaf) (.node 46 30 .leaf .leaf)) (.node 49 18 (.node 48 20 .leaf .leaf) (.node 50 15 .leaf .leaf)))) (.node 59 27 (.node 55 22 (.node 53 19 (.node 52 19 .leaf .leaf) (.node 54 21 .leaf .leaf)) (.node 57 27 (.node 56 19 .leaf .leaf) (.node 58 14 .leaf .leaf))) (.node 63 18 (.node 61 21 (.node 60 14 .leaf .leaf) (.node 62 12 .leaf .leaf)) (.node 65 17 (.node 64 20 .leaf .leaf) (.node 66 21 .leaf .leaf))))))

theorem shape_consistent : shape.consistent = true := by decide +kernel

theorem gaps_exact : shape.gapsInSpan = [] := by decide +kernel

end Talmud.Bavli.Temurah
