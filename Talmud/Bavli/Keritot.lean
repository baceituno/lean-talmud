import Talmud.Kernel.Structure

/-! # Babylonian Talmud: Keritot (כריתות) -/

namespace Talmud.Bavli.Keritot

def shape : TractateShape :=
  { tractate := .keritot
  , amudSegCounts := [0, 0, 5, 32, 32, 30, 33, 31, 30, 30, 24, 28, 25, 26, 21, 21, 31, 24, 18, 20, 22, 21, 13, 25, 22, 22, 20, 16, 28, 24, 20, 16, 26, 24, 19, 24, 18, 20, 11, 11, 25, 18, 22, 26, 18, 21, 16, 18, 21, 19, 31, 22, 26, 24, 32, 9]
  , firstAmud := 2
  , lastAmud := 55
  , nonEmptyAmudim := 54
  , totalSegments := 1211
  , totalWords := 26891 }

def tree : NatTree := (.node 29 24 (.node 15 21 (.node 8 30 (.node 5 30 (.node 3 32 (.node 2 5 .leaf .leaf) (.node 4 32 .leaf .leaf)) (.node 7 31 (.node 6 33 .leaf .leaf) .leaf)) (.node 12 25 (.node 10 24 (.node 9 30 .leaf .leaf) (.node 11 28 .leaf .leaf)) (.node 14 21 (.node 13 26 .leaf .leaf) .leaf))) (.node 22 13 (.node 19 20 (.node 17 24 (.node 16 31 .leaf .leaf) (.node 18 18 .leaf .leaf)) (.node 21 21 (.node 20 22 .leaf .leaf) .leaf)) (.node 26 20 (.node 24 22 (.node 23 25 .leaf .leaf) (.node 25 22 .leaf .leaf)) (.node 28 28 (.node 27 16 .leaf .leaf) .leaf)))) (.node 43 26 (.node 36 18 (.node 33 24 (.node 31 16 (.node 30 20 .leaf .leaf) (.node 32 26 .leaf .leaf)) (.node 35 24 (.node 34 19 .leaf .leaf) .leaf)) (.node 40 25 (.node 38 11 (.node 37 20 .leaf .leaf) (.node 39 11 .leaf .leaf)) (.node 42 22 (.node 41 18 .leaf .leaf) .leaf))) (.node 50 31 (.node 47 18 (.node 45 21 (.node 44 18 .leaf .leaf) (.node 46 16 .leaf .leaf)) (.node 49 19 (.node 48 21 .leaf .leaf) .leaf)) (.node 53 24 (.node 52 26 (.node 51 22 .leaf .leaf) .leaf) (.node 55 9 (.node 54 32 .leaf .leaf) .leaf)))))

theorem shape_consistent : shape.consistent = true := by decide +kernel

theorem gaps_exact : shape.gapsInSpan = [] := by decide +kernel

end Talmud.Bavli.Keritot
