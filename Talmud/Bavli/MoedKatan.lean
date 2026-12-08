import Talmud.Kernel.Structure

/-! # Babylonian Talmud: Moed Katan (מועד קטן) -/

namespace Talmud.Bavli.MoedKatan

def shape : TractateShape :=
  { tractate := .moedKatan
  , amudSegCounts := [0, 0, 15, 19, 22, 13, 22, 18, 24, 20, 16, 16, 15, 13, 20, 12, 24, 21, 16, 14, 21, 13, 19, 23, 17, 16, 17, 21, 25, 18, 23, 29, 26, 19, 17, 24, 11, 13, 17, 17, 16, 20, 14, 23, 10, 12, 18, 12, 24, 15, 27, 25, 25, 19, 24, 29, 7]
  , firstAmud := 2
  , lastAmud := 56
  , nonEmptyAmudim := 55
  , totalSegments := 1026
  , totalWords := 22767 }

def tree : NatTree := (.node 29 18 (.node 15 12 (.node 8 24 (.node 5 13 (.node 3 19 (.node 2 15 .leaf .leaf) (.node 4 22 .leaf .leaf)) (.node 7 18 (.node 6 22 .leaf .leaf) .leaf)) (.node 12 15 (.node 10 16 (.node 9 20 .leaf .leaf) (.node 11 16 .leaf .leaf)) (.node 14 20 (.node 13 13 .leaf .leaf) .leaf))) (.node 22 19 (.node 19 14 (.node 17 21 (.node 16 24 .leaf .leaf) (.node 18 16 .leaf .leaf)) (.node 21 13 (.node 20 21 .leaf .leaf) .leaf)) (.node 26 17 (.node 24 17 (.node 23 23 .leaf .leaf) (.node 25 16 .leaf .leaf)) (.node 28 25 (.node 27 21 .leaf .leaf) .leaf)))) (.node 43 23 (.node 36 11 (.node 33 19 (.node 31 29 (.node 30 23 .leaf .leaf) (.node 32 26 .leaf .leaf)) (.node 35 24 (.node 34 17 .leaf .leaf) .leaf)) (.node 40 16 (.node 38 17 (.node 37 13 .leaf .leaf) (.node 39 17 .leaf .leaf)) (.node 42 14 (.node 41 20 .leaf .leaf) .leaf))) (.node 50 27 (.node 47 12 (.node 45 12 (.node 44 10 .leaf .leaf) (.node 46 18 .leaf .leaf)) (.node 49 15 (.node 48 24 .leaf .leaf) .leaf)) (.node 54 24 (.node 52 25 (.node 51 25 .leaf .leaf) (.node 53 19 .leaf .leaf)) (.node 56 7 (.node 55 29 .leaf .leaf) .leaf)))))

theorem shape_consistent : shape.consistent = true := by decide +kernel

theorem gaps_exact : shape.gapsInSpan = [] := by decide +kernel

end Talmud.Bavli.MoedKatan
