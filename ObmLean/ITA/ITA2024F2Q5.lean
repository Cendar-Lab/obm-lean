import Mathlib.Tactic

/-!
# Vestibular ITA (2024) — 2ª Fase, Matemática, Questão 5

- **Fonte oficial:** https://vestibular.ita.br/provas/matematica_2024_2f.pdf
- **Enunciado:** Encontre e caracterize formalmente todas as raízes em `ℂ` do
  polinômio `p(x) = x^4 - 4*x^3 + 9*x^2 - 10*x - 14`, explorando a simetria
  `p(1 + x) = p(1 - x)`.
- **Autoria:** formalizado com assistência de IA (Cendar Lab), verificado pelo
  kernel Lean 4.36.0.

## Ideia da prova
Centrando em torno de `z = 1`, o polinômio se fatora como
`p(z) = ((z - 1)^2 - 3) * ((z - 1)^2 + 6)`, donde `p(1 + x) = p(1 - x)` e
suas quatro raízes complexas são `1 ± √3` e `1 ± i√6`.
-/

namespace ObmLean.ITA

def pITA2024Q5 (z : ℂ) : ℂ :=
  z ^ 4 - 4 * z ^ 3 + 9 * z ^ 2 - 10 * z - 14

theorem ita2024_f2_q5_simetria (x : ℂ) :
    pITA2024Q5 (1 + x) = pITA2024Q5 (1 - x) := by
  dsimp [pITA2024Q5]
  ring

theorem ita2024_f2_q5_fatoracao (z : ℂ) :
    pITA2024Q5 z = ((z - 1) ^ 2 - 3) * ((z - 1) ^ 2 + 6) := by
  dsimp [pITA2024Q5]
  ring

theorem ita2024_f2_q5 (z : ℂ) :
    pITA2024Q5 z = 0 ↔
      z = 1 + (Real.sqrt 3 : ℂ) ∨
      z = 1 - (Real.sqrt 3 : ℂ) ∨
      z = 1 + Complex.I * (Real.sqrt 6 : ℂ) ∨
      z = 1 - Complex.I * (Real.sqrt 6 : ℂ) := by
  have hs3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hs6 : (Real.sqrt 6 : ℂ) ^ 2 = 6 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)
  have hlin :
      pITA2024Q5 z =
        (z - (1 + (Real.sqrt 3 : ℂ))) *
        (z - (1 - (Real.sqrt 3 : ℂ))) *
        (z - (1 + Complex.I * (Real.sqrt 6 : ℂ))) *
        (z - (1 - Complex.I * (Real.sqrt 6 : ℂ))) := by
    calc
      pITA2024Q5 z = ((z - 1) ^ 2 - 3) * ((z - 1) ^ 2 + 6) := ita2024_f2_q5_fatoracao z
      _ = ((z - 1) ^ 2 - (Real.sqrt 3 : ℂ) ^ 2) *
            ((z - 1) ^ 2 - (Complex.I * (Real.sqrt 6 : ℂ)) ^ 2) := by
          rw [hs3, mul_pow, Complex.I_sq, hs6]
          ring
      _ = (z - (1 + (Real.sqrt 3 : ℂ))) *
            (z - (1 - (Real.sqrt 3 : ℂ))) *
            (z - (1 + Complex.I * (Real.sqrt 6 : ℂ))) *
            (z - (1 - Complex.I * (Real.sqrt 6 : ℂ))) := by ring
  rw [hlin]
  simp only [mul_eq_zero, sub_eq_zero, or_assoc]

end ObmLean.ITA
