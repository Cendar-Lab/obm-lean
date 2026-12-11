import Mathlib.Tactic

/-!
# 48ª OBM (2026) — Fase Única, Nível 2, Problema 5

- **Fonte oficial:** https://www.obm.org.br/content/uploads/2026/10/Prova_2026_Nivel_2.pdf
- **Enunciado:**
  - `(a)` Determine todos os números reais `a` para os quais vale a desigualdade
    `√(12x + 13) ≥ ax + a + 1` para qualquer `x` real com `-1 ≤ x ≤ 1`.
  - `(b)` Prove que `√(12x + 13) + √(12y + 13) - 1 ≥ (x + y + 1)^2` para
    quaisquer `x, y` reais com `-1 ≤ x ≤ 1` e `-1 ≤ y ≤ 1`.
- **Autoria:** formalizado com assistência de IA (Cendar Lab), verificado pelo
  kernel Lean 4.36.0.

## Ideia da prova
Em `(a)`, avaliando em `x = 1` obtemos `2a + 1 ≤ √25 = 5`, logo `a ≤ 2`.
Reciprocamente, se `a ≤ 2` e `-1 ≤ x ≤ 1`, temos `x + 1 ≥ 0`, donde
`a * x + a + 1 = a * (x + 1) + 1 ≤ 2 * x + 3`, e como
`(12 * x + 13) - (2 * x + 3)^2 = 4 * (1 - x^2) ≥ 0`, segue `2x + 3 ≤ √(12x + 13)`.
Em `(b)`, aplicamos `(a)` com `a = 2` para `x` e `y`, obtendo
`√(12x + 13) + √(12y + 13) - 1 ≥ 2x + 2y + 5 ≥ (x + y + 1)^2`, pois a diferença é
`4 - (x + y)^2 ≥ 0` para `x, y ∈ [-1, 1]`.
-/

namespace ObmLean.OBM

theorem obm2026_n2_p5a (a : ℝ) :
    (∀ x : ℝ, -1 ≤ x → x ≤ 1 → a * x + a + 1 ≤ Real.sqrt (12 * x + 13)) ↔ a ≤ 2 := by
  constructor
  · intro h
    have h1 := h 1 (by norm_num) (by norm_num)
    have hsqrt : Real.sqrt (12 * (1 : ℝ) + 13) = 5 := by
      have : (12 * (1 : ℝ) + 13) = 5 ^ 2 := by norm_num
      rw [this, Real.sqrt_sq (by norm_num)]
    linarith
  · intro ha x hx1 hx2
    have hlin : a * x + a + 1 ≤ 2 * x + 3 := by nlinarith
    have hsq : (2 * x + 3) ^ 2 ≤ 12 * x + 13 := by nlinarith
    exact hlin.trans (Real.le_sqrt_of_sq_le hsq)

theorem obm2026_n2_p5b {x y : ℝ}
    (hx1 : -1 ≤ x) (hx2 : x ≤ 1)
    (hy1 : -1 ≤ y) (hy2 : y ≤ 1) :
    (x + y + 1) ^ 2 ≤ Real.sqrt (12 * x + 13) + Real.sqrt (12 * y + 13) - 1 := by
  have hx := (obm2026_n2_p5a 2).mpr le_rfl x hx1 hx2
  have hy := (obm2026_n2_p5a 2).mpr le_rfl y hy1 hy2
  nlinarith

end ObmLean.OBM