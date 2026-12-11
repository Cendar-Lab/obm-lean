import Mathlib.Tactic

/-!
# Vestibular ITA (2024) — 2ª Fase, Matemática, Questão 4

- **Fonte oficial:** https://vestibular.ita.br/provas/matematica_2024_2f.pdf
- **Enunciado:** Dada uma matriz `A ∈ Mₙ(ℝ)` simétrica, dizemos que `A` é
  definida positiva se `Xᵀ A X = [y]` com `y > 0` para toda matriz coluna `X`
  com ao menos uma entrada não-nula. Encontre todos os possíveis valores de
  `b ∈ ℝ` tais que a matriz `A = !![1, b; b, 1]` seja definida positiva.
- **Autoria:** formalizado com assistência de IA (Cendar Lab), verificado pelo
  kernel Lean 4.36.0.

## Ideia da prova
Para `x = (x₀, x₁) ∈ ℝ²`, temos `x ⬝ᵥ (A *ᵥ x) = (x₀ + b x₁)^2 + (1 - b^2) x₁^2`.
Testando `(1, 1)` e `(1, -1)` obtemos `2 + 2b > 0` e `2 - 2b > 0`, logo `-1 < b < 1`.
Reciprocamente, se `-1 < b < 1`, então `1 - b^2 > 0`; se `x ≠ 0`, ou `x₁ ≠ 0`
(e `(1 - b^2) x₁^2 > 0`) ou `x₁ = 0` e `x₀ ≠ 0` (e `x₀^2 > 0`), garantindo
positividade estrita da forma quadrática.
-/

namespace ObmLean.ITA

def EhDefinidaPositiva {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ x : Fin n → ℝ, x ≠ 0 → 0 < dotProduct x (A.mulVec x)

theorem ita2024_f2_q4 (b : ℝ) :
    EhDefinidaPositiva (!![(1 : ℝ), b; b, 1]) ↔ -1 < b ∧ b < 1 := by
  constructor
  · intro h
    have h1 := h ![1, 1] (by intro he; have := congrFun he 0; norm_num at this)
    have h2 := h ![1, -1] (by intro he; have := congrFun he 0; norm_num at this)
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two] at h1 h2
    constructor <;> linarith
  · rintro ⟨hb1, hb2⟩ x hx
    have hquad : dotProduct x ((!![(1 : ℝ), b; b, 1]).mulVec x) =
        (x 0 + b * x 1) ^ 2 + (1 - b ^ 2) * x 1 ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    rw [hquad]
    have h1b2 : 0 < 1 - b ^ 2 := by nlinarith
    by_cases hx1 : x 1 = 0
    · have hx0 : x 0 ≠ 0 := by
        intro h0
        apply hx
        ext i
        fin_cases i <;> simp [h0, hx1]
      have hsq : 0 < x 0 ^ 2 := sq_pos_of_ne_zero hx0
      rw [hx1]
      simpa using hsq
    · have hsq1 : 0 < (1 - b ^ 2) * x 1 ^ 2 := mul_pos h1b2 (sq_pos_of_ne_zero hx1)
      have hsq0 : 0 ≤ (x 0 + b * x 1) ^ 2 := sq_nonneg _
      linarith

end ObmLean.ITA