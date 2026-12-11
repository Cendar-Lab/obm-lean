import Mathlib.Tactic

/-!
# 47ª OBM (2025) — Fase Única, Nível Universitário, Problema 4

- **Fonte oficial:** https://www.obm.org.br/content/uploads/2025/10/provas_obm_2025_nivel_u.pdf
- **Enunciado:** Sejam `A, B ∈ M(n, ℂ)` matrizes `n × n` com entradas complexas e
  `P ∈ ℂ[X]` um polinômio não-constante tal que `P(0) ≠ 0` e `A * B = P(A)`.
  Prove que `A` é invertível e que `A` e `B` comutam (`A * B = B * A`).
- **Autoria:** formalizado com assistência de IA (Cendar Lab), verificado pelo
  kernel Lean 4.36.0.

## Ideia da prova
Decompondo `P = X * P.divX + C (P.coeff 0)`, avaliamos em `A` para obter
`A * (B - aeval A P.divX) = (P.coeff 0) • 1`. Dividindo por `c₀ = P.coeff 0 ≠ 0`,
temos `C := c₀⁻¹ • (B - aeval A P.divX)` tal que `A * C = 1`. Como matrizes
quadradas formam um anel finitamente estável (`IsDedekindFiniteMonoid`),
`C * A = 1`, donde `A` é invertível. Como `B = aeval A P.divX + c₀ • C`, e tanto
`aeval A P.divX` quanto `C` comutam com `A`, segue `A * B = B * A`.
-/

namespace ObmLean.OBMU

theorem obmu2025_p4 {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (P : Polynomial ℂ)
    (_hP_nc : 0 < P.natDegree) (hP0 : P.coeff 0 ≠ 0)
    (hAB : A * B = Polynomial.aeval A P) :
    IsUnit A ∧ A * B = B * A := by
  have hdecomp : P = Polynomial.X * P.divX + Polynomial.C (P.coeff 0) :=
    (Polynomial.X_mul_divX_add P).symm
  have haeval : Polynomial.aeval A P =
      A * Polynomial.aeval A P.divX + (P.coeff 0) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    conv_lhs => rw [hdecomp]
    rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
  have hprod : A * (B - Polynomial.aeval A P.divX) =
      (P.coeff 0) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    calc A * (B - Polynomial.aeval A P.divX)
        = A * B - A * Polynomial.aeval A P.divX := mul_sub A B _
      _ = Polynomial.aeval A P - A * Polynomial.aeval A P.divX := by rw [hAB]
      _ = (P.coeff 0) • (1 : Matrix (Fin n) (Fin n) ℂ) := by rw [haeval]; simp
  let C : Matrix (Fin n) (Fin n) ℂ := (P.coeff 0)⁻¹ • (B - Polynomial.aeval A P.divX)
  have hAC : A * C = 1 := by
    dsimp [C]
    rw [Matrix.mul_smul, hprod, smul_smul, inv_mul_cancel₀ hP0, one_smul]
  have hCA : C * A = 1 := mul_eq_one_comm.mp hAC
  have hunit : IsUnit A := ⟨⟨A, C, hAC, hCA⟩, rfl⟩
  have hB : B = Polynomial.aeval A P.divX + (P.coeff 0) • C := by
    have hsm : (P.coeff 0) • C = B - Polynomial.aeval A P.divX := by
      dsimp [C]
      rw [smul_smul, mul_inv_cancel₀ hP0, one_smul]
    rw [hsm]
    simp
  have hcomm_divX : A * Polynomial.aeval A P.divX = Polynomial.aeval A P.divX * A := by
    calc A * Polynomial.aeval A P.divX
        = Polynomial.aeval A (Polynomial.X * P.divX) := by rw [map_mul, Polynomial.aeval_X]
      _ = Polynomial.aeval A (P.divX * Polynomial.X) := by rw [mul_comm]
      _ = Polynomial.aeval A P.divX * A := by rw [map_mul, Polynomial.aeval_X]
  have hcomm : A * B = B * A := by
    rw [hB, mul_add, add_mul, hcomm_divX, Matrix.mul_smul, Matrix.smul_mul, hAC, hCA]
  exact ⟨hunit, hcomm⟩

end ObmLean.OBMU