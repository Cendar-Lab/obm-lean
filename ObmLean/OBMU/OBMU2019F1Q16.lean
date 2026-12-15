import Mathlib.Tactic

/-!
# 41ª OBM (2019) — 1ª Fase, Nível Universitário, Questão 16

- **Fonte oficial:** https://www.obm.org.br/content/uploads/2019/09/prova_OBM_U_fase_1_2019.pdf
- **Enunciado:** Seja `G` um grupo e sejam `a, b : G` tais que `b ^ 4 = 1` e
  `b * a * b⁻¹ = a ^ 3`. Prove que `a ^ 80 = 1`.
- **Autoria:** formalizado com assistência de IA (Cendar Lab), verificado pelo
  kernel Lean 4.36.0.

## Ideia da prova
Mostramos por indução que `(b * x * b⁻¹) ^ n = b * x ^ n * b⁻¹` e que
`b ^ k * a * (b ^ k)⁻¹ = a ^ (3 ^ k)` para todo `k : ℕ`. Aplicando para
`k = 4` e usando `b ^ 4 = 1`, obtemos `a = a ^ 81 = a ^ 80 * a`, logo
`a ^ 80 = 1` por cancelamento à direita.
-/

namespace ObmLean.OBMU

private lemma conj_pow {G : Type*} [Group G] (b x : G) (n : ℕ) :
    (b * x * b⁻¹) ^ n = b * x ^ n * b⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, pow_succ]
    group

private lemma iter_conj {G : Type*} [Group G] (a b : G) (hconj : b * a * b⁻¹ = a ^ 3) :
    ∀ k : ℕ, b ^ k * a * (b ^ k)⁻¹ = a ^ (3 ^ k) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit :
        b ^ (k + 1) * a * (b ^ (k + 1))⁻¹ = b * (b ^ k * a * (b ^ k)⁻¹) * b⁻¹ := by
      rw [pow_succ']
      group
    rw [hsplit, ih, ← conj_pow, hconj, ← pow_mul]
    congr 1
    ring

theorem obmu2019_f1_q16 {G : Type*} [Group G] (a b : G)
    (hb : b ^ 4 = 1) (hconj : b * a * b⁻¹ = a ^ 3) : a ^ 80 = 1 := by
  have h4 : b ^ 4 * a * (b ^ 4)⁻¹ = a ^ (3 ^ 4) := iter_conj a b hconj 4
  rw [hb] at h4
  simp only [one_mul, inv_one, mul_one] at h4
  have h81 : a ^ 80 * a = 1 * a := by
    rw [← pow_succ]
    have hval : (3 : ℕ) ^ 4 = 80 + 1 := by norm_num
    rw [hval] at h4
    simpa [one_mul] using h4.symm
  exact mul_right_cancel h81

end ObmLean.OBMU
