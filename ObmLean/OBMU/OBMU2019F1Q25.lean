import Mathlib.Tactic

/-!
# 41ª OBM (2019) — 1ª Fase, Nível Universitário, Questão 25

- **Fonte oficial:** https://www.obm.org.br/content/uploads/2019/09/prova_OBM_U_fase_1_2019.pdf
- **Enunciado:** Considere a sequência `a₁ = 0`, `a₂ = 1` e
  `aₙ = (n - 1) * (aₙ₋₁ + aₙ₋₂)` para `n ≥ 3`. Determine e prove formalmente o
  valor de `a 2019 % 2019`.
- **Autoria:** formalizado com assistência de IA (Cendar Lab), verificado pelo
  kernel Lean 4.36.0.

## Ideia da prova
Provamos por indução em `k : ℕ` a identidade de desarranjos
`(a (k + 2) : ℤ) = (k + 2 : ℤ) * (a (k + 1) : ℤ) + (-1 : ℤ) ^ (k + 2)`.
Para `k = 2017`, obtemos `a 2019 = 2019 * a 2018 - 1`, de onde segue
`a 2019 % 2019 = 2018`.
-/

namespace ObmLean.OBMU

private lemma passo_um (a : ℕ → ℕ) (h1 : a 1 = 0) (h2 : a 2 = 1)
    (hrec : ∀ n, 3 ≤ n → a n = (n - 1) * (a (n - 1) + a (n - 2))) :
    ∀ k : ℕ, (a (k + 2) : ℤ) = (k + 2 : ℤ) * (a (k + 1) : ℤ) + (-1 : ℤ) ^ (k + 2) := by
  intro k
  induction k with
  | zero =>
    simp [h1, h2]
  | succ k ih =>
    have hstep : a (k + 3) = (k + 2) * (a (k + 2) + a (k + 1)) := by
      simpa using hrec (k + 3) (by omega)
    have hz : (a (k + 3) : ℤ) = ((k : ℤ) + 2) * ((a (k + 2) : ℤ) + (a (k + 1) : ℤ)) := by
      exact_mod_cast hstep
    have hpow : (-1 : ℤ) ^ (k + 3) = -((-1 : ℤ) ^ (k + 2)) := by
      rw [pow_succ]
      ring
    push_cast at ih ⊢
    linarith

private lemma neg_one_pow_two_mul_add_one (m : ℕ) : (-1 : ℤ) ^ (2 * m + 1) = -1 := by
  rw [pow_add, pow_mul]
  have hsq : (-1 : ℤ) ^ 2 = 1 := by norm_num
  rw [hsq, one_pow]
  norm_num

theorem obmu2019_f1_q25 (a : ℕ → ℕ) (h1 : a 1 = 0) (h2 : a 2 = 1)
    (hrec : ∀ n, 3 ≤ n → a n = (n - 1) * (a (n - 1) + a (n - 2))) :
    a 2019 % 2019 = 2018 := by
  have hstep := passo_um a h1 h2 hrec 2017
  have hpow : (-1 : ℤ) ^ (2017 + 2) = -1 := by
    rw [show 2017 + 2 = 2 * 1009 + 1 from rfl]
    exact neg_one_pow_two_mul_add_one 1009
  rw [hpow] at hstep
  have h2019 : (a 2019 : ℤ) = 2019 * (a 2018 : ℤ) - 1 := by
    have hstep' : (a 2019 : ℤ) = ((2017 : ℤ) + 2) * (a 2018 : ℤ) + -1 := hstep
    linarith
  have hpos : 1 ≤ a 2018 := by omega
  have hnat : a 2019 = 2019 * (a 2018 - 1) + 2018 := by omega
  omega

end ObmLean.OBMU
