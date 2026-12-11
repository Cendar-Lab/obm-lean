import Mathlib.Tactic

/-!
# VII Competição Elon Lages Lima (2026) — Questão 3

- **Fonte oficial:** https://www.obm.org.br/content/uploads/2026/06/7_Competicao_Elon_Lages_Lima_2026_Gabarito.pdf
- **Enunciado:** Seja `f : ℕ → ℝ` tal que `f 1 = 2027` e, para `n > 1`,
  `f 1 + f 2 + ⋯ + f n = n^2 * f n`. Qual o valor de `f 2026`?
- **Autoria:** formalizado com assistência de IA (Cendar Lab), verificado pelo
  kernel Lean 4.36.0.

## Ideia da prova
Para `n ≥ 1`, temos `(n + 1)^2 * f (n + 1) = n^2 * f n + f (n + 1)`, donde
`n * (n + 2) * f (n + 1) = n^2 * f n`, isto é,
`f (n + 1) = (n / (n + 2)) * f n`. Por indução, `f n = 2 * f 1 / (n * (n + 1))`.
Substituindo `n = 2026` e `f 1 = 2027`, resulta `f 2026 = 1 / 1013`.
-/

namespace ObmLean.Elon

private lemma elon2026_q3_formula (f : ℕ → ℝ)
    (hrec : ∀ n : ℕ, 1 < n → (∑ k ∈ Finset.Icc 1 n, f k) = (n : ℝ) ^ 2 * f n) :
    ∀ n : ℕ, 1 ≤ n → f n = 2 * f 1 / ((n : ℝ) * ((n : ℝ) + 1)) := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le hn with h1 | hgt
    · have : n = 0 := by omega
      subst this
      norm_num
    · have hn1 : 1 ≤ n := by omega
      have ih_n := ih hn1
      have hsum_succ := hrec (n + 1) (by omega)
      have hsplit : ∑ k ∈ Finset.Icc 1 (n + 1), f k =
          (∑ k ∈ Finset.Icc 1 n, f k) + f (n + 1) :=
        Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1) f
      have hprev : ∑ k ∈ Finset.Icc 1 n, f k = (n : ℝ) ^ 2 * f n := by
        rcases eq_or_lt_of_le hn1 with heq | hlt
        · rw [← heq]
          simp
        · exact hrec n hlt
      rw [hsplit, hprev] at hsum_succ
      rw [Nat.cast_add, Nat.cast_one] at hsum_succ
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hfac : ((n : ℝ) * ((n : ℝ) + 2)) * f (n + 1) = (n : ℝ) ^ 2 * f n := by
        linarith
      have hne_n : (n : ℝ) ≠ 0 := hn_pos.ne'
      have hne_n2 : (n : ℝ) + 2 ≠ 0 := by positivity
      have hnext : f (n + 1) = ((n : ℝ) / ((n : ℝ) + 2)) * f n := by
        calc f (n + 1) = (((n : ℝ) * ((n : ℝ) + 2)) * f (n + 1)) / ((n : ℝ) * ((n : ℝ) + 2)) := by
              field_simp [hne_n, hne_n2]
          _ = ((n : ℝ) ^ 2 * f n) / ((n : ℝ) * ((n : ℝ) + 2)) := by rw [hfac]
          _ = ((n : ℝ) / ((n : ℝ) + 2)) * f n := by field_simp [hne_n, hne_n2]
      rw [hnext, ih_n]
      push_cast
      field_simp [hne_n, hne_n2]
      ring

theorem elon2026_q3 (f : ℕ → ℝ) (h1 : f 1 = 2027)
    (hrec : ∀ n : ℕ, 1 < n → (∑ k ∈ Finset.Icc 1 n, f k) = (n : ℝ) ^ 2 * f n) :
    f 2026 = 1 / 1013 := by
  have hf := elon2026_q3_formula f hrec 2026 (by omega)
  rw [hf, h1]
  norm_num

end ObmLean.Elon