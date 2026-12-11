import Mathlib.Tactic

/-!
# 48ª OBM (2026) — Fase Única, Nível Universitário, Problema 1

- **Fonte oficial:** https://www.obm.org.br/content/uploads/2026/10/prova_2026_nivel_universitario.pdf
- **Enunciado:** Sejam `λ ∈ ℝ` com `λ ≠ 0` e `|λ| ≠ 1`, e `f : ℝ → ℝ` uma função
  tal que:
  `(i)` `f (λ * x) = λ * f x` para todo `x ∈ ℝ`;
  `(ii)` existe e é finito o limite `lim_{x → 0} f(x) / x`.
  Prove que existe `a ∈ ℝ` tal que `f x = a * x` para todo `x ∈ ℝ`.
- **Autoria:** formalizado com assistência de IA (Cendar Lab), verificado pelo
  kernel Lean 4.36.0.

## Ideia da prova
Seja `a = lim_{x → 0} f(x) / x`. Substituindo `|λ| > 1` por `λ⁻¹` se preciso,
podemos supor `0 < |r| < 1` com `f(r * x) = r * f(x)`. Em `x = 0`, segue `f 0 = 0`.
Para `x ≠ 0`, por indução temos `f (r^n * x) / (r^n * x) = f x / x` para todo
`n : ℕ`. Como `r^n * x → 0` em `{0}ᶜ` quando `n → ∞`, a unicidade do limite
fornece `f x / x = a`, isto é, `f x = a * x`.
-/

namespace ObmLean.OBMU

private lemma obmu2026_p1_aux {r : ℝ} (hr0 : r ≠ 0) (hr1 : |r| < 1)
    {f : ℝ → ℝ} (hf : ∀ x, f (r * x) = r * f x) {a : ℝ}
    (hlim : Filter.Tendsto (fun x => f x / x) (nhdsWithin 0 {0}ᶜ) (nhds a)) :
    ∀ x, f x = a * x := by
  have hr_ne1 : r ≠ 1 := by
    intro h
    rw [h, abs_one] at hr1
    exact lt_irrefl _ hr1
  have hf0 : f 0 = 0 := by
    have h0 := hf 0
    rw [mul_zero] at h0
    have : (1 - r) * f 0 = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (by linarith : r = 1) hr_ne1
    · exact h
  intro x
  by_cases hx : x = 0
  · subst hx
    simp [hf0]
  · have hpow : ∀ n : ℕ, f (r ^ n * x) = r ^ n * f x := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', mul_assoc, hf, ih]
        ring
    have hconst : ∀ n : ℕ, f (r ^ n * x) / (r ^ n * x) = f x / x := by
      intro n
      have hne : r ^ n ≠ 0 := pow_ne_zero n hr0
      rw [hpow n]
      field_simp [hne, hx]
    have htend0 : Filter.Tendsto (fun n : ℕ => r ^ n * x) Filter.atTop (nhds 0) := by
      have h := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr1).mul_const x
      simpa using h
    have htendW :
        Filter.Tendsto (fun n : ℕ => r ^ n * x) Filter.atTop (nhdsWithin 0 {0}ᶜ) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend0 ?_
      refine Filter.Eventually.of_forall fun n => ?_
      simp [pow_ne_zero n hr0, hx]
    have hlimSeq :
        Filter.Tendsto (fun n : ℕ => f (r ^ n * x) / (r ^ n * x)) Filter.atTop (nhds a) :=
      hlim.comp htendW
    have hlimConst :
        Filter.Tendsto (fun n : ℕ => f (r ^ n * x) / (r ^ n * x)) Filter.atTop (nhds (f x / x)) := by
      simp_rw [hconst]
      exact tendsto_const_nhds
    have hdiv : f x / x = a := tendsto_nhds_unique hlimConst hlimSeq
    calc f x = (f x / x) * x := by field_simp [hx]
      _ = a * x := by rw [hdiv]

theorem obmu2026_p1 {lam : ℝ} (hlam0 : lam ≠ 0) (hlam1 : |lam| ≠ 1)
    {f : ℝ → ℝ} (hf : ∀ x, f (lam * x) = lam * f x)
    (hlim : ∃ a : ℝ, Filter.Tendsto (fun x => f x / x) (nhdsWithin 0 {0}ᶜ) (nhds a)) :
    ∃ a : ℝ, ∀ x, f x = a * x := by
  obtain ⟨a, ha⟩ := hlim
  refine ⟨a, ?_⟩
  rcases lt_or_gt_of_ne hlam1 with hlt | hgt
  · exact obmu2026_p1_aux hlam0 hlt hf ha
  · have hinv0 : lam⁻¹ ≠ 0 := inv_ne_zero hlam0
    have hinv1 : |lam⁻¹| < 1 := by
      rw [abs_inv]
      exact inv_lt_one_of_one_lt₀ hgt
    have hfinv : ∀ y, f (lam⁻¹ * y) = lam⁻¹ * f y := by
      intro y
      have h := hf (lam⁻¹ * y)
      rw [← mul_assoc, mul_inv_cancel₀ hlam0, one_mul] at h
      calc f (lam⁻¹ * y) = lam⁻¹ * (lam * f (lam⁻¹ * y)) := by
            rw [← mul_assoc, inv_mul_cancel₀ hlam0, one_mul]
        _ = lam⁻¹ * f y := by rw [← h]
    exact obmu2026_p1_aux hinv0 hinv1 hfinv ha

end ObmLean.OBMU