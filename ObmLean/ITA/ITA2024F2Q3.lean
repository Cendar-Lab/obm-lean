import Mathlib.Tactic

/-!
# Vestibular ITA (2024) — 2ª Fase, Matemática, Questão 3

- **Fonte oficial:** https://vestibular.ita.br/provas/matematica_2024_2f.pdf
- **Enunciado:** Determine e prove exatamente o conjunto dos `x : ℝ` (`x ≠ 0`) tais que
  `|Real.log |x| / Real.log (1/2)| + |Real.log |x| / Real.log 2| < 4`.
- **Autoria:** formalizado com assistência de IA (Cendar Lab), verificado pelo
  kernel Lean 4.36.0.

## Ideia da prova
Como `Real.log (1 / 2) = -Real.log 2` e `Real.log 2 > 0`, as duas parcelas em módulo
são iguais, reduzindo a inequação a `|Real.log |x|| < 2 * Real.log 2 = Real.log 4`,
isto é, `1 / 4 < |x| < 4`, correspondente ao conjunto `(-4, -1/4) ∪ (1/4, 4)`.
-/

namespace ObmLean.ITA

theorem ita2024_f2_q3 (x : ℝ) (hx : x ≠ 0) :
    |Real.log |x| / Real.log (1 / 2)| + |Real.log |x| / Real.log 2| < 4 ↔
      (1 / 4 : ℝ) < |x| ∧ |x| < 4 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_half : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [one_div, Real.log_inv]
  have hsimp :
      |Real.log |x| / Real.log (1 / 2)| + |Real.log |x| / Real.log 2| =
        2 * (abs (Real.log |x|) / Real.log 2) := by
    rw [hlog_half, div_neg, abs_neg, abs_div, abs_of_pos hlog2]
    ring
  have hx_pos : 0 < |x| := abs_pos.mpr hx
  have h4 : (2 : ℝ) * Real.log 2 = Real.log 4 := by
    have hpow : Real.log ((2 : ℝ) ^ 2) = (2 : ℕ) * Real.log 2 := Real.log_pow 2 2
    norm_num at hpow ⊢
    exact hpow.symm
  have h14 : -(2 * Real.log 2) = Real.log (1 / 4 : ℝ) := by
    rw [h4, one_div, Real.log_inv]
  rw [hsimp]
  constructor
  · intro hlt
    have hdiv : abs (Real.log |x|) / Real.log 2 < 2 := by linarith
    have habs : abs (Real.log |x|) < 2 * Real.log 2 := (div_lt_iff₀ hlog2).mp hdiv
    rw [abs_lt] at habs
    have hlow : Real.log (1 / 4 : ℝ) < Real.log |x| := by
      rw [← h14]
      exact habs.1
    have hhigh : Real.log |x| < Real.log 4 := by
      rw [← h4]
      exact habs.2
    exact ⟨(Real.log_lt_log_iff (by norm_num) hx_pos).mp hlow,
      (Real.log_lt_log_iff hx_pos (by norm_num)).mp hhigh⟩
  · rintro ⟨hlow, hhigh⟩
    have hlow' : -(2 * Real.log 2) < Real.log |x| := by
      rw [h14]
      exact (Real.log_lt_log_iff (by norm_num) hx_pos).mpr hlow
    have hhigh' : Real.log |x| < 2 * Real.log 2 := by
      rw [h4]
      exact (Real.log_lt_log_iff hx_pos (by norm_num)).mpr hhigh
    have habs : abs (Real.log |x|) < 2 * Real.log 2 := abs_lt.mpr ⟨hlow', hhigh'⟩
    have hdiv : abs (Real.log |x|) / Real.log 2 < 2 := (div_lt_iff₀ hlog2).mpr habs
    linarith

theorem ita2024_f2_q3_conjunto :
    {x : ℝ | x ≠ 0 ∧ |Real.log |x| / Real.log (1 / 2)| + |Real.log |x| / Real.log 2| < 4} =
      Set.Ioo (-4 : ℝ) (-1 / 4) ∪ Set.Ioo (1 / 4 : ℝ) 4 := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ioo]
  constructor
  · rintro ⟨hx, hineq⟩
    have hband := (ita2024_f2_q3 x hx).mp hineq
    rcases lt_or_gt_of_ne hx with hxneg | hxpos
    · rw [abs_of_neg hxneg] at hband
      exact Or.inl ⟨by linarith, by linarith⟩
    · rw [abs_of_pos hxpos] at hband
      exact Or.inr ⟨by linarith, by linarith⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have hx : x ≠ 0 := by linarith
      have hband : (1 / 4 : ℝ) < |x| ∧ |x| < 4 := by
        rw [abs_of_neg (by linarith)]
        exact ⟨by linarith, by linarith⟩
      exact ⟨hx, (ita2024_f2_q3 x hx).mpr hband⟩
    · have hx : x ≠ 0 := by linarith
      have hband : (1 / 4 : ℝ) < |x| ∧ |x| < 4 := by
        rw [abs_of_pos (by linarith)]
        exact ⟨h1, h2⟩
      exact ⟨hx, (ita2024_f2_q3 x hx).mpr hband⟩

end ObmLean.ITA
