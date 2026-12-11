import Mathlib.Tactic

/-!
# Vestibular ITA (2025) — 2ª Fase, Matemática, Questão 1

- **Fonte oficial:** https://vestibular.ita.br/provas/matematica_2025_2f.pdf
- **Enunciado:** Encontre os valores reais `a` e `b` tais que o polinômio
  `p(x) = x^57 + a x^14 + b x^7 + 1`, ao ser dividido por `x^2 - x + 1`, deixe
  resto `2x + 1`.
- **Autoria:** formalizado com assistência de IA (Cendar Lab), verificado pelo
  kernel Lean 4.36.0.

## Ideia da prova
Seja `q(x) = x^2 - x + 1`. Como `(x^2 - x + 1)(x + 1) = x^3 + 1`, temos
`q ∣ x^3 + 1` e `q ∣ x^6 - 1`. Daí, módulo `q`, `x^57 + 1 ≡ 0`,
`x^14 ≡ x - 1` e `x^7 ≡ x`, reduzindo `p(x) - (2x + 1)` a
`(a + b - 2)x - (a + 1)`. Como `deg(q) = 2` e o resto tem grau no máximo `1`,
`q` divide o resto se e só se ele é nulo, isto é, `a = -1` e `b = 3`.
-/

namespace ObmLean.ITA

private lemma q_dvd_x6_sub_one :
    (Polynomial.X ^ 2 - Polynomial.X + 1 : Polynomial ℝ) ∣ (Polynomial.X ^ 6 - 1) := by
  refine ⟨(Polynomial.X + 1) * (Polynomial.X ^ 3 - 1), ?_⟩
  ring

private lemma q_dvd_x6_pow_sub_one (k : ℕ) :
    (Polynomial.X ^ 2 - Polynomial.X + 1 : Polynomial ℝ) ∣ ((Polynomial.X ^ 6) ^ k - 1) := by
  exact q_dvd_x6_sub_one.trans (sub_dvd_pow_sub_pow (Polynomial.X ^ 6) 1 k |>.trans (by simp))

theorem ita2025_f2_q1 (a b : ℝ) :
    (Polynomial.X ^ 2 - Polynomial.X + 1 : Polynomial ℝ) ∣
      ((Polynomial.X ^ 57 + Polynomial.C a * Polynomial.X ^ 14 +
        Polynomial.C b * Polynomial.X ^ 7 + 1) -
       (2 * Polynomial.X + 1)) ↔ a = -1 ∧ b = 3 := by
  let q : Polynomial ℝ := Polynomial.X ^ 2 - Polynomial.X + 1
  have h57 : q ∣ (Polynomial.X ^ 57 + 1 : Polynomial ℝ) := by
    have hEq : (Polynomial.X ^ 57 + 1 : Polynomial ℝ) =
        Polynomial.X ^ 3 * ((Polynomial.X ^ 6) ^ 9 - 1) +
        q * (Polynomial.X + 1) := by
      dsimp [q]
      ring
    rw [hEq]
    exact dvd_add (dvd_mul_of_dvd_right (q_dvd_x6_pow_sub_one 9) _) (dvd_mul_right q _)
  have h14 : q ∣ (Polynomial.X ^ 14 - (Polynomial.X - 1) : Polynomial ℝ) := by
    have hEq : (Polynomial.X ^ 14 - (Polynomial.X - 1) : Polynomial ℝ) =
        Polynomial.X ^ 2 * ((Polynomial.X ^ 6) ^ 2 - 1) + q := by
      dsimp [q]
      ring
    rw [hEq]
    exact dvd_add (dvd_mul_of_dvd_right (q_dvd_x6_pow_sub_one 2) _) dvd_rfl
  have h7 : q ∣ (Polynomial.X ^ 7 - Polynomial.X : Polynomial ℝ) := by
    have hEq : (Polynomial.X ^ 7 - Polynomial.X : Polynomial ℝ) =
        Polynomial.X * ((Polynomial.X ^ 6) ^ 1 - 1) := by
      ring
    rw [hEq]
    exact dvd_mul_of_dvd_right (q_dvd_x6_pow_sub_one 1) _
  let r : Polynomial ℝ := Polynomial.C (a + b - 2) * Polynomial.X - Polynomial.C (a + 1)
  have hr_eq : r = (Polynomial.C a + Polynomial.C b - 2) * Polynomial.X - (Polynomial.C a + 1) := by
    dsimp [r]
    have hC1 : Polynomial.C (a + b - 2) = Polynomial.C a + Polynomial.C b - 2 := by
      rw [Polynomial.C_sub, Polynomial.C_add, map_ofNat]
    have hC2 : Polynomial.C (a + 1) = Polynomial.C a + 1 := by
      rw [Polynomial.C_add, map_one]
    rw [hC1, hC2]
  have hdiff :
      ((Polynomial.X ^ 57 + Polynomial.C a * Polynomial.X ^ 14 +
        Polynomial.C b * Polynomial.X ^ 7 + 1) - (2 * Polynomial.X + 1)) - r =
      (Polynomial.X ^ 57 + 1) +
      Polynomial.C a * (Polynomial.X ^ 14 - (Polynomial.X - 1)) +
      Polynomial.C b * (Polynomial.X ^ 7 - Polynomial.X) := by
    rw [hr_eq]
    ring
  have hdvd_diff :
      q ∣ ((Polynomial.X ^ 57 + Polynomial.C a * Polynomial.X ^ 14 +
        Polynomial.C b * Polynomial.X ^ 7 + 1) - (2 * Polynomial.X + 1)) - r := by
    rw [hdiff]
    exact dvd_add (dvd_add h57 (dvd_mul_of_dvd_right h14 _)) (dvd_mul_of_dvd_right h7 _)
  have hequiv :
      (q ∣ (Polynomial.X ^ 57 + Polynomial.C a * Polynomial.X ^ 14 +
        Polynomial.C b * Polynomial.X ^ 7 + 1) - (2 * Polynomial.X + 1)) ↔ q ∣ r := by
    have hadd : ((Polynomial.X ^ 57 + Polynomial.C a * Polynomial.X ^ 14 +
        Polynomial.C b * Polynomial.X ^ 7 + 1) - (2 * Polynomial.X + 1)) =
        (((Polynomial.X ^ 57 + Polynomial.C a * Polynomial.X ^ 14 +
          Polynomial.C b * Polynomial.X ^ 7 + 1) - (2 * Polynomial.X + 1)) - r) + r := by ring
    constructor
    · intro hp
      rw [hadd] at hp
      exact (dvd_add_right hdvd_diff).mp hp
    · intro hr
      rw [hadd]
      exact dvd_add hdvd_diff hr
  rw [hequiv]
  constructor
  · intro hqr
    have hr0 : r = 0 := by
      by_contra hr_ne
      have hdeg_le : q.natDegree ≤ r.natDegree := Polynomial.natDegree_le_of_dvd hqr hr_ne
      have hq_deg : q.natDegree = 2 := by
        dsimp [q]
        compute_degree!
      have hr_deg : r.natDegree ≤ 1 := by
        dsimp [r]
        compute_degree!
      omega
    have hc1 := congrArg (fun (p : Polynomial ℝ) => p.coeff 1) hr0
    have hc0 := congrArg (fun (p : Polynomial ℝ) => p.coeff 0) hr0
    simp only [r, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at hc1 hc0
    norm_num at hc1 hc0
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩
    have hr_zero : r = 0 := by
      dsimp [r]
      norm_num
    rw [hr_zero]
    exact dvd_zero q

end ObmLean.ITA