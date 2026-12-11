import Mathlib.Tactic

/-!
# 47ª OBM (2025) — Fase Única, Nível 3, Problema 1

- **Fonte oficial:** https://www.obm.org.br/content/uploads/2025/10/provas_obm_2025_nivel_3.pdf
- **Enunciado:** Prove que existe um inteiro positivo `n` e `2n` números reais
  não negativos `0 ≤ a₁ ≤ ... ≤ aₙ` e `0 ≤ b₁ ≤ ... ≤ bₙ` satisfazendo:
  `(i)` `∑ aᵢ ≥ 2025^2025`; `(ii)` `∑ bᵢ ≥ 2025^2025`;
  `(iii)` `∑ min(aᵢ, bᵢ) ≤ 1 / 2025^2025`. Além disso, encontre o menor `n`
  inteiro positivo com tal propriedade (`n = 2025^4050`).
- **Autoria:** formalizado com assistência de IA (Cendar Lab), verificado pelo
  kernel Lean 4.36.0.

## Ideia da prova
Seja `M = 2025^2025`. Para a minimalidade, como `a` e `b` são monótonas,
`M ≤ ∑ aᵢ ≤ n * aₙ` e `M ≤ ∑ bᵢ ≤ n * bₙ`, donde
`M / n ≤ min(aₙ, bₙ) ≤ ∑ min(aᵢ, bᵢ) ≤ M⁻¹`, implicando `n ≥ M^2 = 2025^4050`.
Para a existência com `n = 2025^4050`, tomamos `aᵢ = M⁻¹` constante e
`bᵢ = M` apenas no último índice (`0` nos demais).
-/

namespace ObmLean.OBM

private lemma existencia_geral (K : ℕ) (hK : 1 ≤ K) :
    ∃ (a b : Fin (K ^ 2) → ℝ),
      Monotone a ∧ Monotone b ∧
      (∀ i, 0 ≤ a i) ∧ (∀ i, 0 ≤ b i) ∧
      (K : ℝ) ≤ ∑ i, a i ∧
      (K : ℝ) ≤ ∑ i, b i ∧
      ∑ i, min (a i) (b i) ≤ (K : ℝ)⁻¹ := by
  let N : ℕ := K ^ 2
  let M : ℝ := (K : ℝ)
  have hMge1 : (1 : ℝ) ≤ M := by
    dsimp [M]
    exact_mod_cast hK
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hMge1
  have hinv_le : M⁻¹ ≤ M := by
    have hmul : M * M⁻¹ = 1 := mul_inv_cancel₀ hMpos.ne'
    have hinv0 : 0 ≤ M⁻¹ := inv_nonneg.mpr hMpos.le
    nlinarith
  have hNpos : 0 < N := by
    dsimp [N]
    exact pow_pos (lt_of_lt_of_le Nat.zero_lt_one hK) 2
  have hNreal : (N : ℝ) = M ^ 2 := by
    dsimp [N, M]
    push_cast
    ring
  let last : Fin N := ⟨N - 1, Nat.sub_lt hNpos Nat.one_pos⟩
  let a : Fin N → ℝ := fun _ => M⁻¹
  let b : Fin N → ℝ := fun i => if i = last then M else 0
  refine ⟨a, b, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ _
    exact le_rfl
  · intro i j hij
    dsimp [b]
    by_cases hi : i = last
    · have hj : j = last := by
        ext
        have h1 : i.val = N - 1 := congrArg Fin.val hi
        have h2 : j.val < N := j.isLt
        have h3 : i.val ≤ j.val := hij
        omega
      simp [hi, hj]
    · simp only [hi, ↓reduceIte]
      split_ifs
      · exact hMpos.le
      · exact le_rfl
  · intro _
    exact inv_nonneg.mpr hMpos.le
  · intro i
    dsimp [b]
    split_ifs
    · exact hMpos.le
    · exact le_rfl
  · have hsum_a : ∑ _i : Fin N, M⁻¹ = (N : ℝ) * M⁻¹ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    change M ≤ ∑ i : Fin N, a i
    dsimp [a]
    rw [hsum_a, hNreal]
    have hmul : M ^ 2 * M⁻¹ = M := by field_simp [hMpos.ne']
    rw [hmul]
  · have hsum_b : ∑ i : Fin N, b i = M := by
      rw [Finset.sum_eq_single last]
      · dsimp [b]; simp
      · intro i _ hi; dsimp [b]; simp [hi]
      · intro h; exact absurd (Finset.mem_univ last) h
    change M ≤ ∑ i : Fin N, b i
    rw [hsum_b]
  · have hmin_last : min (a last) (b last) = M⁻¹ := by
      dsimp [a, b]
      simp [min_eq_left hinv_le]
    have hsum_c : ∑ i : Fin N, min (a i) (b i) = M⁻¹ := by
      rw [Finset.sum_eq_single last]
      · exact hmin_last
      · intro i _ hi
        dsimp [a, b]
        simp [hi, min_eq_right (inv_nonneg.mpr hMpos.le)]
      · intro h
        exact absurd (Finset.mem_univ last) h
    change ∑ i : Fin N, min (a i) (b i) ≤ M⁻¹
    rw [hsum_c]

private lemma minimalidade_geral (K : ℕ) (hK : 1 ≤ K) {n : ℕ} (hn : 0 < n)
    (a b : Fin n → ℝ)
    (ha_mono : Monotone a) (hb_mono : Monotone b)
    (ha0 : ∀ i, 0 ≤ a i) (hb0 : ∀ i, 0 ≤ b i)
    (ha_sum : (K : ℝ) ≤ ∑ i, a i)
    (hb_sum : (K : ℝ) ≤ ∑ i, b i)
    (hc_sum : ∑ i, min (a i) (b i) ≤ (K : ℝ)⁻¹) :
    K ^ 2 ≤ n := by
  let M : ℝ := (K : ℝ)
  have hMge1 : (1 : ℝ) ≤ M := by
    dsimp [M]
    exact_mod_cast hK
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hMge1
  have hnreal : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  have hle_last : ∀ i : Fin n, i ≤ last := by
    intro i
    change i.val ≤ n - 1
    omega
  have ha_ub : ∑ i : Fin n, a i ≤ (n : ℝ) * a last := by
    calc ∑ i : Fin n, a i
        ≤ ∑ _i : Fin n, a last := Finset.sum_le_sum fun i _ => ha_mono (hle_last i)
      _ = (n : ℝ) * a last := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hb_ub : ∑ i : Fin n, b i ≤ (n : ℝ) * b last := by
    calc ∑ i : Fin n, b i
        ≤ ∑ _i : Fin n, b last := Finset.sum_le_sum fun i _ => hb_mono (hle_last i)
      _ = (n : ℝ) * b last := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hMa : M ≤ (n : ℝ) * a last := ha_sum.trans ha_ub
  have hMb : M ≤ (n : ℝ) * b last := hb_sum.trans hb_ub
  have hdiv_a : M / (n : ℝ) ≤ a last := (div_le_iff₀ hnreal).mpr (by linarith)
  have hdiv_b : M / (n : ℝ) ≤ b last := (div_le_iff₀ hnreal).mpr (by linarith)
  have hdiv_min : M / (n : ℝ) ≤ min (a last) (b last) := le_min hdiv_a hdiv_b
  have hsingle : min (a last) (b last) ≤ ∑ i : Fin n, min (a i) (b i) :=
    Finset.single_le_sum (f := fun i => min (a i) (b i))
      (fun i _ => le_min (ha0 i) (hb0 i)) (Finset.mem_univ last)
  have hchain : M / (n : ℝ) ≤ M⁻¹ := hdiv_min.trans (hsingle.trans hc_sum)
  have hmul_n : M ≤ M⁻¹ * (n : ℝ) := (div_le_iff₀ hnreal).mp hchain
  have hM2_le : M ^ 2 ≤ (n : ℝ) := by
    have h1 : M * M ≤ M * (M⁻¹ * (n : ℝ)) := mul_le_mul_of_nonneg_left hmul_n hMpos.le
    have h2 : M * (M⁻¹ * (n : ℝ)) = (n : ℝ) := by field_simp [hMpos.ne']
    rw [h2, ← sq] at h1
    exact h1
  have hcast : ((K ^ 2 : ℕ) : ℝ) ≤ (n : ℝ) := by
    push_cast
    exact hM2_le
  exact_mod_cast hcast

theorem obm2025_n3_p1_existencia :
    ∃ (a b : Fin (2025 ^ 4050) → ℝ),
      Monotone a ∧ Monotone b ∧
      (∀ i, 0 ≤ a i) ∧ (∀ i, 0 ≤ b i) ∧
      (2025 : ℝ) ^ 2025 ≤ ∑ i, a i ∧
      (2025 : ℝ) ^ 2025 ≤ ∑ i, b i ∧
      ∑ i, min (a i) (b i) ≤ ((2025 : ℝ) ^ 2025)⁻¹ := by
  have hK : 1 ≤ 2025 ^ 2025 := Nat.one_le_pow _ _ (by decide)
  have hpow : (2025 ^ 2025) ^ 2 = 2025 ^ 4050 := by rw [← pow_mul]
  obtain ⟨a, b, h1, h2, h3, h4, h5, h6, h7⟩ := existencia_geral (2025 ^ 2025) hK
  refine ⟨fun i => a (i.cast hpow.symm), fun i => b (i.cast hpow.symm), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    exact h1 (Fin.cast_le_cast hpow.symm |>.mpr hij)
  · intro i j hij
    exact h2 (Fin.cast_le_cast hpow.symm |>.mpr hij)
  · intro i; exact h3 _
  · intro i; exact h4 _
  · have heq : ∑ i : Fin (2025 ^ 4050), a (i.cast hpow.symm) = ∑ i : Fin ((2025 ^ 2025) ^ 2), a i :=
      Fintype.sum_equiv (Fin.castOrderIso hpow.symm).toEquiv _ a (fun _ => rfl)
    rw [heq]
    push_cast at h5
    exact h5
  · have heq : ∑ i : Fin (2025 ^ 4050), b (i.cast hpow.symm) = ∑ i : Fin ((2025 ^ 2025) ^ 2), b i :=
      Fintype.sum_equiv (Fin.castOrderIso hpow.symm).toEquiv _ b (fun _ => rfl)
    rw [heq]
    push_cast at h6
    exact h6
  · have heq : ∑ i : Fin (2025 ^ 4050), min (a (i.cast hpow.symm)) (b (i.cast hpow.symm)) =
        ∑ i : Fin ((2025 ^ 2025) ^ 2), min (a i) (b i) :=
      Fintype.sum_equiv (Fin.castOrderIso hpow.symm).toEquiv _ (fun i => min (a i) (b i))
        (fun _ => rfl)
    rw [heq]
    push_cast at h7
    exact h7

theorem obm2025_n3_p1_minimalidade {n : ℕ} (hn : 0 < n)
    (a b : Fin n → ℝ)
    (ha_mono : Monotone a) (hb_mono : Monotone b)
    (ha0 : ∀ i, 0 ≤ a i) (hb0 : ∀ i, 0 ≤ b i)
    (ha_sum : (2025 : ℝ) ^ 2025 ≤ ∑ i, a i)
    (hb_sum : (2025 : ℝ) ^ 2025 ≤ ∑ i, b i)
    (hc_sum : ∑ i, min (a i) (b i) ≤ ((2025 : ℝ) ^ 2025)⁻¹) :
    2025 ^ 4050 ≤ n := by
  have hK : 1 ≤ 2025 ^ 2025 := Nat.one_le_pow _ _ (by decide)
  have hpow : (2025 ^ 2025) ^ 2 = 2025 ^ 4050 := by rw [← pow_mul]
  rw [← hpow]
  refine minimalidade_geral (2025 ^ 2025) hK hn a b ha_mono hb_mono ha0 hb0 ?_ ?_ ?_
  · push_cast; exact ha_sum
  · push_cast; exact hb_sum
  · push_cast; exact hc_sum

end ObmLean.OBM