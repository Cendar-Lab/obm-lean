import Mathlib.Tactic

/-!
# 48ª OBM (2026) — Fase Única, Nível 2, Problema 4

- **Fonte oficial:** https://www.obm.org.br/content/uploads/2026/10/Prova_2026_Nivel_2.pdf
- **Enunciado:** Agnes escreveu `2027` números primos distintos dois a dois ao
  redor de uma circunferência. É possível que todas as `2027` somas de pares de
  primos adjacentes na circunferência sejam quadrados perfeitos?
- **Autoria:** formalizado com assistência de IA (Cendar Lab), verificado pelo
  kernel Lean 4.36.0.

## Ideia da prova
Todo quadrado perfeito é congruente a `0` ou `1` módulo `4`, enquanto todo primo
ímpar é congruente a `1` ou `3` módulo `4`. Assim, dois primos ímpares cuja soma
é um quadrado precisam ter restos distintos módulo `4` (`1` e `3` alternados).
Se `2` não aparece no círculo, `2027` primos ímpares alternam `1, 3, 1, ...`,
impossível num ciclo de comprimento ímpar `2027`. Se `2` aparece em alguma
posição, os dois vizinhos de `2` devem ter resto `3` módulo `4` (pois `2 + 1 ≡ 3`),
mas os `2026` primos ímpares restantes formam um caminho de `2025` passos
alternando `3` e `1`, forçando as extremidades a terem restos distintos.
-/

namespace ObmLean.OBM

private lemma sq_mod_four (k : ℕ) : k ^ 2 % 4 = 0 ∨ k ^ 2 % 4 = 1 := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · left
    have : (m + m) ^ 2 = 4 * (m * m) := by ring
    omega
  · right
    have : (2 * m + 1) ^ 2 = 4 * (m * (m + 1)) + 1 := by ring
    omega

private lemma prime_mod_four_of_ne_two {p : ℕ} (hp : Nat.Prime p) (h2 : p ≠ 2) :
    p % 4 = 1 ∨ p % 4 = 3 := by
  rcases hp.eq_two_or_odd with rfl | hodd
  · exact absurd rfl h2
  · omega

private lemma adj_mod_four_ne {a b k : ℕ}
    (ha : a % 4 = 1 ∨ a % 4 = 3)
    (hb : b % 4 = 1 ∨ b % 4 = 3)
    (hsq : a + b = k ^ 2) : a % 4 ≠ b % 4 := by
  have hk := sq_mod_four k
  rw [← hsq] at hk
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> omega

private lemma alterna_mod_four (r : ℕ → ℕ) :
    ∀ m : ℕ,
      (∀ j ≤ m, r j % 4 = 1 ∨ r j % 4 = 3) →
      (∀ j < m, r j % 4 ≠ r (j + 1) % 4) →
      (m % 2 = 0 → r m % 4 = r 0 % 4) ∧ (m % 2 = 1 → r m % 4 ≠ r 0 % 4) := by
  intro m
  induction m with
  | zero =>
    intro _ _
    constructor
    · intro _; rfl
    · intro h; omega
  | succ m ih =>
    intro hmod halt
    have ihm := ih (fun j hj => hmod j (Nat.le_succ_of_le hj))
      (fun j hj => halt j (Nat.lt_succ_of_lt hj))
    have hm_mod := hmod m (Nat.le_succ m)
    have hsucc_mod := hmod (m + 1) (le_refl _)
    have h0_mod := hmod 0 (Nat.zero_le _)
    have hstep := halt m (Nat.lt_succ_self m)
    constructor
    · intro hpar
      have himp : m % 2 = 1 := by omega
      have hne := ihm.2 himp
      omega
    · intro himp
      have hpar : m % 2 = 0 := by omega
      have heq := ihm.1 hpar
      omega

theorem obm2026_n2_p4 :
    ¬ ∃ p : Fin 2027 → ℕ,
      Function.Injective p ∧
      (∀ i, Nat.Prime (p i)) ∧
      (∀ i : Fin 2027,
        ∃ k : ℕ, p i + p ⟨(i.val + 1) % 2027, Nat.mod_lt _ (by omega)⟩ = k ^ 2) := by
  rintro ⟨p, hinj, hprime, hadj⟩
  by_cases h2 : ∃ i₀ : Fin 2027, p i₀ = 2
  · obtain ⟨i₀, hi₀⟩ := h2
    let q : ℕ → ℕ := fun m => p ⟨(i₀.val + m) % 2027, Nat.mod_lt _ (by omega)⟩
    have hq0 : q 0 = 2 := by
      dsimp [q]
      have hidx0 : (⟨i₀.val % 2027, Nat.mod_lt _ (by omega)⟩ : Fin 2027) = i₀ := by
        ext
        simp [Nat.mod_eq_of_lt i₀.isLt]
      rw [hidx0]; exact hi₀
    have hq2027 : q 2027 = 2 := by
      dsimp [q]
      have hidx2027 : (⟨(i₀.val + 2027) % 2027, Nat.mod_lt _ (by omega)⟩ : Fin 2027) = i₀ := by
        ext
        simp [Nat.add_mod_right, Nat.mod_eq_of_lt i₀.isLt]
      rw [hidx2027]
      exact hi₀
    have hq_adj : ∀ m : ℕ, ∃ k : ℕ, q m + q (m + 1) = k ^ 2 := by
      intro m
      let idx : Fin 2027 := ⟨(i₀.val + m) % 2027, Nat.mod_lt _ (by omega)⟩
      have hidx : (idx.val + 1) % 2027 = (i₀.val + (m + 1)) % 2027 := by
        dsimp [idx]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      obtain ⟨k, hk⟩ := hadj idx
      refine ⟨k, ?_⟩
      simpa [q, idx, hidx] using hk
    have hq_mod : ∀ m, 1 ≤ m → m ≤ 2026 → q m % 4 = 1 ∨ q m % 4 = 3 := by
      intro m hm1 hm2
      have hidx_ne : (⟨(i₀.val + m) % 2027, Nat.mod_lt _ (by omega)⟩ : Fin 2027) ≠ i₀ := by
        intro heq
        have hval : (i₀.val + m) % 2027 = i₀.val := congrArg Fin.val heq
        have hsub : (i₀.val + m) % 2027 = i₀.val % 2027 := by
          simpa [Nat.mod_eq_of_lt i₀.isLt] using hval
        omega
      have hne2 : q m ≠ 2 := by
        intro hqm
        apply hidx_ne
        exact hinj (hqm.trans hi₀.symm)
      exact prime_mod_four_of_ne_two (hprime _) hne2
    have hq1_mod : q 1 % 4 = 3 := by
      obtain ⟨k, hk⟩ := hq_adj 0
      have h1 := hq_mod 1 (by omega) (by omega)
      have hsq := sq_mod_four k
      have hk' : 2 + q 1 = k ^ 2 := by simpa [hq0] using hk
      rw [← hk'] at hsq
      omega
    have hq2026_mod : q 2026 % 4 = 3 := by
      obtain ⟨k, hk⟩ := hq_adj 2026
      have h2026 := hq_mod 2026 (by omega) (by omega)
      have hsq := sq_mod_four k
      have hk' : q 2026 + 2 = k ^ 2 := by simpa [hq2027] using hk
      rw [← hk'] at hsq
      omega
    let r : ℕ → ℕ := fun t => q (t + 1)
    have halt := alterna_mod_four r 2025
      (fun j hj => hq_mod (j + 1) (by omega) (by omega))
      (fun j hj => by
        obtain ⟨k, hk⟩ := hq_adj (j + 1)
        exact adj_mod_four_ne
          (hq_mod (j + 1) (by omega) (by omega))
          (hq_mod (j + 2) (by omega) (by omega))
          hk)
    have hr2025 : r 2025 % 4 ≠ r 0 % 4 := halt.2 (by decide)
    have hre1 : r 0 = q 1 := rfl
    have hre2 : r 2025 = q 2026 := rfl
    omega
  · push Not at h2
    let q : ℕ → ℕ := fun m => p ⟨m % 2027, Nat.mod_lt _ (by omega)⟩
    have hq_mod : ∀ m : ℕ, q m % 4 = 1 ∨ q m % 4 = 3 := fun m =>
      prime_mod_four_of_ne_two (hprime _) (h2 _)
    have hq_adj : ∀ m : ℕ, ∃ k : ℕ, q m + q (m + 1) = k ^ 2 := by
      intro m
      let idx : Fin 2027 := ⟨m % 2027, Nat.mod_lt _ (by omega)⟩
      have hidx : (idx.val + 1) % 2027 = (m + 1) % 2027 := by
        dsimp [idx]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      obtain ⟨k, hk⟩ := hadj idx
      refine ⟨k, ?_⟩
      simpa [q, idx, hidx] using hk
    have halt := alterna_mod_four q 2027
      (fun j _ => hq_mod j)
      (fun j _ => by
        obtain ⟨k, hk⟩ := hq_adj j
        exact adj_mod_four_ne (hq_mod j) (hq_mod (j + 1)) hk)
    have hne : q 2027 % 4 ≠ q 0 % 4 := halt.2 (by decide)
    have heq : q 2027 = q 0 := by simp [q]
    omega

end ObmLean.OBM