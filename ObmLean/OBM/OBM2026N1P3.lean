import Mathlib.Tactic

/-!
# 48ª OBM (2026) — Fase Única, Nível 1, Problema 3

- **Fonte oficial:** https://www.obm.org.br/content/uploads/2026/10/prova-2026-nivel_1.pdf
- **Enunciado:** Em um campeonato de futebol com `2026` times, cada time joga
  exatamente uma vez contra cada um dos outros. Em cada partida, o vencedor ganha
  `3` pontos e o perdedor não ganha pontos; em caso de empate, cada um dos dois
  times ganha `1` ponto. Ao final do campeonato, todos os times terminaram com a
  mesma pontuação `P`.
  - `(a)` Mostre que o número de partidas que terminaram com um vencedor é um
    múltiplo de `2026`.
  - `(b)` Determine os valores mínimo e máximo de `P` (cotas `2025 ≤ P ≤ 3037`).
- **Estado:** parcial. O item `(a)` está completo. Do item `(b)` estão provadas só
  as cotas `2025 ≤ P ≤ 3037` (`obm2026_n1_p3b_cotas`). Falta construir torneios
  que atingem `P = 2025` e `P = 3037`, sem o que o mínimo e o máximo não estão
  determinados: https://github.com/Cendar-Lab/obm-lean/issues/2
- **Autoria:** formalizado com assistência de IA (Cendar Lab), verificado pelo
  kernel Lean 4.36.0.

## Ideia da prova
Se há `v` vitórias e `e` empates entre `n` times, o total de partidas é
`v + e = n * (n - 1) / 2` e a soma total de pontos é `3 * v + 2 * e = n * P`.
Logo `v + n * (n - 1) = n * P`, o que dá `v = n * (P - (n - 1))` e portanto
`n ∣ v`. Para `n = 2026`, como `0 ≤ v ≤ 1013 * 2025` e `2026 ∣ v`, temos
`v = 2026 * q` com `0 ≤ q ≤ 1012`, donde `2025 ≤ P ≤ 3037`.
-/

namespace ObmLean.OBM

theorem obm2026_n1_p3_geral (n v e P : ℕ)
    (hjogos : 2 * (v + e) = n * (n - 1))
    (hpontos : 3 * v + 2 * e = n * P) : n ∣ v := by
  have hrel : v + n * (n - 1) = n * P := by omega
  have hle : n * (n - 1) ≤ n * P := by omega
  have hP : n = 0 ∨ n - 1 ≤ P := by
    by_cases hn : n = 0
    · exact Or.inl hn
    · exact Or.inr (Nat.le_of_mul_le_mul_left hle (Nat.pos_of_ne_zero hn))
  rcases hP with rfl | hleP
  · simp at hrel
    simp [hrel]
  · refine ⟨P - (n - 1), ?_⟩
    rw [Nat.mul_sub_left_distrib]
    omega

theorem obm2026_n1_p3a (v e P : ℕ)
    (hjogos : 2 * (v + e) = 2026 * 2025)
    (hpontos : 3 * v + 2 * e = 2026 * P) : 2026 ∣ v :=
  obm2026_n1_p3_geral 2026 v e P hjogos hpontos

/-- Cotas do item `(b)`: `2025 ≤ P ≤ 3037`. Não prova que os extremos são atingidos
(issue #2), então ainda não determina o mínimo e o máximo de `P`. -/
theorem obm2026_n1_p3b_cotas (v e P : ℕ)
    (hjogos : 2 * (v + e) = 2026 * 2025)
    (hpontos : 3 * v + 2 * e = 2026 * P) : 2025 ≤ P ∧ P ≤ 3037 := by
  obtain ⟨q, hq⟩ := obm2026_n1_p3a v e P hjogos hpontos
  subst hq
  omega

end ObmLean.OBM