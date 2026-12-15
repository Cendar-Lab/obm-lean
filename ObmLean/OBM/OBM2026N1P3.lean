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
  - `(b)` Determine os valores mínimo e máximo de `P` (`2025` e `3037`).
- **Estado:** completo (fecha a issue #2). O item `(a)` prova `2026 ∣ v`; o item `(b)`
  prova as cotas `2025 ≤ P ≤ 3037` conectadas ao modelo formal de torneio todos-contra-todos
  e constrói tabelas explícitas de jogos atingindo `P = 2025` e `P = 3037`.
- **Autoria:** formalizado com assistência de IA (Cendar Lab), verificado pelo
  kernel Lean 4.36.0.

## Ideia da prova
Se há `v` vitórias e `e` empates entre `n` times, o total de partidas é
`v + e = n * (n - 1) / 2` e a soma total de pontos é `3 * v + 2 * e = n * P`.
Logo `v + n * (n - 1) = n * P`, o que dá `v = n * (P - (n - 1))` e portanto
`n ∣ v`. Para `n = 2026`, temos `2025 ≤ P ≤ 3037`.
O mínimo `P = 2025` é atingido quando todas as partidas terminam empatadas (`2025` pontos).
O máximo `P = 3037` para `n = 2 * k` (`k = 1013`) é atingido pelo torneio cíclico em que o
time `i` vence os `k - 1` times seguintes mod `2k`, empata com `i + k (mod 2k)` e perde
dos `k - 1` anteriores, somando `3 * (k - 1) + 1 = 3037` pontos.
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

/-- Cotas do item `(b)`: `2025 ≤ P ≤ 3037`. -/
theorem obm2026_n1_p3b_cotas (v e P : ℕ)
    (hjogos : 2 * (v + e) = 2026 * 2025)
    (hpontos : 3 * v + 2 * e = 2026 * P) : 2025 ≤ P ∧ P ≤ 3037 := by
  obtain ⟨q, hq⟩ := obm2026_n1_p3a v e P hjogos hpontos
  subst hq
  omega

/-- Desfecho possível de uma partida sob o ponto de vista de um time. -/
inductive ResultadoPartida
  | vitoria
  | empate
  | derrota
  deriving DecidableEq, Repr

namespace ResultadoPartida

/-- Inverte o resultado para a perspectiva do adversário. -/
def inverter : ResultadoPartida → ResultadoPartida
  | .vitoria => .derrota
  | .empate => .empate
  | .derrota => .vitoria

/-- Pontos ganhos segundo o regulamento do campeonato (`3`, `1` ou `0`). -/
def pontos : ResultadoPartida → ℕ
  | .vitoria => 3
  | .empate => 1
  | .derrota => 0

@[simp]
theorem inverter_inverter (r : ResultadoPartida) : r.inverter.inverter = r := by
  cases r <;> rfl

end ResultadoPartida

/-- Tabela explícita de um torneio todos-contra-todos entre `n` times. -/
structure Torneio (n : ℕ) where
  resultado : Fin n → Fin n → ResultadoPartida
  simetria : ∀ i j : Fin n, i ≠ j → resultado j i = (resultado i j).inverter

namespace Torneio

/-- Pontuação total de um time `i` somando seus `n - 1` confrontos. -/
def pontuacao {n : ℕ} (T : Torneio n) (i : Fin n) : ℕ :=
  ∑ j ∈ Finset.univ.erase i, (T.resultado i j).pontos

/-- Número de partidas encerradas com vitória (pares ordenados `(vencedor, perdedor)`). -/
def vitorias {n : ℕ} (T : Torneio n) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ T.resultado p.1 p.2 = .vitoria).card

/-- Número de partidas encerradas com empate (`i < j` para contar cada jogo uma vez). -/
def empates {n : ℕ} (T : Torneio n) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ T.resultado p.1 p.2 = .empate).card

private def paresDistintos (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2

private theorem card_paresDistintos (n : ℕ) : (paresDistintos n).card = n * (n - 1) := by
  have hsigma :
      (paresDistintos n).card = ((Finset.univ : Finset (Fin n)).sigma fun i => Finset.univ.erase i).card := by
    refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
    · intro p hp
      simp [paresDistintos] at hp
      simp [Ne.symm hp]
    · intro p₁ _ p₂ _ h
      cases p₁; cases p₂
      simpa using h
    · intro q hq
      simp at hq
      refine ⟨(q.1, q.2), ?_, rfl⟩
      simp [paresDistintos, Ne.symm hq]
  rw [hsigma, Finset.card_sigma]
  have hconst : ∀ i ∈ (Finset.univ : Finset (Fin n)), (Finset.univ.erase i).card = n - 1 := by
    intro i _
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_fin, smul_eq_mul]

private theorem sum_pontuacao_eq_pares {n : ℕ} (T : Torneio n) :
    ∑ i : Fin n, T.pontuacao i = ∑ p ∈ paresDistintos n, (T.resultado p.1 p.2).pontos := by
  have h1 :
      (∑ i : Fin n, T.pontuacao i) =
        ∑ q ∈ (Finset.univ : Finset (Fin n)).sigma fun i => Finset.univ.erase i,
          (T.resultado q.1 q.2).pontos := by
    simp only [Torneio.pontuacao]
    exact (Finset.sum_sigma (Finset.univ : Finset (Fin n))
      (fun i => Finset.univ.erase i) (fun q => (T.resultado q.1 q.2).pontos)).symm
  rw [h1]
  refine (Finset.sum_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_ ?_).symm
  · intro p hp
    simp [paresDistintos] at hp
    simp [Ne.symm hp]
  · intro p₁ _ p₂ _ h
    cases p₁; cases p₂
    simpa using h
  · intro q hq
    simp at hq
    refine ⟨(q.1, q.2), ?_, rfl⟩
    simp [paresDistintos, Ne.symm hq]
  · intro p _
    rfl

private theorem card_vitorias_eq_derrotas {n : ℕ} (T : Torneio n) :
    T.vitorias =
      (Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ T.resultado p.1 p.2 = .derrota).card := by
  unfold Torneio.vitorias
  refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    refine ⟨Ne.symm hp.1, ?_⟩
    rw [T.simetria p.1 p.2 hp.1, hp.2]
    rfl
  · intro p₁ _ p₂ _ h
    exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    refine ⟨(q.2, q.1), ?_, Prod.ext rfl rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨Ne.symm hq.1, ?_⟩
    have hinv := T.simetria q.1 q.2 hq.1
    rw [hq.2] at hinv
    exact hinv

private theorem card_empates_gt_eq {n : ℕ} (T : Torneio n) :
    (Finset.univ.filter fun p : Fin n × Fin n => p.2 < p.1 ∧ T.resultado p.1 p.2 = .empate).card =
      T.empates := by
  unfold Torneio.empates
  refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    refine ⟨hp.1, ?_⟩
    rw [T.simetria p.1 p.2 (ne_of_gt hp.1), hp.2]
    rfl
  · intro p₁ _ p₂ _ h
    exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    refine ⟨(q.2, q.1), ?_, Prod.ext rfl rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hq.1, ?_⟩
    have hinv := T.simetria q.1 q.2 (ne_of_lt hq.1)
    rw [hq.2] at hinv
    exact hinv

private theorem card_empates_total {n : ℕ} (T : Torneio n) :
    (Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ T.resultado p.1 p.2 = .empate).card =
      2 * T.empates := by
  let E := Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ T.resultado p.1 p.2 = .empate
  let E_lt := Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ T.resultado p.1 p.2 = .empate
  let E_gt := Finset.univ.filter fun p : Fin n × Fin n => p.2 < p.1 ∧ T.resultado p.1 p.2 = .empate
  have hpart : E = E_lt ∪ E_gt := by
    ext p
    simp only [E, E_lt, E_gt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hne, he⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨hlt, he⟩
      · exact Or.inr ⟨hgt, he⟩
    · rintro (⟨hlt, he⟩ | ⟨hgt, he⟩)
      · exact ⟨ne_of_lt hlt, he⟩
      · exact ⟨ne_of_gt hgt, he⟩
  have hdisj : Disjoint E_lt E_gt := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [E_lt, E_gt, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact asymm h1.1 h2.1
  change E.card = 2 * T.empates
  rw [hpart, Finset.card_union_of_disjoint hdisj, T.card_empates_gt_eq]
  change T.empates + T.empates = 2 * T.empates
  omega

/-- Dupla contagem de partidas no torneio `T : Torneio n`: `2 * (v + e) = n * (n - 1)`. -/
theorem dupla_contagem_jogos {n : ℕ} (T : Torneio n) :
    2 * (T.vitorias + T.empates) = n * (n - 1) := by
  let V := Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ T.resultado p.1 p.2 = .vitoria
  let E := Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ T.resultado p.1 p.2 = .empate
  let D := Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ T.resultado p.1 p.2 = .derrota
  have hpart : paresDistintos n = V ∪ (E ∪ D) := by
    ext p
    simp only [paresDistintos, V, E, D, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hne
      cases hr : T.resultado p.1 p.2
      · exact Or.inl ⟨hne, rfl⟩
      · exact Or.inr (Or.inl ⟨hne, rfl⟩)
      · exact Or.inr (Or.inr ⟨hne, rfl⟩)
    · rintro (⟨hne, _⟩ | ⟨hne, _⟩ | ⟨hne, _⟩) <;> exact hne
  have hdVE : Disjoint V (E ∪ D) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [V, E, D, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases h2 with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h1.2] at h <;> cases h
  have hdED : Disjoint E D := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [E, D, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [h1.2] at h2
    cases h2.2
  have hcard := card_paresDistintos n
  rw [hpart, Finset.card_union_of_disjoint hdVE, Finset.card_union_of_disjoint hdED] at hcard
  have hV : V.card = T.vitorias := rfl
  have hD : D.card = T.vitorias := T.card_vitorias_eq_derrotas.symm
  have hE : E.card = 2 * T.empates := T.card_empates_total
  rw [hV, hE, hD] at hcard
  omega

/-- Dupla contagem de pontos no torneio uniforme `T : Torneio n`: `3 * v + 2 * e = n * P`. -/
theorem dupla_contagem_pontos {n P : ℕ} (T : Torneio n) (hP : ∀ i : Fin n, T.pontuacao i = P) :
    3 * T.vitorias + 2 * T.empates = n * P := by
  have hsum : ∑ i : Fin n, T.pontuacao i = n * P := by
    calc
      ∑ i : Fin n, T.pontuacao i = ∑ _i : Fin n, P := Finset.sum_congr rfl fun i _ => hP i
      _ = n * P := by simp [Finset.sum_const, smul_eq_mul]
  rw [T.sum_pontuacao_eq_pares] at hsum
  let V := Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ T.resultado p.1 p.2 = .vitoria
  let E := Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ T.resultado p.1 p.2 = .empate
  let D := Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ T.resultado p.1 p.2 = .derrota
  have hpart : paresDistintos n = V ∪ (E ∪ D) := by
    ext p
    simp only [paresDistintos, V, E, D, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hne
      cases hr : T.resultado p.1 p.2
      · exact Or.inl ⟨hne, rfl⟩
      · exact Or.inr (Or.inl ⟨hne, rfl⟩)
      · exact Or.inr (Or.inr ⟨hne, rfl⟩)
    · rintro (⟨hne, _⟩ | ⟨hne, _⟩ | ⟨hne, _⟩) <;> exact hne
  have hdVE : Disjoint V (E ∪ D) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [V, E, D, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases h2 with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h1.2] at h <;> cases h
  have hdED : Disjoint E D := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [E, D, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [h1.2] at h2
    cases h2.2
  rw [hpart, Finset.sum_union hdVE, Finset.sum_union hdED] at hsum
  have hsumV : ∑ p ∈ V, (T.resultado p.1 p.2).pontos = 3 * T.vitorias := by
    have hv : ∀ p ∈ V, (T.resultado p.1 p.2).pontos = 3 := by
      intro p hp
      simp only [V, Finset.mem_filter] at hp
      rw [hp.2.2]
      rfl
    rw [Finset.sum_congr rfl hv, Finset.sum_const, smul_eq_mul]
    change V.card * 3 = 3 * T.vitorias
    have hVc : V.card = T.vitorias := rfl
    omega
  have hsumE : ∑ p ∈ E, (T.resultado p.1 p.2).pontos = 2 * T.empates := by
    have he : ∀ p ∈ E, (T.resultado p.1 p.2).pontos = 1 := by
      intro p hp
      simp only [E, Finset.mem_filter] at hp
      rw [hp.2.2]
      rfl
    rw [Finset.sum_congr rfl he, Finset.sum_const, smul_eq_mul]
    rw [T.card_empates_total]
    omega
  have hsumD : ∑ p ∈ D, (T.resultado p.1 p.2).pontos = 0 := by
    have hd : ∀ p ∈ D, (T.resultado p.1 p.2).pontos = 0 := by
      intro p hp
      simp only [D, Finset.mem_filter] at hp
      rw [hp.2.2]
      rfl
    rw [Finset.sum_congr rfl hd, Finset.sum_const_zero]
  rw [hsumV, hsumE, hsumD] at hsum
  omega

end Torneio

/-- Item `(a)` diretamente para qualquer tabela `T : Torneio 2026` com pontuação uniforme `P`. -/
theorem obm2026_n1_p3a_torneio (T : Torneio 2026) (P : ℕ)
    (hP : ∀ i : Fin 2026, T.pontuacao i = P) : 2026 ∣ T.vitorias :=
  obm2026_n1_p3a T.vitorias T.empates P T.dupla_contagem_jogos (T.dupla_contagem_pontos hP)

/-- Cotas do item `(b)` diretamente para qualquer tabela `T : Torneio 2026` com pontuação uniforme `P`. -/
theorem obm2026_n1_p3b_cotas_torneio (T : Torneio 2026) (P : ℕ)
    (hP : ∀ i : Fin 2026, T.pontuacao i = P) : 2025 ≤ P ∧ P ≤ 3037 :=
  obm2026_n1_p3b_cotas T.vitorias T.empates P T.dupla_contagem_jogos (T.dupla_contagem_pontos hP)

/-- Construção 1 (mínimo): campeonato em que todas as partidas terminam empatadas. -/
def torneioTodosEmpates (n : ℕ) : Torneio n where
  resultado := fun _ _ => .empate
  simetria := fun _ _ _ => rfl

theorem torneioTodosEmpates_pontuacao (n : ℕ) (i : Fin n) :
    (torneioTodosEmpates n).pontuacao i = n - 1 := by
  simp [Torneio.pontuacao, torneioTodosEmpates, ResultadoPartida.pontos,
    Finset.card_erase_of_mem (Finset.mem_univ i)]

/-- Atingibilidade do mínimo `P = 2025` no torneio entre `2026` times. -/
theorem obm2026_n1_p3b_atinge_2025 :
    ∃ T : Torneio 2026, ∀ i : Fin 2026, T.pontuacao i = 2025 :=
  ⟨torneioTodosEmpates 2026, fun i => torneioTodosEmpates_pontuacao 2026 i⟩

/-- Distância modular no ciclo de `2 * k` times: `(j - i) mod (2 * k)`. -/
def distCiclica {k : ℕ} (i j : Fin (2 * k)) : ℕ :=
  (j.val + 2 * k - i.val) % (2 * k)

theorem distCiclica_eq_of_lt {k : ℕ} {i j : Fin (2 * k)} (hlt : i.val < j.val) :
    distCiclica i j = j.val - i.val := by
  have hj : j.val < 2 * k := j.isLt
  dsimp [distCiclica]
  have hsum : j.val + 2 * k - i.val = (j.val - i.val) + 2 * k := by omega
  rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem distCiclica_eq_of_gt {k : ℕ} {i j : Fin (2 * k)} (hgt : j.val < i.val) :
    distCiclica i j = j.val + 2 * k - i.val := by
  have hi : i.val < 2 * k := i.isLt
  dsimp [distCiclica]
  exact Nat.mod_eq_of_lt (by omega)

theorem distCiclica_simetria {k : ℕ} {i j : Fin (2 * k)} (hne : i ≠ j) :
    distCiclica i j + distCiclica j i = 2 * k ∧
      1 ≤ distCiclica i j ∧ distCiclica i j < 2 * k := by
  have hi : i.val < 2 * k := i.isLt
  have hj : j.val < 2 * k := j.isLt
  have hval : i.val ≠ j.val := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne hval with hlt | hgt
  · rw [distCiclica_eq_of_lt hlt, distCiclica_eq_of_gt hlt]
    omega
  · rw [distCiclica_eq_of_gt hgt, distCiclica_eq_of_lt hgt]
    omega

/-- Regra cíclica para `2 * k` times: vence `k - 1` seguintes, empata com o diametralmente oposto. -/
def resultadoCiclico (k : ℕ) (i j : Fin (2 * k)) : ResultadoPartida :=
  let d := distCiclica i j
  if 1 ≤ d ∧ d < k then .vitoria
  else if d = k then .empate
  else .derrota

/-- Construção 2 (máximo): torneio cíclico entre `2 * k` times. -/
def torneioCiclicoMaximo (k : ℕ) : Torneio (2 * k) where
  resultado := resultadoCiclico k
  simetria := by
    intro i j hne
    have hsim := distCiclica_simetria hne
    have hij := hsim.1
    have hd1 := hsim.2.1
    have hd2 := hsim.2.2
    dsimp [resultadoCiclico]
    by_cases hlt : distCiclica i j < k
    · have hji1 : ¬ (1 ≤ distCiclica j i ∧ distCiclica j i < k) := by omega
      have hji2 : distCiclica j i ≠ k := by omega
      simp [hd1, hlt, hji1, hji2, ResultadoPartida.inverter]
    · by_cases heq : distCiclica i j = k
      · have hjieq : distCiclica j i = k := by omega
        have hji1 : ¬ (1 ≤ distCiclica j i ∧ distCiclica j i < k) := by omega
        simp [heq, hjieq, ResultadoPartida.inverter]
      · have hgt : k < distCiclica i j := by omega
        have hjilt : 1 ≤ distCiclica j i ∧ distCiclica j i < k := by omega
        simp [hlt, heq, hjilt, ResultadoPartida.inverter]

/-- Cada time do torneio cíclico de `2 * k` times (`k ≥ 1`) soma `3 * k - 2` pontos. -/
theorem torneioCiclicoMaximo_pontuacao {k : ℕ} (hk : 1 ≤ k) (i : Fin (2 * k)) :
    (torneioCiclicoMaximo k).pontuacao i = 3 * k - 2 := by
  dsimp [Torneio.pontuacao, torneioCiclicoMaximo, resultadoCiclico]
  let f : ℕ → ℕ := fun d => if 1 ≤ d ∧ d < k then 3 else if d = k then 1 else 0
  have hbij :
      (∑ j ∈ Finset.univ.erase i,
          (if 1 ≤ distCiclica i j ∧ distCiclica i j < k then ResultadoPartida.vitoria
           else if distCiclica i j = k then ResultadoPartida.empate
           else ResultadoPartida.derrota).pontos) =
        ∑ d ∈ Finset.Ico 1 (2 * k), f d := by
    refine Finset.sum_bij (fun j _ => distCiclica i j) ?_ ?_ ?_ ?_
    · intro j hj
      have hne : i ≠ j := Ne.symm (Finset.mem_erase.mp hj).1
      have hsim := distCiclica_simetria hne
      exact Finset.mem_Ico.mpr hsim.2
    · intro j₁ hj₁ j₂ hj₂ heq
      have hne1 : i.val ≠ j₁.val := fun h => (Finset.mem_erase.mp hj₁).1 (Fin.ext h.symm)
      have hne2 : i.val ≠ j₂.val := fun h => (Finset.mem_erase.mp hj₂).1 (Fin.ext h.symm)
      rcases lt_or_gt_of_ne hne1 with hlt1 | hgt1 <;> rcases lt_or_gt_of_ne hne2 with hlt2 | hgt2
      · rw [distCiclica_eq_of_lt hlt1, distCiclica_eq_of_lt hlt2] at heq
        exact Fin.ext (by omega)
      · have hi : i.val < 2 * k := i.isLt
        have h1 : j₁.val < 2 * k := j₁.isLt
        rw [distCiclica_eq_of_lt hlt1, distCiclica_eq_of_gt hgt2] at heq
        omega
      · have hi : i.val < 2 * k := i.isLt
        have h2 : j₂.val < 2 * k := j₂.isLt
        rw [distCiclica_eq_of_gt hgt1, distCiclica_eq_of_lt hlt2] at heq
        omega
      · rw [distCiclica_eq_of_gt hgt1, distCiclica_eq_of_gt hgt2] at heq
        exact Fin.ext (by omega)
    · intro d hd
      rcases Finset.mem_Ico.mp hd with ⟨hd1, hd2⟩
      let j : Fin (2 * k) := ⟨(i.val + d) % (2 * k), Nat.mod_lt _ (by omega)⟩
      have hi : i.val < 2 * k := i.isLt
      have hj_ne : j ≠ i := by
        intro heq
        have hv : (i.val + d) % (2 * k) = i.val := congrArg Fin.val heq
        by_cases hlt : i.val + d < 2 * k
        · rw [Nat.mod_eq_of_lt hlt] at hv
          omega
        · have h_add : i.val + d = (i.val + d - 2 * k) + 2 * k := by omega
          rw [h_add, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv
          omega
      refine ⟨j, Finset.mem_erase.mpr ⟨hj_ne, Finset.mem_univ j⟩, ?_⟩
      dsimp [distCiclica, j]
      by_cases hlt : i.val + d < 2 * k
      · rw [Nat.mod_eq_of_lt hlt]
        have h_add : i.val + d + 2 * k - i.val = d + 2 * k := by omega
        rw [h_add, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · have hmod : (i.val + d) % (2 * k) = i.val + d - 2 * k := by
          calc
            (i.val + d) % (2 * k)
                = ((i.val + d - 2 * k) + 2 * k) % (2 * k) := by
                  congr 1; omega
            _ = (i.val + d - 2 * k) % (2 * k) := Nat.add_mod_right _ _
            _ = i.val + d - 2 * k := Nat.mod_eq_of_lt (by omega)
        rw [hmod]
        have hsub : i.val + d - 2 * k + 2 * k - i.val = d := by omega
        rw [hsub]
        exact Nat.mod_eq_of_lt (by omega)
    · intro j _
      by_cases h1 : 1 ≤ distCiclica i j ∧ distCiclica i j < k
      · simp [f, h1, ResultadoPartida.pontos]
      · by_cases h2 : distCiclica i j = k
        · simp [f, h2, ResultadoPartida.pontos]
        · simp [f, h1, h2, ResultadoPartida.pontos]
  rw [hbij]
  have hsplit :
      (∑ d ∈ Finset.Ico 1 (2 * k), f d) =
        (∑ d ∈ Finset.Ico 1 k, f d) + ∑ d ∈ Finset.Ico k (2 * k), f d :=
    (Finset.sum_Ico_consecutive f hk (by omega)).symm
  rw [hsplit, Finset.sum_eq_sum_Ico_succ_bot (a := k) (b := 2 * k) (by omega) f]
  have s1 : ∑ d ∈ Finset.Ico 1 k, f d = (k - 1) * 3 := by
    have hconst : ∀ d ∈ Finset.Ico 1 k, f d = 3 := by
      intro d hd
      rcases Finset.mem_Ico.mp hd with ⟨hd1, hd2⟩
      simp [f, hd1, hd2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
  have s2 : f k = 1 := by
    simp [f]
  have s3 : ∑ d ∈ Finset.Ico (k + 1) (2 * k), f d = 0 := by
    have hzero : ∀ d ∈ Finset.Ico (k + 1) (2 * k), f d = 0 := by
      intro d hd
      rcases Finset.mem_Ico.mp hd with ⟨hd1, _⟩
      have hnot1 : ¬ (1 ≤ d ∧ d < k) := by omega
      have hnot2 : d ≠ k := by omega
      simp [f, hnot1, hnot2]
    rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero]
  rw [s1, s2, s3]
  omega

/-- Atingibilidade do máximo `P = 3037` no torneio entre `2026` times. -/
theorem obm2026_n1_p3b_atinge_3037 :
    ∃ T : Torneio 2026, ∀ i : Fin 2026, T.pontuacao i = 3037 := by
  refine ⟨torneioCiclicoMaximo 1013, fun i => ?_⟩
  have h := torneioCiclicoMaximo_pontuacao (k := 1013) (by omega) i
  omega

/-- Teorema completo do item `(b)`: limites `[2025, 3037]` e atingibilidade dos dois extremos. -/
theorem obm2026_n1_p3b_extremos :
    (∀ (T : Torneio 2026) (P : ℕ), (∀ i, T.pontuacao i = P) → 2025 ≤ P ∧ P ≤ 3037) ∧
    (∃ T : Torneio 2026, ∀ i, T.pontuacao i = 2025) ∧
    (∃ T : Torneio 2026, ∀ i, T.pontuacao i = 3037) :=
  ⟨obm2026_n1_p3b_cotas_torneio, obm2026_n1_p3b_atinge_2025, obm2026_n1_p3b_atinge_3037⟩

end ObmLean.OBM
