import Mathlib.Tactic

/-!
# VII Competição Elon Lages Lima (2026) — Questão 8

- **Fonte oficial:** https://www.obm.org.br/content/uploads/2026/06/7_Competicao_Elon_Lages_Lima_2026_Gabarito.pdf
- **Enunciado:** Considere a matriz
  `A = !![3, -4, 0; 1, -1, 0; 0, 0, 1]`.
  Calcule a soma dos elementos da matriz `A ^ 2026`.
- **Autoria:** formalizado com assistência de IA (Cendar Lab), verificado pelo
  kernel Lean 4.36.0.

## Ideia da prova
Escrevendo `N = A - I = !![2, -4, 0; 1, -2, 0; 0, 0, 0]`, verificamos por
cálculo direto que `N ^ 2 = 0`. Por indução, `A ^ k = I + k • N` para todo
`k : ℕ`. Para `k = 2026`, a soma das entradas de `I` é `3` e a de `N` é `-3`,
logo a soma das entradas de `A ^ 2026` é `3 + 2026 * (-3) = -6075`.
-/

namespace ObmLean.Elon

def matrizA : Matrix (Fin 3) (Fin 3) ℤ :=
  !![3, -4, 0; 1, -1, 0; 0, 0, 1]

private def matrizN : Matrix (Fin 3) (Fin 3) ℤ :=
  !![2, -4, 0; 1, -2, 0; 0, 0, 0]

private lemma matrizA_eq : matrizA = 1 + matrizN := by
  decide

private lemma matrizN_sq : matrizN * matrizN = 0 := by
  decide

private lemma matrizA_pow (k : ℕ) : matrizA ^ k = 1 + (k : ℤ) • matrizN := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [pow_succ, ih, matrizA_eq]
    calc (1 + (k : ℤ) • matrizN) * (1 + matrizN)
        = 1 + (k : ℤ) • matrizN + matrizN + (k : ℤ) • (matrizN * matrizN) := by
          noncomm_ring
      _ = 1 + ((k : ℤ) + 1) • matrizN := by
          rw [matrizN_sq, smul_zero, add_zero, add_assoc, add_smul, one_smul]
      _ = 1 + ((k + 1 : ℕ) : ℤ) • matrizN := by
          push_cast
          rfl

theorem elon2026_q8 :
    (∑ i : Fin 3, ∑ j : Fin 3, (matrizA ^ 2026) i j) = -6075 := by
  rw [matrizA_pow 2026]
  simp [Fin.sum_univ_three, matrizN]

end ObmLean.Elon