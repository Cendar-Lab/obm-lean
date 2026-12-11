import Mathlib.Tactic

/-!
# [Prova e Ano] — [Fase / Nível], [Questão]

- **Fonte oficial:** https://exemplo.org/prova.pdf
- **Enunciado:** Copie aqui o enunciado fiel em português.
- **Autoria:** [humana / assistida-por-ia], verificado pelo kernel Lean 4.36.0.

## Ideia da prova
Descreva em 2 ou 4 linhas a estratégia usada na demonstração formal.
-/

namespace ObmLean.Exemplo

-- Substitua o enunciado e remova o `sorry` antes de mover para `ObmLean/`.
theorem exemplo_problema (n : ℕ) : n + 0 = n := by
  exact Nat.add_zero n

end ObmLean.Exemplo