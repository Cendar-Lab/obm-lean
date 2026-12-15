# OBM-Lean

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25238889.svg)](https://doi.org/10.5281/zenodo.25238889)

Acervo aberto de problemas de olimpíadas brasileiras de matemática e vestibulares militares (OBM, Competição Elon Lages Lima e ITA) formalizados e verificados em **Lean 4 + Mathlib**.

Todo teorema do repositório passa pelo kernel `Lean 4.36.0` com `0 sorry`, `0 admit` e apenas os axiomas padrão (`propext`, `Quot.sound`, `Classical.choice`).

## Problemas verificados (14)

| Prova | Questão | Tema | Arquivo | Fonte oficial |
|---|---|---|---|---|
| 48ª OBM 2026 N1 | Problema 3 | Divisibilidade (`2026 ∣ v`), cotas e construções dos extremos (`2025` e `3037`) | [OBM2026N1P3.lean](ObmLean/OBM/OBM2026N1P3.lean) | [PDF OBM](https://www.obm.org.br/content/uploads/2026/10/prova-2026-nivel_1.pdf) |
| 48ª OBM 2026 N2 | Problema 4 | Primos no círculo (mod 4) | [OBM2026N2P4.lean](ObmLean/OBM/OBM2026N2P4.lean) | [PDF OBM](https://www.obm.org.br/content/uploads/2026/10/Prova_2026_Nivel_2.pdf) |
| 48ª OBM 2026 N2 | Problema 5 | Desigualdade com radicais | [OBM2026N2P5.lean](ObmLean/OBM/OBM2026N2P5.lean) | [PDF OBM](https://www.obm.org.br/content/uploads/2026/10/Prova_2026_Nivel_2.pdf) |
| 47ª OBM 2025 N3 | Problema 1 | Mínimo de sequências monótonas (`2025^4050`) | [OBM2025N3P1.lean](ObmLean/OBM/OBM2025N3P1.lean) | [PDF OBM](https://www.obm.org.br/content/uploads/2025/10/provas_obm_2025_nivel_3.pdf) |
| 48ª OBM 2026 NU | Problema 1 | Equação funcional linear via limite | [OBMU2026P1.lean](ObmLean/OBMU/OBMU2026P1.lean) | [PDF OBM](https://www.obm.org.br/content/uploads/2026/10/prova_2026_nivel_universitario.pdf) |
| 47ª OBM 2025 NU | Problema 4 | Invertibilidade e comutatividade `AB = P(A)` | [OBMU2025P4.lean](ObmLean/OBMU/OBMU2025P4.lean) | [PDF OBM](https://www.obm.org.br/content/uploads/2025/10/provas_obm_2025_nivel_u.pdf) |
| 41ª OBM 2019 NU F1 | Questão 16 | Grupo com `b⁴ = 1` e `bab⁻¹ = a³` implica `a⁸⁰ = 1` | [OBMU2019F1Q16.lean](ObmLean/OBMU/OBMU2019F1Q16.lean) | [PDF OBM](https://www.obm.org.br/content/uploads/2019/09/prova_OBM_U_fase_1_2019.pdf) |
| 41ª OBM 2019 NU F1 | Questão 25 | Recorrência de desarranjos e resto `a₂₀₁₉ mod 2019` | [OBMU2019F1Q25.lean](ObmLean/OBMU/OBMU2019F1Q25.lean) | [PDF OBM](https://www.obm.org.br/content/uploads/2019/09/prova_OBM_U_fase_1_2019.pdf) |
| VII Elon Lages Lima 2026 | Questão 3 | Recorrência de soma parcial `f(2026)` | [Elon2026Q3.lean](ObmLean/Elon/Elon2026Q3.lean) | [PDF OBM](https://www.obm.org.br/content/uploads/2026/06/7_Competicao_Elon_Lages_Lima_2026_Gabarito.pdf) |
| VII Elon Lages Lima 2026 | Questão 8 | Soma das entradas de `A^2026` | [Elon2026Q8.lean](ObmLean/Elon/Elon2026Q8.lean) | [PDF OBM](https://www.obm.org.br/content/uploads/2026/06/7_Competicao_Elon_Lages_Lima_2026_Gabarito.pdf) |
| ITA 2025 2ª Fase | Questão 1 | Resto de `x^57 + a x^14 + b x^7 + 1` | [ITA2025F2Q1.lean](ObmLean/ITA/ITA2025F2Q1.lean) | [PDF ITA](https://vestibular.ita.br/provas/matematica_2025_2f.pdf) |
| ITA 2024 2ª Fase | Questão 3 | Inequação logarítmica modular `(-4, -1/4) ∪ (1/4, 4)` | [ITA2024F2Q3.lean](ObmLean/ITA/ITA2024F2Q3.lean) | [PDF ITA](https://vestibular.ita.br/provas/matematica_2024_2f.pdf) |
| ITA 2024 2ª Fase | Questão 4 | Matriz `2×2` definida positiva | [ITA2024F2Q4.lean](ObmLean/ITA/ITA2024F2Q4.lean) | [PDF ITA](https://vestibular.ita.br/provas/matematica_2024_2f.pdf) |
| ITA 2024 2ª Fase | Questão 5 | Raízes complexas de quártica simétrica em `z = 1` | [ITA2024F2Q5.lean](ObmLean/ITA/ITA2024F2Q5.lean) | [PDF ITA](https://vestibular.ita.br/provas/matematica_2024_2f.pdf) |

## Como rodar

Requer o [elan](https://github.com/leanprover/elan) instalado. A versão do Lean está fixada em `lean-toolchain` (`v4.36.0`).

```bash
lake exe cache get
lake build
bash scripts/ci.sh
```

O script `scripts/ci.sh` verifica ausência de `sorry`/`admit`/`axiom`, compila toda a biblioteca e roda [Auditoria.lean](ferramentas/lean/Auditoria.lean).

## Transparência de autoria

Os 10 problemas iniciais foram formalizados com assistência de IA (Cendar Lab) e verificados integralmente pelo kernel do Lean 4. Todo arquivo e todo PR deve declarar no cabeçalho e na descrição se a formalização foi `humana` ou `assistida-por-ia`.

## Quer contribuir ou começar em Lean 4?

- Guia de contribuição e lista de problemas abertos: [CONTRIBUTING.md](CONTRIBUTING.md) e issues com a label `bom-primeiro-pr`.
- Trilha em português para sair do zero até contribuir no `mathlib4` e no `formal-conjectures`: [guia-br/README.md](guia-br/README.md).
- Comunidade global: [Lean Zulip](https://leanprover.zulipchat.com/).

## Licença

Código e provas sob licença [MIT](LICENSE). Os enunciados pertencem às respectivas provas oficiais citadas em cada arquivo.
## Como citar

Use os metadados em [CITATION.cff](CITATION.cff) ou o DOI conceitual permanente no Zenodo (`10.5281/zenodo.25238889`, que aponta sempre para a versão mais recente; release `v0.1.0`: `10.5281/zenodo.25238890`).
