# PRD — Corpus de avaliação OBM (100 enunciados, split temporal)

| Campo | Valor |
|---|---|
| **Frente** | 1 — Lean 4 |
| **Responsável (humano)** | Moisés |
| **Repositório** | `Cendar-Lab/obm-lean` |
| **Fonte de verdade** | GitHub (este repositório; espelho no Forgejo a definir) |
| **Versão do PRD / data** | 0.1 — 2026-12-12 |
| **Estado** | rascunho (aguarda revisão do dono) |

---

## 1. Problema

Hoje o `obm-lean` tem **10 problemas verificados** — quantidade boa para demonstrar que o pipeline funciona, insuficiente
para medir qualquer coisa. Sem um conjunto maior, com recorte temporal e proveniência, não existe como responder à
pergunta que decide a frente: *o agente está melhorando, ou estamos escolhendo exemplos fáceis?*

O `miniF2F`, referência histórica, está saturado (modelos públicos passam de 90%), então medir nele não distingue
abordagens em 2026. Um corpus brasileiro com teste congelado resolve isso e é, ao mesmo tempo, contribuição original.

## 2. Público

| Quem | O que quer | Como vai usar |
|---|---|---|
| Cendar Lab (pesquisa) | medir o agente (`arandu`) de forma honesta | conjunto congelado, rodado a cada mudança de modelo ou scaffold |
| Comunidade Lean/BR | acervo de problemas brasileiros formalizados | leitura, reuso, contribuição de novos itens |
| Pesquisadores de autoformalização | benchmark com recorte temporal | comparação com outros sistemas |

## 3. O que o projeto **não** é

- Não é competição com o `miniF2F` nem tentativa de bater recorde público.
- Não é submissão de PR ao núcleo do `Mathlib`.
- Não é treinamento de modelo: o corpus mede; não treina.
- Não é tradução automática em massa: item sem revisão humana não entra no conjunto de teste.

## 4. Resultado esperado

> Ao final de 90 dias, o Cendar Lab tem **100 enunciados** de olimpíadas brasileiras formalizados, com proveniência e
> recorte temporal, e consegue dizer com número — e não com impressão — qual fração deles o agente fecha e a que custo.

## 5. Métricas de sucesso

| Métrica | Linha de base (medida em 12/12/2026) | Meta | Como medir |
|---|---|---|---|
| Enunciados no corpus | 10 verificados | 100 | `scripts/ci.sh` verde + contagem no README |
| Itens revisados por humano | 10 | 30 (mínimo do teste) | marcação `revisao: humana` no cabeçalho do item |
| % de itens fechados pelo agente | prova de conceito: 1 item (112 s, US$ 0,24) | ≥ 30% dos 100, com kernel aceitando | execução registrada em `avaliacoes/` |
| Custo por problema | US$ 0,24 (1 item) | < US$ 5,00 | log de tokens e custo por item |
| Taxa de abstenção | não medida | medida e não superior a +5 pp do baseline | relatório de avaliação |
| Axiomas usados | só `propext`, `Quot.sound`, `Classical.choice` | inalterado | `#print axioms` + `ferramentas/lean/Auditoria.lean` |

**Nota sobre a linha de base:** ela existe para **um** item. A primeira tarefa do projeto é rodar o agente nos 10 itens
atuais para ter uma linha de base com n = 10, antes de crescer o corpus.

## 6. Escopo

### 6.1 Dentro

- 100 enunciados de OBM, OBMU, Competição Elon Lages Lima e ITA, níveis 1 a 3.
- Recorte temporal: **treino ≤ 2024**, **teste 2025–2026** (o teste nunca é usado para ajustar prompt).
- Proveniência por item: fonte oficial (PDF), ano, nível, número da questão, data de coleta.
- 30 itens do teste revisados por humano (enunciado fiel ao original, sem simplificação indevida).

### 6.2 Fora (por agora)

- Níveis universitários avançados (OBMU 4–6) além dos já existentes.
- Enunciados sem fonte oficial publicada.
- Qualquer item cuja formalização dependa de axioma fora da lista padrão.

### 6.3 Fases

| Fase | Entrega | Critério de saída (prova) | Esforço |
|---|---|---|---|
| 0 | linha de base com n = 10 | relatório com % fechado, custo e abstenção nos 10 atuais | 1 semana |
| 1 | 40 enunciados novos (2023–2026) | `lake build` verde, `scripts/ci.sh` sem `sorry`, proveniência completa | 3 semanas |
| 2 | 100 enunciados | idem, com 30 do teste revisados por humano | 4 semanas |
| 3 | relatório de avaliação | % fechado, custo por problema, comparação com a fase 0 | 2 semanas |

## 7. Restrições reais da casa

| Restrição | Consequência |
|---|---|
| KVM 4 sem GPU, 4 vCPU, 16 GB, roda 29 containers de produção | no máximo **1 processo Lean por vez**, com `nice`, fora de janela de deploy (ADR-0005) |
| `import Mathlib` ≈ 5,7 GB por processo | não rodar build concorrente com produção |
| CI da casa é o `ci-proprio`, não Actions | este repositório já tem `scripts/ci.sh`; manter, sem workflow de Actions |
| Inferência por API | custo por problema precisa ser medido, não estimado |

## 8. Dependências externas

| Dependência | O que fornece | Licença/termos | Risco se sumir |
|---|---|---|---|
| Lean 4.36.0 + Mathlib | kernel e biblioteca | Apache-2.0 | versão fixada em `lean-toolchain`; cache local |
| PDFs oficiais da OBM/ITA | enunciados | **ver seção 9** | item sem fonte sai do corpus |
| Modelo via API | inferência | termos do provedor | troca de modelo; o corpus continua válido |

## 9. Dados e conformidade

- **Os enunciados são públicos, mas não são de domínio livre.** São provas publicadas pela OBM e pelo ITA, com autoria
  própria. Formalizar não transfere titularidade.
- **Decisão recomendada:** publicar o **enunciado formal em Lean + link para o PDF oficial**, sem copiar o texto
  original integralmente; e, antes de abrir o dataset no Hugging Face, pedir autorização à OBM para redistribuir os
  enunciados. Até a resposta, o conjunto de teste fica privado.
- Não há dado pessoal neste projeto. LGPD não se aplica aos enunciados; aplica-se a eventuais dados de autores.

## 10. Riscos

| # | Risco | Prob. | Impacto | Mitigação |
|---|---|---|---|---|
| R1 | Corpus crescer em quantidade e cair em qualidade | alta | alto | revisão humana obrigatória nos 30 do teste; item reprovado sai |
| R2 | Vazamento de teste para o prompt | média | alto | teste congelado, com hash; proibido citar item de teste no ajuste |
| R3 | Build competir com produção na KVM 4 | média | alto | 1 processo, `nice -n 19`, limite de memória |
| R4 | Enunciado simplificado demais (prova fácil de algo mais fraco) | alta | alto | revisão por humano compara com o PDF oficial |
| R5 | Custo por problema estourar | média | médio | teto por item; registrar custo em cada execução |
| R6 | Questão de direitos autorais | média | médio | ver seção 9; teste privado até autorização |

## 11. Plano de avaliação

- **Conjunto:** 100 itens; teste = 2025–2026, congelado por hash no primeiro commit da fase 3.
- **Linha de base:** `arandu` no estado atual (fase 1c), rodado nos 10 itens atuais (fase 0).
- **Métrica principal:** % de itens em que o kernel aceita a prova, sem `sorry` e sem axioma extra.
- **Métricas de guarda:** custo por problema, taxa de abstenção, tempo por item.
- **Critério de "passou", definido antes:** ≥ 30% dos 100 com custo < US$ 5,00 por problema. Abaixo disso, revisar
  modelo, scaffold ou granularidade antes de escalar (portão P2 do plano de 90 dias).
- **Registro:** `avaliacoes/AAAA-MM-DD-<modelo>.md`, com comando exato, versão do modelo e custo.

## 12. Decisões e perguntas abertas

| # | Pergunta | Opções | Recomendação | Quem decide | Prazo | Estado |
|---|---|---|---|---|---|---|
| Q1 | Publicar enunciados integrais ou só a formalização + link? | integral · só formal + link · aguardar OBM | só formal + link, e pedir autorização | Moisés | antes da fase 3 | aberta |
| Q2 | Quem faz a revisão humana dos 30? | o próprio dono · terceiro contratado · dupla | dupla (dono + revisor) para reduzir viés | Moisés | fase 2 | aberta |
| Q3 | O corpus vive aqui ou em repositório próprio? | aqui · `corpus-obm-avaliacao` separado | **aqui** (ADR-0001: menos repositório, mais coerência) | Moisés | agora | recomendada |
| Q4 | Split temporal: 2024/2025 ou 2024/2026? | ≤2024 treino · teste 2025–2026 | ≤2024 treino, teste 2025–2026 | Moisés | fase 1 | recomendada |

## 13. Aprovação

| Papel | Nome | Data | Como aprovou |
|---|---|---|---|
| Dono do projeto | Moisés | pendente | — |
| Revisão técnica | Manus (rascunho) | 2026-12-12 | abriu este PRD para revisão |
