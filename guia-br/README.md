# Guia em português para contribuir no ecossistema Lean 4

Este guia conecta quem está começando no Brasil aos projetos globais da comunidade Lean (`lean4game`, `mathlib4` e `formal-conjectures`).

## 1. Aprenda a sintaxe jogando no navegador (sem instalar nada)

1. **[Natural Number Game (NNG4)](https://adam.math.hhu.de/#/g/leanprover-community/nng4)** — já traduzido para `pt-BR`. Ensina `rw`, `induction`, `apply` e `exact` construindo os números naturais.
2. **[Set Theory Game (STG4)](https://adam.math.hhu.de/#/g/djvelleman/stg4)** — lógica proposicional, conjuntos, uniões e interseções (bom próximo passo em táticas).
3. **[Lean 4 Game Server](https://github.com/leanprover-community/lean4game)** — a interface web já tem tradução em `pt-BR`; traduções de novos jogos também são bem-vindas via arquivos `.po`.

## 2. Instale o Lean 4 localmente em 2 passos

1. Instale o gerenciador oficial **elan** seguindo as instruções de [lean-lang.org/install](https://lean-lang.org/install/).
2. No diretório deste repositório, baixe o cache pré-compilado da Mathlib antes de compilar:

```bash
lake exe cache get
lake build
bash scripts/ci.sh
```

> Nunca compile o `mathlib` do zero sem rodar `lake exe cache get` antes.

## 3. Dê seu primeiro passo aqui no `obm-lean`

1. Pegue uma issue marcada como [`bom-primeiro-pr`](https://github.com/Cendar-Lab/obm-lean/issues?q=is%3Aopen+label%3Abom-primeiro-pr).
2. Siga o roteiro de [CONTRIBUTING.md](../CONTRIBUTING.md) e rode `bash scripts/ci.sh`.
3. Se travar em alguma tática, peça revisão na própria issue ou no [Lean Zulip](https://leanprover.zulipchat.com/) (canal `#new members`).

## 4. Salto para os repositórios globais (upstream)

Quando já tiver aberto 1 ou 2 PRs em `obm-lean`, os próximos alvos de maior impacto são:

- **[`leanprover-community/mathlib4`](https://github.com/leanprover-community/mathlib4):** sempre que sentir falta de um lema genérico ao formalizar um problema brasileiro (veja nossas issues com label `upstream-mathlib`), envie o lema para a biblioteca padrão da comunidade seguindo o [guia de contribuição do Mathlib](https://leanprover-community.github.io/contribute/index.html).
- **[`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures):** formalize enunciados de conjecturas abertas (requer assinar o [Google CLA](https://cla.developers.google.com/)).
- **[Lean Zulip](https://leanprover.zulipchat.com/):** fórum oficial de matemática formal (use nome real e procure `#new members` ou `#Is there code for X?`).