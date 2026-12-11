# Como contribuir

Cada problema é um arquivo independente. Você não precisa conhecer toda a biblioteca para abrir o seu primeiro Pull Request.

## Passo a passo

1. Escolha uma issue aberta com a label `bom-primeiro-pr` (ou proponha outro problema oficial com link do PDF).
2. Copie [docs/modelo-problema.lean](docs/modelo-problema.lean) para a pasta da prova correspondente:
   - `ObmLean/OBM/` (OBM Níveis 1, 2, 3 e OBMEP)
   - `ObmLean/OBMU/` (OBM Nível Universitário)
   - `ObmLean/Elon/` (Competição Elon Lages Lima)
   - `ObmLean/ITA/` (ITA / IME)
3. Preencha o cabeçalho do arquivo com a URL oficial do PDF, o enunciado em português e a ideia da prova.
4. Importe o novo módulo em `ObmLean.lean`.
5. Rode a verificação completa antes de abrir o PR:

```bash
bash scripts/ci.sh
```

## Regras de qualidade

- **Enunciado fiel:** não enfraqueça hipóteses nem mude o tipo do resultado para facilitar a prova.
- **Zero atalhos:** `0 sorry`, `0 admit` e `0 axiom` customizado (`Auditoria.lean` falha se aparecer qualquer axioma além de `propext`, `Quot.sound` e `Classical.choice`).
- **Transparência:** informe no cabeçalho do arquivo e no texto do PR se a prova foi escrita de forma `humana` ou `assistida-por-ia`.
- **Ponte para o Mathlib:** se a formalização precisar de um lema genérico que não existe na `mathlib4`, registre ou abra uma issue com a label `upstream-mathlib` para enviá-lo primeiro ao repositório oficial da comunidade.