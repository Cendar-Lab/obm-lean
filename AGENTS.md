# Regras do repositório `obm-lean`

Estas regras valem para qualquer pessoa ou agente que editar este repositório.

## Rigor formal

1. **Fonte oficial obrigatória:** todo arquivo em `ObmLean/` deve trazer no docstring de módulo o nome da prova, ano, questão e a URL direta da fonte oficial (`obm.org.br`, `obmep.org.br`, `vestibular.ita.br`, `ime.eb.mil.br`).
2. **Proibição de atalhos:** `0 sorry`, `0 admit`, `0 axiom` em `ObmLean/`. Apenas `{propext, Quot.sound, Classical.choice}` são aceitos.
3. **Opções de compilação travadas:** `autoImplicit = false` e `relaxedAutoImplicit = false` em `lakefile.toml`.
4. **Fidelidade matemática:** nunca alterar hipóteses, tipos ou conclusões do enunciado original para contornar uma prova difícil.
5. **Transparência:** declarar no cabeçalho do arquivo se a formalização foi `humana` ou `assistida-por-ia`.

## Infraestrutura e CI

- Não criar workflows em `.github/workflows/`. A verificação oficial roda via `bash scripts/ci.sh`.
- Na KVM 4, reutilizar sempre o toolchain de `/srv/matematica/.elan` (somente leitura) e nunca rodar `lake update` nem modificar `/srv/matematica/`.
- Só fazer push ou abrir PR após `bash scripts/ci.sh` terminar verde (`CI VERDE`).