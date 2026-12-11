import Lean
import ObmLean

/-!
# Auditoria formal da biblioteca `ObmLean`

Verifica diretamente no ambiente compilado pelo kernel do Lean 4:
1. Nenhuma declaracao `axiom` definida dentro de `ObmLean.*`.
2. Nenhuma constante (inclusive as geradas) depende de `sorryAx` ou de axiomas fora de
   `propext`, `Quot.sound` e `Classical.choice`.
3. Pelo menos 10 teoremas formais presentes na biblioteca.

Alcance: só os módulos importados por `ObmLean.lean`. Arquivo de `ObmLean/` fora desses imports passa
apenas pela checagem textual do `scripts/ci.sh`.
-/

open Lean Elab Command

namespace ObmLeanAuditoria

def doProjeto (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i => (`ObmLean).isPrefixOf env.header.moduleNames[i.toNat]!
  | none => false

def sufixosGerados : List String :=
  ["noConfusionType", "ctorElimType", "ctorElim", "inj", "injEq", "sizeOf_spec", "noConfusion",
   "recOn", "casesOn", "below", "brecOn", "ibelow", "binductionOn", "ctorIdx", "toCtorIdx",
   "ofNat", "mk", "ofNat_ctorIdx", "eq_def"]

def gerada (env : Environment) (n : Name) : Bool :=
  let u := (privateToUserName? n).getD n
  let ultimo := match u with
    | .str _ s => s
    | _ => ""
  let penultimo := match u with
    | .str (.str _ s) _ => s
    | _ => ""
  u.isInternalDetail || isAuxRecursor env n || isNoConfusion env n
    || sufixosGerados.contains ultimo || penultimo.startsWith "match_"
    || ultimo.startsWith "match_" || ultimo.startsWith "proof_" || ultimo.startsWith "eq_"
    || ultimo.startsWith "inst" || ultimo.startsWith "repr" || ultimo.startsWith "decEq"
    || ultimo.startsWith "_"
    || (env.getProjectionFnInfo? n).isSome
    || (u.toString.splitOn "._").length > 1

def axiomasPermitidos : List Name :=
  [``propext, ``Quot.sound, ``Classical.choice]

def categoriaModulo (modName : Name) : String :=
  if (`ObmLean.OBMU).isPrefixOf modName then "ObmLean.OBMU"
  else if (`ObmLean.OBM).isPrefixOf modName then "ObmLean.OBM"
  else if (`ObmLean.Elon).isPrefixOf modName then "ObmLean.Elon"
  else if (`ObmLean.ITA).isPrefixOf modName then "ObmLean.ITA"
  else "Outros"

end ObmLeanAuditoria

open ObmLeanAuditoria in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut totalTeoremas := 0
  let mut totalDefinicoes := 0
  let mut modulos : Std.HashSet Name := {}
  let mut porCategoria : Std.HashMap String Nat := {}
  let mut violacoes : Array String := #[]

  for (n, ci) in env.constants.toList do
    unless doProjeto env n do continue
    let modName := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `desconhecido
    let u := (privateToUserName? n).getD n

    -- Auditoria: vale para toda constante do projeto, sem filtro por nome.
    if let .axiomInfo _ := ci then
      violacoes := violacoes.push s!"axiom declarado no projeto: {u} ({modName})"
    else
      let axs ← liftCoreM <| collectAxioms n
      let ruins := axs.filter fun a => !axiomasPermitidos.contains a
      unless ruins.isEmpty do
        violacoes := violacoes.push s!"{u} ({modName}) usa axiomas nao permitidos: {ruins.toList}"

    -- Contagem do relatorio: ignora construtores e constantes geradas.
    if gerada env n || ci.isCtor then continue
    modulos := modulos.insert modName

    match ci with
    | .thmInfo _ =>
      totalTeoremas := totalTeoremas + 1
      let cat := categoriaModulo modName
      porCategoria := porCategoria.insert cat ((porCategoria.getD cat 0) + 1)
    | .defnInfo _ =>
      totalDefinicoes := totalDefinicoes + 1
    | _ => pure ()

  logInfo s!"Modulos verificados: {modulos.size} | Teoremas: {totalTeoremas} | Definicoes: {totalDefinicoes}"
  for cat in ["ObmLean.OBM", "ObmLean.OBMU", "ObmLean.Elon", "ObmLean.ITA", "Outros"] do
    let qtd := porCategoria.getD cat 0
    if qtd > 0 then
      logInfo s!"  - {cat}: {qtd} teoremas"

  unless violacoes.isEmpty do
    throwError s!"Violacoes encontradas na auditoria formal: {violacoes.toList}"

  if totalTeoremas < 10 then
    throwError s!"Esperados pelo menos 10 teoremas formais em ObmLean.*, encontrados apenas {totalTeoremas}"

  logInfo "Auditoria concluida: 0 sorry / axiomas padrao OK"