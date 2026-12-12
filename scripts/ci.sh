#!/usr/bin/env bash
# Pipeline de verificacao local e na KVM 4 para obm-lean.
set -euo pipefail

RAIZ="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd -P)"
cd "$RAIZ"

# shellcheck source=scripts/env-kvm4.sh
source "$RAIZ/scripts/env-kvm4.sh"

echo "== [1/3] Checando ausencia de sorry, admit e axiom em ObmLean/ =="
VIOLACOES=$(find ObmLean -type f -name '*.lean' | sort | xargs awk '
  BEGIN { depth = 0; bad = 0 }
  FNR == 1 { depth = 0 }
  {
    line = $0
    out = ""
    i = 1
    n = length(line)
    while (i <= n) {
      c2 = substr(line, i, 2)
      if (depth == 0 && c2 == "--") {
        break
      } else if (c2 == "/-") {
        depth++
        i += 2
        continue
      } else if (depth > 0 && c2 == "-/") {
        depth--
        i += 2
        continue
      } else if (depth == 0) {
        out = out substr(line, i, 1)
      }
      i++
    }
    if (out ~ /(^|[^[:alnum:]_])(sorry|admit)([^[:alnum:]_]|$)/ || out ~ /^[[:space:]]*((@\[.*\]|(private|protected|noncomputable|unsafe)[[:space:]])[[:space:]]*)*axiom([^[:alnum:]_]|$)/) {
      printf "%s:%d: %s\n", FILENAME, FNR, $0
      bad = 1
    }
  }
  END { exit bad }
' 2>&1) || {
  echo "ERRO: token proibido encontrado fora de comentario:" >&2
  echo "$VIOLACOES" >&2
  exit 1
}
echo "Checagem textual OK: nenhum sorry, admit ou axiom em ObmLean/."

echo "== [2/3] Compilando biblioteca ObmLean ($(lean --version | head -n 1)) =="
nice -n 19 ionice -c 3 lake build

echo "== [3/3] Executando auditoria formal de axiomas (Auditoria.lean) =="
nice -n 19 ionice -c 3 lake env lean ferramentas/lean/Auditoria.lean

echo ""
echo "CI VERDE: 0 sorry, 0 admit, axiomas padrao OK."