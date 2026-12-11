#!/usr/bin/env bash
# Ambiente de execucao do obm-lean.
# Na KVM 4, reutiliza o toolchain Lean 4.36.0 de /srv/matematica/.elan (somente leitura)
# e grava temporarios em tmp/ dentro do repositorio. Em qualquer outra maquina, usa ~/.elan.

if [ -z "${ELAN_HOME:-}" ] && [ -d /srv/matematica/.elan ]; then
  export ELAN_HOME=/srv/matematica/.elan
fi

if [ -z "${TMPDIR:-}" ] || [ "${TMPDIR:-}" = /tmp ]; then
  export TMPDIR="${RAIZ:-$(pwd -P)}/tmp"
fi
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"

mkdir -p "$TMPDIR"

ELAN_BIN="${ELAN_HOME:-$HOME/.elan}/bin"
case ":$PATH:" in
  *":$ELAN_BIN:"*) ;;
  *) [ -d "$ELAN_BIN" ] && export PATH="$ELAN_BIN:$PATH" ;;
esac