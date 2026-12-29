# The newest main of Lyren, for the scripts of this directory, which source this file.
#
# lyren_main keeps a clone in .lyren (or $LYREN_DIR), moves it to origin/main and boots
# it if the commit is new. It sets dir, head and lyr. Never point it at a checkout that
# you work in.

lyren_main() {
    local remote=${LYREN_REMOTE:-https://github.com/ubugeeei-prod/lyren}
    dir=${LYREN_DIR:-$root/.lyren}
    [ -d "$dir/.git" ] || git clone --quiet "$remote" "$dir"
    if [ -n "$(git -C "$dir" status --porcelain 2>/dev/null)" ]; then
        echo "lyren: $dir has changes of its own. Use --lyr for a patched build." >&2
        exit 2
    fi
    git -C "$dir" fetch --quiet origin main
    git -C "$dir" checkout --quiet --detach FETCH_HEAD
    head=$(git -C "$dir" rev-parse HEAD)
    local mark=$dir/.work/probe-booted
    if [ "$(cat "$mark" 2>/dev/null || true)" != "$head" ] ||
        [ ! -x "$(cat "$dir/.work/boot-path" 2>/dev/null || true)" ]; then
        echo "lyren: booting main at ${head:0:10}" >&2
        (cd "$dir" && ./x boot) > "$dir/.git/probe-boot.log" 2>&1 || {
            tail -n 20 "$dir/.git/probe-boot.log" >&2
            echo "lyren: the boot of Lyren failed" >&2
            exit 2
        }
        printf '%s\n' "$head" > "$mark"
    fi
    lyr=$(cat "$dir/.work/boot-path")
}
