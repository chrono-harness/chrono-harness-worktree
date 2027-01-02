#!/bin/sh
set -eu

# All external calls, including filesystem probes, are strict shell doubles.
exercise() (
    scenario=$1
    main='/main tree'
    linked='/linked * tree'
    here=$main
    task=.chrono-harness/state/123-bench_1
    native=.chrono-harness/state/native-check
    allocation=$native/check-0Az12345bC6789xy
    native_marker=$allocation/.chrono-native-owner
    target=$task/target
    case $scenario in native_*) target=$allocation/cargo ;; esac
    inc=$target/debug/incremental
    hash=6d9d1d216e0f83abc5e5662ca62c92b4f23009466b54fa27321a69acdb778bb2
    CHRONO_PROCESS_FDS=12,13
    set -- --cargo-incremental "$linked"
    case $scenario in
        no_lease) unset CHRONO_PROCESS_FDS ;;
        self) set -- "$1" "$main" ;;
        relative) set -- "$1" relative ;;
        missing) set -- ;;
        extra) set -- "$@" x ;;
        mode) set -- --other "$linked" ;;
    esac
    pwd() {
        [ "$*" = -P ] || exit 90
        printf '%s\n' "$here"
    }
    cd() {
        [ "$#" = 2 ] && [ "$1" = -P ] || exit 91
        case "$here/$2" in
            "$main/$linked") here=$linked
                if [ "$scenario" = alias ]; then here=/replacement; fi ;;
            "$linked/$native") here=$linked/$native
                if [ "$scenario" = native_alias ]; then here=/elsewhere; fi ;;
            "$linked/$inc") here=$linked/$inc
                if [ "$scenario" = nested_alias ]; then here=/elsewhere; fi ;;
            *) exit 92 ;;
        esac
    }
    command() {
        if [ "$*" = "cmp -s - $native_marker" ]; then
            IFS= read -r line && [ "$line" = '1 31' ] || exit 102
            if IFS= read -r line || [ -n "$line" ]; then exit 103; fi
            case $scenario in
                native_wrong) return 1 ;;
                native_unreadable) return 2 ;;
            esac
            return 0
        fi
        if IFS= read -r line || [ -n "$line" ]; then exit 93; fi
        case $scenario in
            linux|native_linux) stat_flag=-c; find_root="find . -regextype posix-extended"
                allocations="find $native -regextype posix-extended"
                list="find .chrono-harness/state -regextype posix-extended" ;;
            *) stat_flag=-f; find_root="find -E ."; list="find -E .chrono-harness/state"
                allocations="find -E $native" ;;
        esac
        case "$*" in
            'uname -sm')
                case $scenario in
                    linux|native_linux) echo 'Linux x86_64' ;;
                    unsupported) echo 'Unknown arm64' ;;
                    *) echo 'Darwin arm64' ;;
                esac ;;
            'test -d .chrono-harness/state') return 0 ;;
            'test -L .chrono-harness/state') [ "$scenario" = symlink ] ;;
            "test -d $native")
                case $scenario in native_*|both) return 0 ;; *) return 1 ;; esac ;;
            "$allocations -mindepth 1 -maxdepth 1 -type d -mmin +1440 -cmin +1440 -regex [.]chrono-harness/state/native-check/check-[a-zA-Z0-9]{16} -print")
                case $scenario in
                    native_list_error) return 23 ;;
                    native_fresh|native_cutoff) return 0 ;;
                    *) echo "$allocation" ;;
                esac ;;
            "find $allocation -mindepth 1 -maxdepth 1 -name .chrono-native-owner -type f -links 1 -mmin +1440 -cmin +1440 -print")
                case $scenario in
                    native_unmarked|native_linked|native_owner_new) return 0 ;;
                    native_hidden) return 24 ;;
                    *) echo "$native_marker" ;;
                esac ;;
            "stat $stat_flag %d:%i $allocation") echo 1:31 ;;
            "stat $stat_flag %d:%i $linked/$allocation")
                if [ "$scenario" = native_stale ]; then echo 1:32
                else echo 1:31; fi ;;
            "lsof -nP +D $allocation/cargo $allocation $native_marker")
                case $scenario in
                    native_lease|native_cargo_busy) echo reader ;;
                    native_probe) echo error >&2; return 1 ;;
                    *) return 1 ;;
                esac ;;
            "find $allocation/cargo -xdev ( -type l -o -iname .git -o ! -mmin +1440 -o ! -cmin +1440 ) -print")
                if [ "$scenario" = native_hazard ]; then echo "$target/.git"; fi ;;
            "git --literal-pathspecs ls-files --cached --with-tree=HEAD -- $allocation")
                if [ "$scenario" = native_tracked ]; then echo "$native_marker"; fi ;;
            "test -d $allocation/cargo/debug/incremental")
                target=$allocation/cargo
                inc=$target/debug/incremental ;;
            "test -d $inc") [ "$scenario" != absent ] ;;
            "test -f $target/CACHEDIR.TAG") [ "$scenario" != unmarked ] ;;
            "test -f $target/debug/.cargo-lock") [ "$scenario" != no_lock ] ;;
            "test -L $target/CACHEDIR.TAG") [ "$scenario" = tag_link ] ;;
            "test -L $target/debug/.cargo-lock") [ "$scenario" = lock_link ] ;;
            "shasum -a 256 $target/CACHEDIR.TAG"|"sha256sum $target/CACHEDIR.TAG")
                case "$scenario/$1" in linux/sha256sum|native_linux/sha256sum) ;; *linux/*|*/sha256sum) exit 94 ;; esac
                [ "$scenario" != hash_error ] || return 15
                if [ "$scenario" = bad_tag ] || [ "$scenario" = native_tag ]; then echo 'bad tag'; else echo "$hash  tag"; fi ;;
            "stat $stat_flag %d:%i $inc")
                if [ "$scenario" = volume ]; then echo 2:45; else echo 1:45; fi ;;
            "stat $stat_flag %d:%i .")
                if [ "$here" = "$linked" ]; then echo 1:17
                elif [ "$scenario" = replaced ]; then echo 1:46
                else echo 1:45; fi ;;
            "git -C $inc rev-parse --show-toplevel")
                if [ "$scenario" = nested_repo ]; then echo "$linked/$target"; else echo "$linked"; fi ;;
            "git --literal-pathspecs ls-files --cached --with-tree=HEAD -- $inc")
                if [ "$scenario" = index_error ]; then return 16; fi
                if [ "$scenario" = tracked ]; then echo "$inc/a.o"; fi ;;
            "lsof -nP +D $target/debug")
                case $scenario in
                    busy) echo reader ;;
                    probe_error) echo error >&2; return 1 ;;
                    *) return 1 ;;
                esac ;;
            "$list -mindepth 1 -maxdepth 1 -type d -regex [.]chrono-harness/state/[0-9]+-[a-zA-Z0-9_-]+ -print")
                if [ "$scenario" = list_error ]; then return 17; fi
                case $scenario in native_*|no_task) return 0 ;; *) echo "$task" ;; esac ;;
            'find . -xdev ( -type l -o -name .git -o ! -mmin +1440 -o ! -cmin +1440 ) -print')
                [ "$here" = "$linked/$inc" ] || exit 96
                case $scenario in
                    recent|boundary|new_metadata|nested_git|link) echo ./protected ;;
                    scan_error) return 18 ;;
                esac ;;
            "$find_root -xdev -type f -links 1 -mmin +1440 -cmin +1440 -regex "*)
                [ "$here" = "$linked/$inc" ] || exit 97
                while [ "$1" != -regex ]; do shift; done
                [ "$2" = './[a-zA-Z0-9_]+-[a-z0-9]+/s-[a-z0-9]+-[a-z0-9]+-[a-z0-9]+/([a-z0-9]+[.](o|pre-lto[.]bc)|(dep-graph|query-cache|work-products|thin-lto-past-keys)[.]bin)' ] || exit 98
                shift 2
                case "$*" in
                    '-delete -print')
                        case $scenario in
                            linux|mac|remaining|readback_error|native_mac|native_linux|native_fixture|both) printf './a.o\n./b.o\n' ;;
                            interrupted|native_interrupted) echo ./a.o; echo interrupted >&2; return 19 ;;
                            empty|hardlink|unknown|native_repeat) return 0 ;;
                            *) exit 99 ;;
                        esac ;;
                    -print)
                        if [ "$scenario" = remaining ]; then echo ./b.o; fi
                        if [ "$scenario" = readback_error ]; then return 20; fi ;;
                    *) exit 100 ;;
                esac ;;
            *) printf 'unexpected command %s\n' "$*" >&2; exit 101 ;;
        esac
    }
    . ./.chrono-harness/maintain-linked.sh
)

check() {
    actual=$(
        {
            code=0
            err=$(exercise "$1" </dev/null 2>&1 >&3) || code=$?
            printf '|%s|%s' "$code" "$err"
        } 3>&1
    )
    expected="${3:+$3
}|$2|$4"
    if [ "$actual" != "$expected" ]; then
        printf '%s expected <%s> got <%s>\n' "$1" "$expected" "$actual" >&2
        exit 1
    fi
}
for os in mac linux; do
    check "$os" 0 'cargo incremental files removed 2 in .chrono-harness/state/123-bench_1/target' ''
done
for reason in empty hardlink unknown; do
    check "$reason" 0 'cargo incremental files removed 0 in .chrono-harness/state/123-bench_1/target' ''
done
for reason in missing extra mode relative self no_lease unsupported alias nested_alias symlink replaced; do
    check "$reason" 2 '' 'linked scratch requires a leased physical checkout'
done
for reason in absent no_task unmarked bad_tag no_lock tag_link lock_link tracked volume busy recent boundary new_metadata nested_repo nested_git link; do
    check "$reason" 0 '' ''
done
check hash_error 15 '' ''
check index_error 16 '' ''
check list_error 17 '' ''
check scan_error 18 '' ''
check probe_error 2 '' 'cannot verify Cargo readers'
check interrupted 19 '' 'interrupted'
check remaining 2 '' 'incremental files remain after cleanup'
check readback_error 20 '' ''
native_path=.chrono-harness/state/native-check/check-0Az12345bC6789xy/cargo
for reason in mac linux fixture; do
    check "native_$reason" 0 "cargo incremental files removed 2 in $native_path" ''
done
check both 0 "cargo incremental files removed 2 in .chrono-harness/state/123-bench_1/target
cargo incremental files removed 2 in $native_path" ''
check native_repeat 0 "cargo incremental files removed 0 in $native_path" ''
for reason in fresh cutoff owner_new unmarked linked wrong lease cargo_busy tag hazard tracked; do
    check "native_$reason" 0 '' ''
done
for reason in stale alias; do
    check "native_$reason" 2 '' 'linked scratch requires a leased physical checkout'
done
check native_unreadable 2 '' ''
check native_probe 2 '' 'cannot verify Cargo readers'
check native_list_error 23 '' ''
check native_hidden 24 '' ''
check native_interrupted 19 '' 'interrupted'
