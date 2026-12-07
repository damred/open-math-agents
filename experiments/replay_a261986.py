"""Replay the numerical A261986 lower-bound search on x86-64 Linux.

Pass a checkout of Neill Clift's ac2fastfg as the sole argument.
Source: https://dev.azure.com/neillclift/ac2fastfg/_git/ac2fastfg
This benchmark is separate from the Lean proof.
"""
from pathlib import Path
import subprocess
import sys
import tempfile

REVISION = "b6dde5e632524d49d72c13ff4d025300e418c871"
source = subprocess.check_output(
    ["git", "-C", sys.argv[1], "show", f"{REVISION}:ac2fastfg.cpp"]
).decode("cp1252")
# Keep the author's search routines and replace the Windows worker pool with a serial loop.
source = source.split("static Stats ChainsPartial", 1)[0]
source = source.replace('#include <intrin.h>', """#include <immintrin.h>
#include <cassert>
#include <climits>
#include <cstring>
#include <numeric>
#include <atomic>
#define _ASSERT assert
#define _atoi64 atoll
#define _rotl64 std::rotl""")
source = source.replace('#include <windows.h>', """using LONG=int; using DWORD=unsigned long; using LONG64=long long; using SRWLOCK=int;
#define SRWLOCK_INIT 0
#define AcquireSRWLockExclusive(x) ((void)0)
#define ReleaseSRWLockExclusive(x) ((void)0)
#define InterlockedIncrement(x) __atomic_add_fetch(x,1,__ATOMIC_SEQ_CST)
#define InterlockedDecrement(x) __atomic_sub_fetch(x,1,__ATOMIC_SEQ_CST)
#define InterlockedAdd64(x,y) __atomic_add_fetch(x,y,__ATOMIC_SEQ_CST)
#define InterlockedExchangeAdd64(x,y) __atomic_fetch_add(x,y,__ATOMIC_SEQ_CST)
static long long InterlockedCompareExchange64(long long* p,long long n,long long o){__atomic_compare_exchange_n(p,&o,n,false,__ATOMIC_SEQ_CST,__ATOMIC_SEQ_CST);return o;}""")
source = source.replace('using namespace std;', """using namespace std;
template<class A,class B> requires (!std::is_same_v<A,B>) auto min(A x,B y){using T=std::common_type_t<A,B>;return std::min(T(x),T(y));}
template<class A,class B> requires (!std::is_same_v<A,B>) auto max(A x,B y){using T=std::common_type_t<A,B>;return std::max(T(x),T(y));}
#define _ftelli64 ftello
#define _fseeki64 fseeko
#define DebugBreak() abort()
#define __debugbreak() abort()
#define __assume(e) ((void)0)""")
source = source.replace("MAX_KNUTH_STOLARSKY_SMALL_STEPS 6", "MAX_KNUTH_STOLARSKY_SMALL_STEPS 3")
source += r"""
int main(int argc, char** argv) {
    if (argc != 3) return 1;
    const auto target = std::atoll(argv[1]);
    const int maximum = std::atoi(argv[2]);
    for (int steps = 1; steps <= maximum; ++steps) {
        AdditionChainState state(target, steps);
        BoundArray(state);
        Crouton node{};
        node.Active = 1;
        node.Depth = 0;
        node.Value[0] = 1;
        node.TrailingSmallSteps = steps;
        state.ResetStats();
        unsigned long long visits = 0;
        for (;;) {
            auto depth = node.Depth;
            state.ValueBound[depth].a = node.Value[node.Active - 1];
            if (depth == state.lb) {
                std::cout << "found " << state.lb << std::endl;
                return 0;
            }
            ++visits;
            find_children(depth, node, state);
            if (state.Empty()) break;
            state.Pop(node);
        }
        std::cout << "excluded " << state.lb << " nodes " << visits << std::endl;
    }
}
"""

with tempfile.TemporaryDirectory() as work:
    cpp = Path(work) / "search.cpp"
    binary = Path(work) / "search"
    cpp.write_text(source)
    subprocess.run(["g++", "-std=c++20", "-O3", "-march=native", "-fopenmp",
                    str(cpp), "-o", str(binary)], check=True)
    for target, steps in [(382, 4), (30958077, 6), (123832308, 5)]:
        print(f"target {target}", flush=True)
        subprocess.run([str(binary), str(target), str(steps)], check=True)
