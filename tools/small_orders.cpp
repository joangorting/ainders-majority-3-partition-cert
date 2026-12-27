// small_orders N : for every 2-edge-coloured graph on N <= 6 labelled vertices, look for a
// majority 3-partition.  Plain enumeration of all 3^(N(N-1)/2) graphs.  No SAT, no lemma.
#include <cstdio>
#include <cstdlib>
#include <vector>

int main(int argc, char **argv) {
    int n = argc == 2 ? atoi(argv[1]) : 0;
    if (n < 1 || n > 6) return 2;
    std::vector<int> eu, ev;
    for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) { eu.push_back(i); ev.push_back(j); }
    long graphs = 1, maps = 1, bad = 0;
    for (size_t i = 0; i < eu.size(); i++) graphs *= 3;
    for (int i = 0; i < n; i++) maps *= 3;
    std::vector<std::vector<int>> parts;                // classes as bit masks, vertex 0 in class 0
    for (long p = 0; p < maps; p++) {
        std::vector<int> c(3, 0);
        long q = p;
        for (int i = 0; i < n; i++) { c[q % 3] |= 1 << i; q /= 3; }
        if (c[0] & 1) parts.push_back(c);
    }
    for (long g = 0; g < graphs; g++) {
        int N[2][6] = {};
        long q = g;
        for (size_t e = 0; e < eu.size(); e++) {        // 0 = no edge, 1 and 2 = the colours
            int c = q % 3;
            q /= 3;
            if (c) { N[c - 1][eu[e]] |= 1 << ev[e]; N[c - 1][ev[e]] |= 1 << eu[e]; }
        }
        bool good[64];
        for (int S = 0; S < (1 << n); S++) {
            good[S] = true;
            for (int v = 0; v < n && good[S]; v++) if (S >> v & 1)
                for (int c = 0; c < 2; c++)
                    if (__builtin_popcount(N[c][v] & S) > __builtin_popcount(N[c][v] & ~S)) good[S] = false;
        }
        bool found = false;
        for (auto &c : parts) if (good[c[0]] && good[c[1]] && good[c[2]]) { found = true; break; }
        bad += !found;
    }
    printf("n=%d graphs=%ld without_majority_3_partition=%ld\n", n, graphs, bad);
    return bad == 0 ? 0 : 1;
}
