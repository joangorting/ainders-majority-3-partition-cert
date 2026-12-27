/* enumerate_graph GRAPH.txt : for every map V -> {0,1,2} test the definition of a majority
   partition edge by edge, and count the maps that satisfy it.  File format: n, then lines
   "u v colour" with colour 1 or 2.  Written separately from the enumeration in
   verify.py (count_majority_maps), which works with neighbourhoods. */
#include <stdio.h>
int main(int argc, char **argv) {
    static int E[400][3];
    int n, u, v, k, m = 0, got;
    FILE *f = argc == 2 ? fopen(argv[1], "r") : 0;
    if (!f || fscanf(f, "%d", &n) != 1 || n < 1 || n > 16) return 2;
    while ((got = fscanf(f, "%d %d %d", &u, &v, &k)) == 3) {
        if (u < 0 || v < 0 || u >= n || v >= n || u == v || k < 1 || k > 2 || m == 400) return 2;
        for (int i = 0; i < m; i++)
            if ((E[i][0] == u && E[i][1] == v) || (E[i][0] == v && E[i][1] == u)) return 2;
        E[m][0] = u; E[m][1] = v; E[m++][2] = k - 1;
    }
    if (got != EOF) return 2;
    long maps = 1, majority = 0;
    for (int i = 0; i < n; i++) maps *= 3;
    for (long t = 0; t < maps; t++) {
        int cls[16], in[16][2] = {{0}}, out[16][2] = {{0}}, ok = 1;
        long x = t;
        for (int i = 0; i < n; i++) { cls[i] = x % 3; x /= 3; }
        for (int i = 0; i < m; i++) {
            int *e = E[i];
            if (cls[e[0]] == cls[e[1]]) { in[e[0]][e[2]]++; in[e[1]][e[2]]++; }
            else { out[e[0]][e[2]]++; out[e[1]][e[2]]++; }
        }
        for (int i = 0; i < n && ok; i++)
            if (in[i][0] > out[i][0] || in[i][1] > out[i][1]) ok = 0;
        majority += ok;
    }
    printf("n=%d edges=%d maps=%ld majority=%ld\n", n, m, maps, majority);
    return 0;
}
