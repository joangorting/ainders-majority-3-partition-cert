// lrat_check: a small checker for LRAT proofs in text form.
// Usage: lrat_check FORMULA.cnf PROOF.lrat      prints ACCEPT (exit 0) or REJECT ... (exit 1)
//
// It accepts only if the empty clause is derived.  Every clause added up to that point must
// follow by unit propagation: with the negated clause assumed, the hint clauses are taken in
// their order, each one must be unit under the current assignment, until one is false (the
// conflict).  A step without a conflict is refused, also if later steps do not use it.
// What it does not check, because the refutation is complete without it:
//  - hints after the conflict are read as numbers, but not looked at (a clause that contains
//    both l and -l has its conflict at once, before the first hint);
//  - the file after the first accepted empty clause is not read;
//  - the deletion of an unknown clause is ignored.
// A negative hint (RAT step) that is reached before the conflict is refused.
#include <cctype>
#include <cstdio>
#include <cstdlib>
#include <unordered_map>
#include <vector>
typedef long long ll;

static FILE *f;
static int ch;

static void next() { ch = getc_unlocked(f); }
static void skip() { while (ch == ' ' || ch == '\n' || ch == '\r' || ch == '\t') next(); }
static int reject(const char *why) { printf("REJECT %s\n", why); return 1; }

static bool number(ll &x) {                    // reads one integer; false at end or on garbage
    skip();
    bool neg = false;
    if (ch == '-') { neg = true; next(); }
    if (!isdigit(ch)) return false;
    x = 0;
    while (isdigit(ch)) {
        x = x * 10 + (ch - '0');
        if (x > 4000000000000000LL) return false;
        next();
    }
    if (neg) x = -x;
    return true;
}

int main(int argc, char **argv) {
    if (argc != 3) return reject("usage");
    f = fopen(argv[1], "r");
    if (!f) return reject("cannot open formula");
    ll nv, nc, x;
    if (fscanf(f, "p cnf %lld %lld", &nv, &nc) != 2 || nv < 1 || nv > 100000000 || nc < 1) return reject("bad header");
    next();
    std::unordered_map<ll, std::vector<int>> clause;
    std::vector<int> c;
    ll id = 0;
    while (number(x)) {
        if (x == 0) { clause[++id] = c; c.clear(); }
        else if (llabs(x) > nv) return reject("formula: variable out of range");
        else c.push_back((int)x);
    }
    skip();
    if (ch != EOF || id != nc || !c.empty()) return reject("malformed formula");
    fclose(f);

    f = fopen(argv[2], "r");
    if (!f) return reject("cannot open proof");
    next();
    std::vector<signed char> value(2 * (size_t)nv + 1, 0);
    signed char *val = value.data() + nv;
    std::vector<int> trail;
    ll last = nc, steps = 0;
    auto assign = [&](int l) { val[l] = 1; val[-l] = -1; trail.push_back(l); };
    while (number(x)) {
        ll me = x;
        skip();
        if (ch == 'd') {                       // deletion
            next();
            for (;;) {
                if (!number(x)) return reject("malformed deletion");
                if (x == 0) break;
                clause.erase(x);
            }
            continue;
        }
        if (me <= last) return reject("clause numbers do not increase");
        last = me;
        c.clear();
        for (;;) {
            if (!number(x)) return reject("malformed clause");
            if (x == 0) break;
            if (llabs(x) > nv) return reject("proof: variable out of range");
            c.push_back((int)x);
        }
        trail.clear();
        bool conflict = false;
        for (int l : c) {
            if (val[l] == 1) conflict = true;  // the clause contains l and -l
            else if (val[l] == 0) assign(-l);
        }
        for (;;) {
            if (!number(x)) return reject("malformed hints");
            if (x == 0) break;
            if (conflict) continue;
            if (x < 0) return reject("RAT step");
            auto it = clause.find(x);
            if (it == clause.end()) return reject("hint names an unknown clause");
            int unit = 0, open = 0;
            bool satisfied = false;
            for (int l : it->second) {
                if (val[l] == 1) satisfied = true;
                else if (val[l] == 0 && (open == 0 || l != unit)) { unit = l; open++; }
            }
            if (satisfied) return reject("hint clause is satisfied");
            if (open == 0) conflict = true;
            else if (open == 1) assign(unit);
            else return reject("hint clause is not unit");
        }
        for (int l : trail) val[l] = val[-l] = 0;
        if (!conflict) return reject("no conflict");
        steps++;
        if (c.empty()) { printf("ACCEPT %lld steps\n", steps); return 0; }
        clause[me] = c;
    }
    return reject("the empty clause is not derived");
}
