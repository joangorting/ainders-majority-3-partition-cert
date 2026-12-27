#!/usr/bin/env python3
"""Does the shipped log of a full run belong to the files of this package?

  check_log.py [LOG LEAF_LIST]     default: logs/full_run.log logs/full_run_leaves.jsonl

It checks that
 1. the log lists the SHA-256 of every program, test, record and graph file, and that these are
    the hashes of the files in this package now;
 2. the log is the output of one full run that passed: one start line, the six numbered headings once
    and in order, no FAILED or RESUMED, and FULL CHECK PASSED followed by the closing lines and nothing else;
 3. the leaf list has the SHA-256 that the log states;
 4. the leaf list contains every leaf of the first proof and of orders 7 to 9 of the second proof
    exactly once, with the recorded formula hash (and, for the first proof, proof hash).  If the
    closing lines say that the leaves of order 10 of the second proof were solved too, the list must
    contain these as well.
A log is a record of a run, not a proof.  To check the result itself, run the full mode.
"""
import os
import re
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import verify as V                 # noqa: E402


def check(root, log, leaf_list):
    text = open(log, encoding='utf-8').read()
    lines = text.split('\n')
    listed = [m.groups() for m in (re.fullmatch(r'  ([0-9a-f]{64})  (\S.*)', l) for l in lines) if m]
    now = [(V.sha256(os.path.join(root, p)), p) for p in V.program_files(root)]
    V.need(sorted(listed) == sorted(now), 'log: it belongs to other files: %s'
           % ', '.join(sorted({p for _, p in set(listed) ^ set(now)}) or ['a file is listed twice']))
    R10, _, open10 = V.second_order_10(root)
    endings = {solved: V.full_check_text(open10, solved) for solved in (False, True)}
    solved10 = [k for k, e in endings.items() if lines[-len(e) - 1:] == e + ['']]
    V.need('FAILED' not in text and 'RESUMED' not in text and len(solved10) == 1
           and re.fullmatch(r'FULL CHECK PASSED in \d+ s\.', lines[-len(endings[solved10[0]]) - 2]), 'log: the run did not pass as a full check')
    V.need(re.fullmatch(r'started \d{4}-\d\d-\d\d \d\d:\d\d UTC', lines[0]) and lines[1].startswith('mode full; ')
           and [l[:2] for l in lines if re.match(r'\d\. ', l)] == ['1.', '2.', '3.', '4.', '5.', '6.']
           and sum(l.startswith(('started', 'mode ', 'FULL CHECK')) for l in lines) == 3, 'log: not the output of exactly one full run')
    done = V.read_leaf_log(leaf_list)
    V.need('  leaf list: %d lines, sha256 %s' % (len(done), V.sha256(leaf_list)) in lines, 'log: the leaf list is not the one of this run')
    want = {}
    for path, with_proof in ((('first_proof', 'leaves.jsonl'), True), (('second_proof', 'leaves_7_to_9.jsonl'), False)):
        R = V.load_records(os.path.join(root, *path), with_proof)
        want.update((k, r) for k, r in R.items() if 'split' not in r)
    if solved10[0]:
        want.update((k, r) for k, r in R10.items() if 'split' not in r)
    V.need(set(done) == set(want), 'log: leaves are missing or not in the records')
    for k, r in want.items():
        V.need(done[k]['cnf_sha256'] == r['cnf_sha256'], 'log: other formula hash: %s %s' % k)
        V.need('proof_sha256' not in r or done[k]['proof_sha256'] == r['proof_sha256'], 'log: other proof hash: %s %s' % k)
    return len(listed), len(done), sum('proof_sha256' in r for r in want.values())


if __name__ == '__main__':
    try:
        V.need(len(sys.argv) in (1, 3), 'usage: check_log.py [LOG LEAF_LIST]')
        a = sys.argv[1:] or [os.path.join(V.ROOT, 'logs', x) for x in ('full_run.log', 'full_run_leaves.jsonl')]
        files, leaves, proofs = check(V.ROOT, *a)
        V.say('%d program, test, record and graph files have the hashes stated in the log.' % files)
        V.say('The leaf list has %d leaves, exactly those of the records that this run solved, with equal formula hashes; %d proof hashes are equal too.' % (leaves, proofs))
        V.say('LOG BELONGS TO THIS PACKAGE. (A log is a record, not a proof.)')
    except (V.Failure, OSError, ValueError) as e:
        V.say('FAILED: %s' % e)
        sys.exit(1)
