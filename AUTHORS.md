# Authors

## Human author

- **Anders Houlberg**, Ainders Math Lab, Copenhagen, Denmark (ORCID 0009-0001-5943-3957). Sole author.

## AI-assisted research and verification disclosure

This work was conducted by Anders Houlberg using Ainders Math Lab's AI-assisted mathematical research workflow powered by commercial frontier language models from Google, OpenAI, and Anthropic. AI systems were used for the literature search, the search for the 11-vertex graph, the lemmas and their proofs, all programs, and the text.

What was checked, and how:

- **Two audits inside the lab.** Both were made by AI systems from Anthropic, separately from the authors of the proof. They are not reviews from outside.
- **First audit.** It derived the lemmas and the case split of the first proof again, line by line. It had read the lemmas before, but it froze its own programs before it read the formula programs of the first proof. It also produced the second proof, with separately written programs. That proof is complete for orders 7 to 10. Most of its computation for order 10 was done later in the lab, with the same formula programs.
- **Second audit.** It was given a release candidate of the paper and the package, and it wrote down its verdict before it saw any report of the authors. It checked all hand proofs, including the one for the 11-vertex graph (Proposition 2) and the case split of the second proof, and found no error in the mathematics. It solved all 919 leaves of order 10 again. It found that the verification script could have accepted the work of a wrong solver, and nine smaller faults. These were repaired.
- **Review of an earlier release candidate.** An AI system from OpenAI reviewed the candidate that followed. It found the theorem sound on the stated assumptions, and it solved all 1476 leaves of the full mode again. It found one false statement about a test: the text said that the formula of the case (4,4,1) had been tested, but the test left out the clauses of Lemma 7. It also found ten smaller faults. The test, the text and the smaller faults are repaired in this version.
- **Finite computation.** Every leaf formula in the records was refuted by a SAT solver, and separate programs accepted the proofs that the solver wrote. For order 10 of the second proof this was done once in the lab and is recorded, not repeated by the full mode.
- **No formalisation.** There is no Lean formalisation, and none in any other proof assistant.
- **Final review.** The final review of the frozen version is done with AI systems from OpenAI and Google. This text was written before that review and does not report its result.

No person outside the lab has reviewed the work. The human author takes full responsibility for the release.
