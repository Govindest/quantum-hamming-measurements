# Optimal fixed measurement schedules for quantum Hamming codes

A MathLab research note and Lean proof.

For every rank (r \ge 3), exactly (2r+1) fixed Pauli stabilizer measurement bits are required in the following site-support model. The syndrome space is `(F₂^r)²`. The three nonidentity Pauli errors at site `a ≠ 0` have syndromes `(a,0)`, `(0,a)`, and `(a,a)`. A schedule is the ordered evaluation of binary linear forms on this space. A fault-free input error supplies its full word. An internal fault on clean input supplies zeros before the faulty measurement, an arbitrary bit at that measurement, and the subsequent word for a residual error of weight at most one. The decoder corrects every fault-free input exactly. After an internal fault it leaves at most one site in error.

The attaining decoder makes no correction on a measurement-bit-only fault. The lower bound also applies to decoders that may leave a one-site error after a bit-only fault.

## Original question and correspondence

Delfosse and Reichardt ask for the minimum length of fault-tolerant Pauli measurement sequences for distance-three quantum Hamming codes. Their circuit example already exhibits a fault producing both a data error and a wrong measurement bit. Shi, Xu, Cheng, D.-S. Wang, and Y.-J. Wang later give a cyclic construction for `r ≡ 1 (mod 3)` and identify uniform minimality as open in their conclusion. The present result uses an ordered syndrome model, a suffix-injectivity lower bound, and a two-rank recurrence that replaces the middle row of a five-row outer block. The lower bound uses faults with a zero current bit. The recurrence tolerates either current-bit value. [Delfosse–Reichardt, §§II, V.1 and VI](https://arxiv.org/html/2008.05051#S6) · [Shi et al., §§III–V](https://arxiv.org/html/2601.10042v1#S5)

The separate circuit argument uses an accepted verified cat, transversal cat–data coupling, and a single-location Pauli fault. Ancillary parity checks and any retries are outside the count. The physical lower bound assumes a one-site idle fault is admissible just after the first measurement and the decoder uses the data-stabilizer bits alone. See the [circuit assumptions and proof](HAMMING_VERIFIED_CAT_BRIDGE.md). Hardware-level fault rates, adaptive protocols, correlated faults, and protocols that use ancilla verification bits for decoding are outside the asserted optimum.

## Proof and replay

- [Written all-rank proof](HAMMING_UNIFORM_GLUING.md) and [independent AI-agent reconstruction](HAMMING_GLUING_INDEPENDENT_AUDIT.md).
- [Independent operational-run specification](SourceSpec.lean) and [kernel-checked decoder bridge](DecoderBridge.lean). The bridge proves the lower bound for the weaker decoder specified above and derives a decoder satisfying the stronger bit-only condition.
- [Boolean cat-support lemmas](CatContainment.lean) verify adjacent parity acceptance, invariant cat X support during verification, and one-site transfer through transversal coupling without axioms. The embedding of those support calculations into quantum circuit semantics remains a written argument.
- [Exact formal theorem](Solution.lean), [challenge](Challenge.lean), and [Comparator configuration](comparator.json). Lean 4.36.0 and Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` are pinned. The theorem depends on `propext`, `Classical.choice`, and `Quot.sound` and has no proof placeholders. The challenge deliberately omits the proof.
- [Priority assessment and scope](PRIORITY.md). Priority remains provisional. The review and replay evidence are AI-agent and mechanical verification. Human peer review has not occurred.

```sh
lake exe cache get
lake build
python3 hamming_uniform_gluing.py --rank 9 --check-through 12
python3 check_hamming_gluing_independent.py
```

The Lean recurrence starts from rank two and rank three. Its rank-two gadget is an abstract construction, with physical claims starting at rank three. The Python recurrence instead uses rank three and rank four starts and a concrete pivot choice. Finite replays check sample instances and the stated cat support propagation. The symbolic Lean theorem covers every rank in its abstract scope.

## Attribution and release status

MathLab is the project label. Govind Ramanan directed the research program, selected research problems, and coordinated AI-assisted investigation and verification. Substantive AI-agent work included schedule search, the gluing proof, independent proof reconstruction, the circuit-support analysis, the explicit-decoder connection, formalization, and reproducibility code. See the cited sources for prior problem statements, syndrome conventions, constructions, and the measurement primitive.

Govind Ramanan serves as the responsible maintainer of the Lean formalization. The human credit in `formalization.yaml` records formalization responsibility. The research note uses MathLab as its project label and has no scholarly byline.

The original MathLab Lean code is licensed under [Apache-2.0](LICENSE). This grant covers the Lean code. Scholarly text and other materials retain their respective rights. Third-party dependencies retain their own licenses and notices.
