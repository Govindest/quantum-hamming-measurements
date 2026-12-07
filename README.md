# Optimal fixed measurement schedules for quantum Hamming codes

This repository formalizes the exact worst-case length of a fixed binary syndrome measurement schedule in an abstract site-support model. At rank \(r\ge 3\) the optimum is \(2r+1\). All three kinds of nontrivial one-site Pauli errors are represented by the syndrome vectors \((a,0),(0,a),(a,a)\) with \(a\ne0\) in the product of two binary vector spaces of dimension \(r\).

A fault-free input error yields its entire measured syndrome word. A single internal fault on initially clean data yields zeros before the fault, an arbitrary bit at the faulty measurement, and the residual one-site error's word on subsequent measurements. The result gives a schedule and decoder that correct every fault-free input error, leave at most one erroneous site after an internal fault, and leave clean data untouched for a measurement-bit-only fault. The accompanying lower bound holds even for a decoder that may leave one erroneous site after a measurement-bit-only fault.

## Correspondence and provenance

Delfosse and Reichardt give the fault-tolerant measurement problem and discuss data errors accompanied by an incorrect measurement bit. Shi and coauthors give a cyclic construction in the residue class \(r\equiv1\pmod{3}\) and identify uniform minimality as open in their conclusion. The present formalization uses ordered linear syndrome measurements, a suffix-injectivity lower bound, and a two-rank gluing proof that tolerates either value of the faulty bit. Rank two supplies an abstract seed for the proof by recurrence. The stated optimum starts at rank three. [Delfosse and Reichardt](https://arxiv.org/html/2008.05051#S6) · [Shi and coauthors](https://arxiv.org/html/2601.10042v1#S5)

The archived statement concerns the abstract site-support model. Physical correspondence requires the separate hypotheses of a verified cat state, transversal cat–data coupling, and a single-location Pauli fault. Ancillary checks and retries are outside the measurement count. Hardware-level faults, adaptive sequences, and protocols decoding with the verification bits are outside the scope. The mathematical exposition and the circuit argument remain at their pinned prior publication. Priority beyond the cited literature remains provisional. [Written proof](https://github.com/Govindest/quantum-hamming-measurements/blob/11777145d0818d317bca5875f5662d668b2b717e/HAMMING_UNIFORM_GLUING.md) · [Circuit argument](https://github.com/Govindest/quantum-hamming-measurements/blob/11777145d0818d317bca5875f5662d668b2b717e/HAMMING_VERIFIED_CAT_BRIDGE.md) · [Priority review](https://github.com/Govindest/quantum-hamming-measurements/blob/11777145d0818d317bca5875f5662d668b2b717e/PRIORITY.md)

## Verification

Comparator checks `MathLab.Hamming.exactOptimum`. [Challenge.lean](Challenge.lean) specifies the independent abstract model and target. [SourceSpec.lean](SourceSpec.lean) defines the operational error model used by [DecoderBridge.lean](DecoderBridge.lean). [Solution.lean](Solution.lean) assembles the lower bound and construction. The proof uses only `propext`, `Classical.choice` and `Quot.sound` as axioms. Use the pinned Lean 4.36.0 and Mathlib revision in the Lake files, then run `lake build`. The [Comparator configuration](comparator.json) selects the exact result.

MathLab is the project label. Govind Ramanan directed the research program, selected problems, coordinated the AI-assisted workflows, and serves as responsible maintainer. The required human credit in the metadata records that responsibility. Substantive AI contributions include the schedule construction, proof, independent reconstruction, formalization, and computational verification. Human peer review has not occurred.

## Licence

The contents of this formalization snapshot are distributed under [Apache-2.0](LICENSE). The pinned dependencies and quoted or linked third-party sources keep their respective licenses and notices. The separate publications linked above are outside this snapshot and their rights are unchanged.
