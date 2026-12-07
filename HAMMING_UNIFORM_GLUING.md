# Uniform optimal schedules in the abstract simultaneous-bit fault model

For every integer r ≥ 3, the minimum M(r) is 2r+1 in the following abstract fixed-schedule model. A measurement row is a binary linear functional on the full syndrome space F₂^r × F₂^r. A nonzero single-site Pauli error has label a ∈ F₂^r\{0} and type X, Z, or Y, with syndrome (a,0), (0,a), or (a,a), respectively. A fault-free input error has its full readout. An internal data fault on otherwise clean input has earlier measurements zero, its current measurement bit arbitrary, and later measurements equal to the full readout of the residual single-site error. An isolated measurement fault has a unit readout. The required decoder exactly corrects a fault-free input error and leaves at most one site in error after an internal data fault. An internal fault and a full input word may therefore share a readout only when the two data labels agree. The result is for this specified abstract model. Its concrete circuit realization needs an independent fault-containment argument, including faults that propagate during measurement. [Delfosse and Reichardt, Sections II, IV and VI](https://arxiv.org/html/2008.05051) · [Shi et al., Sections II and III](https://arxiv.org/html/2601.10042v1)

## Five-row balanced outer block

Use the rank-two outer schedule with integer masks `6, 11, 1, 7, 9`, encoding an X-coordinate mask in the low two bits and a Z-coordinate mask in the high two bits. Number the decoder's readout bits from the first measurement upward, starting at the least significant bit. Its nine nonzero single-site input words are listed by type below. The first and last two outer measurements are injective, separately for X, Z and Y labels. Their projected ranks are all two. The full outer syndrome map has rank four.

| Label | X | Z | Y |
| --- | ---: | ---: | ---: |
| 1 | 30 | 9 | 23 |
| 2 | 11 | 18 | 25 |
| 3 | 21 | 27 | 14 |

The finite checker compares every word to the suffix of every data word after each of the five cuts, with each of the two possibilities at the cut bit. All input words have at least two ones and are distinct. Any matching full input word belongs to the same label. The rank-two block is a combinatorial certificate. It needs no physical rank-two Hamming code.

## Gluing across the outer center

Take any valid inner schedule on F₂^s × F₂^s with 2s+1 rows and full rank 2s. Split a label of the new code into an outer label a ∈ F₂² and an inner label x ∈ F₂^s. A Pauli type is shared by both components. Either label component can vanish, including for a globally nonzero data error.

Keep the first and last two outer rows and replace the single middle row by the inner schedule. Add the original outer middle row, supported on the outer coordinates, to one inner row whose coefficient in the unique nonzero inner dependence is one. Such a row exists, and it can be found by deleting a row and testing whether the remaining rank stays equal to 2s. If m is the original middle readout bit and v the inner full syndrome, the new block word is B(v)+m e_j, where e_j is the pivot row's unit word. The inner dependence applied to this word equals m. After subtracting m e_j, full inner rank recovers v. Consequently the whole middle block is injective in (v,m).

Full readouts are injective because intact middle blocks recover both the inner syndrome and the original outer middle bit, after which the outer full readout recovers the outer syndrome. Since the combined syndrome consists of the two same-type components, it uniquely determines any nonzero input label and the Pauli type. A nonzero outer label contributes a nonzero bit in both preserved outer halves, and a zero outer label makes the middle block read exactly as the inner word. Thus every nonzero input word has weight at least two, excluding all measurement-only and zero-word collisions.

Suppose a full input word agrees with a faulty readout. Write its components as (a,x) and those of the internal fault as (b,y).

1. **Cut in the first two rows.** The middle block and last two rows are wholly after the cut. Decoding the block gives identical inner full syndromes and identical outer middle bits. The old outer prefix, the arbitrary cut bit, and the intact outer middle and suffix therefore define exactly an admissible fault collision in the outer schedule. If a and b are both nonzero, outer validity says a=b. If a=0, the intact outer suffix forces b=0. If b=0, the full old outer word of the input could have a one only at the cut bit. The weight-two minimum forces a=0. Equality of the inner syndromes gives x=y even if one component vanishes.
2. **Cut within the middle block.** The full first two outer rows of the input are zero, forcing a=0. Equality on the last two outer rows then forces b=0. Both original middle bits vanish, so the middle block compares an ordinary inner full input word with an inner truncated fault word at the same relative cut. Nonzero full labels require x and y to be nonzero. Inner validity implies x=y.
3. **Cut in the last two rows.** The intact early prefix forces a=0. The entire middle block of the observed word is zero, so its injectivity forces x=0. There is no nonzero input in this case.

These arguments cover a cut at the first or last measurement, including the empty parts of their prefix or suffix. The total row count is 2(s+2)+1, and the constructed map has full rank. The separately certified rank-three and rank-four schedules supply the odd and even starts. Gluing with the same rank-two outer block closes every rank ≥3. The lower-bound suffix argument gives 2r+1 under precisely this abstract model. [Formal lower bound](HammingMeasurementLower.lean)

## Replay

Run `python3 hamming_uniform_gluing.py --rank 9 --check-through 12`. The two independent verification paths use explicit per-cut readouts and exact ranks of the forbidden-pair linear systems. They agree on every cut at ranks 3 through 12, including all 1,533 rank-nine data input words. These finite replays check sample instances. The rank-three through rank-eight certificates remain valid independent witnesses. [Construction and replay](hamming_uniform_gluing.py) · [Previously certified rank-three seed](hamming_joint_r3.json) · [Rank-four seed](hamming_joint_extensions.json)

## Verification scope and literature

Lean 4.36.0 checks the complete theorem `simultaneousBitOptimality` on ordered additive readouts of the canonical binary syndrome space. The formal statement asserts a safe, injective readout at length 2r+1 and the lower bound for every schedule of the specified model. `jointSafeFullRank` additionally derives injectivity from positive-length safety. The transport from a flattened cut to its head, middle or tail case is part of the checked proof. For the all-rank upper bound, the Lean proof uses the directly checked rank-two and rank-three seeds, and carries the old center bit in a word outside the shorter additive readout image. The Python generator instead selects a concrete pivot unit from the unique row relation and keeps the rank-three and rank-four starts. Both yield the same optimal count. The verified-cat bridge remains a separate written result. The three standard axioms suffice throughout. [Lean structural proof and exact gadget](HammingUniformGluing.lean) · [Canonical coordinates and induction](HammingUniformTheorem.lean) · [Exact optimum and lower-bound transport](HammingUniformOptimality.lean)

To replay the three local modules with Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, set `src` to the absolute directory holding these files and run from the pinned Lake project:

```sh
out=$(mktemp -d)
lake env lean --root="$src" -o "$out/HammingUniformGluing.olean" "$src/HammingUniformGluing.lean"
lake env lean --root="$src" -o "$out/HammingMeasurementLower.olean" "$src/HammingMeasurementLower.lean"
lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" lean --root="$2" -o "$1/HammingUniformTheorem.olean" "$2/HammingUniformTheorem.lean"' sh "$out" "$src"
lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" lean "$2/HammingUniformOptimality.lean"' sh "$out" "$src"
```

Delfosse–Reichardt's original open problem asks for minimum-length fault-tolerant Pauli measurement sequences for the Hamming family. They also explicitly identify the possibility of a data error and a same-measurement bit flip in an example. Shi et al. give their cyclic construction on r≡1 mod 3 and ask about general rank. The recurrence here uses their Hamming syndrome encoding and the prior suffix collision reasoning while allowing either current-bit value and using a different construction. A focused literature search did not locate this center-row replacement recurrence. Priority remains provisional. The separately written verified-cat argument gives a sufficient physical bridge for an explicit circuit model. [Original problem and simultaneous-bit example](https://arxiv.org/html/2008.05051#S6) · [Shi et al., Sections III and V](https://arxiv.org/html/2601.10042v1) · [Circuit bridge](HAMMING_VERIFIED_CAT_BRIDGE.md)
