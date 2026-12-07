"""Generate optimal abstract joint-bit schedules by replacing a balanced center row."""

import argparse
import json
from pathlib import Path

from check_hamming_measurements import valid, joint_fault_conflicts
from hamming_rank_verifier import bad_pairs, project, rank


OUTER = [6, 11, 1, 7, 9]


def embed(row, source_rank, total_rank, offset=0):
    """Embed the X and Z coordinate masks at the same label offset."""
    return ((row & ((1 << source_rank) - 1)) << offset) | (
        (row >> source_rank) << (total_rank + offset))


def glue(inner_rank, inner):
    """Replace the middle outer row, storing its readout in the inner parity."""
    assert len(inner) == 2 * inner_rank + 1
    assert rank(inner) == 2 * inner_rank
    pivot = next(i for i in range(len(inner))
                 if rank(inner[:i] + inner[i + 1:]) == 2 * inner_rank)
    total_rank = inner_rank + 2
    outer = [embed(row, 2, total_rank) for row in OUTER]
    block = [embed(row, inner_rank, total_rank, 2) for row in inner]
    block[pivot] ^= outer[2]
    return outer[:2] + block + outer[-2:]


def generated_schedule(r):
    """Start with the certified rank-three or rank-four schedule."""
    if r < 3:
        raise ValueError("rank must be at least three")
    directory = Path(__file__).parent
    if r % 2:
        seed = json.loads((directory / "hamming_joint_r3.json").read_text())
    else:
        seed = json.loads((directory / "hamming_joint_extensions.json").read_text())[0]
    rows = seed["rows"]
    for rank_value in range(seed["r"], r, 2):
        rows = glue(rank_value, rows)
    return rows


def explicit_joint_replay(r, rows):
    """Independently enumerate every input and both outcomes at every cut."""
    decoder = {}
    for a in range(1, 1 << r):
        for syndrome in (a, a << r, a | (a << r)):
            word = sum(((row & syndrome).bit_count() & 1) << i
                       for i, row in enumerate(rows))
            assert word.bit_count() >= 2 and word not in decoder
            decoder[word] = a
    for word, a in decoder.items():
        for k in range(len(rows)):
            suffix = word & ~((1 << (k + 1)) - 1)
            assert decoder.get(suffix, a) == a
            assert decoder.get(suffix | (1 << k), a) == a
    return len(decoder)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--rank", type=int, default=9)
    parser.add_argument("--check-through", type=int, default=10)
    options = parser.parse_args()
    for block in (OUTER[:2], OUTER[-2:]):
        assert all(rank([project(row, 2, t) for row in block]) == 2
                   for t in range(3))
    assert rank(OUTER) == 4
    assert valid(2, OUTER) and not joint_fault_conflicts(2, OUTER)
    assert explicit_joint_replay(2, OUTER) == 9
    for r in range(3, max(options.rank, options.check_through) + 1):
        rows = generated_schedule(r)
        assert rank(rows) == 2 * r
        inputs = explicit_joint_replay(r, rows)
        assert inputs == 3 * ((1 << r) - 1)
        assert all(bad_pairs(r, rows, cut, joint=True) == 0
                   for cut in range(len(rows)))
        print(f"r={r}, rows={len(rows)}, input syndromes={inputs}, all joint-bit cuts pass")
    print(json.dumps({"r": options.rank, "rows": generated_schedule(options.rank)}))


if __name__ == "__main__":
    main()
