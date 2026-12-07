"""Compute exact fault collision counts via small binary rank tests."""
from itertools import product


def rank(rows):
    basis = {}
    for vector in rows:
        while vector:
            pivot = vector.bit_length() - 1
            if pivot not in basis:
                basis[pivot] = vector
                break
            vector ^= basis[pivot]
    return len(basis)


def project(row, r, pauli):
    mask = (1 << r) - 1
    lower, upper = row & mask, row >> r
    return (lower, upper, lower ^ upper)[pauli]


def nonzero_unequal_solutions(r, equations):
    """Count solutions outside the three subspaces a=0, b=0 and a=b."""
    unit = tuple(1 << i for i in range(r))
    excluded = (unit, tuple(x << r for x in unit), tuple(x | (x << r) for x in unit))
    count = 0
    for flags in product((0, 1), repeat=3):
        restrictions = tuple(row for flag, group in zip(flags, excluded)
                             if flag for row in group)
        count += (-1) ** sum(flags) * (1 << (2 * r - rank(tuple(equations) + restrictions)))
    return count


def bad_pairs(r, rows, cut, joint=False):
    """The cut is the number of earlier zero bits.

    In the joint model bit cut is arbitrary and the later bits are unaffected.
    In the suffix model bit cut is the first bit of the remaining syndrome.
    """
    total = 0
    tail = cut + int(joint)
    for a_type, b_type in product(range(3), repeat=2):
        prefix_eqs = [project(row, r, a_type) for row in rows[:cut]]
        suffix_eqs = [project(row, r, a_type) | (project(row, r, b_type) << r)
                      for row in rows[tail:]]
        total += nonzero_unequal_solutions(r, prefix_eqs + suffix_eqs)
    return total


def explicit_bad_pairs(r, rows, cut, joint=False):
    """Independent slow variant for testing."""
    from check_hamming_measurements import columns

    decoded = columns(r, rows)
    low = (1 << cut) - 1
    tail = (1 << (cut + int(joint))) - 1
    return sum(
        not (a & low) and not ((a ^ b) & ~tail) and a_label != b_label
        for a, a_label in decoded.items() for b, b_label in decoded.items()
    )


if __name__ == "__main__":
    import json
    from pathlib import Path
    from check_hamming_measurements import joint_fault_conflicts, valid

    directory = Path(__file__).parent
    certificates = json.loads((directory / "hamming_measurement_certificates.json").read_text())
    for r, rows in sorted((int(r), rows) for r, rows in certificates.items()):
        assert rank(rows) == 2 * r
        suffix = [bad_pairs(r, rows, cut) for cut in range(len(rows) + 1)]
        joint = [bad_pairs(r, rows, cut, True) for cut in range(len(rows))]
        assert not any(suffix) and any(joint), (r, suffix, joint)
        if r <= 6:
            assert suffix == [explicit_bad_pairs(r, rows, cut) for cut in range(len(rows) + 1)]
            assert joint == [explicit_bad_pairs(r, rows, cut, True) for cut in range(len(rows))]
        print(f"r={r}: no suffix conflicts, {sum(joint)} joint-bit conflicts")
    witnesses = [json.loads((directory / "hamming_joint_r3.json").read_text())]
    witnesses.extend(json.loads((directory / "hamming_joint_extensions.json").read_text()))
    for witness in witnesses:
        r, rows = witness["r"], witness["rows"]
        assert rank(rows) == 2 * r and valid(r, rows)
        assert joint_fault_conflicts(r, rows) == 0
        for cut in range(len(rows)):
            assert bad_pairs(r, rows, cut, True) == explicit_bad_pairs(r, rows, cut, True) == 0
        print(f"r={r}: {len(rows)} measurements verified under the abstract joint-bit model")
