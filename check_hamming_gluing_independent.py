"""Independent tuple replay and symbolic dependency extraction for Hamming gluing."""

import json
from itertools import product
from pathlib import Path


OUTER = (6, 11, 1, 7, 9)


def evaluate(rows, syndrome):
    return tuple((row & syndrome).bit_count() % 2 for row in rows)


def check_cuts(rank, rows):
    decoder = {}
    for label in range(1, 1 << rank):
        for x, z in ((label, 0), (0, label), (label, label)):
            word = evaluate(rows, x + (z << rank))
            assert sum(word) >= 2 and word not in decoder
            decoder[word] = label

    for word, label in decoder.items():
        for cut in range(len(rows)):
            for fault_bit in (0, 1):
                readout = (0,) * cut + (fault_bit,) + word[cut + 1:]
                assert decoder.get(readout, label) == label
    return len(decoder)


def highest_dependency_pivot(rows):
    basis = {}
    dependencies = []
    for index, row in enumerate(rows):
        support = 1 << index
        while row and row.bit_length() in basis:
            basis_row, basis_support = basis[row.bit_length()]
            row ^= basis_row
            support ^= basis_support
        if row:
            basis[row.bit_length()] = row, support
        else:
            dependencies.append(support)
    assert len(basis) == len(rows) - 1 and len(dependencies) == 1
    return dependencies[0].bit_length() - 1


def extend(rank, rows):
    def embed(mask, width, offset):
        z, x = divmod(mask, 1 << width)
        return (x << offset) + (z << (rank + 2 + offset))

    pivot = highest_dependency_pivot(rows)
    shell = tuple(embed(mask, 2, 0) for mask in OUTER)
    block = tuple(embed(mask, rank, 2) ^ (shell[2] if index == pivot else 0)
                  for index, mask in enumerate(rows))
    return shell[:2] + block + shell[3:]


def check_cat_preparation():
    checked = accepted = 0
    for width in range(1, 17):
        # H on the first cat wire, fanout, then neighboring parity checks.
        circuit = [(0,)] + [(0, j) for j in range(1, width)]
        for j in range(width - 1):
            circuit.extend(((j, width + j), (j + 1, width + j)))
        cat_mask = (1 << width) - 1

        def accepted_x_weight(x, z, tail):
            for gate in tail:
                control = 1 << gate[0]
                if len(gate) == 1:
                    if bool(x & control) != bool(z & control):
                        x ^= control
                        z ^= control
                else:
                    target = 1 << gate[1]
                    if x & control:
                        x ^= target
                    if z & target:
                        z ^= control
            if x & ~cat_mask:
                return None
            return min(x.bit_count(), (x ^ cat_mask).bit_count())

        for time in range(len(circuit) + 1):
            # Extra idle locations over-approximate any concrete sequential layout.
            locations = [(j,) for j in range(2 * width - 1)]
            if time:
                locations.append(circuit[time - 1])
            for location in locations:
                for paulis in product(range(4), repeat=len(location)):
                    if not any(paulis):
                        continue
                    x = sum(1 << j for j, pauli in zip(location, paulis) if pauli & 1)
                    z = sum(1 << j for j, pauli in zip(location, paulis) if pauli & 2)
                    weight = accepted_x_weight(x, z, circuit[time:])
                    checked += 1
                    if weight is not None:
                        assert weight <= 1
                        accepted += 1
    print(f"Cat preparation: {checked} fault cases and {accepted} accepted cases pass")


def main():
    assert check_cuts(2, OUTER) == 9
    for half in OUTER[:2], OUTER[-2:]:
        for pauli_mask in (1, 4, 5):
            assert len({evaluate(half, pauli_mask * label) for label in range(4)}) == 4

    directory = Path(__file__).parent
    odd = json.loads((directory / "hamming_joint_r3.json").read_text())
    even = json.loads((directory / "hamming_joint_extensions.json").read_text())[0]
    assert (odd["r"], even["r"]) == (3, 4)
    for seed in (odd, even, {"r": 2, "rows": OUTER}):
        rows = seed["rows"]
        for rank in range(seed["r"], 15, 2):
            assert len(rows) == 2 * rank + 1
            count = check_cuts(rank, rows)
            assert count == 3 * ((1 << rank) - 1)
            print(f"seed {seed['r']}, rank {rank}: {count} columns pass both bit values at every cut")
            rows = extend(rank, rows)
    check_cat_preparation()


if __name__ == "__main__":
    main()
