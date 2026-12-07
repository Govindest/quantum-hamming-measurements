"""Exact finite replay for fixed stabilizer schedules in the single-fault model."""
import argparse
import json
import random
from pathlib import Path


def readout(rows, syndrome):
    return sum(((row & syndrome).bit_count() % 2) << i for i, row in enumerate(rows))


def columns(r, rows):
    return {
        readout(rows, e): a
        for a in range(1, 1 << r)
        for e in (a, a << r, a | (a << r))
    }


def valid(r, rows):
    if len(rows) != 2 * r + 1 or any(not 0 < x < 1 << (2 * r) for x in rows):
        return False
    decoded = columns(r, rows)
    if len(decoded) != 3 * ((1 << r) - 1) or 0 in decoded:
        return False
    if any(bits.bit_count() == 1 for bits in decoded):
        return False
    for bits, label in decoded.items():
        remainder = bits
        while remainder:
            remainder &= remainder - 1
            other = decoded.get(remainder)
            if other is not None and other != label:
                return False
    return True


def independent_replay(r, rows):
    """Explicit data-fault cut positions and separate measurement-only flips."""
    assert len(rows) == 2 * r + 1 and all(0 < x < 1 << (2 * r) for x in rows)
    decoder = {}
    for a in range(1, 1 << r):
        for syndrome in (a, a << r, a | (a << r)):
            word = tuple((row & syndrome).bit_count() % 2 for row in rows)
            assert any(word) and word not in decoder
            decoder[word] = a
    for k in range(len(rows)):
        assert tuple(int(i == k) for i in range(len(rows))) not in decoder
    for word, a in decoder.items():
        for k in range(len(rows)):
            for observed_at_fault in (0, word[k]):
                observed = (0,) * k + (observed_at_fault,) + word[k + 1 :]
                assert decoder.get(observed, a) == a
    return len(decoder)


def joint_fault_conflicts(r, rows):
    """Count collisions in a stronger model with an arbitrary bit at the fault."""
    decoded = columns(r, rows)
    return sum(
        decoded.get((bits & ~((1 << (k + 1)) - 1)) | (1 << k), label) != label
        for bits, label in decoded.items()
        for k in range(len(rows))
    )


def shi_schedule(r):
    length = 2 * r
    seed = 1 | (1 << (r + 1)) | (1 << (length - 1))
    mask = (1 << length) - 1
    rows = [((seed << k) | (seed >> (length - k))) & mask for k in range(length)]
    return rows + [seed]


def search(r, trials):
    rng = random.Random(20261206 + r)
    for _ in range(trials):
        rows = [rng.randrange(1, 1 << (2 * r)) for _ in range(2 * r)]
        # An even-parity readout also rules out any measurement-only flip collision.
        extra = 0
        for row in rows:
            extra ^= row
        k = rng.randrange(len(rows) + 1)
        rows.insert(k, extra)
        if valid(r, rows):
            return rows
    return None


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--search", type=int)
    parser.add_argument("--trials", type=int, default=100000)
    args = parser.parse_args()
    if args.search is not None:
        print(json.dumps(search(args.search, args.trials)))
    else:
        with Path(__file__).with_name("hamming_measurement_certificates.json").open() as handle:
            for r, rows in json.load(handle).items():
                assert valid(int(r), rows)
                print(f"r={r}: {independent_replay(int(r), rows)} input syndromes, all cuts passed;"
                      f" {joint_fault_conflicts(int(r), rows)} stronger-model conflicts")
        for r in (4, 7, 10):
            assert valid(r, shi_schedule(r))
            print(f"published cyclic construction r={r}: {independent_replay(r, shi_schedule(r))}"
                  " input syndromes, all cuts passed")
