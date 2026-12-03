"""Independently check the four-part coloop witness."""

from itertools import product
import sys


def pairwise_disjoint(left, right):
    return all(a != b for a, b in zip(left, right))


def replay(n):
    edges = list(product(range(1, n + 1), repeat=4))
    family_a = [
        (v, u, w, q)
        for v, u, w, q in edges
        if (v == 1) + (u == 1) + (w == 1) >= 2 or (v, w, q) == (1, 2, 1)
    ]
    family_b = [
        (v, u, w, q)
        for v, u, w, q in edges
        if v == 1
        or (u == 1 and (w in (1, 2) or q == 1))
        or (w == 1 and q == 1)
    ]
    family_c = [edge for edge in edges if 1 in edge[:3]]
    counts = (len(family_a), len(family_b), len(family_c))
    expected = (3 * n**2 - n - 1, n**3 + 4 * n**2 - 7 * n + 3,
                3 * n**3 - 3 * n**2 + n)
    assert counts == expected, (counts, expected)
    coordinate_masks = [
        {
            value: sum(1 << i for i, edge in enumerate(family_c) if edge[j] == value)
            for value in range(1, n + 1)
        }
        for j in range(4)
    ]
    all_c = (1 << len(family_c)) - 1

    def compatible_c(edge):
        forbidden = 0
        for j, value in enumerate(edge):
            forbidden |= coordinate_masks[j][value]
        return all_c ^ forbidden

    b_masks = [(b, compatible_c(b)) for b in family_b]
    disjoint_pairs = 0
    for a in family_a:
        compatible_a = compatible_c(a)
        for b, compatible_b in b_masks:
            if pairwise_disjoint(a, b):
                disjoint_pairs += 1
                assert not compatible_a & compatible_b, (a, b)
    print(f"n={n}: sizes={counts}, disjoint A-B pairs={disjoint_pairs}, rainbows=0")


def replay_four_families(n):
    edges = list(product(range(1, n + 1), repeat=3))
    family_a = [
        (v, u, w)
        for v, u, w in edges
        if (v <= 2) + (u == 1) + (w == 1) >= 2 or (v, u, w) == (1, 2, 2)
    ]
    family_b = [
        (v, u, w)
        for v, u, w in edges
        if v == 1
        or (v == 2) + (u == 1) + (w == 1) >= 2
        or ((v == 2 or u == 1 or w == 1) and (u == 2 or w == 2))
    ]
    family_c = [edge for edge in edges if edge[0] <= 2 or 1 in edge[1:]]
    counts = (len(family_a), len(family_b), len(family_c), len(family_c))
    expected_c = 4 * n**2 - 5 * n + 2
    expected = (5 * n - 3, n**2 + 7 * n - 10, expected_c, expected_c)
    assert counts == expected, (counts, expected)
    compatible_masks = [
        sum(1 << j for j, c2 in enumerate(family_c) if pairwise_disjoint(c1, c2))
        for c1 in family_c
    ]

    def compatible_c(edge):
        return sum(1 << j for j, c in enumerate(family_c) if pairwise_disjoint(edge, c))

    b_masks = [(b, compatible_c(b)) for b in family_b]
    disjoint_pairs = 0
    for a in family_a:
        compatible_a = compatible_c(a)
        for b, compatible_b in b_masks:
            if not pairwise_disjoint(a, b):
                continue
            disjoint_pairs += 1
            allowed_c = compatible_a & compatible_b
            indices = allowed_c
            while indices:
                bit = indices & -indices
                assert not compatible_masks[bit.bit_length() - 1] & allowed_c, (a, b)
                indices ^= bit
    print(f"four families, n={n}: sizes={counts}, disjoint A-B pairs={disjoint_pairs}, rainbows=0")


if __name__ == "__main__":
    for part_size in [int(arg) for arg in sys.argv[1:]] or [6, 7, 8]:
        if part_size < 6:
            raise ValueError("The displayed lower-bound comparison assumes n >= 6.")
        replay(part_size)
    replay_four_families(10)
