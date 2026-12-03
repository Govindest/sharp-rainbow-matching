"""Replay the upper bound on the four-color, three-part leading coefficient."""

from functools import cache
from itertools import combinations, permutations, product

PARTS = range(3)
COLORS = range(4)
VERTICES = range(9)
PAIRS = tuple(
    (1 << a) | (1 << b)
    for a, b in combinations(VERTICES, 2)
    if a // 3 != b // 3
)
PAIR_INDEX = {pair: j for j, pair in enumerate(PAIRS)}
ALL_PAIRS = (1 << len(PAIRS)) - 1
PART_ORDERS = tuple(permutations(PARTS))


def individual_bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def singleton_mask(counts):
    return sum(((1 << count) - 1) << (3 * part) for part, count in enumerate(counts))


def two_singletons(a, b):
    return a != 0 and b != 0 and (a | b).bit_count() >= 2


def three_singletons(a, b, c):
    return (two_singletons(a, b) and two_singletons(a, c)
            and two_singletons(b, c) and (a | b | c).bit_count() >= 3)


@cache
def pair_families(counts, size):
    """All families of the given size that are lower ideals in each residual grid."""
    if size == 0:
        return (0,)
    grids = []
    for left, right in combinations(PARTS, 2):
        a, b = counts[left], counts[right]
        grid = []
        for heights in product(range(4 - b), repeat=3 - a):
            if any(x < y for x, y in zip(heights, heights[1:])) or sum(heights) > size:
                continue
            mask = 0
            for i, height in enumerate(heights, a):
                for j in range(b, b + height):
                    pair = (1 << (3 * left + i)) | (1 << (3 * right + j))
                    mask |= 1 << PAIR_INDEX[pair]
            grid.append(mask)
        grids.append(grid)
    return tuple(x | y | z for x, y, z in product(*grids)
                 if (x | y | z).bit_count() == size)


def has_rainbow(singletons, pair_masks):
    choices = [
        tuple(individual_bits(singles)) +
        tuple(PAIRS[bit.bit_length() - 1] for bit in individual_bits(pairs))
        for singles, pairs in zip(singletons, pair_masks)
    ]
    choices.sort(key=len)

    def visit(i, used):
        if i == len(choices):
            return True
        return any(visit(i + 1, used | core) for core in choices[i] if not (used & core))

    return visit(0, 0)


def profiles():
    options = [
        tuple(counts for counts in product(range(4), repeat=3) if sum(counts) in (i, i + 1))
        for i in (1, 2, 3)
    ]
    for tail in product(*options):
        variants = (tuple(tuple(counts[part] for part in order) for counts in tail)
                    for order in PART_ORDERS)
        if tail == min(variants):
            yield ((0, 0, 0),) + tail


def compatible_with_first_pair(singletons, color):
    """Delete pairs creating a rainbow with the first pair and two singletons."""
    a, b = (singletons[i] for i in COLORS if i not in (0, color))
    return tuple(
        sum(1 << j for j, other in enumerate(PAIRS)
            if first & other or not two_singletons(a & ~(first | other), b & ~(first | other)))
        for first in PAIRS
    )


def run():
    first_options = pair_families((0, 0, 0), 6)
    profile_count = 0
    partial_count = 0
    promotion_count = 0
    for counts in profiles():
        profile_count += 1
        singletons = tuple(map(singleton_mask, counts))
        allowed_first = sum(
            1 << j for j, pair in enumerate(PAIRS)
            if not three_singletons(*(mask & ~pair for mask in singletons[1:]))
        )
        if allowed_first.bit_count() < 6:
            continue
        needed = [6 + sum(x * y for x, y in combinations(signature, 2))
                  if sum(signature) == i else 0 for i, signature in enumerate(counts)]
        options = [pair_families(signature, size) for signature, size in zip(counts, needed)]
        if any(not choices for choices in options):
            continue
        compatibility = {i: compatible_with_first_pair(singletons, i) for i in (1, 2, 3)}
        selected = [0] * 4
        for first in first_options:
            if first & ~allowed_first:
                continue
            selected[0] = first
            surviving = {}
            for i in (1, 2, 3):
                allowed = ALL_PAIRS
                for bit in individual_bits(first):
                    allowed &= compatibility[i][bit.bit_length() - 1]
                surviving[i] = [family for family in options[i] if not (family & ~allowed)]
            if any(not choices for choices in surviving.values()):
                continue
            partial_count += 1
            remaining = sorted(surviving, key=lambda i: len(surviving[i]))

            def scan(depth):
                nonlocal promotion_count
                if depth == len(remaining):
                    return True
                i = remaining[depth]
                for family in surviving[i]:
                    selected[i] = family
                    promotion_count += 1
                    if not has_rainbow(singletons, selected) and scan(depth + 1):
                        return True
                selected[i] = 0
                return False

            if scan(0):
                raise AssertionError(f"Obstruction: {counts=}, {selected=}")
            assert selected[1:] == [0, 0, 0]
    print(f"singleton profiles: {profile_count}")
    print(f"first-color six-pair ideals: {len(first_options)}")
    print(f"first-color choices surviving two-pair tests: {partial_count}")
    print(f"recursive pair-family assignments checked: {promotion_count}")
    print("obstructions with adjusted leading coefficient at least 6: 0")


if __name__ == "__main__":
    run()
