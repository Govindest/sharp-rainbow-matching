"""Independent exact check for the four-color leading coefficient."""

from functools import cache
from itertools import combinations, product


@cache
def ideals(profile, target_size):
    """Choose subsets of the residual pairs and test their predecessors."""
    pairs = [(3 * i + a, 3 * j + b)
             for i, j in combinations(range(3), 2)
             for a in range(profile[i], 3)
             for b in range(profile[j], 3)]
    predecessors = {
        (a, b): tuple(pair for pair in (
            (a - 1, b) if a % 3 > profile[a // 3] else None,
            (a, b - 1) if b % 3 > profile[b // 3] else None,
        ) if pair is not None)
        for a, b in pairs
    }
    results = []
    for choice in combinations(pairs, target_size):
        selected = set(choice)
        if all(selected.issuperset(predecessors[pair]) for pair in choice):
            results.append(tuple((1 << a) | (1 << b) for a, b in choice))
    return results


def singleton_options(profile):
    return tuple(1 << (3 * part + level)
                 for part, count in enumerate(profile)
                 for level in range(count))


def rainbow(choices):
    """Try each option disjoint from all already chosen options."""
    choices = sorted(choices, key=len)

    def extend(role, used):
        if role == len(choices):
            return True
        return any(extend(role + 1, used | option)
                   for option in choices[role] if used & option == 0)

    return extend(0, 0)


def run():
    profile_options = [
        tuple(counts for counts in product(range(4), repeat=3)
              if color <= sum(counts) <= color + 1)
        for color in (1, 2, 3)
    ]
    first_ideals = ideals((0, 0, 0), 6)
    profile_count = initial_count = partial_count = complete_count = 0
    for tail in product(*profile_options):  # includes all common part orderings
        profile_count += 1
        singletons = tuple(map(singleton_options, tail))
        additional = [
            ideals(counts, 6 + sum(a * b for a, b in combinations(counts, 2)))
            if sum(counts) == i else [()]
            for i, counts in enumerate(tail, 1)
        ]
        if any(not options for options in additional):
            continue
        # A direct, independent disjoint-choice test at each depth is sufficient.
        order = sorted(range(3), key=lambda i: len(additional[i]))
        for first in first_ideals:
            initial_count += 1
            staged = [first, *singletons]
            if rainbow(staged):
                continue

            def scan(depth):
                nonlocal partial_count, complete_count
                if depth == len(order):
                    raise AssertionError((tail, tuple(staged)))
                j = order[depth]
                for family in additional[j]:
                    partial_count += 1
                    staged[j + 1] = singletons[j] + family
                    if depth + 1 == len(order):
                        complete_count += 1
                    if not rainbow(staged):
                        scan(depth + 1)
                staged[j + 1] = singletons[j]

            scan(0)
    print(f"labelled singleton profiles: {profile_count}")
    print(f"first-color six-pair ideals: {len(first_ideals)}")
    print(f"profile and first-color combinations tested: {initial_count}")
    print(f"partial pair assignments tested: {partial_count}")
    print(f"complete pair assignments tested without earlier pruning: {complete_count}")
    print("obstructions with adjusted linear coefficient at least 6: 0")


if __name__ == "__main__":
    run()
