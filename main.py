# Divisor Sum Sprint: exact sigma(x) for every x below 2^62.
# Pipeline for one value:
#   * peel off primes up to 100 after a single primorial gcd,
#   * prove the remaining cofactor prime (or not) with deterministic
#     Miller-Rabin tiers sized to the cofactor,
#   * crack composite cofactors with Brent's variant of Pollard rho,
#     gcd-batched 128 steps at a time, reseeding the polynomial
#     constant whenever a walk closes without a factor,
#   * route perfect squares through their root with doubled
#     multiplicity so prime squares skip the rho walk entirely.
import os
from math import gcd, isqrt

# Every prime <= 100, plus their product for the opening gcd peel.
_SMALL_PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43,
                 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97)
_PRIMORIAL = 1
for _prime in _SMALL_PRIMES:
    _PRIMORIAL *= _prime

# Deterministic Miller-Rabin tiers: (exclusive bound, witness bases).
# The fallback set is exact for all integers below 2^64.
_MR_TIERS = (
    (4759123141, (2, 7, 61)),
    (2152302898747, (2, 3, 5, 7, 11)),
    (3474749660383, (2, 3, 5, 7, 11, 13)),
    (341550071728321, (2, 3, 5, 7, 11, 13, 17)),
)
_MR_BIG = (2, 325, 9375, 28178, 450775, 9780504, 1795265022)


def is_prime(n):
    """Exact primality across the full input range and beyond."""
    if n < 2:
        return False
    for p in _SMALL_PRIMES:
        if n % p == 0:
            return n == p
    odd = n - 1
    twos = (odd & -odd).bit_length() - 1
    odd >>= twos
    top = n - 1
    bases = _MR_BIG
    for bound, tier in _MR_TIERS:
        if n < bound:
            bases = tier
            break
    for a in bases:
        a %= n
        if a < 2:
            continue
        x = pow(a, odd, n)
        if x == 1 or x == top:
            continue
        for _ in range(twos - 1):
            x = x * x % n
            if x == top:
                break
        else:
            return False
    return True


def rho_factor(n):
    """Return one nontrivial factor of composite n (Brent rho)."""
    if n % 2 == 0:
        return 2
    # Start point and polynomial constant derive from n itself, so
    # runs are reproducible; a sterile cycle bumps the constant.
    const = 1 + (n >> 24) % 977
    while True:
        y = 2 + (n >> 12) % 251
        span = 1
        product = 1
        found = 1
        anchor = replay = 0
        while found == 1:
            anchor = y
            for _ in range(span):
                y = (y * y + const) % n
            done = 0
            while done < span and found == 1:
                replay = y
                step = span - done
                if step > 128:
                    step = 128
                for _ in range(step):
                    y = (y * y + const) % n
                    product = product * (anchor - y) % n
                found = gcd(product, n)
                done += step
            span <<= 1
        if found == n:
            # Batch collapsed onto n; replay it step by step.
            found = 1
            while found == 1:
                replay = (replay * replay + const) % n
                found = gcd(anchor - replay, n)
        if found != n:
            return found
        const += 1


def gather(m, mult, bag):
    """Merge prime factors of m, each counted mult times, into bag."""
    pending = [(m, mult)]
    while pending:
        m, mult = pending.pop()
        if m == 1:
            continue
        root = isqrt(m)
        if root * root == m:
            pending.append((root, mult * 2))
            continue
        if is_prime(m):
            bag[m] = bag.get(m, 0) + mult
            continue
        split = rho_factor(m)
        pending.append((split, mult))
        pending.append((m // split, mult))


def sigma(x):
    """Sum of all positive divisors of x as an exact integer."""
    bag = {}
    rest = x
    if gcd(rest, _PRIMORIAL) > 1:
        for p in _SMALL_PRIMES:
            if rest % p == 0:
                exp = 0
                while rest % p == 0:
                    rest //= p
                    exp += 1
                bag[p] = exp
                if rest == 1:
                    break
    if rest > 1:
        gather(rest, 1, bag)
    total = 1
    for p, exp in bag.items():
        total *= (pow(p, exp + 1) - 1) // (p - 1)
    return total


def solve():
    in_dir = os.environ.get("MAKEFUN_INPUT_DIR") or "/input"
    out_dir = os.environ.get("MAKEFUN_OUTPUT_DIR") or "/output"
    name = [f for f in os.listdir(in_dir) if f.endswith(".in")][0]
    with open(os.path.join(in_dir, name), "rb") as fh:
        nums = list(map(int, fh.read().split()))
    cache = {}
    lines = []
    append = lines.append
    lookup = cache.get
    values = nums[1:1 + nums[0]] if nums else []
    for x in values:
        hit = lookup(x)
        if hit is None:
            hit = str(sigma(x))
            cache[x] = hit
        append(hit)
    out_path = os.path.join(out_dir, name[:-3] + ".out")
    with open(out_path, "wb") as fh:
        fh.write(("\n".join(lines) + "\n").encode())
    os.chmod(out_path, 0o644)


solve()
