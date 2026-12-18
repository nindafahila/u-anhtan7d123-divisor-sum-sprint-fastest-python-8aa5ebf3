# Divisor Sum Sprint entry: exact sigma(x) for x < 2^62, as fast as
# pure Python allows.  Strategy per number:
#   1. strip prime factors <= 100 with one gcd against their primorial,
#   2. decide primality of the cofactor with size-tiered deterministic
#      Miller-Rabin base sets (exact far past 2^62),
#   3. split stubborn composites with Brent's Pollard rho, batching
#      128 steps between gcds, retrying with a fresh polynomial
#      constant whenever a cycle closes without exposing a factor,
#   4. perfect squares are factored through their root at double
#      multiplicity, so prime squares never reach the rho walk.
import os
from math import gcd, isqrt

# Primes up to 100 and their product, used for the opening gcd strip.
_SMALL = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
          53, 59, 61, 67, 71, 73, 79, 83, 89, 97)
_PRIMORIAL = 1
for _p in _SMALL:
    _PRIMORIAL *= _p

# Deterministic Miller-Rabin tiers: (exclusive bound, bases).
# The last set decides every integer below 2^64.
_TIERS = (
    (4759123141, (2, 7, 61)),
    (2152302898747, (2, 3, 5, 7, 11)),
    (3474749660383, (2, 3, 5, 7, 11, 13)),
    (341550071728321, (2, 3, 5, 7, 11, 13, 17)),
)
_BIG_BASES = (2, 325, 9375, 28178, 450775, 9780504, 1795265022)


def is_prime(n):
    """Exact primality for the whole input range (and beyond)."""
    if n < 2:
        return False
    for p in _SMALL:
        if n % p == 0:
            return n == p
    d = n - 1
    s = (d & -d).bit_length() - 1
    d >>= s
    nm1 = n - 1
    bases = _BIG_BASES
    for bound, tier in _TIERS:
        if n < bound:
            bases = tier
            break
    for a in bases:
        a %= n
        if a < 2:
            continue
        x = pow(a, d, n)
        if x == 1 or x == nm1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == nm1:
                break
        else:
            return False
    return True


def rho_split(n):
    """One nontrivial factor of composite n via Brent's rho walk."""
    if n % 2 == 0:
        return 2
    # Deterministic start/constant derived from n; on a sterile cycle
    # bump the constant and walk again (covers x^2+1 trap numbers).
    c = 1 + (n >> 24) % 977
    while True:
        y = 2 + (n >> 12) % 251
        r = 1
        q = 1
        g = 1
        x = ys = 0
        while g == 1:
            x = y
            for _ in range(r):
                y = (y * y + c) % n
            k = 0
            while k < r and g == 1:
                ys = y
                step = r - k
                if step > 128:
                    step = 128
                for _ in range(step):
                    y = (y * y + c) % n
                    q = q * (x - y) % n
                g = gcd(q, n)
                k += step
            r <<= 1
        if g == n:
            # The batch collapsed; replay it one step at a time.
            g = 1
            while g == 1:
                ys = (ys * ys + c) % n
                g = gcd(x - ys, n)
        if g != n:
            return g
        c += 1


def collect(m, mult, bag):
    """Add prime factors of m (each counted mult times) into bag."""
    stack = [(m, mult)]
    while stack:
        m, mult = stack.pop()
        if m == 1:
            continue
        root = isqrt(m)
        if root * root == m:
            stack.append((root, mult * 2))
            continue
        if is_prime(m):
            bag[m] = bag.get(m, 0) + mult
            continue
        d = rho_split(m)
        stack.append((d, mult))
        stack.append((m // d, mult))


def sigma(x):
    """Sum of all positive divisors of x, exact integer."""
    bag = {}
    rest = x
    shared = gcd(rest, _PRIMORIAL)
    if shared > 1:
        for p in _SMALL:
            if rest % p == 0:
                e = 0
                while rest % p == 0:
                    rest //= p
                    e += 1
                bag[p] = e
                if rest == 1:
                    break
    if rest > 1:
        collect(rest, 1, bag)
    total = 1
    for p, e in bag.items():
        total *= (pow(p, e + 1) - 1) // (p - 1)
    return total


def main():
    in_dir = os.environ.get("MAKEFUN_INPUT_DIR") or "/input"
    out_dir = os.environ.get("MAKEFUN_OUTPUT_DIR") or "/output"
    names = [f for f in os.listdir(in_dir) if f.endswith(".in")]
    name = names[0]
    with open(os.path.join(in_dir, name), "rb") as fh:
        nums = list(map(int, fh.read().split()))
    count = nums[0]
    cache = {}
    lines = []
    append = lines.append
    for x in nums[1:1 + count]:
        hit = cache.get(x)
        if hit is None:
            hit = str(sigma(x))
            cache[x] = hit
        append(hit)
    out_path = os.path.join(out_dir, name[:-3] + ".out")
    with open(out_path, "wb") as fh:
        fh.write(("\n".join(lines) + "\n").encode())
    # The grader reads the output as a different user; make it public.
    os.chmod(out_path, 0o644)


main()
