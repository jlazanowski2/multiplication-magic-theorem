"""Exact checks for the denominator proposition. Requires Python 3 and NumPy."""
import numpy as np


def check_core(k):
    """Enumerate unsigned Pauli labels in blocks of 64 shifts."""
    n = 2*k - 5
    size = 1 << n
    width = k - 3
    mask = (1 << width) - 1
    x = np.arange(size)
    u, v, high = x & mask, (x >> width) & mask, x >> (2*width)
    f = (((4*u + 1)*(4*v + 1) + (high << (k-1))) >> k) & 1
    signs = (1 - 2*f).astype(np.int32)

    # Each expectation has absolute value |W| / 2^n. Ignore zeros.
    histogram = np.zeros(n+1, dtype=np.int64)
    moment = 0
    for start in range(0, size, 64):
        w = signs[:, None] * signs[x[:, None] ^ x[None, start:start+64]]
        for _ in range(n):
            left, right = np.split(w, 2, axis=0)
            w = np.stack((left+right, left-right), axis=1).reshape(size, -1)
        freq = np.bincount(np.abs(w.ravel()), minlength=size+1)
        for j in range(n+1):
            histogram[n-j] += freq[1 << j::2 << j].sum()
        # Promote to Python integers before taking fourth powers.
        moment += sum(int(freq[i])*int(i)**4 for i in np.flatnonzero(freq))

    d = int(np.flatnonzero(histogram)[-1])
    count = int(histogram[d])
    valuation = (moment & -moment).bit_length() - 1 - 4*(n-d)
    odd_cubes, remainder = divmod((1 << (5*n)) - moment, 1 << (n+1))
    flats, extra = divmod(odd_cubes, 1344)
    if remainder or extra or flats % 128 != 64:
        raise ArithmeticError(f"Flat-count check failed for k={k}")
    if (d, count, valuation) != (2*k-8, size*size//4, n+1):
        raise ArithmeticError(f"Pauli check failed for k={k}")
    print(k, n, d, count, valuation, flats % 128)


if __name__ == "__main__":
    print("k n d L_d scaled_valuation flats_mod_128")
    for column in range(6, 10):
        check_core(column)
