# Reproducing the numerical tables

Run commands from the directory containing the top-level README, using 64-bit Python with NumPy. Leave Python assertions enabled. The CPU code uses arbitrary-precision Python integers and split accumulation for the larger moments. The archived [exact table](exact_gpu_table.txt) records the original run, including the backend for each row. Machine-dependent timings will differ.

## Start with the short checks

```shell
python scripts/pauli_denominators.py
python scripts/gpu_exact_pauli4.py --mode cpu
```

The first command checks the Pauli denominator exponent, multiplicity, scaled valuation and flat-count residue in Section 5 of the paper. Expected output follows.

```text
k n d L_d scaled_valuation flats_mod_128
6 7 4 4096 8 64
7 9 6 16384 10 64
8 11 8 1048576 12 64
9 13 10 16777216 14 64
```

The second command runs the standard CPU checks, generally through 13 qubits, plus additional fixed checks. It includes the offset-two coefficient calculation and the nonzero-shift certificate for the 17-qubit odd multiplication core. Computing that certificate is faster than recomputing the entire 17-qubit moment.

## Match the paper to the archive

The preprint's Table 1 identifies the proof method for each claim. Table 2 summarizes reductions and dimensions. For the numerical tables, match the size and family to the following sections of the archived output.

| Preprint | Archived section | What to compare |
| --- | --- | --- |
| Table 3 | 1 and 3 | Addition carries, reduced carries and transition columns. The unreduced eighth carry follows by multiplying the reduced moment by 32. |
| Table 4 | 2 and 7 | Odd multiplication for columns 4 through 11. Section 7 checks the nonzero-shift maximum for column 11. |
| Table 5 | 4 | All-operand product columns 2 through 9. |
| Table 6 | 5 and 6 | Congruence-restricted cores and the offset-two closed form. |
| Proposition 3.3 | 6 | The five coefficients from the spectral projectors and exact evaluations for m = 2 through 6. |
| Comparison with random functions | 8 | Seed 20261211, 12 functions of each type at each of 7, 9 and 11 qubits. |

## Extended CPU checks

```shell
python scripts/gpu_exact_pauli4.py --mode cpu --max-cpu-qubits 16
python scripts/gpu_exact_pauli4.py --mode cpu --max-cpu-qubits 17
```

The second command includes the first range. These runs can take hours. The GPU labels in the archive describe that particular run. Separate CPU checks can be compared to the same integer columns.

| Table | Extra rows | Exact checks |
| --- | --- | --- |
| 3 | Transition m = 7 and 8 | Compare the moments at 15 and 17 qubits with Section 3 and the exact formula. |
| 4 | k = 10 and 11 | The integer moments are 494561110652685910016 and 317979064839420199829504. |
| 5 | k = 7 and 8 | The integer moments are 8435230009584517120 and 5718379651148088868864. |
| 6 | 14-qubit rows (m,k) = (3,10), (4,11), (5,12) | The odd factors are 2609268881, 214255931 and 20150015. |
| 6 | 16-qubit rows (3,11), (4,12), (5,13) | The odd factors are 833809153585, 33832713401 and 3179663447. |
| 6 | (6,14) at offset two | The reduced 15-qubit check in Section 6 gives the odd factor 315519863. |

For Table 4 at k = 11, a direct signed 64-bit sum can wrap at zero shift. The script uses a split accumulator. Section 7 bounds every nonzero shift by 5848515595875647488 in the scaled fourth-power sum.

### Three additional reduced rows in Table 6

The main CPU loop uses the unreduced width, so even the 17-qubit command skips the three 18-qubit rows. To reproduce the corresponding reduced 17-qubit checks, run the following Python code from the project root. It uses functions in the supplied script. This is an additional long calculation.

```python
from scripts.gpu_exact_pauli4 import cpu_exact_pauli4, truth_2powm_red

expected_full = {
    (3, 12): 9105928702582356302626816,
    (4, 13): 11903032307816392887894016,
    (5, 14): 17745565455414293130379264,
}
for (m, k), full in expected_full.items():
    bits, width = truth_2powm_red(m, k)
    reduced, _ = cpu_exact_pauli4(bits, width)
    assert width == 17 and 32 * reduced == full
    print(m, k, reduced)
```

The factor 32 comes from the one-qubit reduction. Compare with the three lines marked `GPU(18=17)` in Section 5 of the archive.

## Full GPU table

On a compatible NVIDIA system with the CUDA driver and NVRTC available, run the following command. It writes a separate file so you can compare it with the archive.

```shell
python scripts/gpu_exact_pauli4.py --mode gpu --out reproduced_gpu_table.txt
```

The all-operand row at k = 9 (18 qubits) and the reduced (m,k) = (6,16) row (19 qubits) rely on the GPU run. The commands above do not supply a separate CPU check of those two rows. Numerical checks support the examples. The universal integer identities are proved in the [Lean project](../lean/README.md).
