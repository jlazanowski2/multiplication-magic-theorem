# Exact 2-Rényi Stabilizer Entropy Laws for Binary Addition and Multiplication

Justin Lazanowski · Preprint · December 2026 · Version 1.0.0

[Read the paper](paper/multiplication_quantum_magic_law.pdf) · [LaTeX source](paper/multiplication_quantum_magic_law.tex) · [Lean proof guide](lean/README.md) · [Numerical checks](scripts/VERIFICATION_MANIFEST.md)

## What the paper shows

Take a uniform quantum superposition of input pairs. Change the sign of each pair for which one chosen bit of an arithmetic result is 1. The paper studies a quantity called the **normalized Pauli fourth moment** of the resulting state. Its negative base-two logarithm is the order-two stabilizer Rényi entropy, a measure of quantum magic.

For two odd $b$-bit inputs, number the product bits from zero. For every $b \geq k \geq 6$, the fourth moment for bit $k$ is

$$2^{-M_2}=\frac{D_k}{2^{8k-33}}, \qquad D_k\text{ odd and independent of }b.$$

At bit 6 the fraction is $3179/32768$. The denominator in lowest terms grows by exactly 256 each time the bit index increases by one. The numerator also changes, so the denominator law alone leaves the entropy growth rate open.

The paper also gives an exact formula for addition carry and comparison, and two closed forms for special families of multiplication bits.

## What has been checked

| Result | Where to check it |
| --- | --- |
| Central integer identities and the exact power of two in the multiplication law | Table 1 in the paper specifies the formalization. The [Lean project](lean/) contains the proofs. |
| Affine-subspace count, Pauli multiplicities and the circuit bound | Section 5 of the paper gives mathematical proofs. The short Python check below tests the counts at four sizes. |
| Finite examples and comparisons | The [numerical verification guide](scripts/VERIFICATION_MANIFEST.md) maps the tables to the scripts and [archived results](scripts/exact_gpu_table.txt). |

The circuit result concerns **exact unitary Clifford+T preparation of this phase state**. It requires at least $4k-15$ T or inverse T gates with clean stabilizer auxiliaries. This bound leaves approximate and measurement-assisted preparation open.

The manuscript describes the use of AI tools in the research and drafting process. This release is a preprint. Independent review is welcome.

## Reproduce the checks

Run these commands from the directory containing this README. The Python checks use Python 3.11 and NumPy. The first command checks $k=6,7,8,9$. The second runs the default CPU suite.

```shell
python scripts/pauli_denominators.py
python scripts/gpu_exact_pauli4.py --mode cpu
```

For the formal proofs, install Lean 4.36.0 and Lake. Once the toolchain is installed the project builds offline without Mathlib.

```shell
cd lean
lake build
lake env lean MultiplicationMagic/AxiomAudit.lean
```

## Citation and reuse

Justin Lazanowski (2026). *Exact 2-Rényi Stabilizer Entropy Laws for Binary Addition and Multiplication*. Preprint, version 1.0.0. https://doi.org/10.5281/zenodo.25422591

If you use this work, a citation to the archived preprint or a link to your application in a repository issue would help the author follow subsequent work.

The [MIT license](LICENSE) applies to the Lean formalization and Python code. See the publication record for the terms covering the manuscript, its LaTeX source, documentation and numerical tables.
