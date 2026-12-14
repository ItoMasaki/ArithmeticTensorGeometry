# What the Lean proof checks

Run `bash lean/check.sh` from the repository root with Lean and Lake 4.19.0 on PATH.
The script uses mathlib v4.19.0 at the pinned revision, downloading the needed
precompiled dependencies into a separate checkout. Set `MATHLIB_DIR` to reuse
an existing checkout at that revision. No generated proof objects are committed.

## The statement

Fix a nonzero tensor on a finite planar placement. Let a label of size
$q>0$ on a nonempty subset $I$ denote the shared diagonal $D_I(q)$,
with one-dimensional factors outside $I$. If local matrices witness
$D_I(q)\le T\le D_J(r)$, then

$$
\Delta(I)\log_2 q \le \mathcal P_2(T) \le \Delta(J)\log_2 r.
$$

Here $X\le Y$ means a product of local linear maps sends $Y$ to $X$.
The Lean predicate `Sends` takes the **source** first.
[LocalMaps.lean](LocalMaps.lean) defines these maps by finite sums over sparse
tensor entries and proves the CP and scaled selection identities.
[Bounds.lean](Bounds.lean) includes the one-dimensional spectator axes in
both directions and connects the witnesses to spectral values.

- `upper_witness` and `lower_witness` turn coefficient checks into restrictions.
- `sandwich` proves the inequalities for the real supremum of a nonempty
  family. It derives boundedness from reconstruction.
- `prefix_sound` and `search_sound` prove that intersecting verified intervals
  preserves validity after any finite number of steps.
- `exact_when_closed` uses equality of the endpoints to identify the value.

## Assumptions and scope

The inputs include a nonempty family of functionals, restriction monotonicity
and the diagonal normalization from
[Arithmetic tensor geometry, Theorem on planar spectral functionals](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex)
(`thm:geometric-cost`). The real-valued family can be extended by zero at the
zero tensor for the monotonicity argument. The zero tensor itself is handled
separately by the library using the paper's negative-infinity convention.
For the paper's application, take the family of all compatible systems and
supply the half-perimeter function for Δ.

The proof does not construct those systems, prove the geometric normalization,
verify Python or SymPy, or assert that the search always closes the gap.
The checker prints the axiom dependencies of the key theorems.

## Worked certificate

[Parity.lean](Parity.lean) checks the two concrete triples of local matrices
for the even-parity tensor in [the Python example](../examples/search_bounds.py).
For the unnormalized Hadamard matrix $H$, the lower maps are
$(H/4,H,H)$ and the upper maps are $(2H,H/2,H/2)$. The proof checks
all eight coefficients of each image. Given $\Delta(\{0,1,2\})=3/2$
and the family assumptions above, `ATG.Parity.exact_value` yields $3/2$.

## PyTorch refinement and replay

[Refinement.lean](Refinement.lean) accepts proposed matrices without assuming
anything about their origin. An accepted trial must satisfy the full coefficient
identities and strictly improve its endpoint. The theorems `reject`, `nested`,
`sound` and `exact_value` show that failed checks leave the certificate intact,
the interval cannot widen, the spectral value stays inside it, and matching
endpoints determine that value. These results apply after conversion to exact
scalars. They make no convergence or numerical stability assumption about Adam.

[Optimized.lean](Optimized.lean) spells out both matrix triples for the input
`01111111`. [BinaryData.lean](BinaryData.lean) records the 86 additional exact
cases in the binary benchmark. Each row stores an input byte (most significant
bit first, from entry 000 through 111) and six matrices in axis order, lower
first. A matrix has four row-major integer numerators and a positive common
denominator. [BinaryCheck.lean](BinaryCheck.lean) clears denominators and
checks every output coefficient in both directions. The kernel evaluates
`replay` using `decide +kernel`, checking the count, strict ordering of the
input bytes and all 1,376 coefficient identities. For any recorded case,
`all_exact` proves the value $3/2$ over a characteristic-zero field given
the family above and the unit triangle half-perimeter. The selection of the
86 cases by the Python benchmark is an empirical result.

To compare a new run with the committed snapshot without overwriting it, run
the following from the repository root with PyTorch and Lean installed.

```bash
tmp=$(mktemp -d)
mkdir "$tmp/lean"
cp lean/*.lean lean/check.sh lean/lean-toolchain "$tmp/lean/"
python examples/benchmark_binary.py --write-lean "$tmp/lean/BinaryData.lean"
diff -q lean/BinaryData.lean "$tmp/lean/BinaryData.lean"
bash "$tmp/lean/check.sh"
```

A different optimizer run can discover different exact maps. A successful
Lean check certifies the cases in the file being checked, independently of
the numerical residuals. The committed snapshot can be checked without
Python or PyTorch using `bash lean/check.sh`.
