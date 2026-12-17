# What the Lean proof checks

Run `bash lean/check.sh` from the repository root with Lean and Lake 4.19.0 on PATH.
The script uses mathlib v4.19.0 at the pinned revision, downloading the needed
precompiled dependencies into a separate checkout. Set `MATHLIB_DIR` to reuse
an existing checkout at that revision. No generated proof objects are committed.
With `make` available, the checker compiles two independent modules at a
time by default. Set `ATG_LEAN_JOBS=1` for serial compilation or choose
a larger positive integer on machines with enough memory. Each run
starts in an empty output directory and audits all registered modules.

## Basic theorems

[Restriction.lean](Restriction.lean) identifies a sparse contraction with the
full finite sum over all keys. This gives independence from the choice of sparse
presentation, composition of local maps, reflexivity and transitivity of
`Sends`, and invariance of the spectral value under mutual restrictions.

[Normalization.lean](Normalization.lean) constructs dimension truncations on
a fixed nonempty support $I$. The v0.5 theorems use a `BitFamily` with three
properties for each member $H$.

- Local linear maps cannot increase $H$.
- $H(D_I(2))=\Delta(I)$.
- $H(D_I(q^k))=kH(D_I(q))$ for every positive $q$ and natural $k$.

For $m=\lfloor k\log_2 q\rfloor$, one can truncate from $2^{m+1}$ to $q^k$
and then to $2^m$. The difference between the two bounding prices is one
bit on the support. The Archimedean property eliminates that slack as $k$
increases. `BitFamily.diagonal` derives the logarithmic formula for all label
sizes. `BitFamily.toFamily` supplies the interface used by the earlier theorems.

## Every nonzero binary tensor on the unit triangle

[Geometry.lean](Geometry.lean) computes distances from the three coordinates
and proves the pair and triple prices for a shared bit. The input byte uses
row-major order, with entry 000 as its most significant bit.
[Census.lean](Census.lean) combines the original 86 certificates with
[169 additional rows](IntervalData.lean) from the baseline search. Those
rows allow different supports and different sizes at the two endpoints.
[IntervalCheck.lean](IntervalCheck.lean) handles dimensions of one at spectator
sites and checks every coefficient by clearing denominators.

- `coverage` and `represented` check the 255 entries and membership of every
  input byte from 1 through 255. `totals` counts the five types of results.
- `certified` and `exact_value` apply the proofs to any nonempty `BitFamily`
  over a characteristic-zero field with the specified geometry. The three
  exact values 0, 1 and 3/2 occur 27, 54 and 122 times. The other 52 rows
  have lower bound 1 and upper label size 3 (40 cases) or 4 (12 cases).
- `reject_rescaled` checks 510 negative controls. Scaling one matrix on
  either side by 1/2 causes rejection in every case.

Run `python examples/verify_binary.py` to recompute all baseline results and
compare the 169 rows to the committed file. The previous 86 input identifiers
are read from BinaryData.lean and checked to have open baseline intervals.
To regenerate the second file use
`python examples/verify_binary.py --write-lean lean/IntervalData.lean`.
Keep the two sets synchronized when replacing a benchmark run.

## Replaying another tensor

Run `python examples/export_lean.py > W.lean` and
`bash lean/check.sh W.lean`. Additional generated modules may be supplied
as separate arguments. Only run Lean files from trusted sources.

The Python function `lean_certificate(tensor, points, bounds)` emits typed
sparse coordinates, diagonal labels and both lists of matrices. It first
checks the original placement and both bounds. [Replay.lean](Replay.lean)
proves that the finite enumeration reaches every output key, including
zeros. [Scalars.lean](Scalars.lean) proves that pair arithmetic on rational
coefficients commutes with evaluation in a characteristic-zero field.
For Gaussian rationals the theorem takes an element $z$ satisfying $z^2=-1$.
The real rational case uses $z=0$ with zero imaginary coefficients.

The generated theorem `replay` recomputes both identities using
`decide +kernel`. The theorem `bounds` applies to every compatible geometry,
so the user-supplied coordinates are not embedded. A common diagonal label,
or size one on both sides, also gives `exact_value`. Python's evaluation of
arbitrary convex hulls is outside this proof. The default 256-entry export
limit can be changed, but Lean evaluation can be expensive even below it.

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

The earlier theorems use a nonempty family of functionals, restriction monotonicity
and the diagonal normalization from
[Arithmetic tensor geometry, Theorem on planar spectral functionals](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex)
(`thm:geometric-cost`). The real-valued family can be extended by zero at the
zero tensor for the monotonicity argument. The zero tensor itself is handled
separately by the library using the paper's negative-infinity convention.
For the paper's application, take the family of all compatible systems and
supply the half-perimeter function for Δ.

The proof does not construct those systems, derive the shared-bit law,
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

## Two errors (v0.6)

For the real flattening, write A = 2^b Z and H = G / 2^q with both matrices
integral. The following results formalize the matrix estimate in
`thm:robust-cut-rank` of the [preprint](https://github.com/openai/math/tree/main/preprints/Arithmetic-tensor-geometry-December-11-2026).

- [Dyadic](Dyadic.lean) extracts a full-rank minor and uses multilinearity
  to prove divisibility by M^(s − rank A) for the determinant of an
  s-by-s matrix A + M H. Here M = 2^(b+q).
- [Frobenius](Frobenius.lean) bounds rank loss at the identity and bounds
  the log determinant by the squared Frobenius norm via the Gram spectrum.
- [RobustRank](RobustRank.lean) combines the estimates. The only structural
  hypothesis on Y in `robust_cut_rank` is a `Blocks` witness. The averaging
  argument allows unused rows and columns and blocks sharing a row or column.
- [ErrorReplay](ErrorReplay.lean) checks the full relative error and passes
  a single sufficiently accurate block to `selected_bound`. The exporter
  also checks its identity entries. The proof applies directly to the
  displayed matrices, independently of how Python found the block.
  When possible, `integral_bound` certifies k < rank using a rational
  enclosure of the square root and log₂(1+x) ≤ 2x for x ≥ 0.
- [ErrorSpectrum](ErrorSpectrum.lean) proves the entropy cap including
  zero weights. The spectral and wire consequences are conditional on their
  displayed inequalities. The modular hyperedge theorem itself is open
  in this formalization.

Run `python examples/export_error.py > DyadicCase.lean` followed by
`bash lean/check.sh DyadicCase.lean`. Each export is a standalone module.

## Modular inequality (v0.6.1)

The reference is the [two-error proof](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L1953-L2190).
There are two separate routes in namespace `ATG.Modular`.

### Direct two-site estimate

[TwoSite.lean](TwoSite.lean) proves `two_site` for the explicit functional
D log₂(rank). The only tensor input is the real matrix theorem of v0.6
with its block and grid hypotheses. Positivity of θ forces ε < 1/3.
Bounding the log penalty plus ε² by α gives rank ≥ θr. Taking logs
gives a deficit at most −θ log₂ θ after weighting by θ, per unit distance.
This is at most the ternary entropy. No transfer or flux hypothesis occurs.
Identification with the supremum over the whole flat is outside this result.

`theta_pos_iff` checks the strict threshold (1+3ε)^(b+q) < 2^q.
`integral_case` specializes to b = ε = 0 with arbitrary grid error.
The generated example uses the same verified rank bound as the general
proof. It checks the threshold at ε² = 1/512 and takes D = 1.

### General conditional estimate

1. [Modular.lean](Modular.lean) bounds the product of two binomial
   coefficients M by testing against any positive probability triple
   (t,a,b) summing to one. M t^z a^l b^g ≤ 1 gives a linear bound on
   log₂ M. Summing at a common cutoff avoids a separate Jensen step.
   The count caps imply tL ≤ aZ and tG ≤ bZ for aggregate counts.
   Thus the comparison in `BoxComparison` gives a bound with additive
   slack. Continuity of x log x sends the slack and cutoff offsets to
   zero from above, even at zero weights. `spectral_from_box` connects
   the result to the previous spectral estimate.
2. [Probes.lean](Probes.lean) proves that two copies of the selector
   probes suffice by bounding the bit count by twice the volume.
   `remove_probes` uses a quarter of the requested slack for each
   unit of loss. `modular_from_probes` takes `ProbeComparison` as an
   explicit premise. This states existence of a finite retained count
   profile and simultaneous imaged cost bounds reaching the flux budget
   for every strict cutoff and positive slack.
3. [Truncation.lean](Truncation.lean) separately proves exponential
   decay of the scalar binomial tail and a common ceiling exponent
   for a signed sum after clearing denominators. These estimates do
   not establish the finite comparison. The signed permutation expectation and lattice
   boundary code are treated in v0.6.2. Conditional flux and probe
   transfer results appear in v0.6.3 and v0.6.4.

The script compiles all four modules and prints axiom dependencies.
An axiom audit does not remove explicit hypotheses from a theorem.

## Signed draws and boundary codes (v0.6.2)

These results address the finite ingredients of the [box construction](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L1981-L2099).

### Randomized contraction

[SignedPermutation](SignedPermutation.lean) models a draw as an independent
permutation and sign table for each leg. For two different input words,
flipping one sign cancels their Gram entry. Swapping coordinates identifies
all diagonal means. The sum of those entries is the original squared
Frobenius norm. The proof of `gram_mean_both` applies to real rectangular
matrices with finite, nonempty input alphabets.

[Propagation](Propagation.lean) applies the Gram identity to each column
of an incoming matrix. [Network](Network.lean) uses a bijection to pack all
spectator coordinates into columns. A `Term` starts with a deterministic
vector and appends independent local draws. Its three kinds of node have
root mean square gains bounded by 1, ε and 1+ε. `Term.moment` inducts
over this construction, including arbitrary rewiring between stages.
`two_steps` illustrates the construction starting at an identity matrix.

[Discard](Discard.lean) proves a triangle inequality for finite RMS norms
and combines it with the binomial tail from v0.6.1. `network_discard`
uses the moment theorem for every supplied expansion term with at least
m small-error tiles. If m ≥ an and a > α, a single draw bounds all entries
of the discarded sum by the starting scale times exp(−(a−α)n log 2).
The terms can reuse the same draws. `discard_boundary` gives a threshold
on the side length for any requested exponential decay per boundary unit.

### Direction-independent boundary

[BoundarySweep](BoundarySweep.lean) solves parity checks recursively in
a strictly increasing level order over any additive commutative group.
[Lattice](Lattice.lean) constructs that order by counting check locations
of greater height. A port with no neighboring tile becomes an external
leg. The others are in bijection with tile and nonmaximizing-port pairs.

[Chambers](Chambers.lean) defines a single code by tile equalities and
permuted parity equations. Internal coordinates are tile symbols, so the
port permutations can incorporate the inverse tile relabeling. Each
strict maximizing direction gives an equivalence `chamber` from the
same boundary support to the incoming words. The sign may depend on
the entire configuration. For M checks, N tiles and h ports, the support
has size |A|^((M−N)(h−1)) for a finite alphabet A. `joint_count` multiplies
these sizes over independent labels. [Directional](Directional.lean)
computes the directional sum and its finite centered weighted average.

The finite sum is only one part of the flux argument. See v0.6.3 for the measure
and conditional asymptotic lower bound, and v0.6.4 for the probe
theorem. Identifying the full tensor-network expansion with a family
of `Term` witnesses is still required.

### Independent finite checks

The Python tests enumerate 3,072 signed input/output draws for a 2 by 6
matrix. For an eight-tile box with three ports, they freeze a seeded
relabeling for each modulus (2 and 3) and exhaust the inputs of each
independent degree layer. All six strict orders are compared with direct
parity enumeration, including the signs, across 46,824 layer sweeps.

## Boundary flux (v0.6.3)

The reference is the [boundary flux lemma and proof](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L1606-L1849).
Use `bash lean/check.sh` for the Lean modules and
`python -m unittest discover -s tests -p test_flux.py -v` for independent
planar tests. The Python tests require the installed package.

### Geometry and limits

[ContinuousFlux](ContinuousFlux.lean) integrates the directional identity
for arbitrary centered measures with integrable projections. This covers
one or many independent labels. The choice of maximizing input only
needs to maximize almost everywhere. The resulting integral is expressed
in terms of the supplied measure. The Gaussian normalization identifying
this with the paper's width is outside the proof.

[FluxCapacity](FluxCapacity.lean) derives the common bit count from
bijective support projections. It proves that grouping legs by terminal
and chamber membership preserves the directional sum and total bits.
[FluxPoles](FluxPoles.lean) constructs signed sums of normals with a
unique maximizer off the walls and a common dilation above the terminal
scores. [FluxLimit](FluxLimit.lean) compares the original projections
H v + x to the union with the outer readers at (H+1) v. The support
function increment stabilizes pointwise almost everywhere. Its absolute
value is bounded by the absolute peak plus the absolute terminal score,
independently of H. Dominated convergence gives the integral limit.

[BoundaryFlux](BoundaryFlux.lean) uses the constant capacity to identify
the limiting total increment with the pole width times that capacity
minus the original flux. For any δ > 0 a single H works for every vector
of nonnegative leg weights with absolute error at most δ times the total
bits. This ordering lets the boundary scale tend to infinity afterwards.

### Algebraic ingredients

- [FluxExterior](FluxExterior.lean) proves the signed exterior
  anticommutator and the adjacent-degree binomial ratio bounds.
- [FluxInterpolation](FluxInterpolation.lean) proves the finite
  endpoint selection and overhead estimates for a joint probability law.
- [FluxCopy](FluxCopy.lean) proves that the three integer tests enforce
  copying and return a free diagonal on consistent inputs.
  [FluxVandermonde](FluxVandermonde.lean) factors each bounded integer
  zero test into a sum of products using an inverse Vandermonde matrix.
- [FluxDecode](FluxDecode.lean) decodes a signed support to an exact
  diagonal. The integer map preserves divisibility and denominator
  clearing, and amplifies the maximum error by at most the ambient
  input cardinality. The final lemma applies it to the lattice code.

### What remains conditional

The main statement `ATG.Flux.Geometry.boundary_flux_of_projection`
proves that the positive part of the flux deficit is little-o of the
scale, including for a growing subsequence. Its `Preparation` argument
requires an adjusted midpoint budget, a copying budget, and a converse
for high-precision outer diagonals. [FluxAssembly](FluxAssembly.lean)
reduces copying to one leg group at a time using actual width differences.
Its `modular_from_boxes` also requires a family of boxes with a mesh lower
estimate and retained-profile upper estimate for every cutoff and slack.
These structures expose assumptions. The existence of all these data
for an arbitrary approximant is open here. The algebraic lemmas do not
yet construct the iterated spectral preparations, or establish the
high-precision diagonal theorem from existence of a modular flat.

### Independent two-terminal result

[FluxRank](FluxRank.lean) uses the explicit real matrix cost D log₂ rank.
For the order-r identity and grid error of modulus 2^q with q ≥ 2,
`finite_rank_flux` bounds the positive deficit by 2D log₂(2+b)
when the squared residual is at most r/16 and 2^b clears denominators.
`line_flux` makes this loss sublinear under log r = O(N),
log(2+b) = o(N) and entrywise errors eventually bounded by exp(−cN)
for every c > 0. No preparation premise is needed. The separate
`no_grid` theorem gives full real rank at error at most 1/(2r).

## Spectral spaces and testing upper bounds by wires (v0.6.4)

The target is [the auxiliary-wire lemma and its simultaneous form](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L1912-L1951).
The Lean namespace is `ATG.Wire`. The source space `E` may be an entire
Euclidean space. A tensor identifier `T` includes its placement and refers
to a nonzero tensor. An omitted zero summand needs no test. The finite
family of bounds can be empty.

### Statements and assumptions

- [WireSpace](WireSpace.lean) defines a chart for a commutative semiring
  with a restriction relation and rank comparisons. Its nonzero elements
  are closed under sums and products. The function on placed identifiers
  is shared across charts. `Atlas.cover` requires every rule visible on
  a finite domain to come from a supported chart or a local compatibility
  rule. This allows explicit constraints for insertion of trivial factors.
- `Atlas.simultaneous` chooses the finite extension and one natural
  multiplicity before quantifying over the target pseudometric space,
  nonexpansive map and evaluation. `Pullback` requires exact binary wire
  lengths in the image, local spectral laws, nonnegativity and gathering
  to any marked point. [WireTransport](WireTransport.lean) derives the
  last two requirements from positivity rules and transport of grouped
  legs to a single point where the value is zero.
- [WireProduct](WireProduct.lean) interprets the sum of lengths as the
  value of a nonzero product of binary wires in any supported chart
  representing those wires. Each ordered pair occurs m times. The
  diagonal terms vanish and both orientations count, so each unordered
  pair of distinct points occurs 2m times.
- [WireOptimum](WireOptimum.lean) proves compactness under the gathering
  and nonnegativity assumptions on global flats. For a nonempty flat
  family the supremum is attained. `Atlas.optimum_iff_tests` characterizes
  an upper bound on this supremum by the tests with every positive slack.
  For necessity in the reverse direction one tests the inclusion into E.
  The one-sided transfer from a pointwise bound does not require attainment.

### Why finite wires suffice

[WireScale](WireScale.lean) and [SpectralRules](SpectralRules.lean)
express the scaled logarithms of monotone semiring homomorphisms by
closed relations. At positive scale the exponential satisfies the direct
sum law. At zero scale the rank bound and nonnegativity force vanishing.
[WireMetric](WireMetric.lean) proves unique extension of each transported
evaluation to the completion. `complete_spectral` in WireTransport extends
the evaluations jointly for a fixed finite set of slots, preserving all
specified charts, extra closed rules and wire lengths by density.

The proof of transfer uses a compact product indexed by all placed
identifiers. It bypasses the pointed ultralimit in the paper. For a
chosen origin each coordinate fits in the closed interval from zero
to its gathering budget. [WireTransfer](WireTransfer.lean) fills unused
coordinates with zero and proves this leaves the local tests unchanged.
For any finite set U the penalty in [WireCost](WireCost.lean) is

$$
L_U(h)=\sum_{x,y\in U}\bigl(d(x,y)-h(\mathrm{wire}(x,y))\bigr).
$$

A failure for every finite extension and multiplicity would give a
family of closed bad sets with the finite intersection property. For
a finite subfamily take the union of its sites and the largest
multiplicity. [WireCompact](WireCompact.lean) then obtains one global
evaluation satisfying every local rule and violating the bound with
slack for every multiplicity. Each loss must vanish. Thus every pair
retains its distance, contradicting the bound on flats. The proof gives
existence, with no computable bound on the number of sites or wires.

### Connection to the modular inequality

[WireBoxes](WireBoxes.lean) takes a common probe P for Z, L, G and the
selector J. It uses P once for the summand and twice for the selector.
The image evaluation can vary across centers and scales. The local
multinomial selector costs at most two bits per tile. Summation yields
the earlier `Flux.Upper` estimate with the probe losses eliminated.
`Atlas.modular_from_optima` uses the attained flat optima and the positive
parts of the two excess costs. The selector still needs a flat upper
bound. The assembly hypothesis supplies a box for every choice of
probes with a mesh estimate, the boundary preparations and an upper
bound using raw retained costs. The comparison of each of the four
imaged values with its flat bound is now a conclusion.

Constructing this atlas and all the assembly data for arbitrary tensors
over a field remains open here. The complete geodesic spectral extension,
pointed ultralimit and curvature theorems of the paper are outside this proof.

### Examples

[WireExample](WireExample.lean) instantiates the rank semiring of
two-terminal diagonal labels at unit distance. It constructs the flat,
proves uniqueness and gathering, and shows that rank four passes the
tests exactly for bounds at least two. [The Python tests](../tests/test_wires.py)
enumerate 1,127 maps using two finite model scores. They illustrate why
extra sites and multiple copies may be needed. The tree score carries
no assertion of spectral realizability.

## Which hypotheses can be discharged (v0.6.4.post1)

The [boundary flux lemma](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L1606-L1623)
and [shared-label theorem](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L1877-L1909)
in the paper assume the existence of a modular spectral flat.
The earlier Lean interfaces exposed additional assumptions related
to costs, spectra and assembly. The results below distinguish these.

### Spectrum and tests

[FlatLocal](FlatLocal.lean) imposes exactly the same local conditions on
the limiting evaluations as on the finite images. The family is compact.
The following are equivalent for a source with a specified origin.

- A global admissible flat exists.
- On each finite set some image realizes all distances exactly.
- On each finite set, for every positive tolerance, some image realizes
  all distances up to that tolerance.

The finite witnesses need no consistency. One can extend unused entries
by zero and apply compactness to the closed constraints. Every nonempty
family attains its optimum. In the empty case the extended-real
supremum is minus infinity and a finite obstruction exists.
`Atlas.extended_iff_tests` needs neither a nonemptiness premise nor
a separate gathering estimate. This uses the admissible family. On
the original family, `extended_agree` records exactly when the two
suprema coincide under the stated sufficient hypotheses.

[FlatGather](FlatGather.lean) prices a label of dimension d by comparing
its powers against binary wires in both directions. [StarRestriction](StarRestriction.lean)
realizes every tensor by a restriction of a star over any field.
It supplies the actual local maps and proves the coefficient identity.
`Presentation` still specifies how the concrete objects map into the
abstract semiring, including compatibility with products and restrictions.

[FlatClosure](FlatClosure.lean) proves compactness for represented charts
and a dichotomy between an attained maximum and a finite obstruction.
It also proves that a successful family of box constructions forces
existence of an admissible flat. If the family were empty, the comparison
could be applied with a unit deficit and zero correction costs, contrary
to positive theta. `modular_of_boxes` obtains all four optima from the
box input. `modular_represented` converts the result to the original
family for represented charts. The selector coefficient is its actual
optimum. Identifying it with the width of an arbitrary Euclidean support
is a separate geometric step.

[FlatObstructions](FlatObstructions.lean) checks countermodels to
dropping premises from the older abstract interfaces. For example, an
unrestricted extra coordinate can make the family noncompact. Even if
its value is bounded by one, image gathering can force it to zero while
the original flat optimum is one. A two-terminal diagonal of dimension
2^n has flux n, so a free budget of zero cannot satisfy the old boundary
claim. These examples concern the abstract data types only.

### Direct proofs for two terminals

[MatrixSpectrum](MatrixSpectrum.lean) works over any field. Local
restriction of a finite matrix is equivalent to the rank comparison.
Rank defines a normalized spectral point, and every such point agrees
with it on each matrix. [RankBridge](RankBridge.lean) computes the
supremum over those points on nonzero matrices, relates it to the
diagonal chart and proves the following applications over the reals.

- [Radix](Radix.lean) works with an arbitrary natural base D at least
  two, denominator exponent b and grid exponent q at least one.
  [SharedBlocks](SharedBlocks.lean) constructs the disjoint identity
  blocks and their total energy for arbitrary embeddings of the
  shared and private label words into the two terminals. This permits
  unused positions. `Shared.spectral_modular` and `spectral_ordinary`
  prove the loss bound with only the entropy term. These proofs also
  establish nonvanishing of the approximant.
- [FluxFiber](FluxFiber.lean) extracts a signed identity minor from
  a boundary support with two bijective readings. Fix the second
  terminal's first reading and take a largest fiber of the first
  terminal's opposite reading. Every nonzero mixed entry would make
  the two selected words equal by the two bijections.
  [FluxReadings](FluxReadings.lean) computes the flux from actual leg
  dimensions and coordinates. No factorization of the code into
  independent labels is needed.
- [FluxMinor](FluxMinor.lean), [FluxCodes](FluxCodes.lean) and
  [FluxTerminals](FluxTerminals.lean) bound this flux by the price
  of the approximation. For r support words the finite entrywise
  thresholds are 1/(2r) in the ordinary case and 1/(4r) with a grid
  error. The grid penalty at distance δ is δ log₂(4(2+b)).
  `Code.uniform_ordinary` and `Code.uniform_grid` pass to the high
  precision limit. Both use the spectral upper bound on the given
  approximant directly, with no preparation or box input.

### Additional legs and open cases

[SignSlice](SignSlice.lean) proves conservation of mean squared
Frobenius error under independent signed covectors on extra legs.
[SliceLocal](SliceLocal.lean) implements the contraction with certified
local linear maps. In [SliceBound](SliceBound.lean) the ideal extra
word is a function of the first terminal. Consequently the first
terminal can remove the induced sign exactly. The chosen contraction
preserves the integer grid and controls the norm. The two conclusions
give a concrete restriction of the approximant and a spectral lower
bound on the resulting matrix. They do not identify its price with
the price of a general tensor at the original positions.

The general many-terminal geometric argument still requires the
construction of `System.BoxInput` from raw approximation hypotheses,
including the boundary comparison at high precision. The ordinary tensor semiring is now available in v0.6.7. The
selector width identity is still outstanding. No claim here establishes
existence of a modular k-flat for every k.

[Exact regression tests](../tests/test_flux_codes.py) exhaust the
4,096 signed codes for two specified binary readings, test unequal
fibers, and exercise the grid penalty on 32 rank-loss examples.
A separate four-site fixture checks all 16 sign assignments.

## Modular comparison and the high-precision diagonal bound (v0.6.5)

The reference is the December 11 [preprint source](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex).
The following results use the coordinate convention of lines 855–913.

### Modular preorder on based dyadic tensors

[ModOrder](ModOrder.lean) allows heterogeneous finite types on the same
sites. In `run` the same copy label occurs at every site. In `power` each
site stores a word of length $n$. A rational is of height at most $a$ if
its absolute value is at most $2^a$ and multiplying it by $2^a$ gives an
integer. A single height bound on a tensor is uniform in its entries.
[ModCopies](ModCopies.lean) proves `rel_iff_real`, so quantifying over
positive integer rates $r$ with $|J|^r\le 2^n$ gives exactly the original
quantifier over positive real copy exponents. The formulas extend to
smaller site sets. The paper uses at least two sites.

| Proof | Conclusion |
| --- | --- |
| [ModHeight](ModHeight.lean), [ModAccuracy](ModAccuracy.lean) | If a map has height $h$, at most $2^a$ copies and $2^b$ input coordinates, then $|\iota|h+b+a+d$ bits suffice for $d$ bits of output accuracy including both errors. |
| [ModCompose](ModCompose.lean), [ModTrans](ModTrans.lean) | Compose the actual arrays and split the copy exponent. Choose the inner precision after fixing the outer height. `Based` has a Lean `Preorder` instance. |
| [ModExact](ModExact.lean), [ModRounding](ModRounding.lean) | Tensor powers commute with the local restrictions. Exact one-copy rational restrictions between dyadic tensors imply modular comparison, including maps with odd denominators. |
| [ModProduct](ModProduct.lean), [ModZero](ModZero.lean) | Tensor product is monotone in both factors. A tensor lies below zero exactly when it is zero. |
| [ModPin](ModPin.lean), [ModTail](ModTail.lean) | With a unit target entry and a nonempty site set, witnesses on large multiples of a fixed positive stride suffice. The stride may depend on both rates. The extra supply words pay for deleting the excess length. |
| [ModReal](ModReal.lean), [ModSynthesis](ModSynthesis.lean) | Starting with real maps of at most exponential magnitude on block multiples, round them uniformly on a dyadic grid. One bit of slack absorbs the added error. `RealBlocks.rel` and `Rel.real_blocks` give the two directions under the indicated hypotheses. |

The remaining parts of the paper's semiring lemma include addition,
grouping, trivial-site extension and monotonicity for every bipartite
flattening. The modules do not construct a quotient semiring of all
rational tensors or a decision procedure for comparison.

### The general theorem and its hypotheses

[PrecisionBound](PrecisionBound.lean) follows lines 1372–1452. It proves
the ordinary and divisible conclusions as little-o bounds on the positive
part of the deficit, also for arbitrary size sequences tending to infinity.
For the lattice case this means

$$
\max\left(0,\sum_i\log_2(d_{m,i})\,w_i-c_m-\delta\log_2(2+h_m)\right)=o(n_m).
$$

The index set $I$ is fixed, finite and nonempty, all alphabet sizes are
positive integers and their total bit count is $O(n_m)$. The widths
$w_i$ and full-set width $\delta$ are strictly positive. For the paper
choose all supports of size at least two, combine labels on equal supports,
use size one for missing labels, and pin singleton labels. This input
normalization is external. The theorem takes the following mathematical
data explicitly.

- [PrecisionModel](PrecisionModel.lean) specifies `Flat`, a monotone
  evaluation with its formulas on the target and augmented supply,
  allowing both zero and positive scale. `Spectrum` supplies the ordinary
  point family, coordinate selection, and the binary-label and direct-sum
  evaluations. To apply this to the paper one must supply the actual full
  spectrum over the chosen field and derive the evaluation laws from the
  modular flat. The abstract point type alone does not assert completeness.
- [PrecisionNoise](PrecisionNoise.lean) handles entrywise errors in a
  characteristic-zero normed field. `ordinary` uses every positive
  exponential decay rate. `divisible` uses an even radix, the ceiling of
  the real accuracy exponent on the high term, and an integer clearing
  exponent for the low term. No size bound is imposed on the high term.
- `DiagonalLift` states the subsequence lemma specialized to
  these binary tensors. Its input has strict ordinary spectral comparison
  along a growing subsequence, all fixed error rates and, in the lattice
  case, the eventual inequality $\log_2(2+h_m)<b_m k$. The full lemma
  in the paper also treats other integral tensors and a non-strict
  limsup threshold.

The proof is by contradiction. [PrecisionLimit](PrecisionLimit.lean)
extracts a common convergent subsequence of normalized rates from a linear
deficit. [PrecisionBlock](PrecisionBlock.lean) rounds each positive
direction strictly down, including at integer boundaries.
[PrecisionGap](PrecisionGap.lean) chooses one fixed pair of exponent
vectors and enough selector bits. [PrecisionLabels](PrecisionLabels.lean)
constructs the coordinate embeddings and proves their action on powers.
[PrecisionSupply](PrecisionSupply.lean) builds the actual direct sum with
the shared selector, exhibits a unit entry, and bounds the cost at positive
scale. `Spectrum.strict` handles a different maximizing support at each
ordinary point. The cut of the approximant works simultaneously for all
points and all accuracy rates. After the assumed lifting step,
`Flat.compare` contradicts the strict gap. [PrecisionLoss](PrecisionLoss.lean)
turns this into the little-o statement and shows how to remove a sublinear
denominator charge.

### Progress inside the lifting step

[PrecisionLift](PrecisionLift.lean) proves `lift_iff_real_blocks`. This
isolates the remaining construction of real local maps on repeated
blocks from the spectral hypotheses on possibly sparse powers. The
conversion to dyadic maps and the passage from multiples to every large
power are proved. In v0.6.5 the construction from sparse powers remained open
in this formalization.

[PrecisionTruncate](PrecisionTruncate.lean) bounds the ordinary discarded
tail and counts retained terms. [PrecisionBranch](PrecisionBranch.lean)
bounds denominator loss and recursion depth when the processed positions
are fresh and numerous enough. [PrecisionDigit](PrecisionDigit.lean)
bounds small branches with signed radix exponents and absorbs the
low-denominator words of a large branch into a single radix multiple.
`large_digit` instantiates this split at the computed cutoff. Producing
all branches, proving their combined count and accumulated error budgets,
and assembling them into the required maps were separate steps at v0.6.5.

### A direct result without the lifting hypothesis

[PrecisionSlice](PrecisionSlice.lean) and
[PrecisionAsymptotic](PrecisionAsymptotic.lean) handle two distinguished
terminal legs and any number of additional legs determined by the first.
The finite estimates cover disjoint identity blocks. On an identity of
order $r$ the ordinary estimate gives full rank after a signed local
restriction when the squared error is below one. On the integer grid
a squared residual at most $r/16$ gives a loss of at most
$\delta\log_2(2+h)+2\delta$ in the restricted matrix price. The limiting
statements use exponential ambient growth, superexponential accuracy and,
for the grid corollary, a sublinear log denominator. The price is computed
from signed local reductions. Identifying it with a full geometric price
at arbitrary sites would require an additional argument.

[Exact Python tests](../tests/test_mod_order.py) exercise both error types,
negative controls, rational rounding, copy counts, separation at zero, and
the rank-one example in lines 1390–1398. Run them independently with
`python -m unittest discover -s tests -p 'test_mod_order.py' -v`.

## Diagonal lifting (v0.6.6)

The [subsequence lemma](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L1454-L1567)
takes approximations along an unbounded sequence and obtains modular
comparisons at every sufficiently large power. The Lean proposition
`ATG.Precision.DiagonalLift` uses the binary products and augmented supplies
needed by the diagonal lower bound. Here the block lengths tend to infinity
and can have arbitrary gaps. The following results have different premises.

### A full shared label, any finite number of sites

[Shared](LiftShared.lean) and [SharedSpectrum](LiftSharedSpectrum.lean)
use the matrix rank of one site against the remaining sites. There must
be at least two sites. Restricting to columns where the other sites
agree on the entire word gives an identity minor in each target power.
[MatrixNoise](LiftMatrixNoise.lean) controls its rank under either noise
model over the reals or complexes. [SharedProof](LiftSharedProof.lean)
uses this to force the integer dimension inequality $t \le x+k$ and
constructs a coordinate restriction of the augmented supply.

- `Shared.diagonal_over` proves `DiagonalLift` for that concrete spectrum.
  `Shared.diagonal_of_cut` applies to any family containing that rank test.
- `Shared.diagonal_boundary` allows $\limsup_m \log_2(2+h_m)/n_m \le k$,
  including $k=0$. The grid argument works for every integer radix at least two.
- [SharedBound](LiftSharedBound.lean) proves the finite estimate
  $d \le 4(2+h)\operatorname{rank}(A)$ at precision $4d\le 2^q$ for any
  positive alphabet size $d$. The ordinary estimate sets $h=0$.
  `Shared.rank_limit` yields a sublinear positive deficit for log rank at
  unit width, with a charge of zero for ordinary errors and $\log_2(2+h)$
  on a grid. Neither a flat evaluation nor spectral completeness is a premise.

### Several labels, each shared at every site

[Full](LiftFull.lean) represents target letters by a dependent product
and supply letters by a disjoint union together with a selector.
[FullSpectrum](LiftFullSpectrum.lean) evaluates the concrete one-site
flattening. [FullProof](LiftFullProof.lean) proves
`Full.diagonal_over` over both fields and for both error models, including
source alphabets whose sizes lie strictly between powers of two.
`Full.diagonal_of_cut` also works for any family containing this test.
[FullRates](LiftFullRates.lean) handles the non-strict limsup threshold
used by `Full.diagonal_boundary`.

[FullOrder](LiftFullOrder.lean) proves a converse for modular comparison.
Writing $T$ for the product of target alphabet sizes and $R$ for the
total supply size including the selector, every admissible test gives
$T^n\le 4(2+Kn)jR^n$ for some fixed $K$ and copy count $j$.
[FullGrowth](LiftFullGrowth.lean) uses all copy rates to deduce $T\le R$.
The reverse implication is an exact coordinate selection. Thus
[FullCost](LiftFullCost.lean) computes the minimum selector size for
nonempty label sets as
$\max(0,\sum_i t_i-\lfloor\log_2(\sum_i 2^{x_i})\rfloor)$ bits.
These results require every label to be visible at every site.

### Why the abstract spectrum needs a stronger hypothesis

[Obstruction](LiftObstruction.lean) proves that the shared bit cannot be
obtained from a singleton under the modular preorder. An empty point family
would nevertheless pass every strict comparison. [Nonempty](LiftNonempty.lean)
proves `Pair.marked_fails` with a singleton point family. Its score is
the rank of the indicator matrix of entries equal to one. This respects
selection and the required values on binary data, but perturbing every
entry of the identity of order $2^n$ by $-2^{-n^2}$ makes the score zero.
For arithmetic errors, `Pair.marked_fails_grid` uses the identity of
order $4^n$ and subtracts $D^{-n^2}$ from each entry. A single selector
bit per block length covers the denominator charge eventually, but the
augmented singleton has only two letters per factor. The necessary
dimension inequality fails. Both counterexamples apply to the v0.6.5
interface. The paper imposes stronger laws on ordinary spectral points.

### Ordinary errors and linear denominator exponents

[Integral](LiftIntegral.lean) treats any integral target $T$ and integral
supply $X$ with a unit coordinate in $X$. `integral_lift` and
`integral_grid_lift` use `FixedComparison`, the instance of the
[earlier spectral proposition](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L619-L635)
needed for the given shapes. At a fixed length $n$, strict comparison
of a nonzero approximant $Z$ with $X^n$ at all points has to give exact
local restrictions of $Z^a$ from a bounded number of copies of $(X^n)^a$
for every positive $a$. The bound is independent of $a$. This premise
has no height, precision or modular conclusion. The [v0.6.7 derivation](CompareLift.lean) supplies it for the
full ordinary spectrum.

1. [Repeat](LiftRepeat.lean) and [Batch](LiftBatch.lean) derive exponential
   bounds on coefficients by repeating a fixed finite batch. A zero
   approximant is handled with an empty set of copies.
2. [Retain](LiftRetain.lean) constructs the retained terms using pinning
   at the unit supply entry. [Error](LiftError.lean), [High](LiftHigh.lean)
   and [Count](LiftCount.lean) control the discarded terms and copies.
   [Real](LiftReal.lean) takes real parts, charging at most two choices
   per site. [Remainder](LiftRemainder.lean) extends a stride multiple
   to the desired length by supplying its bounded remainder exactly.
   The target need not have a unit entry.
3. For even radix and $h_m=O(n_m)$, [Grid](LiftGrid.lean) forces the low
   residual to vanish at a sufficiently high requested precision.
   There is no magnitude limit on the divisible error.

For binary labels, [Ordinary](LiftOrdinary.lean) uses the corresponding
`SpectralComparison` to prove `ordinary_lift` and `linear_grid_lift`.
[Bounds](LiftBounds.lean) gives `ordinary_bound`, `linear_grid_bound`
and `linear_grid_rated` under this comparison and the `Flat` laws.
They prove $\max(0,w_m-c_m)=o(n_m)$ without assuming `DiagonalLift`.
The general high-precision theorem with a lift premise remains available.

### Two simultaneous errors

[Separated](LiftSeparated.lean) proves a lift when the approximant and
high term are bounded by $2^{G_m}$, the high term is divisible by
$2^{q n_m}$ for every fixed $q$ eventually, and the low term is
$2^{-\omega(n_m+G_m+2)}$. It first discards high multiples while the
remaining factors are integral, then truncates the low terms. The
clearing exponent is unrestricted. Ordinary superexponential accuracy
alone need not pay for multiplication by very large high coefficients.

[Digits](LiftDigits.lean) states the `DigitConstruction`
obligation for unrestricted mixed errors. Starting with one accurate
block and its exact restrictions, it asks for a family of branch maps,
an entrywise decomposition, and an error budget for each branch.
Generating those maps by recursive digit expansion and controlling
roundoff at each generation are proved in v0.6.11 for even D ≥ 2.

- [Exponent](LiftExponent.lean) counts initial exponent lists with
  sum at most $Mnb$. [History](LiftHistory.lean) encodes the first
  processing generation and route for each position and accounts for
  a stopping marker. [Pack](LiftPack.lean) uses the selector tensor.
- [Assembly](LiftAssembly.lean) combines the maps, sums errors, and
  converts the result to dyadic comparison. `selector_slack` pays for
  sublinear selector overflow with extra copies. `grid_boundary_of_digits`
  proves the non-strict threshold from the two named hypotheses,
  `SpectralComparison` and `DigitConstruction`. `grid_lift_of_digits`
  specializes it to the strict selector margin used in `DiagonalLift`.

Run `bash lean/check.sh` to compile every module with warnings treated
as errors. The final audit traverses the dependencies of all theorem
declarations in these modules, including generated lemmas. It permits
only `propext`, `Classical.choice` and `Quot.sound`. Explicit premises
are visible in theorem signatures and are distinct from axioms.
[Exact finite tests](../tests/test_diagonal_lift.py) cover both truncations,
a failed accuracy budget, copy and selector counts, nonbinary alphabets,
and the marked-rank obstruction.

## Spectral comparison and scalar extension (v0.6.7)

[CompareTheorem](CompareTheorem.lean) states
`ATG.Ordinary.comparison_and_scalar_extension` in the order of the
[proposition in the preprint](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L593-L635).
The field and its extension are arbitrary Lean fields in `Type`. The sites
form a finite type with at least two elements. The choice of decidable
equality on the sites is for finite sums and products. A single joint
evaluation can involve an infinite family of finite tensors.

### What the theorem quantifies over

[CompareRaw](CompareRaw.lean) uses a finite coordinate type at every site.
`X.Res Y` gives one matrix per site sending $Y$ to $X$ with exact arithmetic.
[CompareRing](CompareRing.lean) quotients by mutual restriction and proves
the commutative semiring laws. The sum places its arguments into disjoint
local blocks. The product groups coordinates at each site.
[ComparePower](ComparePower.lean) identifies powers and sums of copies with
these operations. [CompareLaws](CompareLaws.lean) proves the order bounds
by selecting a nonzero entry and by expanding into coordinate tensors.
[CompareNatural](CompareNatural.lean) proves that diagonal orders reflect
ordinary integer inequalities using a matrix cut.

A [point](CompareBase.lean) is a monotone unital semiring homomorphism
into the reals. Order preservation implies nonnegativity. The quantifier in
[CompareTensor](CompareTensor.lean) ranges over **all** such maps. The
point space is nonempty. [CompareCompact](CompareCompact.lean) realizes
it as closed conditions in a product of compact intervals and gives a
uniform positive gap for strict comparisons.

### How one copy bound works for every power

1. [CompareCatalyst](CompareCatalyst.lean) records the relation
   $a\preceq b$ when $az\le bz$ for some nonzero $z$. This auxiliary
   relation allows cancellation of common nonzero factors.
2. [ComparePolynomial](ComparePolynomial.lean) and
   [CompareAdjoin](CompareAdjoin.lean) prove an order extension lemma
   with a subtraction-free divided difference identity. The argument
   follows [Fritz, Abstract Vergleichsstellensätze I, §§5–6](https://arxiv.org/abs/2003.13835).
   Common multipliers record denominators inside the semiring.
3. [CompareZorn](CompareZorn.lean) extends a failed comparison maximally.
   [CompareStrict](CompareStrict.lean) proves totality and
   [CompareValue](CompareValue.lean) uses rational upper bounds to construct
   a real-valued monotone homomorphism. This point would violate strict
   comparison, so the auxiliary tensor $Z$ must exist.
4. Reusing $Z$ gives $X^n Z\le Y^n Z$. The inequalities $1\le Z\le C$
   absorb it, with one integer $C$ for all $n$. The proof is classical
   and does not compute an optimal constant or efficient local maps.

### Scalar extension

[CompareMap](CompareMap.lean) proves that coefficient extension is a
monotone semiring homomorphism. Given one restriction upstairs,
[CompareProjection](CompareProjection.lean) takes its powers and applies
a linear retraction to the ground field **after** multiplying local
coefficients. [CompareCode](CompareCode.lean) groups monomials by exponent
vectors. [CompareDescent](CompareDescent.lean) uses at most $(n+1)^d$
copies downstairs for a fixed $d$. [ComparePolyRate](ComparePolyRate.lean)
removes this factor from exponential comparisons.

[CompareSeparator](CompareSeparator.lean) constructs two semiring
expressions from a finite set of separated coordinates by splitting a
sum of squares into positive terms on opposite sides. Compactness and
strict comparison then give [point extension](CompareExtension.lean).
[CompareField](CompareField.lean) proves that a single point extends on
all tensors at once, and that restriction of points gives the reverse
inclusion of joint evaluation sets. There is no finite-degree assumption.

### Connection to arithmetic lifting

[CompareLift](CompareLift.lean) supplies the old `FixedComparison`
premise for arbitrary shapes, using [CompareTranslate](CompareTranslate.lean)
to recover actual `ConstantCopies` witnesses. The ordinary and linear-grid
integral corollaries in [CompareTheorem](CompareTheorem.lean) use real
or complex coefficients and need no assumed spectral comparison theorem.
The comparison at each point along the input sequence remains an input.

[CompareLabelClass](CompareLabelClass.lean) and [CompareSupply](CompareSupply.lean)
compute the binary label and direct sum in the quotient. Adapting the
full point family to the earlier `Precision.Spectrum` requires its
`nontrivial` law, expressed by `Active`. A full-set label suffices.
This condition applies only to that adapter. The unrestricted mixed-error
lift uses `DigitConstruction`, now proved below for even D ≥ 2. The geometric price bounds also
require the appropriate `Flat` laws.

[CompareExamples](CompareExamples.lean) tests both directions for diagonal
sizes two and three, simultaneous evaluation over the rationals and
complex numbers, and a three-site lift with two different supports.
[CompareMatrix](CompareMatrix.lean) obtains one copy in the two-site case.
The scaled tests in [CompareMatrixLift](CompareMatrixLift.lean) are
auxiliary evaluations used for weak rank inequalities. Only the unscaled
rank is used as a normalized matrix spectral point.
[Independent exact tests](../tests/test_spectral_comparison.py) cover
projection, copy counts and the risk of checking only one cut.

## Recursive radix expansion (v0.6.8)

[ATG.Radix.mixed_dyadic](LiftRadixDyadic.lean) proves the finite coordinate
estimate. For an even radix D ≥ 2, write Z = A + N with Z integral,
D^h A integral and |N| ≤ ν ≤ 1. Let P be an arbitrary integer array and
q positive. For fixed g, L, C and charge a, use b ≤ g r, M ≤ H₀ b
and 4(H₀+1) ≤ D^a. The theorem constructs an integer z and a list of
leaves (d,u,s) with signed exponent, integral coefficient and |s| ≤ cut.
For sufficiently large b the absolute difference between

    product_i (Z_i + D^q P_i)

and

    2^M z + sum_leaves D^d u product_{i in s} N_i

is at most D^(-C b). The statement includes the two quantitative
inequalities on amplification and discards. The party type is fixed.
The input arrays, weights, index types and contraction dimensions may
vary with b. Each signed group product must have an exact real contraction
with entries bounded by D^H and total absolute integer weight at most W.

1. [LiftRadix](LiftRadix.lean) rounds toward zero and allows endpoint
   digits ±D. [LiftPlanes](LiftPlanes.lean) uses one array of digits
   across all contractions of the same entries. With n parties and m
   digits, exponents are between −nm and nH. The error is at most
   W n D^(Hn) D^(-m). [LiftRadixBuild](LiftRadixBuild.lean) constructs
   the group data.
2. [LiftRadixSum](LiftRadixSum.lean) proves lattice absorption and
   addition of certificates. [LiftRadixStep](LiftRadixStep.lean) bounds
   discarded terms and the roundoff at its introduction.
   [LiftRadixRec](LiftRadixRec.lean) inducts on remaining generations.
   For high exponents it expands N as Z−A. Words with fewer than r
   selected positions enter the lattice. All other words remove at least
   r pending positions before recursion, including when the next Z
   expansion selects no further A positions.
3. [LiftRadixRate](LiftRadixRate.lean) uses m = (L+C+a+3(g+1))b.
   At fixed g the polynomial plane count fits in D^b eventually.
   [LiftRadixTheorem](LiftRadixTheorem.lean) applies this to contractions.
4. [LiftRadixHigh](LiftRadixHigh.lean) keeps the signed terminal quotient
   in the lattice. [LiftRadixMixed](LiftRadixMixed.lean) sums only the
   surviving errors. [LiftRadixComplete](LiftRadixComplete.lean) handles
   both errors at one coordinate. [LiftRadixCount](LiftRadixCount.lean)
   injects surviving high-digit lists into ExponentPlan.

The leaf list records the scalar result. It has no bound on its length
and carries no simultaneous local-map witness. The conservative tree
bound spends 3(g+1)b radix digits in the discard estimate. It does not
give a cutoff uniform in unbounded g. The fixed-depth shared family is now constructed below.
[DigitConstruction](LiftDigits.lean) also requires the sharper count across
generations, and the copy and height bounds of [Expansion](LiftAssembly.lean).
The next sections supply those estimates and the mixed diagonal lift.

## Shared histories and local maps (v0.6.9)

[ATG.Shared.common_histories](LiftSharedMain.lean) starts with a real
block X, an integral supply Y with a unit entry, and ConstantCopies for
the powers of X over an RCLike field. The number of sites is finite
and positive. Fix an even radix D ≥ 2, target rate C, depth g and
modulus rate H₀. The theorem chooses k, F and β before the repetition
count b. For all sufficiently large b it works for any data satisfying

- Z = X + N with Z integral, D^h X integral and |N| ≤ D^(-q),
- T integral with no magnitude bound, q > 0 and M ≤ H₀ b,
- b ≤ g r, h(r−1) ≤ b and β b ≤ q(cut+1), using natural subtraction.

The high term is D^q T. The finite list of histories is determined by
the schedule with H = k(b+1), m = Fb and the high-position parameters.
Each history has a restriction from Y^b. There is one finite copy type J
and one family of real local matrices for the entire sum. For each x,
the contraction U(x) equals the sum of the replays and there exists
an integer z(x) satisfying

    |(Z + D^q T)^b(x) − 2^M z(x) − U(x)| ≤ D^(-Cb).

Here powers of tensors mean tensor powers. The matrices are chosen before
x. Only the integer witness and numerical evaluations may vary with x.

1. [Schedule](LiftSharedSchedule.lean), [local errors](LiftSharedStep.lean) and
   [recursive correctness](LiftSharedRec.lean) separate the branch tests
   from coefficient values. [High digits](LiftSharedHigh.lean) are chosen
   at individual block keys. [Replay](LiftSharedTrace.lean) preserves
   multiplicities and [validity](LiftSharedFresh.lean) proves that each
   return consumes at least r fresh positions and stops within the cutoff.
2. [Block maps](LiftSharedMaps.lean) join restrictions on disjoint
   positions, using coordinate expansions for the high and residual
   factors. [Recursion](LiftSharedWalk.lean), [assembly](LiftSharedWhole.lean)
   and [individual histories](LiftSharedRouteMaps.lean) give the witnesses.
3. [Plane construction](LiftSharedPlane.lean) rounds local matrix entries
   once per group. [Group preparation](LiftSharedGroups.lean) fills
   unreachable overlapping pairs only for the scalar interface.
   [Error propagation](LiftSharedError.lean) yields the
   [simultaneous theorem](LiftSharedTheorem.lean) for varying blocks.
4. [Signed powers](LiftSharedPowers.lean) and [ConstantCopies](LiftSharedCopies.lean)
   derive the required disjoint restrictions. [Amplification](LiftSharedGrowth.lean)
   and [discard rates](LiftSharedCut.lean) remove the corresponding
   numerical premises at fixed depth.

The list is explicit in Lean and noncomputable. There is no claim that
it is compressed into Lift.Paths. The copy counts and coefficient bounds
in each Rep are existential. In particular β and F can depend on g and
the fixed block. The uniform estimates needed by DigitConstruction and
the unrestricted mixed diagonal lift are addressed in the next two sections.

## Uniform resources (v0.6.10)

[uniform_resources](LiftBudgetMain.lean) assumes even D ≥ 2, integral supply Y
with a unit entry and ConstantCopies for the fixed real block X over ℝ or ℂ.
Fix H₀. There exists L before choosing the accuracy C and depth g. For
each C,g there is β and for all sufficiently large b the following holds.
Use integral Z,T with Z = X+N, integral D^h X, |N| ≤ D^(-q), q positive,
M ≤ H₀ b, b ≤ g w, h(w−1) ≤ H₀ b and β b ≤ q(cut+1). Here w is the
recursion width, distinct from the copy parameter r below.

Modulo 2^M the b-fold power of Z + D^q T is represented with absolute
error ≤ D^(-Cb) in every coordinate. Each ExponentPlan × History slot
uses at most 2^(3b) (card(Key A)+1)^(cut+⌊M/q⌋) copies of the b-fold
supply, with local coefficient magnitude ≤ 2^(Lb). Height here measures
log magnitude, with no assertion about denominators.

1. [Digit support](LiftBudgetLeading.lean) controls the exponent of a
   nonzero plane. [Routes](LiftBudgetRoute.lean) pay for disjoint fresh
   positions. [History](LiftBudgetHistory.lean) includes high digits.
2. [Counting](LiftBudgetCount.lean) preserves list multiplicity.
   [Slots](LiftBudgetSlots.lean) absorbs the polynomial plane factor
   into 2^b for fixed g. [Packing](LiftBudgetPack.lean) embeds occurrences
   by cardinality and pads with zeros. Slot labels need not decode a route.
3. [uniform_gate](LiftBudgetGate.lean) takes positive r,d, n ≥ 24r and
   card(Key A)+1 ≤ 2^(dn). Set p = 16rd, cut = ⌊b/p⌋ and take positive
   q ≥ max(p H₀, β p). Then the per-slot count a satisfies a^(4r) ≤ 2^(nb).

This proves the numerical copy gate of [Expansion](LiftAssembly.lean).
The total number of slots still depends on g. The precision threshold
can depend on g and X, and the starting b can depend on g. Instantiating
the block parameters in the order required by [DigitConstruction](LiftDigits.lean)
and transporting the result to the full Paths interface are done below.

## Depth-uniform precision (v0.6.11)

[uniform_precision](LiftTailMain.lean) applies to even D ≥ 2, positive r,d,
an integral supply Y with a unit entry, and a real block X with
ConstantCopies over ℝ or ℂ. Write d,e,J for exponents satisfying
card(Key A)+1 ≤ 2^d, card(Key B) ≤ D^e and |Y| ≤ D^J before powering.
Given a modulus and denominator budget H and desired accuracy C, take

```text
p = 16rd
Q = p (2H + 2 + (1+e+J) + C + (H+3) + (d+1))
cut = floor(b/p)
```

Q is independent of n, X, its comparison maps, h and g. Fix n ≥ 24r and
the block X. The height multiplier L precedes C. For each C, all
sufficiently large b work simultaneously for **every** depth g. With
recursion width w, assume b ≤ gw, M ≤ Hnb, h(w−1) ≤ Hnb, integral
D^h X, Z = X+N integral, |N| ≤ D^(-q) and q ≥ Qn.
For arbitrary integral T the b-fold power of Z + D^q T is represented
modulo 2^M with absolute error at most D^(-Cnb) in every coordinate.
Each slot uses a copies with a^(4r) ≤ 2^(nb) and coefficients bounded
by 2^(Lb). The construction is existential and need not be efficient.

- [Mass](LiftTailMass.lean) bounds an integer digit on s fresh positions
  by D^(l + D·number_of_sites + (1+e+J)s) for the current supply.
  [Reserve](LiftTailStep.lean) accounts for each fresh position once.
  [Subset summation](LiftTailSums.lean) and [recursion](LiftTailRec.lean)
  replace repeated full-tree factors by (2+2g)^b (1+card P)^(g+1),
  including errors at internal nodes. P is the type of digit planes.
- [Error](LiftTailError.lean) separates discarded residuals from roundoff.
  [Payment](LiftTailPay.lean) and [rows](LiftTailRows.lean) allow the
  internal digit width to depend on the depth and the comparison maps.
  The precision of the input stays fixed.
- [All depths](LiftTailDepth.lean) takes a common eventual threshold
  over the finitely many depths with 2+2g below the block output
  dimension. Above or at that threshold, [wide](LiftTailWide.lean)
  distributes a dense residue representation across the available
  slots with zero error. This uses the cardinality of History, not a
  requirement that each slot decode a particular recursive trajectory.
- [Noise](LiftTailNoise.lean) recovers the real grid from the complex
  hypothesis. [Expansion](LiftTailExpansion.lean) flattens the blocks,
  uses stopping index zero, and places the residual at one path.
  [digit_construction](LiftTailDigits.lean) proves the original
  [DigitConstruction](LiftDigits.lean) with j=1, M=c, n₀=24r, H=c,
  J=0 and C=c+k+2. No upper bound on h is needed for this step.
- [mixed_boundary and mixed_divisible](LiftTailBound.lean) remove the
  digit premise, including the limsup boundary in the former.
  [diagonal_grid](LiftTailSpectrum.lean) uses the concrete spectrum on
  nontrivial site types with Active, which follows from a full label.
  The sequence must still satisfy the stated spectral, selector and
  noise conditions. The geometric lower bound still requires Flat and
  the input estimates of Precision.divisible.

[Exact tests](../tests/test_tail_precision.py) check nonzero discards,
the recurrence, the precision boundary and signed dense residues.

## Geometric evaluations (v0.7.0)

The new theorems are in `ATG.Geo`. They address the geometry behind
[Euclidean flats and the Hilbert-space corollary](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L1279-L1329)
on a fixed finite set of sites. The tensor order here is the dyadic
`ModOrder.Rel`. The geometric evaluation below is monotone for this
order. Its spectral product and direct-sum laws on arbitrary tensors,
compatibility under changing the site set, and the paper's general
modular spectral flat existence theorem remain open in this development.

### From cuts to width

For a cut $L$, let $c_L(S)$ equal one when $S$ meets both sides and
zero otherwise. [GeoCompare](GeoCompare.lean) compares an identity
minor on one side of the modular order with a height-zero block
factorization on the other. It uses powers and both error terms.
[GeoCapacity](GeoCapacity.lean) minimizes the number of such blocks
over all dominating tensors. This minimum exists and is monotone.
Write $P_L(X)$ for its base-two logarithm, clamping the count to at
least one. [GeoPrice](GeoPrice.lean) proves, for proper cuts,

$$
P_L(\mathrm{target}(S,t))=\sum_i t_i c_L(S_i),\qquad
P_L(\mathrm{supply}(S,x,k))=k+\log_2\sum_i 2^{x_i c_L(S_i)}.
$$

Here the target is a product of shared binary labels. The supply
is a direct sum with a global branch tag and $k$ additional selector
bits. Repeated supports are allowed. [GeoFlat](GeoFlat.lean) uses
one cut and a positive multiplier to construct a `Precision.Flat`.
[GeoBound](GeoBound.lean) specializes the ordinary and mixed-error
lower bounds to labels crossing a common cut.

[GeoLine](GeoLine.lean) decomposes each projected diameter into gaps,
including ties. Integration gives one system of nonnegative cut weights
$w_L$ that works for every nonempty subset at once. [GeoNormal](GeoNormal.lean)
constructs the standard Gaussian measure by density and computes the
law of each scalar projection via its characteristic function.
[GeoGaussian](GeoGaussian.lean) supplies the absolute first moment.
By symmetry the expected range is twice the expected maximum, giving

$$
W_p(S)=\sqrt{2\pi}\,\mathbb E\max_{i\in S}\langle G,p_i\rangle
      =\sum_L w_L c_L(S).
$$

[GeoGeometry](GeoGeometry.lean) proves the pair and triple formulas.
[GeoHull](GeoHull.lean) proves monotonicity under convex hull inclusion
in finite dimensions. [GeoIsometry](GeoIsometry.lean) shows independence
of the finite-dimensional realization. [GeoHilbert](GeoHilbert.lean)
works in the finite span of an arbitrary placement, so the ambient real
inner product space may even be infinite dimensional.
[GeoSpan](GeoSpan.lean) handles two placements in a common span.

### An invariant evaluation for every based dyadic tensor

[GeoEnvelope](GeoEnvelope.lean) takes a supremum over all finite
families of nonempty supports and natural bit counts on the fixed sites,

$$
H_X(p)=\sup\left(\{0\}\cup\left\{
\sum_i t_i W_p(S_i)\mid \mathrm{target}(S,t)\le X\right\}\right).
$$

The weighted cut value $\sum_L w_L P_L(X)$ bounds all claims and is
exact on targets. Thus $H$ is finite and also exact on targets.
[GeoMain](GeoMain.lean) proves minimality among nonnegative monotone
evaluations with these prescribed values. [GeoInvariant](GeoInvariant.lean)
proves distance invariance across spaces, translation invariance,
joint convexity, nonnegative homogeneity and the binary wire formula.
The three-site shared bit costs half the perimeter, even at degenerate
placements. [GeoTransport](GeoTransport.lean) gives the stability bound

$$
|H_X(p)-H_X(q)|\le\sum_i P_{\{i\}}(X)\,\mathrm{dist}(p_i,q_i).
$$

The weighted cut value separately has the exact selector increment
$kW_p(\mathrm{univ})$ by [GeoWeighted](GeoWeighted.lean). This selector
statement concerns the cut value. We do not assume it for the supremum.

### What is needed for the arithmetic lower bound

Fix a nonempty label family and set $W_i=W_p(S_i)$ and
$\delta=W_p(\mathrm{univ})>0$. The prescribed prices at scale $\delta$ are

$$
T(t)=\sum_i t_i W_i,\qquad
R(x,k)=\delta\log_2\left(\sum_i 2^{x_i W_i/\delta}\right)+k\delta.
$$

[hilbert_flat_iff](GeoMain.lean) proves existence of a `Precision.Flat`
at this scale exactly when both implications hold for every choice of
natural parameters.

1. `TargetTest` requires $T(t)\le R(x,k)$ whenever
   $\mathrm{target}(S,t)\le\mathrm{supply}(S,x,k)$.
2. `SupplyTest` requires $R(x,k)\le R(y,j)$ whenever
   $\mathrm{supply}(S,x,k)\le\mathrm{supply}(S,y,j)$.

[GeoExtension](GeoExtension.lean) constructs the extension by taking
the infimum of the cut value and all dominating supply prices.
[GeoJensen](GeoJensen.lean) proves that the weighted cut value on a
supply is **at least** $R(x,k)$. An upper estimate by this cut value
therefore does not suffice for the first test.
[GeoMismatch](GeoMismatch.lean) rules out the unmodified sum of the
two unit cut prices on the line $0,1,2$ for the adjacent pairs. With
$k=0$ the zero-bit case forces scale 2, while two bits on each branch
give $2\log_2 5>4=R((2,2),0)$. This excludes that evaluation at every
scale and leaves other evaluations possible.

[hilbert_extreme](GeoMain.lean) constructs a flat if each width is
either zero or $\delta$. When every width equals $\delta$,
`full_width_bound` gives the mixed-error lower bound without a flat
hypothesis. It retains nontrivial sites, `Active`, even radix at least
two, the stated dimension growth, ordinary spectral bound and rated
noise assumptions. For general positive widths [GeoTransfer](GeoTransfer.lean)
derives the same form of bound from `TargetTest` and those inputs alone,
via [high_precision_of_tests](PrecisionBound.lean). Establishing that
test in general remains a separate problem.

[Independent tests](../tests/test_geometry_cuts.py) use integer elimination
on small cut matrices, check the line formula for tied coordinates,
and compare the two branch prices above with a selector bit.

## Wordwise comparisons (v0.7.1)

For a fixed finite set of sites on the real line, let $W(S)$ be the range
of a nonempty support $S$ and let $\delta=W(\mathrm{univ})>0$.
[GeoLineFlat](GeoLineFlat.lean) gives a single monotone evaluation
`lineValue z` for **all** finite families on the given placement $z$.
It realizes both $T$ and $R$ from the previous section. The corresponding
`lineFlat` has scale $\delta$. Ties, zero-width labels and repeated
supports are allowed. The supply index type must be nonempty.

| Lean result | Scope |
| --- | --- |
| [target_quote](GeoTarget.lean) | The demand has ordered endpoints for the chosen cuts. The supply can use a different family. |
| [supply_quote](GeoSumTest.lean) | Each demand word, including its global tag, admits ordered endpoints. The supply family is unrestricted. |
| [line_target](GeoTarget.lean), [line_supply](GeoSumTest.lean) | Both comparisons hold on every line of positive range. |
| [target_of_ranges](GeoRanges.lean) | A line realizes the given label widths with total range at most $\delta$. |
| [two_target](GeoTwo.lean), [star_target](GeoTarget.lean) | Any two nonempty supports, or any number of pairs with a common endpoint, for arbitrary cut weights. |
| [chain_flat](GeoChain.lean) | A finite family of nonempty supports totally ordered by inclusion, for arbitrary cut weights. |
| [line_bound and star_bound](GeoTargetBound.lean) | Mixed-error high-precision lower bounds for line ranges and Hilbert star lengths. |

Here cut weights are nonnegative and vanish on trivial cuts, as in
`Cuts`. The last two lower bounds still assume positive label widths,
`Active`, nontrivial sites, even radix at least two, dimension growth,
the ordinary spectral bound and rated noise. The line evaluation is on
based dyadic tensors for a fixed site set. Full spectral laws on arbitrary
rational tensors and general modular spectral flats remain open.

### A common matrix for different cuts

For every demand label $U_i$, choose two readers $a_i,b_i\in U_i$.
[Oriented](GeoLineEnds.lean) means that every positive-weight cut $L$
splitting $U_i$ has $a_i\in L$ and $b_i\notin L$. Minima and maxima work
on a line. For a star, [fold complementary cuts](GeoStar.lean) towards
its center without changing any width. A chain of supports admits a line
realization preserving the full width as well. For just two supports a
smaller total range suffices for the target inequality because
[`sumPrice` is nondecreasing in the positive scale](GeoRanges.lean).

[GeoEndpoints](GeoEndpoints.lean) sums out the other readers by exact
local maps. Every consistent assignment has exactly one extension.
[GeoRead](GeoRead.lean) uses the first endpoint for the row and the
second for the column. If the readers coincide, an equality mask adds
the same identity factor to both sides. For $m$ copies of the demand
this gives an identity of size $2^{mD}$ where $D=\sum_i t_i$.

[GeoWords](GeoWords.lean) expands $n$ supply copies by branch words
$w\in I^n$. Write $c_L(S)$ for the crossing indicator. For each word
the factorization through cut $L$ uses the following number of bits
before counting copies of the restriction.

$$
B_L(w)=m\sum_i t_i(1-c_L(U_i))+nk+\sum_{j=1}^n x_{w_j}c_L(S_{w_j}).
$$

The first term transmits a missing row or column coordinate when the
endpoints lie on the same side. [GeoPorts](GeoPorts.lean) proves there
is exactly one consistent choice at each live entry. [GeoRoute](GeoRoute.lean)
applies the cut factorization without increasing the height budget for
these extra coordinates. Choose a cut for each word with $B_L(w)$ at
most its weighted mean. With $T=\sum_i t_i W(U_i)$, [GeoWordCost](GeoWordCost.lean)
then gives

$$
\sum_w 2^{B_{L(w)}(w)}
\le 2^{m(D-T/\delta)} 2^{nR(x,k)/\delta}.
$$

All words contribute to one matrix. [GeoWordRank](GeoWordRank.lean)
uses the robust identity estimate **after** summation, so the approximation
errors are only required for the original witness. For $J$ restriction
copies and factor height $h$, [GeoFinite](GeoFinite.lean) cancels the
common dimension factor and obtains

$$
2^{mT/\delta}\le 4(2+2h)\,|J|\,2^{nR(x,k)/\delta}
$$

at positive accuracy exponent $q$ with $4\cdot 2^{mD}\le 2^q$.
Taking $m=n$ and applying [GeoGrowth](GeoGrowth.lean) proves the
target inequality for the modular order.

### Extracting a product from a direct sum

For a comparison with another supply on the left, group its words
by the histogram of their branch and selector symbols. With alphabet
size $p$, there are at most $(n+1)^p$ histograms. [GeoTypes](GeoTypes.lean)
selects a group of largest total weight and rounds its size down to a
power of two. The total loss is at most $2(n+1)^p$. The new tag
selects a word, and a common permutation matches the data positions
at every site. [GeoExtract](GeoExtract.lean) proves equality on all
entries, including inconsistent inputs.

[GeoMenuSize](GeoMenuSize.lean) and [GeoSelect](GeoSelect.lean) control
the height and precision required to apply the finite inequality with
$m=1$ to this growing product. The extra cost is linear in $n$ in
the exponents. The polynomial factor disappears by `growth_poly`.
The global tag needs ordered endpoints too. This explains the stronger
hypothesis in `supply_quote`. Taking the infimum over the original cut
value and all dominating supply prices gives `lineValue`.

### Examples and scope

[GeoAdjacent](GeoAdjacent.lean) revisits the adjacent pairs on $0,1,2$.
With two bits per branch and no selector, the new evaluation gives
$4$ while the sum of cut prices gives $2\log_2 5$.

[GeoTriangleGap](GeoTriangleGap.lean) compares three bits of demand on
each of the three edges with six bits on each supply branch and no
selector. Every line passes the numerical inequality. On the unit
equilateral triangle it would require $9\le(3/2)\log_2 48$, which is
false. This shows the limits of using just the line inequalities.
The modular obstruction for these tensors is proved in [v0.7.4](MixedObstruction.lean).

[Independent tests](../tests/test_geometry_words.py) contract signed
local maps to an identity matrix, check the word estimates with integer
weights and verify tag extraction and permutation on all local inputs
of a small example.

## Exact slice rank (v0.7.2)

In `ATG.Slices`, a term in direction $i$ has the form
$f(x_i)g(x_{\widehat i})$. [HasSlices](SliceBase.lean) expresses the
independence of $g$ from $x_i$ by invariance under every update of
that coordinate. The finite types $J_i$ index terms in each direction.
[Three-site bounds](SliceThree.lean) use $r_i=|J_i|$.

Let $X$ be the equality tensor of a finite family of labels with
positive alphabet sizes $d_p$ and reader sets $S_p$. Define

$$
D_i=\prod_{p\,:\,i\in S_p,\ |S_p|\ge 2}d_p.
$$

For any finite nonempty set of sites, [SliceExact](SliceExact.lean)
proves the following formulas over both the rationals and the reals.

$$
1\le\sum_i\frac{r_i}{D_i^n},
\qquad
\operatorname{sliceRank}(X^{\otimes n})=\min_i D_i^n.
$$

The first formula applies to every exact decomposition of the power.
The second is an `IsLeast` statement about [attainable totals](SliceCount.lean).
The theorems `labels_lower` and `labels_rank` use rational entries.
Their real counterparts have suffix `_real`. [SliceSites](SliceSites.lean)
identifies $D_i$ with the singleton cut capacity for dyadic targets.
The proof allows empty and repeated reader sets, three-way labels,
alphabet size one and the zeroth power. A slice always separates one
site. With four sites this leaves general two-against-two cuts open.

### Proof

1. [Pin](SlicePin.lean) private letters to zero and [forget](SliceSelect.lean)
   them in the reverse direction. Both selections preserve the same index
   family $J_i$, including after taking powers.
2. [SliceGram](SliceGram.lean) shows that on the reduced tensor every
   flattening has orthogonal rows of equal squared norm. A second reader
   determines each letter, and simultaneous alphabet permutations move any
   row to any other. [SlicePower](SlicePower.lean) multiplies the Gram
   entries over the $n$ factors.
3. At site $i$, [project](SliceProjector.lean) onto the span of the $r_i$
   one-variable factors. Its trace is at most $r_i$. If $Y$ is the
   reduced power, [the trace identity](SliceTrace.lean) gives
   $\|P_iY\|^2=\operatorname{tr}(P_i)\|Y\|^2/D_i^n$.
4. The [coordinate projections](SliceAction.lean) commute. Every slice
   is fixed by its own projection, so $Y$ is orthogonal to their common
   kernel. Removing one projection at a time and applying Pythagoras gives
   $\|Y\|^2\le\sum_i\|P_iY\|^2$ in [projection_cover](SliceLoss.lean).
   [weighted_lower](SliceLower.lean) divides by the positive mass.
   [Slicing along a smallest axis](SliceUpper.lean) attains the minimum.

### An exact obstruction on the triangle

For the edges from [GeoTriangleGap](GeoTriangleGap.lean), three demand
bits per edge give $D_i=8\cdot 8=64$. Thus `triangle_rank` gives $64^m$
for demand power $m$. On the supply side each word of length $n$ chooses
one six-bit edge per position. The selector has zero bits. Each edge
crosses two singleton cuts, so the three cut costs in bits sum to $12n$.
[triangle_choice](SliceWordChoice.lean) finds a cut costing at most $4n$
bits for each word. Over $3^n$ words this uses at most $3^n 2^{4n}=48^n$
slices per copy.

[supply_count](SliceWords.lean) splits the local-map contraction on each
chosen cut and groups its terms by site. For rational maps with shared
copy index $J$, [triangle_exact_cost](SliceTriangle.lean) proves
$64^m\le |J|48^n$ whenever all output entries equal the demand.
For $m=n>0$, cubing gives a contradiction if $|J|^3\le2^n$, since
$64^3>2\cdot48^3$. This is `triangle_exact_obstruction`. The argument
places no height bound on the maps. The [mixed-error proof](MixedTriangle.lean)
uses the height budget supplied by the modular relation.

[Independent tests](../tests/test_exact_slices.py) check the Gram
identity, a private-letter counterexample to using the raw dimensions,
a nonzero projection residual, a mixed equality case and the triangle
word counts for powers zero through eight.

## Integer annihilators (v0.7.3)

At one site write the $r$ one-variable factors as columns of
$F\in\mathbb Q^{D\times r}$. The Lean family `f j a` denotes the entry
in column $j$ at coordinate $a$. [Height](ModHeight.lean) $h$ means
$|F_{aj}|\le 2^h$ and $2^h F_{aj}\in\mathbb Z$ for every entry.
In [SmallKernel](SmallKernel.lean) we use

$$
W=\operatorname{span}_{\mathbb R}
  \{v\in\{-1,0,1\}^D:F^\top v=0\},
\qquad s=\dim(\mathbb R^D/W).
$$

`smallSpan_annihilates` shows that $W$ lies in the real kernel.
[small_basis](SmallBasis.lean) extracts $D-s$ independent integer
generators of $W$. The inclusion can be strict. A single column
$(1,2,4,8,16)^\top/4$ has $h=2$ and distinct binary subset sums,
so the only ternary annihilator is zero.

### Counting in the quotient

[SmallCoordinates](SmallCoordinates.lean) selects $s$ coordinate vectors
whose images form a basis modulo $W$. On these coordinates the map
$u\mapsto 2^h F^\top u$ on the binary cube is injective. A collision
gives a ternary difference in $W$ supported on the selected coordinates,
so the difference vanishes.

For each column, shift every subset sum by the sum of the magnitudes
of its negative entries after scaling and restriction. A scaled entry
$z$ contributes $\max(z,0)$ if selected and $\max(-z,0)$ otherwise.
Each contribution is in $[0,2^{2h}]$. Thus [binary_code](SmallImage.lean)
and [smallCodim_count](SmallCount.lean) give

$$
2^s\le (s\,2^{2h}+1)^r .
$$

Write $L(t)=\lceil\log_2 t\rceil$ for $t\ge1$ and $L(0)=0$.
[smallCodim_le](SmallBound.lean) bounds $s$ by the smaller of

$$
r(2h+L(D+1)),\qquad 2r(2h+L(r)+1).
$$

The first bound uses $s\le D$. For the [second bound](SmallGrowth.lean),
take $r>0$, $m=\lfloor s/r\rfloor$ and $b=2h+L(r)$. The count implies
$2^m\le (m+1)2^b$, forcing $m<2(b+1)$. For $r=0$ the original count gives
$s=0$. The standalone estimate `smallCodim_le_bits` uses
$r(2h+L(D)+1)$. For a single factor of height zero, `smallCodim_single`
gives $s\le1$.

### A product of integer tests

For a tensor $X$ and vectors $v_i$, the contraction is

$$
C_X(v)=\sum_x X(x)\prod_i v_i(x_i).
$$

[SmallCancel](SmallCancel.lean) shows that the contraction of a mixed
slice sum vanishes if each $v_i$ annihilates the local one-variable
factors. The other factors need only be invariant under updates at $i$.

To keep a nonzero contraction of an isotropic demand, let $P_i$ be the
[orthogonal projection](SmallProjector.lean) with kernel $W_i$.
Its trace is $s_i$. Suppose every product of ternary annihilators gives
zero. By [multilinearity](SmallSpan.lean), the same holds for products
of vectors from the spans $W_i$. Each row of $I-P_i$ lies in $W_i$.
[SmallRebuild](SmallRebuild.lean) reconstructs any tensor in the common
kernel using these rows. It must therefore be orthogonal to the demand.
[generator_cover](SmallCover.lean) now applies the v0.7.2 projection
inequality, giving $1\le\sum_i s_i/D_i$.

Consequently, if $\sum_i s_i/D_i<1$, [survives_codim](SmallSurvival.lean)
gives a product of actual ternary annihilators detecting the demand.
`survives_height` uses the explicit bounds above and allows different
heights at different sites. [SmallIntegral](SmallIntegral.lean) transfers
the contraction back to the rationals. On a tensor of height zero its
value is an integer with magnitude at most the number of input keys.

For a power of a shared-label tensor, [pin_embedding](SmallEmbed.lean)
selects the reduced axes. [Extension by zero](SmallExtend.lean) returns
the integer vectors to the original axes without changing the contraction.
[separate_slices](SmallDemand.lean) applies the dimension test using
$D_i^n$, where $D_i$ counts only shared letters. It gives $C_Y(v)=0$
on the slice sum and $C_X(v)=k$ on the demand with
$1\le |k|\le\prod_i D_i^n$.

For the three-bit demand on the triangle and $R=\sum_i r_i$,
[triangle_witness](SmallTriangle.lean) gives the sufficient condition
$(2h+6n+1)R<64^n$. The [independent tests](../tests/test_small_annihilators.py)
include $n=h=1$ with one slice per direction and a demand contraction
of one. [MixedContract](MixedContract.lean) controls both error terms
under the contraction.

## Mixed errors and the triangle (v0.7.4)

[MixedObstruction](MixedObstruction.lean) proves
`ATG.Geo.TriangleGap.obstruction` for the [three edges](GeoTriangleGap.lean).
The demand is a product with three bits on each edge. The supply is
a direct sum of six-bit edge tensors with zero selector bits.
`lines_insufficient` pairs the existing numerical inequality on every
real line with the failure of this particular modular comparison.

### The finite lower bound

In [ModOrder](ModOrder.lean), `Accuracy q X Y` allows each entry of
$X-Y$ to equal $2^q z+\ell$, with integer $z$ and $|\ell|\le 2^{-q}$.
For the product test of v0.7.3, the signed coefficients of the
contraction are in $\{-1,0,1\}$. On $N$ input keys the contracted high
term is still a multiple of $2^q$. The low term has magnitude at most
$N/2^q$.

If the slice sum contracts to zero, the demand contracts to an integer
$k$ with $|k|\le N$. The low term is then an integer as well. Under
$N<2^q$ it must vanish, forcing $k=0$. This contradicts the witness
from `survives_height`. [MixedContract](MixedContract.lean) also proves
that equality at the threshold can defeat the scalar argument. For
$q>0$, the integer $2^q-1$ is the sum of the high term $2^q$ and the
low term $-1$ when $N=2^q$. This boundary example concerns the
contracted scalar inequality.

[MixedLower](MixedLower.lean) proves the normalized loss bound for any
nonzero isotropic demand of height zero. [MixedLabels](MixedLabels.lean)
restricts the entire comparison to the pinned axes before summing errors.
For demand power $m$ set $D_i=\operatorname{siteDim}(S,d,i)^m$.
With $N=\prod_i D_i<2^q$, `labels_mixed_lower` and `labels_mixed_bits`
give

$$
1\le \sum_i\frac{\operatorname{codimBound}(D_i,r_i,h_i)}{D_i}
\le \sum_i\frac{r_i(2h_i+\lceil\log_2 D_i\rceil+1)}{D_i}.
$$

Only the factors on the separated sites need height bounds. The
approximation condition applies once to the entire mixed sum.

### Counting supply slices

[SliceWords](SliceWords.lean) factors the restricted contribution of
each word across its chosen singleton cut. If the maps have height $H$
and the supply axis at site $i$ has at most $2^{b_i}$ readings, the
one-site factor has height at most $H+b_i$. The weighted count in
`supply_factors` holds for arbitrary weights on the sites.
[MixedWords](MixedWords.lean) uses it for unequal axis dimensions,
different supply and demand families, and independently chosen powers.

For the triangle, [MixedSize](MixedSize.lean) counts $64+64+1=129$
readings at each supply site, hence $129^n\le 2^{8n}$.
The [word choice](SliceWordChoice.lean) uses at most $48^n$ slices
per copy. On the demand side each axis has size $64^m$, giving
$N=2^{18m}$. Thus [triangle_mixed_cost](MixedTriangle.lean) proves

$$
64^m\le (2(H+8n)+6m+1)|J|48^n
\quad\text{whenever}\quad 18m<q.
$$

### Quantifier order

Choose copy exponent $r=3$ and accuracy multiplier $c=19$ before
the height constant $K$ in `Rel`. For every positive $n$ the precision
condition holds with $m=n$ and $q=19n$. The height $H=Kn$ gives the
factor $P(n)=(2K+22)n+1$. For fixed $K$, eventually $P(n)^{15}\le 2^n$.
Together with $|J|^3\le 2^n$, [MixedGrowth](MixedGrowth.lean) yields

$$
(P(n)|J|48^n)^{15}\le (2^6\cdot48^{15})^n < (64^{15})^n.
$$

Consequently `test_fails K` holds eventually for every $K$, contradicting
the eventual success required by `Rel`. The proof uses no assumption
of a general three-site `TargetTest` or `Flat`. [Independent tests](../tests/test_mixed_triangle.py)
check both errors, the strict precision threshold, signed dyadic maps,
the word count and the growth estimate using exact arithmetic.

## Three-site target test (v0.7.5)

[GeoThreeTarget](GeoThreeTarget.lean) proves `three_target P S small`
for any nonempty site type of cardinality at most three, any cut system
`P` and any finite nonempty family of subsets `S`. For different demand
and supply families, `three_quote` gives

$$
\operatorname{target}(T,t)\le\operatorname{supply}(S,x,k)
\implies A\le Q,\qquad
A=\sum_a t_a\Delta(T_a),\quad Q=P.\mathrm{quoteSupply}(S,x,k).
$$

For $\delta=\Delta(V)>0$, $Q=\delta\log_2(\sum_i 2^{x_i\Delta(S_i)/\delta})+k\delta$.
For $\delta=0$, all widths vanish, and the maximum in the zero-scale
definition gives $Q=A=0$. Empty, private and repeated labels are allowed.

### From word costs to one mixed inequality

Every positive cut separates some sites. On at most three sites, the
cut or its complement is a singleton, and both sides have the same
crossing predicate on every subset. The more general `singleton_quote`
only requires this predicate agreement for positive cuts. It applies
on larger sets whenever `Cuts.SingletonCuts` holds.

Put $B=\sum_a t_a$ and let $D_i$ be the pinned local dimension of one
copy of the dyadic demand. [GeoSiteBits](GeoSiteBits.lean) proves

$$
D_i\, 2^{\operatorname{missing}(\{i\},T,t)} = 2^B .
$$

For each supply word of length $n$, use the cut from
[GeoWordCost](GeoWordCost.lean) with demand power $m$. Replace this cut
by a matching singleton $i$. Multiplying the [mixed lower bound](MixedWords.lean)
by $2^{mB}$ now turns the denominator $D_i^m$ into exactly the missing-bit
factor in the word cost. This keeps the choice of $i$ local to the word
while testing the errors on the entire approximation. The remaining
height factor has a common upper bound since $D_i^m\le 2^{mB}$.

With height $H$, copy set $J$, at most $2^b$ readings at each powered
supply axis and $\prod_i D_i^m<2^q$, [site_finite_price](GeoSitePrice.lean)
gives, for $\delta>0$,

$$
2^{m A/\delta}\le \big(2(H+b)+m B+1\big)\, |J|\,2^{n Q/\delta}.
$$

Set $m=n$ and choose the accuracy multiplier $|V|B+1$ before receiving
the height constant $K$ from `Rel`. This ensures the strict precision
condition for all $n>0$. Both $H=Kn$ and the axis budget from `axis_size`
are linear in $n$. [growth_real](GeoGrowth.lean) removes that factor
and the subexponential copy count, giving $A\le Q$.

### Consequences and scope

[GeoThreeBound](GeoThreeBound.lean) transfers the comparison to Hilbert
widths on nonempty supports, including coincident sites. Its `three_bound`
specializes [high_precision](GeoTransfer.lean) under the same activity,
positive-width, spectral, growth and noise assumptions. At positive total
width `three_flat_iff_supply` reduces the existence of a prescribed-scale
`Flat` to `SupplyTest`. The supply test is proved in [v0.7.6](GeoThreeSupply.lean).
On four sites a two-against-two cut need not agree with any singleton.

[GeoThreeExample](GeoThreeExample.lean) recovers the v0.7.4 obstruction
from the new theorem. It also compares five bits per edge with branches
of eight, eight and twelve bits plus a two-bit selector. Every line
passes by [lines_of_min](GeoTriangleGap.lean), as does the unit equilateral
triangle by its twelve-bit branch. Singleton masses $(1,2,1)$ give edge
widths $(3,3,2)$ and total width four. Here $Q=8+4\log_2 192<40=A$,
so `menu_obstruction` rules out the modular comparison.
[Exact tests](../tests/test_three_target.py) check the word estimates,
the need for varying directions and the degenerate cases.

## Three-site supply test (v0.7.6)

[GeoThreeSupply](GeoThreeSupply.lean) proves `three_supply P S small`
for every cut system on at most three sites. Its cross-family form
`three_supply_quote` allows distinct finite nonempty branch families,
including empty, private, repeated and zero-width supports. Write
$Q_L=P.\mathrm{quoteSupply}(T,t,j)$ and $Q_R=P.\mathrm{quoteSupply}(S,x,k)$.
Then

$$
\operatorname{supply}(T,t,j)\le\operatorname{supply}(S,x,k)
\quad\Longrightarrow\quad Q_L\le Q_R.
$$

At total width $\delta=0$ every support has width zero and both quotes
vanish. For $\delta>0$ put $L=2^{Q_L/\delta}$ and $R=2^{Q_R/\delta}$.
The proof of `singleton_supply_quote` works whenever every positive
cut has the same crossings as some singleton, including on larger sets.

### Extracting the selector without increasing the histogram degree

Let $A$ be the left branch type, $p=|A|$ and $n$ the left power.
[GeoDominantMenu](GeoDominantMenu.lean) applies `dominant` with zero
selector bits. There are at most $(n+1)^p$ branch histograms. Choose a
class of maximal total weight and let $2^d$ be the largest power of
two at most its size. [GeoSelectorTag](GeoSelectorTag.lean) pairs the
selected words with **all** sequences of selector values, producing
a shared tag of $jn+d$ bits. Reordering branch data still uses the
same permutation at every site for a given tag. The degree of the
polynomial loss drops from $2^j p$ for joint histograms to $p$.

For the representative word $w$ the load of the extracted product obeys

$$
jn+d+\sum_{r=1}^n t_{w_r}\le Hn,\qquad H=j+p+\sum_a t_a .
$$

### Finite and asymptotic bounds

[GeoSiteSelect](GeoSiteSelect.lean) reads the selected rows of the
local maps directly. This preserves their coefficient height $K$ and
the original mixed accuracy $q$. Apply `site_finite_price` at demand
power one to this growing product. For right power $m$, copy set $J$
and each powered right axis of size at most $2^b$,
[`Cuts.site_supply_price`](GeoThreeSupply.lean) gives

$$
L^n\le 2(n+1)^p\big(2(K+b)+Hn+1\big)|J|R^m
\quad\text{if}\quad |V|Hn<q .
$$

The powers may differ. For `Rel` set $m=n$ and request precision
multiplier $|V|H+1$ before the height rate is supplied. The height
and the axis budget then grow at most linearly. [growth_poly](GeoGrowth.lean)
absorbs the polynomial factor and the subexponential copy count.
Monotonicity of the exponential gives the price inequality.

### Placements and examples

[GeoSupplyPlacement](GeoSupplyPlacement.lean) proves the comparison
for Hilbert widths on nonempty supports, allowing coincident points.
For each fixed family, `three_flat_exists` and `three_hilbert_flat_exists`
give a prescribed-scale Flat. At positive width this follows from
`three_flat_iff_supply`. At zero width the constant zero map suffices.
A single evaluation working simultaneously for all families on a
fixed three-site placement is constructed in [v0.7.7](GeoThreeFlat.lean).

[GeoSupplyExample](GeoSupplyExample.lean) compares two supplies on the
same three edges. With left bits $(4,4,4)$ and selector ten, right bits
$(16,16,24)$ and selector zero, every line and the unit equilateral
triangle pass. Widths $(3,3,2)$ give $L=20480>12288=R$, so
`supply_obstruction` rules out the modular comparison.
[Independent tests](../tests/test_three_supply.py) check the tagged
extraction, the cost estimates and this gap using exact arithmetic.

## Simultaneous flat evaluations (v0.7.7)

[GeoThreeFlat](GeoThreeFlat.lean) proves `three_common_flat`. For every
cut system $P$ on one to three sites, there is one function $H$ on all
based dyadic tensors such that **every** finite nonempty family $S$
admits a `Flat` with exactly this $H$ and scale $\Delta(V)$. The function
is chosen before the arity, supports or bit counts. The following example
evaluates a supply on $T$ using the Flat constructed for $S$.

```lean
import GeoThreeFlat
open ATG.Geo ATG.Precision

example {ι A B : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype B] [DecidableEq B] [Nonempty B]
    (P : Cuts ι) (small : Fintype.card ι ≤ 3)
    (S : A → Finset ι) (T : B → Finset ι) (x : B → ℕ) (k : ℕ) :
    (threeFlat P small S).H (supply T x k) = P.quoteSupply T x k := by
  rw [threeFlat_same P small S T]
  exact (threeFlat P small T).on_supply x k
```

### Construction

[GeoCommon](GeoCommon.lean) records a price $r$ on a tensor $Y$ as
`Prescribed W Y r`, where $W$ assigns a width to every subset. The
two constructors encode the product and supply formulas. The product
may have no labels. A supply has at least one branch. Both allow
empty, private and repeated supports. `CommonFlat W H` requires
monotonicity, nonnegative values and agreement with every prescription.

For $W=\Delta$, monotonicity of the raw cut value and its upper bound on
supply prices settle comparisons with a product on the right. For a supply
on the right, [v0.7.5](GeoThreeTarget.lean) and [v0.7.6](GeoThreeSupply.lean)
provide the two cross-family inequalities. These arguments work whenever
`Cuts.SingletonCuts` holds. They prove `OrderedPrices W`, including
consistency when a tensor has several presentations.

[GeoSupplyCover](GeoSupplyCover.lean) covers each $X$ by a diagonal
supply with one branch for each coordinate tuple and one unused branch.
The map places the coefficient at one site and checks the coordinate at
every site. The unused branch handles empty axes. This exact dyadic
comparison makes the upper set nonempty and bounds the lower set.
[GeoCommonOrder](GeoCommonOrder.lean) then constructs

$$
H_-(X)=\sup(\{0\}\cup\{r:\exists Y\le X,\ \mathrm{Prescribed}(W,Y,r)\}),
\qquad
H_+(X)=\inf\{r:\exists Y\ge X,\ \mathrm{Prescribed}(W,Y,r)\}.
$$

These are the least and greatest common evaluations in pointwise order.
[`OrderedPrices.between`](GeoCommonBounds.lean) characterizes the common
evaluations as the monotone functions between them. For a single input
$X$, any $r\in[H_-(X),H_+(X)]$ is attained by the function
$Y\mapsto\max(H_-(Y),\min(r,H_+(Y)))$. The interval may collapse.
At zero total width the only common evaluation is the zero function.

### Geometry and checks

[GeoCommonHilbert](GeoCommonHilbert.lean) extends Hilbert width by zero
on the empty support. `hilbertFlatValue` uses $H_-$ and is invariant
under equality of all pairwise distances, even across different ambient
spaces. On at most three sites it dominates the earlier target-only
`envelope`. It is defined by a supremum over modular comparisons and
does not provide a numerical procedure for arbitrary tensors.

[GeoCommonExample](GeoCommonExample.lean) evaluates the same function on
three families at widths $(3,3,2)$, giving $40$, $20$ and $8$.
[Independent tests](../tests/test_three_flat.py) check row selections,
diagonal covers, equivalent cut representations and the extremal
construction on a finite preorder.

## Four-site partition rank (v0.8.0)

[PartitionBase](PartitionBase.lean) defines `HasPartition X L` over a field.
Each summand is a product of two functions. The first reads only coordinates
in its own proper cut $L_j$, the second only its complement.
[PartitionRank](PartitionRank.lean) proves that on finite axes with at least
two sites the minimum is attained and every slice decomposition is eligible.
[PartitionCuts](PartitionCuts.lean) classifies the seven unoriented cuts of
four sites. [`seven_cuts`](PartitionFour.lean) normalizes every summand by
swapping its factors as needed, preserving the total count.

### Two distinct lower bounds

For a **fixed** proper cut, [`target_fixed`](PartitionFixed.lean) gives the
exact minimum $2^{n b(L)}$ for the $n$th power of a binary label product.
Here $b(L)$ counts the bits read on both sides. The identity minor bounds
the number of factors in a matrix product. Only the upper bound transfers
directly to the unrestricted minimum.

For **mixed** cuts, [`diagonal_lower`](PartitionDiagonal.lean) takes one
local map from a common finite alphabet $D$ into each axis. If the resulting
array has entry one exactly on constant tuples and zero elsewhere, every
partition decomposition has at least $|D|$ terms. The result works over
arbitrary fields and for any finite number of sites with a chosen reference
site. With at least two sites, `diagonal_rank` gives equality on the diagonal.

The proof removes one non-reference site at a time. If $r$ terms isolate
that site, [`free_rows`](PartitionFree.lean) annihilates their one-variable
factors while keeping at least $|D|-r$ coordinates equal to one. The
[contraction](PartitionContract.lean) restricted to these coordinates is a
smaller diagonal. Every surviving term retains a proper cut. In particular
a two-against-two term becomes a three-site slice. Induction pays for the
discarded letters using the eliminated terms.

### From shared labels to a diagonal

A [`Packing S t p`](PartitionPacking.lean) assigns each binary slot to
at most one of $p$ bits. The supports carrying each given bit must cross
every proper cut. On the selected local words this forces each bit to agree
everywhere. [`Packing.sharp`](PartitionTarget.lean) gives exact rank
$2^{pn}$ when some proper cut has just $p$ crossing bits.

Let $m$ be the minimum of $b(L)$ over the seven cuts.
[PartitionWords](PartitionWords.lean) regroups the $n$ copies of each label
into one word before packing. A connected family on four sites contains
a connected subfamily of at most three slots. Each step of the
[greedy construction](PartitionGreedy.lean) consumes at most three slots
per cut. Thus `target_bounds` gives, for every support family and $n\ge 0$,

$$
2^{\lceil nm/3\rceil}\le \operatorname{prank}_{\mathbb Q}(Y^{\otimes n})\le 2^{nm}.
$$

An empty family, disconnected supports or the zeroth power give rank one.
[PartitionLabels](PartitionLabels.lean) also allows arbitrary positive label
dimensions. Any binary packing fitting those dimensions gives a lower bound.
Each proper cut gives an upper bound using the original crossing dimensions.
The Python method [`partition_rank_bounds()`](../src/arithmetic_tensor_geometry/product.py)
searches for a packing in batches. Its greedy choices may leave a gap.
The Lean theorems justify the bounds for valid packings. The Python
implementation is tested independently.

[PartitionPath](PartitionPath.lean) proves that the path with dimensions
$4,2,4$ has partition rank $2^n$ and slice rank $4^n$. The gap is strict
for every positive power. [Finite checks](../tests/test_four_partition.py)
cover all 2,048 simple families of shared binary supports, the path,
incompatible flattenings and a three-letter diagonal over $\mathbb F_2$.
The next section treats mixed arithmetic errors with bounded factors.
See v0.8.2 below for the obstruction to general four-site flats at the prescribed scale.

## Mixed arithmetic errors in partition rank (v0.8.1)

[PartitionBounded](PartitionBounded.lean) fixes the canonical side of each
of the seven cuts. On a singleton cut it is the isolated site. In a tie
it is the pair containing site zero. Only that factor needs height $h$,
meaning $|f|\le 2^h$ and $2^h f\in\mathbb Z$. The opposite factor may use
arbitrary rationals. The theorem `bounded_of_both` accepts any orientation
when both factors meet the height budget.

For the entire sum $Y$, the existing predicate `Accuracy q X Y` requires

$$
X(x) = Y(x)+2^q Z(x)+E(x),\qquad
Z(x)\in\mathbb Z,\quad |E(x)|\le 2^{-q}.
$$

[PartitionMixedRank](PartitionMixedRank.lean) defines `mixedRank X h q` as
the least feasible term count $R_{h,q}(X)$. Exact expansion along site
zero shows existence on finite axes. Selecting coordinates independently
at the four sites cannot increase this minimum.

### Why the height matters

[PartitionUnbounded](PartitionUnbounded.lean) proves that every four-site
unit diagonal on $d$ letters admits a one-term approximation at any
precision if the height bound is dropped. The term on input $(a,b,c,e)$ is
$2^{qa}\mathbf{1}_{b=c=e}2^{-qe}$. For $a>e$ its nonzero off-diagonal
entries are multiples of $2^q$. For $a<e$ each is at most $2^{-q}$.
The maximum magnitude of the first factor grows as $2^{q(d-1)}$ for $d>0$.

### The diagonal test

Suppose local selections give the unit diagonal on $D\le 2^p$ letters.
If $q>4p$, [`mixed_diagonal_lower`](PartitionMixed.lean) gives
$D\le R(2h+3p+1)$ for any feasible approximation with $R$ terms.
On the diagonal itself, `mixed_diagonal_split` gives the finer inequality

$$
D\le R_0(2h+p+1)+(R-R_0)(2h+3p+1)
$$

where $R_0$ counts terms isolating site zero.

1. [PartitionSupport](PartitionSupport.lean) picks a ternary annihilator
   of maximum support $U$ for the $R_0$ factors. There is no nonzero
   ternary annihilator on its complement, since it would extend the
   support. The earlier codimension bound gives $D-|U|\le R_0(2h+p+1)$.
2. [PartitionPivot](PartitionPivot.lean) contracts site zero with this
   vector. Divisibility by $2^q$ survives. Summing the low errors costs
   at most $p$ bits, so precision $q-p$ suffices for the next step.
3. [PartitionResidual](PartitionResidual.lean) eliminates the $R_0$ terms.
   Each remaining singleton cut or balanced cut yields one slice with
   height at most $h+p$ on its singleton factor.
4. The remaining diagonal has entries $\pm1$ on $U$.
   [PartitionSigned](PartitionSigned.lean) computes its Gram matrices
   and applies the three-site mixed bound, using $|U|^3<2^{q-p}$.
   Combining the two losses proves the claim. The precision inequality
   is sufficient. No optimality of the threshold is assumed.

### Products, powers and mapped supplies

For a binary shared-label product $Y$, let $m$ be the smallest number of
bits crossing a proper cut. For $p\le\lceil nm/3\rceil$ and $4p<q$,
[`mixed_target_bounds`](PartitionMixedTarget.lean) and the
[fixed-cut construction](PartitionAttain.lean) give

$$
\left\lceil\frac{2^p}{2h+3p+1}\right\rceil
\le R_{h,q}(Y^{\otimes n})\le 2^{mn}.
$$

An explicit packing can improve the numerator. `Packing.truncate` permits
fewer bits at lower precision. `labels_mixed_lower` also handles arbitrary
positive alphabet sizes by embedding binary subalphabets. The Python method
[`mixed_partition_lower_bound`](../src/arithmetic_tensor_geometry/product.py)
uses the greedy packing and caps its bit count at $\lfloor(q-1)/4\rfloor$
for $q>0$. At $q=0$ the zero tensor suffices for binary entries.
[Independent tests](../tests/test_mixed_partition.py) exercise the
arithmetic with exact fractions and both errors nonzero.

[PartitionSupply](PartitionSupply.lean) factors the output of the local
maps word by word. Each word may use its own canonical cut. If all local
maps have height $K$ and the supply key space has size at most $2^b$, the
canonical factors have height at most $4K+b$.
[`mixed_word_lower`](PartitionMixedWords.lean) bounds the total number of
terms, counting copies and crossing blocks, even when the error estimate
is available only after summing over all words.

When a packing of $p$ bits meets a cut of $p$ bits, take $h=Kn$ and any
$q>4pn$. [PartitionRate](PartitionRate.lean) absorbs the linear loss.
For every positive integer $s$, [`Packing.mixed_rate_sharp`](PartitionMixedPath.lean)
gives $2^{(sp-1)n}\le R_{h,q}^s$ and $R_{h,q}\le 2^{pn}$ for all sufficiently
large $n$ when $p>0$. At $p=0$ the rank is one. The formal statement uses
natural-number subtraction. For the path with edge sizes $4,2,4$, the
exponential rate is therefore one bit per copy. At $n=10,h=0,q=41$,
`Path.mixed_tenth` certifies a lower bound of 34 terms.

## Four-site target prices and a crossing counterexample (v0.8.2)

For sites indexed by `Fin 4`, let $D=\sum_a t_a\Delta(T_a)$,
$R=P.\mathrm{quoteSupply}(S,x,k)$ and $\delta=\Delta(\mathrm{univ})$.
The implication under study is
$\mathrm{target}(T,t)\le\mathrm{supply}(S,x,k)\Rightarrow D\le R$.
[TargetTest](GeoExtension.lean) uses $T=S$ and quantifies over all bit
budgets and selectors. The results below also compare different families.

### When the exact inequality holds

- [`four_quote` and `four_target`](GeoFourTarget.lean) allow arbitrary
  menus and all singleton cuts with at most one positive balanced
  direction, counting complements together.
- [`four_quote_no_pair`](GeoFourTarget.lean) permits all seven directions
  if each supply branch with $x_i>0$ has support size different from two.
  A zero-bit branch still contributes to the menu size. The demand
  may contain arbitrary pairs. For a menu with no pairs,
  `four_target_no_pair` gives the full test.
- [`FourChoice`](GeoFourChoice.lean) states the shared sufficient condition.
  Replace each positive cut by one of the four singletons or a fixed
  balanced direction without increasing either the missing demand bits
  or any branch's crossing bits. In the second case above, every balanced
  cut sees the same active branches. Choose one maximizing the demand
  bits it separates.
- [`four_quote_le_twice`](GeoFourApprox.lean) gives $D\le 2R$ without
  restrictions on the cut weights or supports. Keep the heaviest
  balanced direction and all singletons. Their quote is at most $R$.
  Every pair has width at least the total discarded weight, since at
  most one balanced direction misses it. A single cut maximizing the
  target bit count therefore bounds the discarded contribution by $R$.
  No sharpness claim is made for the factor two.

[GeoFourHilbert](GeoFourHilbert.lean) applies the last two bounds to
real inner product spaces with nonempty supports. The high-precision
corollary for menus without pairs retains the spectral, growth and
positivity hypotheses of the transfer theorem. For positive total width
and either exact test above, `four_flat_iff_supply` reduces existence of
a flat at scale $\delta$ to the remaining supply test.

### Why the balanced cut can be charged separately

For a power $m$ of the demand, put $d_C=\sum_{a:C\text{ splits }T_a}t_a$.
Suppose a bounded partition has $r_C$ terms on each singleton and on
one fixed balanced cut. Use the canonical orientation of
[BoundedPartition](PartitionBounded.lean), height $h$ on the first factor
and accuracy $q$ on the complete sum. For $b\ge4m\sum_a t_a$ and $q>2b$,
[`four_weighted_lower`](GeoFourLoss.lean) proves

$$
1\le (2(h+b)+b+1)\sum_C r_C\,2^{-m d_C}.
$$

1. Pin private labels. [Project the four axes](GeoFourProjection.lean)
   onto the spans of ternary annihilators. The relative squared error
   is at most the sum of the four normalized codimensions.
2. [Contract the terms](GeoFourFactor.lean) against independent tests
   on the two sides. All singleton terms vanish. Each surviving term
   has one factor of height at most $h+b$. Choose a [product basis](GeoFourSpan.lean)
   of at most $2^b$ tests. The [integral matrix estimate](GeoFourRank.lean)
   bounds the exact projected rank by $r_C(2(h+b)+b+1)$ on the balanced
   cut. One contraction and one row test together cost at most $2b$
   bits in the integer gap argument.
3. Fixing all internal shared labels gives
   [disjoint identity minors](GeoFourMinor.lean) of size $2^{m d_C}$.
   Their diagonals exhaust the nonzero entries. The [sum of the rank
   deficits](GeoFourEnergy.lean) bounds the squared error from below.
4. [Count the word terms](PartitionSupply.lean) with their own cut
   weights, then apply [the finite price bound](GeoFourPrice.lean).
   For local map height $K$ and at most $2^s$ source keys use $h=4K+s$.
   Taking equal powers in the comparison makes the loss linear in
   the power, so it disappears in the exponential growth bound.

A separate consequence of v0.8.1, [`four_packing_quote_mul`](GeoFourPacking.lean),
gives $\delta p\le dR$ for any packing of $p$ bits in $d>0$ copies,
even with crossing cuts. In particular $\delta\,\mathrm{minBits}(T,t)\le3R$.

[GeoFourExample](GeoFourExample.lean) takes all six edges at four demand
bits each. Offer 24 bits on each of $01,23$ and 16 on each remaining
edge, with no extra selector. Every singleton mixture passes the price
test. With unit weights on the four singletons and $01\mid23$, the
price gap $64>48+5\log_2 6$ rules out the comparison.

### A counterexample to the unrestricted cut statement

[GeoFourGap](GeoFourGap.lean) puts unit weights on $01\mid23$ and
$03\mid12$. This Hamming square has side widths 1, diagonal widths 2
and $\delta=2$. Use the same six branches on both sides. Demand 9 bits
on $02$ and 512 on $13$. Supply 1034 bits on each side, zero on the
diagonals and one selector bit. Then

$$
R=2\log_2(4\cdot 2^{517}+2)+2 < 1042=D.
$$

The [crossing decomposition](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/curvature.tex)
motivates testing two different factorizations. The proof here uses
the following elementary dyadic identity, verified directly in Lean.
On bit strings of length 512 let $\Gamma_i$ flip bit $i$ with sign
$(-1)^{\sum_{a<i}k_a}$ on row $k$. The
[anticommutator](GeoFourClifford.lean) gives

$$
\tfrac12(\Gamma_i\Gamma_j+\Gamma_j\Gamma_i)_{k\ell}
=\mathbf1_{i=j}\mathbf1_{k=\ell}.
$$

The [two networks](GeoFourSquare.lean) use wires $(01,03,23)$ and
$(12,23,03)$ respectively, with loads $(512,512,9)$. Each choice costs
1033 bits. For a length-$n$ selector word, group positions by selector
and wire. A batch of $s$ bits takes $\lfloor s/1034\rfloor+1$ slots.
The [schedule](GeoFourSchedule.lean) fits for $n\ge6\cdot1034$.
[Encoding](GeoFourEncode.lean) checks equality at exactly the readers
of each wire. [Local decoding](GeoFourRun.lean) realizes the entire
powered sum with one copy, height at most $n$ and zero errors.

Thus [`square_comparison`, `square_not_target` and `square_no_flat`](GeoFourCounterexample.lean)
give an actual modular comparison, failure of the test and nonexistence
of a flat **at the prescribed scale**. [`square_not_hilbert`](GeoFourMetric.lean)
rules out realizing the six distances in any real inner product space.
The exact inequality for general Hilbert placements with active pairs
remains open in this development.

[Python tests](../tests/test_four_target.py) check the finite counts,
the disjoint minors, the two price examples, signed permutations and
slot rounding independently of the Lean proofs.

## Euclidean four-site prices and crossing cuts (v0.8.3)

[`four_hilbert_quote_sqrt_two`](GeoQuadHilbert.lean) proves
$T\le\sqrt{2}\,R$ under modular comparison, for arbitrary finite
demand and nonempty supply menus on four sites in a real inner product
space. Here $T$ is the sum of the demanded bits times their widths
and $R$ is the supply log-sum price including the selector. Repeated
points, zero scale and active pair labels are allowed. The proof also
applies to any cut measure whose six pair widths are Hilbert distances.

### Geometry and a single tree

Order the three sums of opposite distances as $A\le B\le C$.
[Euler's quadrilateral identity and Ptolemy's inequality](GeoQuadDistance.lean)
give $C^2\le A^2+B^2$. The deficit is the squared norm of twice the
midpoint displacement plus twice the Ptolemy deficit. Thus
$C\le\sqrt{2}B$, with equality exactly for a square, including
the all-coincident case.

[Combine complementary cuts](GeoQuadProfile.lean) and fix site zero.
In the resulting order, $A,B,C$ correspond to $01|23,02|13,03|12$.
If $\delta$ is the total width, the three balanced cut masses are

$$
a=(B+C)/2-\delta,\qquad b=(A+C)/2-\delta,\qquad c=(A+B)/2-\delta.
$$

They satisfy $a\ge b\ge c\ge0$ and $4b\le C$. Define

$$
\kappa=\max\left\{1+\frac{2(b-c)}{B},\
1+\frac{2b}{C+2c},\ 1+\frac{c}{2b+c}\right\}
$$

with zero fractions evaluated as zero when both terms vanish.
[`quadFactor_le_sqrt_two`](GeoQuadFactor.lean) shows
$1\le\kappa\le\sqrt{2}$. If $c=0$ and $B>0$, this reduces to $C/B$.

[`profile_tree`](GeoQuadTree.lean) sets $p=1-1/\kappa$,
$t=\min\{c,p(b+c)\}$ and $v=\min\{b-t,pd_{03}/2\}$. It retains
mass $a-b+2t-c$ on $01|23$, adds $b-t+c/2-v$ to each singleton
at 0 and 3, and adds $c/2+v$ at 1 and 2. This
[tree](GeoQuadBuild.lean) has the same total width. Pair losses are
$t$ on 01 and 23, $c-t$ on 02 and 13, $2v$ on 03 and $2(b-t-v)$ on 12.
Each lies between zero and $p$ times the original pair distance.
The [triple perimeter formula](GeoQuadSupport.lean) extends both
inequalities to every subset simultaneously. Apply the v0.8.2 exact
test to the tree and [use monotonicity of the supply price](GeoQuadQuote.lean)
to obtain $T\le\kappa R$.

On the [Euclidean unit square](GeoQuadSharp.lean), every single
dominated tree has diagonal sum at most 2, while the actual sum is
$2\sqrt{2}$. This proves sharpness for the tree approximation.
Whether $T\le R$ holds for unrestricted Hilbert placements remains open.

### Charging just one diagonal

Return to cyclic labels 0, 1, 2, 3. If the segments 02 and 13 meet,
their projections overlap on every line. The projected perimeter is
twice the range. [Integration](GeoQuadConvex.lean) gives
$2\delta=d_{01}+d_{12}+d_{23}+d_{30}$, so every dominated tree of
equal scale preserves [all four cycle edges](GeoQuadCycle.lean).

One can [choose either diagonal](GeoQuadDiagonal.lean) to absorb the
entire loss $g=d_{02}+d_{13}-\max\{d_{01}+d_{23},d_{03}+d_{12}\}$.
Let $L_D$ count the demanded bits on diagonal $D$ plus half the
demanded bits on triples containing $D$. The full support has no loss.
[`four_hilbert_crossing_quote`](GeoQuadCrossing.lean) proves

$$
T\le R+g\min\{L_{02},L_{13}\}.
$$

When either load is zero the exact inequality follows for arbitrary
supply. For a shared menu in which one diagonal occurs only inside
the full support, [`four_hilbert_diagonal_target`](GeoQuadBoundary.lean)
gives `TargetTest`. The same module derives the high-precision
asymptotic bound under the hypotheses of `Cuts.high_precision`.

For the [v0.8.2 Clifford menu](GeoQuadClifford.lean), the squared
diagonal lengths sum to at most four times the square of the longest
side. Since $4(9^2+512^2)\le1025^2$, the demand is at most 1025
times the longest side. The supply already covers 1034 times that
length before the selector. This rules out a price violation for
this particular comparison on every Hilbert placement.

The [planar implementation](../src/arithmetic_tensor_geometry/quad.py)
computes the same masses and tree from half-perimeters. With $c=0$,
the sorted diagonals are 03 and 12, and `crossing_penalty` takes
supports in the original input order. [Exact tests](../tests/test_four_euclidean.py)
check all 16 subsets, all three branches of the factor, and all
24 permutations of a placement with an interior point.

## Two-diagonal demand and supply prices (v0.8.4)

### Exact tests with both diagonals present

Call the cycle tight when twice the total width equals the sum of the
four side widths. This holds if segments 02 and 13 intersect. The
alternating cut $02|13$ then has zero mass. Both remaining balanced
directions separate both diagonals and every triple. If no positive-bit
supply branch is a side pair, choose the direction that misses fewer
demand bits. The [word argument](GeoDualMatch.lean) gives $T\le R$
for arbitrary demand, including positive loads on both diagonals.
It also allows active supply sides in one opposite pair if the cut
missing that pair minimizes missed demand bits.

For a common menu with no side pair,
`four_hilbert_no_side_target` proves `TargetTest` and
`four_hilbert_no_side_bound` gives the high-precision consequence.
For [arbitrary cut measures](GeoDualTrim.lean), deleting $02|13$
preserves all demands contained in either diagonal and can only lower
the supply price. Thus `four_pairing_target` works without tightness
for menus consisting of subsets of either diagonal.

### Discounts on the supply branches

Write $\delta$ for the total width and $g$ for the excess of the sum of
the diagonals over the larger sum of opposite sides. For $D=02,13$ let
$c_D(s)$ equal 1 for $s=D$, $1/2$ for triples containing $D$, and 0
otherwise. With $0\le z\le1$, set $c_z=zc_{02}+(1-z)c_{13}$ and
$L_z=\sum_a t_a c_z(T_a)$. The two [endpoint trees](GeoQuadDiagonal.lean)
have the same three opposite sums and total width. They therefore have
the same balanced masses. Their [convex combination](GeoDualTree.lean)
is still a tree with at most one balanced direction. Its width on
every support $s$ is exactly $\Delta(s)-gc_z(s)$.

For a tight cycle of positive scale, write $W_i=x_i\Delta(S_i)$.
Applying the exact tree test with the new widths on both sides gives
[`four_split_quote`](GeoDualQuote.lean) in the equivalent form

$$
T\le U(z)=k\delta+\delta\log_2 M(z),\qquad
M(z)=\sum_i 2^{(W_i+g(L_z-x_i c_z(S_i)))/\delta}.
$$

[`four_split_exact`](GeoDualCertificate.lean) recovers the original price
when $M(z)\le\sum_i2^{W_i/\delta}$. This tests the sufficient bound
for a given comparison. A failing test supplies no counterexample.
The zero-width case follows directly since every support has width zero.

The [exponential sum](GeoDualPrice.lean) is convex as a function of $z$.
It attains its minimum on the unit interval. The better endpoint already
bounds the demand by at most $R+g\min(L_{02},L_{13})$. For
$M(z)=\sum_i2^{(b_i+z r_i)/\delta}$, the sign of the slope is the sign of
$\sum_i r_i2^{(b_i+z r_i)/\delta}$. The [tangent bound](GeoDualOptimize.lean)
certifies endpoints, stationary points and intervals bracketing a
minimizer. A symmetry exchanging the two corrections while preserving
branch prices certifies the midpoint.

### Other placements

For an arbitrary order, let $b$ equal half the cycle perimeter minus
$\delta$. Deleting the alternating cut of mass $b$ gives a tight
cycle at scale $\delta-b$ with gap $g+2b$. Subtract $b$ from the width
of every supply support meeting both diagonals, compute the split price
at the new scale, and add $b$ per demand bit meeting both diagonals.
[`four_hilbert_general_split_quote`](GeoDualGeneral.lean) proves this
bound without any intersection assumption. The optimal split within
this family need not improve the v0.8.3 multiplicative bound.

### A strict interior improvement

On the [3 by 4 rectangle](GeoDualRectangle.lean), the two diagonals
have width 5, $\delta=7$ and $g=2$. The [network](GeoDualNetwork.lean)
demands 7 bits on each diagonal. It uses two 21-bit diagonal branches
in a menu also offering 7 bits on each of 01 and 03, with one selector
bit. The [verified masses](GeoDualExample.lean) are

$$
M(1/2)=32864 < 65560 = \sum_i 2^{W_i/7}
< M(0)=M(1)=133216.
$$

[Python](../src/arithmetic_tensor_geometry/dual.py) chooses the matching
with the largest sum as the diagonals, retaining original site indices.
`four_site_quote_exact` evaluates a specified share, defaulting to one
half. `optimize_four_site_quote_exact` bisects the slope using SymPy
sign comparisons. The returned interval contains a minimizer and has
width at most $2^{-\mathrm{steps}}$. Coincident endpoints certify an
optimal share. Otherwise the routine uses the better endpoint. A sign
that cannot be resolved raises `ValueError`. The [tests](../tests/test_dual_quote.py)
include the exact masses, asymmetric optima, nonzero alternating mass,
repeated sites, relabeling and invalid inputs.

## Simultaneous four-site cut bounds (v0.8.5)

### A single distribution for seven cuts

Fix finite demand labels $(T_a,t_a)$, a nonempty finite family of
supply branches $(S_i,x_i)$ and $k$ selector bits. Keep repeated branches.
Let $c_j(U)$ be one if $U$ meets both sides of cut $j$ and zero otherwise.
For the four singleton cuts and $01\mid23$, $02\mid13$, $03\mid12$, put

$$
A_{ji}=k+x_i c_j(S_i)-\sum_a t_a c_j(T_a),\qquad
r_j(p)=H_2(p)+\sum_i p_i A_{ji}.
$$

At positive total width $\delta$, [folding complementary cuts](GeoJointWeights.lean)
and dividing their masses by $\delta$ gives a probability $q$ on these seven
rows. Every such $q$ occurs at unit width. [`joint_margin_eq`](GeoJointScale.lean)
identifies the normalized supply minus demand price with

$$
(R-T)/\delta=F(q)=\log_2\sum_i 2^{\sum_j q_j A_{ji}} .
$$

Both prices vanish at zero width. For any finite nonempty row and column
sets, [`joint_saddle`](GeoJointDuality.lean) proves the attained equality

$$
\min_q F(q)=\max_p \min_j r_j(p).
$$

The [entropy inequality](GeoJointEntropy.lean) gives
$\sum_j q_j r_j(p)\le F(q)$, with equality at the Gibbs weights of the
column scores. For the reverse bound, [minimize the exponential sum](GeoJointMin.lean)
on the closed simplex and differentiate along the segment to each
vertex. Even at a boundary minimum the right derivatives are nonnegative.
Consequently its Gibbs distribution earns at least the minimum on each
row, with equality on every row of positive weight.

[`four_joint_threshold_iff`](GeoJointTarget.lean) characterizes all
uniform estimates $T+b\delta\le R$ by the seven inequalities $r_j(p)\ge b$.
With $b=0$ and the same menu on both sides, `four_joint_target_iff`
quantifies over all valid modular comparisons. The distribution may
depend on the comparison but must be common to all seven directions.
The resulting bound [also applies](GeoJointTarget.lean) to real inner
product placements. Necessity here concerns the full cut simplex.

### Combining the three balanced directions

For each balanced cut $L$, a [valid comparison supplies a distribution](GeoJointFaces.lean)
$p_L$ covering $L$ and the four singleton cuts. For any mixture
$p=\sum_L w_Lp_L$, the [entropy gain](GeoJointMix.lean)
$G=H_2(p)-\sum_L w_L H_2(p_L)$ is nonnegative and

$$
r_j(p)=G+\sum_L w_L r_j(p_L).
$$

The singleton inequalities survive automatically. [`four_mixture_iff`](GeoJointCombine.lean)
tests just the three remaining rows for this mixture. For actual
unoriented masses $m_j$, [`four_weighted_surplus`](GeoJointWeighted.lean)
retains the signed bound $R-T\ge\sum_j m_j r_j(p)$. Discarding positive
surpluses gives the correction in `four_mixture_residual`,

$$
T\le R+\sum_{j\text{ balanced}}m_j\max(0,-r_j(p)).
$$

[`four_triangle_menu_target`](GeoJointTriangle.lean) needs no additional
numerical hypothesis. After relabeling, every support may be a subset
of $012$, the triple $123$, the full set, or any singleton. A tree
measure preserves all these widths simultaneously. In contrast,
[`Clifford.square_faces_not_joint`](GeoJointExample.lean) shows that
the three separate five-row certificates need not yield a seven-row
certificate. The Hamming square violates the unrestricted cut claim
and leaves the general Euclidean question open.

### An exact optimum and a strict improvement

In order $02,13,01,23,03,12$, take $t=(8,8,1,1,1,1)$, six 21-bit branches
and $k=1$. [`route_labels`](GeoJointNetwork.lean) realizes the comparison.
On the cyclic $3\times4$ rectangle the total width is 7, demand is 94,
and the supply mass is 74752 before the selector. The [minimum split
mass](GeoJointGap.lean) from v0.8.4 is $17408\cdot2^{16/7}>74752$.
Yet the [simple distribution](GeoJointWitness.lean) with probability
$1/4$ per diagonal and $1/8$ per side guarantees $94+35/4\le R$.
[`rectangle_separation`](GeoJointExample.lean) verifies the comparison,
the improvement and the failure of every diagonal split on the same placement.

The [optimal distribution](GeoJointExact.lean) has probability $8/21$
per diagonal and $5/84$ per side. [`sharp_margin`](GeoJointSharp.lean)
gives the exact largest uniform margin

$$
b_*=\frac32+\log_2(84/5)-\frac{16}{21}\log_2(32/5).
$$

For total diagonal probability $d$, averaging the four singleton rows
bounds $b-H_2(p)$ by $3/2$. Averaging the $01$ and $03$ rows bounds it
by $3/2+(21/2)(d-16/21)$. The entropy inequality gives
$H_2(p)\le\log_2(84/5)-d\log_2(32/5)$. The two resulting affine bounds
meet at $d=16/21$, where the displayed distribution attains both.

### Checking a fixed comparison in Python

[`joint_cut_test`](../src/arithmetic_tensor_geometry/joint.py) searches
for witnesses using floating point, then normalizes them to exact rational
distributions. Both can be supplied directly to replay a result. The
[integer bounds](../src/arithmetic_tensor_geometry/_joint_bounds.py)
round the minimum row surplus down and the log mass up. A nonnegative
lower endpoint certifies the price inequality on the entire simplex.
A negative upper endpoint gives a violating cut distribution. Otherwise
the result is undecided. Precision controls endpoint rounding and the
search budget controls candidate selection. The arithmetic implementation
is covered by Python tests, including the exact margin above. The Lean
proofs concern the mathematical inequalities independently of the search.

## Euclidean restrictions on simultaneous cut tests (v0.8.6)

### From pair distances to cut masses

Let $s$ be the sum of the four singleton masses. Cyclically order the
balanced masses $01\mid23,02\mid13,03\mid12$ as $a,b,c$ so that $c$ is
minimal. Set $u=a-c$, $v=b-c$, $X=s+4c$. The three opposite pair sums
are $X+2v$, $X+2u$, and $X+2u+2v$. Euler's quadrilateral identity and
Ptolemy's inequality give

$$
(X+2v)^2+(X+2u)^2-(X+2u+2v)^2=X^2-8uv\ge0.
$$

[`region_deficit`](GeoRegionDistance.lean) identifies the deficit with
a squared midpoint displacement term plus twice the Ptolemy slack.
If $u\ge v$, this yields $2\sqrt{2}\,v\le X$. The [unit square](GeoRegionSquare.lean)
attains equality with $v>0$, so the coefficient is sharp. These facts
hold for any representation whose pair widths are Hilbert distances.

The [Hamming square](GeoRegionExample.lean) has $u=v=1$ and $X=0$.
Conversely, the [three-spoke star](GeoRegionLimit.lean) satisfies every
product constraint strictly. Its three leaves would have pairwise
distances 2 and distance 1 to the center, contradicting the centroid
identity. The constraints therefore give an outer approximation.

### Piecewise linear bounds and the finite test

Write $m=u+v$ and $(u,v)=m(1-r,r)$. If $m=0$ any ratio in $[0,1]$
works. On an interval $[l,h]$ choose nonnegative endpoint heights
$L,H$ bounded by $g(l),g(h)$ where $g(r)=\sqrt{8r(1-r)}$.
[`region_mass`](GeoRegionChord.lean) proves that for $r=(1-t)l+th$,

$$
X\ge m g(r)\ge m\big((1-t)L+tH\big).
$$

On the [uniform grid](GeoRegionGrid.lean) of $n>0$ intervals the heights
are rounded down to multiples of $2^{-p}$. The maximum vertical error
in the height is at most $\sqrt{2/n}+2^{-p}$. This estimate concerns the
geometric approximation. The search for a branch distribution may have
an additional optimization gap.

Fix a branch distribution and subtract the desired margin $b_*$ from
each of the seven row surpluses to obtain $R_j$. For each of the five
values

$$
d\in\left\{R_0,R_1,R_2,R_3,(R_{01}+R_{02}+R_{03})/4\right\},
$$

test $d\ge0$ and the two endpoint inequalities

$$
(1-l)R_a+lR_b+Ld\ge0,\qquad (1-h)R_a+hR_b+Hd\ge0.
$$

Here subscripts $a,b$ designate the directions carrying the corresponding
masses. [`region_vertices_iff`](GeoRegionVertices.lean) reduces these
15 conditions to the minimum of the five values and the same two
endpoint tests. [`region_select`](GeoRegionBound.lean) combines them
with the chord bound to prove a nonnegative weighted surplus.
[`region_cover_iff`](GeoRegionDuality.lean) applies the v0.8.5 minimax
identity to the normalized rays in each region, including mixtures of
the rays. This equivalence concerns the regional relaxation.

[`four_region_bound` and `four_hilbert_region_bound`](GeoRegionTarget.lean)
yield $T+b_*\delta\le R$ for every admissible cut measure and every real
inner product placement, including zero width. The distribution may vary
with the interval and the choice of lightest cut. A global certificate
[works unchanged](GeoRegionData.lean). A certificate also survives
[refinement](GeoRegionRefine.lean) whenever both new endpoints lie on or
above the previous chord within its interval. `four_region_target`
requires a certificate for each valid modular comparison of the menu.

### The Clifford comparison

[`six_regions` and `square_region_margin`](GeoRegionExample.lean) use
two intervals with midpoint height $7/5$ and the three possible choices
of lightest cut. In branch order $01,03,12,23,02,13$ the two distributions
are $(w,1/2-w,1/2-w,w,0,0)$ with $w=59/240$ or $61/240$.
Their [entropy](GeoRegionBias.lean) is at least $119/60$ bits.
The [endpoint inequalities](GeoRegionClifford.lean) prove the uniform
bound $T+4\delta\le R$. [`grid_certificate`](GeoRegionReplay.lean) transfers
this certificate to the two-interval grid at every precision of at least
seven bits.

[`euclidean_cut_test`](../src/arithmetic_tensor_geometry/euclidean.py)
uses [rational rays](../src/arithmetic_tensor_geometry/_region.py).
It compares the unrestricted candidate and a separate candidate for
each region. The final decision uses rational lower bounds. Supplying
the branch distributions explicitly bypasses the search. A negative
lower bound leaves the Euclidean question open. The test concerns prices
for the specified menu and does not establish a modular comparison.

## Euclidean realization of four-site distances (v0.8.7)

### The anchored Gram test

[`DistanceData`](GeoGramData.lean) assumes a symmetric, nonnegative
four-by-four real table $D$ with zero diagonal. Distinct labels may
coincide. With anchor 0 form the matrix

$$
G_{ij}=(D_{0i}^2+D_{0j}^2-D_{ij}^2)/2,\qquad i,j=1,2,3.
$$

[`realizable_iff_rank`](GeoGramRealize.lean) proves that $D$ is realized
in $\mathbb R^n$ exactly when $G$ is positive semidefinite and has rank at
most $n$. The inner products of the differences from the anchor give
necessity. For sufficiency [`gram_factor_dim`](GeoGramRank.lean) uses a
factorization $G=B^\mathsf{T}B$, takes an orthonormal basis of the column
span and pads with zeros as needed. Inserting the origin recovers all
six distances. The proof includes rank zero.

For a real symmetric matrix of order three,
[`gram3_psd_iff`](GeoGramMinors.lean) checks all seven principal minors.
The determinant of $G+tI$ is strictly positive for every $t>0$ if all
these minors are nonnegative, ruling out negative eigenvalues.
[Heron's identity](GeoGramMetric.lean) makes the order-two minors
nonnegative under the triangle inequalities, which every nonnegative cut
measure satisfies. Thus for cut distances a negative determinant excludes
every Hilbert placement, zero permits a planar one, and positive requires
exactly three dimensions. [`gram_implies_region`](GeoGramCut.lean)
recovers the v0.8.6 product restrictions. The [three-spoke star](GeoGramExamples.lean)
satisfies those restrictions but its Gram determinant is $-4$.

### A certificate for failure

For any $w$ with $\sum_i w_i=0$, write $v=(w_1,w_2,w_3)$. Then

$$
\sum_{i,j} w_i w_j D_{ij}^2=-2v^\mathsf{T}Gv.
$$

[`distanceGram_obstruction_iff`](GeoGramNegative.lean) proves that a
strictly positive left side is a complete obstruction. This criterion
also shows that relabeling or changing the anchor preserves feasibility.
The [Python implementation](../src/arithmetic_tensor_geometry/gram.py)
accepts distances, squared distances or the seven unoriented cut masses.
[Symmetric elimination](../src/arithmetic_tensor_geometry/_gram_factor.py)
keeps a change of basis for lifting any negative direction. A zero pivot
with a nonzero off-diagonal entry supplies a strict witness too. On
success the factor gives coordinates in minimum dimension. Floating
inputs are interpreted at their stored binary values. The Python code
is tested independently of the Lean proofs.

### Which widths do the distances determine?

[`cut_width_interval`](GeoGramInterval.lean) gives all possible full
widths of cut measures with fixed pair data. Let $T_i$ be half the
perimeter of the triangle opposite site $i$, and $C_{ij}$ half the
length of the four-cycle crossing the partition $ij\mid k\ell$. At
full width $\delta$ the [inverse formulas](GeoGramScale.lean) are

$$
s_i=\delta-T_i,\qquad a_{ij}=C_{ij}-\delta .
$$

Nonnegativity is equivalent to $\max_i T_i\le\delta\le\min_{ij}C_{ij}$.
The interval is nonempty exactly when the triangle inequalities hold.
For [six unit distances](GeoGramAmbiguity.lean) the interval is
$[3/2,2]$, although the common Gram determinant is $1/2$.

All [proper support widths](GeoGramWidths.lean) already agree for
measures with identical pair data. If a Hilbert placement exists,
[`unique_geometric_width`](GeoGramScale.lean) picks out exactly one
geometric full width in the cut interval. A singleton interval therefore
settles full compatibility once the pairs are realizable.
[`GramFull`](GeoGramFull.lean) tests the remaining equality using any
one three-dimensional realization. The resulting `gram_target_iff`
reduces the geometric target question to a condition on full profiles.
It leaves the price inequality for arbitrary comparisons open.

## Four-site Gaussian width (v0.8.8)

For a nonnegative symmetric hollow table $D$ let $G$ be the anchored
Gram matrix from v0.8.7. The new
[`gram_width_realization`](GeoGaussWidth.lean) gives an exact test
for a prescribed width $\delta$ in dimension $n$. The three conditions
are $G\succeq0$, $\operatorname{rank}G\le n$ and
$\delta=\operatorname{gramWidth}(D)$. The scalar formula needs no choice
of a factor of $G$. When the input is a cut measure, `gram_full_width_iff`
reduces the test to $\det G\ge0$ and equality of the total mass with
this same width.

### Scalar formula

Write $Q_{ij}=D_{ij}^2$. For each unordered edge $ij$ let $k,\ell$
be the other two sites. Define

$$
L=Q_{ij},\quad U=(Q_{ik}+L-Q_{jk})/2,\quad
V=(Q_{i\ell}+L-Q_{j\ell})/2,\quad
W=(Q_{ik}+Q_{i\ell}-Q_{k\ell})/2 .
$$

Projecting off the edge gives a two-by-two Gram matrix with diagonal
$Q_{ik}-U^2/L,Q_{i\ell}-V^2/L$ and off-diagonal $W-UV/L$.
For strict triangle inequalities the [edge formula](GeoGaussEdges.lean)
is

$$
\theta_{ij}=\arccos\!\left(
\frac{UV-LW}{\sqrt{(LQ_{ik}-U^2)(LQ_{i\ell}-V^2)}}\right),
\qquad
\Delta=\sum_{i<j}\frac{D_{ij}\theta_{ij}}{2\pi}.
$$

The sign selects the **exterior** dihedral angle. The formula also
covers coplanar points with no collinear triple. An edge supporting the
hull contributes half its length, while a line separating the other
two vertices contributes zero. A [tight triangle](GeoGaussFlat.lean)
forces the singleton mass of its middle site to vanish. The width
then equals the largest triangle half-perimeter, even for coincident
sites. This branch avoids every zero-length edge and zero projected
face direction.

### From the Gaussian integral to the edge sum

1. Translate the cone where site $i$ uniquely maximizes
   $\langle z,p_i\rangle$ by evaluating its indicator at $Z+t p_i$.
   [Differentiating the shifted Gaussian density](GeoGaussTilt.lean)
   at zero gives the integral of $\langle z,p_i\rangle$ over that cone.
2. [Telescope the three half-space indicators](GeoGaussVertex.lean).
   For each moving face, [resample the edge component](GeoGaussSplit.lean)
   as an independent standard Gaussian. The [one-dimensional difference
   quotient](GeoGaussSlice.lean) is bounded by the displacement speed
   times the density at zero. Nonzero residual directions give locally
   constant remaining indicators almost everywhere, justifying
   [dominated convergence](GeoGaussCone.lean).
3. The remaining two projections have a [joint law determined by
   their Gram matrix](GeoGaussWedge.lean). The [polar integral on the
   plane](GeoGaussPolar.lean) gives the sector probability
   $\theta_{ij}/(2\pi)$, including both endpoint angles.
4. Multiplication by $\sqrt{2\pi}$ cancels the scalar density at zero.
   [Summing over the four cones](GeoGaussSupport.lean) omits only a
   null tie set. The two directed coefficients on each edge sum to
   $\langle p_i-p_j,p_i-p_j\rangle/D_{ij}=D_{ij}$.
   Congruence then extends the result to arbitrary real inner product
   spaces by compression to three coordinates.

[`gram_distance_target_iff`](GeoGaussTarget.lean) expresses the geometric
target question using only PSD distance data and the original modular
comparisons. On two or three sites, `gramPrice` uses the sum of ordered
distances divided by $2(|S|-1)$. It is zero for at most one site and
uses `gramWidth` for the full support. The equivalence does not prove
the price inequality for every comparison.

For the [unit tetrahedron](GeoGaussExample.lean) the width is
$3\arccos(-1/3)/\pi$, strictly between $3/2$ and $2$. In the earlier
`equidistantCuts` family, `equidistant_gram_full_iff` identifies the
unique singleton mass $t=\Delta-3/2$. Each balanced mass is $2-\Delta$.

### Evaluating the formula

[Python](../src/arithmetic_tensor_geometry/gram.py) uses the planar
convex hull in ranks zero through two and exact SymPy angles in rank
three. For rational squared distances, [outward rounding](../src/arithmetic_tensor_geometry/_gram_bounds.py)
uses integer square roots. In rank three it computes squared sine and
cosine before rounding, reflects to an angle at most $\pi/4$ and uses
the half-angle tangent. An alternating arctangent series with a
first-omitted-term bound and Machin's identity enclose the angles and
$\pi$. Precision increases until the **absolute** span is at most
$2^{-\mathrm{bits}}$. An enclosure containing a proposed width cannot
by itself establish equality unless it collapses to that width.

The Lean proofs cover the real-valued formulas. The Python algorithms
are [tested separately](../tests/test_gaussian_width.py), including
relabeling, independent outward normals and distances on both sides
of the planar boundary.

## Geometric target certificates (v0.8.9)

### Exact and finite families of distributions

For a distance table $D$ with positive semidefinite anchored Gram matrix,
write $\delta=\operatorname{gramWidth}(D)$ and let $m_j$ be the seven
unoriented masses recovered by the v0.8.7 inverse formulas.
[`gram_mass_eq`](GeoGramSurplus.lean) identifies each mass with the
corresponding folded cut weight. At positive width $q_j=m_j/\delta$
is a probability distribution. With $A$ the matrix `cutPayoff` of a
fixed comparison, the price gap is

$$
R-T=\delta\log_2\sum_i 2^{\sum_j q_j A_{ji}}
=\max_{p\in\Delta_I}\sum_j m_j
\left(H_2(p)+\sum_i p_i A_{ji}\right).
$$

[`gram_gibbs_eq`](GeoGramSurplus.lean) proves attainment by the Gibbs
distribution of the column scores. [`gram_weighted_target_iff`](GeoGramTarget.lean)
requires nonnegative weighted surplus for every modular comparison and
every realizable table. A branch distribution can depend on both. The
zero-width case has zero gap and requires no division by a positive scale.

For nonempty supports, translation, compression and dilation reduce
positive-width profiles to [anchored placements of width one](GeoGramCompact.lean)
in three coordinates per site. The diameter is at most one and Gaussian
width is continuous even at collisions. This set is compact, hence the
[minimum normalized margin](GeoGramMinimum.lean) is attained.
[`gram_threshold_iff`](GeoGramTarget.lean) tests a proposed margin $b$
on distance tables of Gaussian width one.

For every $\varepsilon>0$, [`joint_finite_approx`](GeoGramFinite.lean)
selects finitely many branch distributions by compactness of the cut
simplex. [`gram_finite_target_iff`](GeoGramTarget.lean) gives the
following equivalent condition for the geometric target question.

1. Fix any valid modular comparison and any $\varepsilon>0$.
2. Select a finite family of branch distributions.
3. For every PSD distance table of width one, at least one member must
   have weighted surplus at least $-\varepsilon$.

The family precedes the distance table in this quantifier order. The
remaining domain of distance tables is continuous. If the gap is strictly
above $b$ at every normalized placement, `gram_cover_of_strict` gives a
finite family at $b$ itself. The [examples](GeoGramComparison.lean)
apply this to actual modular comparisons. The general sign of the
margin for all modular comparisons remains open.

### A sharp family with two diagonal demands

The four side branches on $01,03,12,23$ each carry $d$ bits. The two
diagonal branches carry zero bits. Demand $a,b\ge0$ on $02,13$, and let
$k$ be the selector cost. Put $C=\sqrt{a^2+b^2}$ and $L=4\cdot2^{d/2}$.
When

$$
d\ge 8,\qquad 2C\le d\,L/(L+2),
$$

[`side_margin_iff`](GeoRmsSharp.lean) gives the exact greatest uniform
coefficient in $T+m\delta\le R$ as $m=k+\log_2(L+2)-C$.

To see why, divide the sides by $\delta>0$ and let $r$ be their root
mean square. The cycle bound implies $r\ge 1/2$. The [quadrilateral
identity and Cauchy–Schwarz](GeoRmsGeometry.lean) bound the normalized
demand by $2Cr$. At $d\ge8$ a [global tangent inequality](GeoRmsMass.lean)
gives $\sum_{i=1}^4 2^{d s_i}\ge4\cdot 2^{d r}$, where $s_i$ are the
normalized sides. This step uses the tangent at $r^2$ in the **squared**
side variable, including small or zero sides. The [two-group Gibbs
bound](GeoRmsSlope.lean) at $r=1/2$ and the slope hypothesis then give
the claimed [lower estimate](GeoRmsPrice.lean).

The [rhombus](GeoRmsRhombus.lean) with half-diagonals $a,b$ has full
width $2C$ and normalized sides $1/2$. Every inequality is tight there.
When both demands vanish any nontrivial rhombus works. Outside the
slope regime, the same witness bounds the optimum from above, and a
[universal lower estimate](GeoRmsBaseline.lean) replaces $C$ by $a+b$.
The two bounds coincide if either demand vanishes.

### Two different strict improvements

- [Clifford comparison](GeoRmsClifford.lean). For $(a,b,d,k)=(9,512,1034,1)$
  the sharp coefficient is $1+\log_2(4\cdot 2^{517}+2)-\sqrt{262225}$
  and exceeds $7.92$. The previous [product region](GeoRmsRegionGap.lean)
  includes the masses $(0,3,0,3,2,0,2)$ with Gram determinant $-6400$ and
  margin below five. No refinement covering that whole region can reach
  five. Here the Euclidean constraint already explains the gain.
- [Full width versus PSD alone](GeoGramSeparation.lean). Demand one bit
  on each of the six pairs, offer eight bits on each and pay one selector
  bit. The optimal uniform margin for cuts with PSD pair data is
  $1+\log_2 12$. Six equal distances of one and the upper cut width of
  two attain that value. The [strict exponential estimate](GeoGramEqual.lean)
  rules out equality for every normalized geometric placement using the
  exact regular tetrahedron width. Compact attainment turns this pointwise
  strict inequality into a uniform improvement. Its size is not evaluated.

### Python certificates

[`gram_target_test`](../src/arithmetic_tensor_geometry/gram_target.py)
uses rational squared distances and ignores any supplied cut total.
After rescaling to diameter one it combines the seven cut terms into
signed coefficients of distances and full width, collecting proportional
square roots before rounding. Outward bounds on the scores and monotonicity
of the log-sum give a normalized margin interval of span at most
$2^{-\mathrm{precision}}$. At width zero it reports the exact gap zero.

[`diagonal_target_test`](../src/arithmetic_tensor_geometry/diagonal_target.py)
returns a lower bound over all configurations and an upper bound from
a replayable placement. When `sharp` is true the span is at most
$2^{-\mathrm{precision}}$. Otherwise there can also be a gap between the
analytic bounds. The [pointwise tests](../tests/test_gram_target.py)
and [uniform tests](../tests/test_diagonal_target.py) exercise the Python
implementations separately from the Lean proofs. A negative price gap
only yields a counterexample to a modular target claim if the corresponding
modular comparison has also been established.

## Optimal margins with independent side capacities (v0.8.10)

Use the six supports in `Clifford.S`. The side capacities $d_i$ are in
order $01,03,12,23$, the last two supply capacities are zero, and $k$
is the selector cost. The objective for real $a,b\ge0$ is

$$
F=k+\log_2\left(2+\sum_i2^{d_i s_i}\right)-au-bv,
\qquad
(s_0,s_1,s_2,s_3,u,v)=
\frac{(D_{01},D_{03},D_{12},D_{23},D_{02},D_{13})}{\delta}.
$$

Here $\delta$ is the full Gaussian width. The [price identity](GeoAsymPrice.lean)
gives the original slack $\delta F$ at positive width. The original
inequality holds with equality at width zero. [`asym_bound_iff`](GeoAsymOptimal.lean)
identifies `asymOpt` with the largest uniform coefficient, and
`asym_attained` produces a geometric cut profile realizing it. For integer
demands [`asym_target_iff`](GeoAsymTarget.lean) specializes this criterion
to a single target and supply. The test with a given menu does not
establish its modular premise.

### Finite certificates with an explicit error

[Three plane rotations](GeoAsymTriangular.lean) put the translated points in
the [frame](GeoAsymData.lean)
$0,(x_0,0,0),(x_1,x_2,0),(x_3,x_4,x_5)$. Zero pivots are allowed.
[Rescaling](GeoAsymNormalize.lean) to $\max |x_i|=1$ leaves $F$ unchanged.
The frame width is then at least one. A coordinate change bounded by
$\varepsilon$ moves each of the three free points by at most
$2\varepsilon$. The full width changes by at most $6\varepsilon$,
the distances by at most $4\varepsilon$, and their [normalized values](GeoAsymFrame.lean)
by at most $10\varepsilon$. The log-sum is 1-Lipschitz in the largest
absolute score change, so the objective changes by at most
$10(\max d_i+a+b)\varepsilon$.

[Round to the nearest multiple of $1/n$](GeoAsymGrid.lean) on each
face, preserving a unit coordinate. There are at most $12(2n+1)^5$
grid points. For $n>0$, [`asym_grid_enclosure`](GeoAsymOptimal.lean)
gives

$$
M_n-\frac{5(\max d_i+a+b)}n \le M\le M_n,
\qquad M=\min F,\quad M_n=\min_{\text{grid } n}F .
$$

Thus the grids converge even when the minimizing configuration changes
rank. `asym_grid_iff` also handles a zero optimum. No finite sign decision
at exact equality follows from convergence alone.

The [Python search](../src/arithmetic_tensor_geometry/asymmetric_target.py)
starts with uniform and regional lower bounds and replayable geometric
candidates. Floating point only proposes distributions and planar
placements. Central reflection leaves six positive faces to cover.
The [adaptive search](../src/arithmetic_tensor_geometry/_asymmetric_boxes.py)
bisects the longest coordinate of a box with smallest lower bound.
Each child retains its parent's bound. [`asym_cover_lower`](GeoAsymTarget.lean)
justifies the center estimate with variable radii. The implementation
also intersects distance intervals with the triangle and tour bounds
on total width. Centers use [rational squared distances](../src/arithmetic_tensor_geometry/_asymmetric_frame.py)
and outward bounds for the Gaussian width. The Python implementation
and its [tests](../tests/test_asymmetric_target.py) are separate from
the kernel proofs. The returned interval includes any unresolved search gap.

### Cases with attaining formulas

- If $\max(d_0 2^{d_0},d_3 2^{d_3})\le\min(d_1,d_2)$, the [exponential
  tangents](GeoAsymSplit.lean) at $(1,0,0,1)$ and $\sum s_i\ge2$ prove
  $M=k+\log_2(2^{d_0}+2^{d_3}+4)-a-b$. The segment $(0,1,1,0)$
  saturates both demands. The opposite pairing works after interchanging
  sites 1 and 3.
- When $b=0$, try $(0,x,1,y)$ with $x,y\in[0,1]$. For capacities
  $l,r>0$ on a two-edge path, clip $(r+\log_2(r/l))/(l+r)$ to $[0,1]$.
  Put all length on a zero-capacity leg when available. Apply this to
  $(d_0,d_2)$ and $(d_1,d_3)$. At $t=(x,y,1-x,1-y)$ write
  $w_i=d_i2^{d_it_i}/(2+\sum_j2^{d_jt_j})$. Each positive leg has the
  smaller slope of its path. For $m=\min(w_0,w_2)$ and $n=\min(w_1,w_3)$,
  the [logarithmic tangent](GeoAsymLine.lean) changes by at least
  $m(R-1)+n(S-1)$ where $R=s_0+s_2$ and $S=s_1+s_3$.
  Since $R,S\ge u$ and $R+S\ge2$, this is at least $|m-n|(u-1)$.
  Thus $a\ge|m-n|$ suffices for optimality. The proof takes the
  endpoint or equal-slope conditions as hypotheses. The Python helper
  checks them exactly for rational splits and can also enclose an
  irrational optimum using rational Gibbs probabilities.
- [`asym_equal_optimal`](GeoAsymSharp.lean) recovers the earlier
  rhombus formula when the four capacities agree and the slope condition holds.

### A computable lower bound for distinct capacities

Let $\ell=\min_i d_i\ge8$, $S=\sum_i d_i^{-2}$, $T=1/\sqrt S$,
$C=\sqrt{a^2+b^2}$ and $z=\sqrt{\sum_i s_i^2}\ge1$.
[Weight the exponential tangents](GeoAsymRms.lean) by $d_i^{-2}$
at the common argument $Tz\ge4$. The quadratic terms cancel and the
mass is at least $\ell^2 S\,2^{Tz}$. Combine $au+bv\le Cz$ from Euler's
identity with $au+bv\le a+b$. For $0\le r\le1$ and $rC\le T$,
[`asym_rms_lower`](GeoAsymEstimate.lean) yields

$$
M\ge k+\log_2(\ell^2 S)+T-rC-(1-r)(a+b).
$$

[Branchwise monotonicity](GeoSupplyMono.lean) preserves the original
Clifford modular comparison when every $d_i\ge1034$. At
$d=(1034,1037,1036,1035)$, $a=9$, $b=512$, $k=1$,
the [lower estimate](GeoAsymExample.lean) takes $r=1$. An
[integer placement](GeoAsymWitness.lean) with crossing diagonals
has all four scores at most $517.75$ and demand at least $512.0792$.
Including both idle branches gives the [kernel-checked interval](GeoAsymClifford.lean)
$8.665<M<8.671$. Neither endpoint is claimed to be attained.

## Scalar budgets for the high-precision bound (v0.8.11)

Fix a finite site set and a nonempty finite family of supports $S_i$.
Write $T(t)=\sum_i w_it_i$ for demand, $B(x)=\max_i w_ix_i$ for the
peak branch cost, and $k\delta$ for the separate selector cost.
All comparison tests below quantify over actual modular relations
$\mathrm{target}(S,t)\le\mathrm{supply}(S,x,k)$. No cut relaxation
is substituted for that premise.

### Exact reduction with the same additive constant

For $w_i>0$ and $b\ge0$, put $u_i(b)=\lfloor b/w_i\rfloor$.
The equivalence $B(x)\le b\iff x\le u(b)$ gives
$x\le u(B(x))$, $B(u(B(x)))=B(x)$ and $u(B(u(b)))=u(b)$.
[Coordinate selection](GeoSupplyMono.lean) embeds the original comparison
in the larger supply. As the maximum is attained at some branch, the
following tests are equivalent for each fixed $C$.

- The [original branch condition](PrecisionBudget.lean) asks for some $i$
  with $T(t)\le w_ix_i+k\delta+C$ whenever the relation holds.
- `PeakTest` asks for $T(t)\le B(x)+k\delta+C$ on the same relations.
- [`BudgetTest`](PrecisionBudgetNormalize.lean) checks only supplies
  $u(b)$ with right-hand side $b+k\delta+C$. Testing $b=mw_i$ for
  $i\in I$ and $m\in\mathbb N$ already suffices.

For nonnegative widths, [`FreeBudgetTest`](PrecisionBudgetZero.lean)
uses a common integer $Z$ on the zero-width coordinates. In the reverse
direction take their largest original capacity, or zero if none exist.
No fixed finite vector can dominate every supply of peak zero when a
width vanishes. The spectral transfer below requires positive widths.

### A weaker sufficient hypothesis and integer budgets

For $w_i,\delta>0$, [`high_precision_of_rate`](PrecisionBound.lean) allows

$$
\forall\varepsilon>0\ \exists C_\varepsilon\ \forall t,x,k,\quad
\mathrm{target}(S,t)\le\mathrm{supply}(S,x,k)\ \Longrightarrow\
T(t)\le (1+\varepsilon)(B(x)+k\delta)+C_\varepsilon .
$$

The constant may depend on the fixed family and tolerance. To see why
this works, suppose a linear deficit persists along a subsequence.
The assumed linear growth of the total input size lets us choose one
$\eta>0$ such that shrinking sizes by $1/(1+\eta)$ preserves at least
half that deficit. [`fixed_blocks_rate`](PrecisionRateGap.lean) uses the
existing fixed-block argument with overhead
$(C_\eta+\sum_i w_i)/(1+\eta)$. Rescaling the integer demands by
$1+\eta$ and rounding down loses at most $\sum_i w_i$. The resulting
single comparison contradicts the estimate at $\eta$.

This [rate condition is equivalent](PrecisionBudgetGrid.lean) to testing
$u(n\delta)$ against the threshold $Q=(1+\varepsilon)(n+k)\delta$ for
every sufficiently large $n+k$, with $n,k\in\mathbb N$. In one direction
use tolerance $\varepsilon/2$ and absorb its constant. Conversely,
if the threshold starts at $N$, use $n=N+\lceil B(x)/\delta\rceil$.
The rounding and shift cost at most $(1+\varepsilon)(N+1)\delta$.

### Finite demand sets at each budget

For fixed $Q\ge0$ retain exactly those $t$ with $Q<T(t)$ and
$T(t)\le Q+w_i$ for every $i$ with $t_i>0$. Each satisfies
$t_i\le\lfloor Q/w_i\rfloor+1$. Every violation contains such a
subdemand and [reducing demands preserves the relation](PrecisionBudgetFrontier.lean).
Thus [`FrontierRateTest`](PrecisionBudgetCriterion.lean) excludes just
these finitely many comparisons per $(\varepsilon,n,k)$. A failure
requires witnesses at arbitrarily large $n+k$ for one fixed positive
tolerance. This does not give a global finite cutoff.

The [Python iterator](../src/arithmetic_tensor_geometry/supply_budget.py)
uses exact rational arithmetic. Sort by decreasing width. For each prefix
under the threshold, add the least number of bits on the next coordinate
that exceeds the remaining budget, and set all later coordinates to zero.
Removing any active bit now restores the bound. Every minimal excess has
a unique last active coordinate in this order, so it occurs exactly once.
The iterator enumerates candidates without deciding modular reachability.

### From the criterion to the lower bound

[`ATG.Ordinary.high_precision_of_frontier` and `high_precision_of_budget`](PrecisionBudgetTransfer.lean)
retain the active spectrum, even radix, growth, spectral and rated noise
hypotheses of the ordinary lift. Either test suffices to prove

$$
\max\left(0,\sum_i w_i\log_2 d_{m,i}
   -c_m-\delta\log_2(2+h_m)\right)=o(n_m).
$$

For $\delta>0$, [`sumPrice_peak_bounds`](PrecisionBudgetSharp.lean)
bounds the log-sum price between $B(x)$ and $B(x)+\delta\log_2 |I|$.
The upper gap is attained at zero capacities. Hence a geometric
`TargetTest` implies a budget test with that additive constant.
Normalization may increase the log-sum price. The equivalence of peak
and budget tests does not imply the exact `TargetTest`.

When one cut crosses every support and all widths equal $0<r\le\delta$,
the **optimal constant** is $r\lfloor\log_2 |I|\rfloor$.
The [cut bound](GeoBudgetCut.lean) gives
$2^{\sum_i t_i}\le 2^k\sum_i 2^{x_i}$, so the integer excess over
$k+\max_i x_i$ is at most $\lfloor\log_2 |I|\rfloor$.
Conversely, [explicit local maps](GeoBudgetCutSharp.lean) encode that
many bits on any nonempty support using only branch tags, with all
$x_i=k=0$. This forces $C\ge w_i\lfloor\log_2 |I|\rfloor$ for each
such support even if the widths differ.
[`crossing_budget_iff` and `crossing_budget_bound`](GeoBudgetBridge.lean)
give the sharp test and its high-precision consequence for equal widths
in real inner product spaces, with no restriction to four sites.

## Normalized asymptotic comparison (v0.8.12)

Fix at least two sites, a nonempty finite family of positive-width
supports $S_i$, widths $w_i>0$ and selector price $\delta>0$. Write
$M=|I|$, $T=\sum_i t_iw_i$, $B=\max_i x_iw_i$, $u_i(b)=\lfloor b/w_i\rfloor$
and $P=\delta\log_2\sum_i 2^{x_iw_i/\delta}+k\delta$. Each assertion
about a price assumes the actual modular relation
$\mathrm{target}(S,t)\le\mathrm{supply}(S,x,k)$.

### General Euclidean proof using the spectral flat theorem

The geometric input is the [Euclidean flats theorem](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L1279-L1291)
and the [flat diagonal law](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L819-L831)
of *Arithmetic tensor geometry*. The input is explicit in Lean.
The kernel does not prove the dimension induction that supplies the flats.

1. Embed the grid $G_m=\{0,\ldots,m+1\}^{m+1}$ in a modular spectral
   $(m+1)$-flat. Restrict its functional to the distinct grid sites.
   By the [restriction and normalization rule](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L1122-L1136),
   the grid has a modular spectral point $\Phi_m=2^{H/\delta_m}$ where
   $\delta_m=W(G_m)>0$. The diagonal law identifies
   $H(D_A(2))=W(A)=\sqrt{2\pi}\,\mathbb E\max_{a\in A}g\cdot a$.
   Thus $\Phi_m(D_A(2))=2^{W(A)/\delta_m}$ for every support $|A|\ge2$.
   Restricting from rational tensors to the dyadic representatives retains
   monotonicity. The [comparison definition](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L925-L949)
   allows the same two simultaneous errors as [`ModOrder.Rel`](ModOrder.lean).
   Its positive copy exponents can be tested on $1/r$ by cofinality.
   This supplies [`GridPoint m`](GeoRateSpectral.lean) for every $m$.
   **This step invokes the paper.** There is no new axiom in the Lean files.
2. [`ModularPoint`](PrecisionRatePoint.lean) uses monotonicity, multiplicativity
   on finite tensor products and additivity on finite direct sums. The coordinate
   identifications for binary powers, demand and zero-selector supply give
   $2^{T/\delta_m}\le\sum_i 2^{x_iw_i/\delta_m}$. For normalized capacities
   at budget $n\delta_m$ the right side is at most $M2^n$.
   Hence $T\le(n+\log_2 M)\delta_m$. Taking
   $n\ge(\log_2 M)/\varepsilon$ gives the desired relative bound.
   [`ModularPoint.sparse`](PrecisionRateEvaluation.lean) proves this step.
3. [`universalRate_of_gridPoints`](GeoRateSpectral.lean) uses only
   arbitrarily large such grids. The reductions below yield the normalized
   [`FrontierRateTest`](PrecisionBudgetCriterion.lean) and the exact
   log-sum inequality for every finite real inner-product placement,
   including coincident sites when the tested widths remain positive.
   [`high_precision_of_gridPoints`](GeoRateSpectral.lean) feeds this
   result into the ordinary high-precision theorem, retaining the original
   hypotheses on the spectrum, growth, radix and error.

### A fixed constant for every finite family

For arbitrary positive widths, [`peakRateTest_iff_fixed`](PrecisionRateAmplify.lean)
proves the equivalence
$$
\begin{aligned}
&\forall\varepsilon>0\ \exists C_\varepsilon\ \forall t,x,k,\quad
  \mathrm{rel}\Rightarrow T\le (1+\varepsilon)(B+k\delta)+C_\varepsilon\\
&\quad\Longleftrightarrow\quad
  \forall t,x,k,\quad\mathrm{rel}\Rightarrow T\le B+\delta(k+\log_2 M).
\end{aligned}
$$
The right side can equivalently be checked on $x=u(b)$ with right side
$b+\delta(k+\log_2 M)$ for $b$ an integer multiple of a branch width.
This gives a [finite witness of failure](PrecisionRateZero.lean), with a
minimal excessive demand. It gives no uniform cutoff on the budgets.

To prove the forward implication, [group](PrecisionRebatchCard.lean)
$r$ copies of a comparison. At large power $n$, regroup the $nr$ old
positions into $n$ positions. Encode all branch and selector names with
$\lceil r(k+\log_2 M)\rceil$ selector bits per new position. The positions
using a particular branch fit in batches of $r+1$, with rounding absorbed
for large $n$. The new demand is $rt$ and the new capacity vector is
$(r+1)x$. [Exact local selections](PrecisionBatch.lean) and
[the transfer of modular witnesses](PrecisionRebatchRel.lean) preserve
both error bounds with the appropriate copy exponent. Divide by $r$,
let $r$ grow, and then send $\varepsilon$ to zero. The converse follows
from nonnegativity. The constant works uniformly and need not be optimal.

### Recovering the logarithmic price without selector bits

Suppose a branch $h$ has $S_h$ equal to the whole site set and $w_h=\delta$.
[`sparseTest_iff_logTest`](PrecisionRateSparse.lean) proves $T\le P$ for
all comparisons **if and only if** for each $\varepsilon>0$ there are
arbitrarily large integers $n$ at which the minimal excessive demands
above $(1+\varepsilon)n\delta$ are excluded for $u(n\delta)$ with $k=0$.
The same equivalence holds with `PeakRateTest`. A singleton full menu
follows from the full-support rank bound. Otherwise use a distinct branch
as a delimiter.

- Fix an original comparison, $r>0$, and $b\ge rP+1+\sum_i w_i$.
  Then $y=u(b)$ satisfies $y_iw_i\ge rP+1$. For a word of $Nr$
  source positions, write $c_i$ for its multiplicities and
  $A=\sum_i c_ix_iw_i$ for its payload cost.
  [Allocate](PrecisionRateSlots.lean) $\lfloor c_ix_i/y_i\rfloor+1$
  slots per branch. With $N$ large the remaining $q$ slots after one
  delimiter satisfy $NrP\le A+q y_h\delta$.
- The [exponential mass identity](PrecisionRateKraft.lean) over all
  branch and selector words is $\sum 2^{A/\delta}=2^{NrP/\delta}$.
  Consequently at most $2^{q y_h}$ words use a given $q$. Mark $q$ by
  [a prefix of full-support slots and the delimiter](PrecisionBatchSlots.lean).
  The full-support array carries the index within that class in addition
  to its own payload. [All sites recover the word](PrecisionBatchShared.lean).
  The [regrouped relation](PrecisionRateCode.lean) has demand $rt$,
  normalized capacity $u(b)$ and selector length zero.
- Along the good budgets choose $r$ as large as the displayed room
  permits. If $T>P$, use any intermediate positive price $P<U<T$ to
  choose $r=\lfloor(b-1-\sum_i w_i)/U\rfloor$ and a small tolerance
  with $(1+\varepsilon)U<T$. This contradicts $rT\le(1+\varepsilon)b$
  for large $b$. This argument also handles $P=0$.

### Quantifiers over menus and placements

The following equivalences have no spectral existence hypothesis.

- [`hilbertMenuRate_iff_log`](GeoRateCriterion.lean) moves from all
  positive menus to exact log-sum comparisons, even for families lacking
  a full-support branch. Add one such branch and [replicate the other
  branches](PrecisionRebatchMenu.lean) $2^b$ times. A common $b$-bit
  target index selects the replica. After cancelling $b\delta$ on both
  sides, the added branch contributes $2^{-b}$ to the original mass.
  [Pass to the limit](PrecisionRebatchLog.lean). This argument uses
  the enlarged families. It makes no assertion that a rate test on
  an arbitrary fixed family lacking a full support implies its exact price.
- For $N$ sites, [compress the affine span](GeoRateLimit.lean) to at
  most $N-1$ dimensions, approximate by scaled integer tables and
  [separate coincident rows](GeoRateLimitDistinct.lean) by distinct
  residues. [Rate comparisons are closed](PrecisionRateLimit.lean)
  at positive limiting widths, without uniform additive constants.
  [Pack repeated labels](GeoRateReduce.lean) and [store duplicate
  branch names](GeoRateReduceMenu.lean) in finitely many extra selector
  bits. This leaves [one menu](GeoRateReduceInteger.lean) with
  $2^N-N-1$ supports on each distinct integer table.
- [Embed each such table](GeoRateGrid.lean) by translation and zero
  padding into every sufficiently large $G_m$. [Support widths are
  unchanged](GeoRateWidthMap.lean). To [adjoin unused sites](PrecisionRateAdjoinLabels.lean)
  to a comparison, contract their supply legs with ones. Every contributing
  old input word determines exactly one extension because all sites read
  its tags. [The modular bounds](PrecisionRateAdjoin.lean) are unchanged.
  Only the old zero-selector inequality is transferred, so the two full
  widths need not agree. Its additive constant is enough at arbitrarily
  large budgets on the smaller configuration.
- Therefore [`universalRate_iff_grids`](GeoRateUniversal.lean) reduces
  every finite placement to `SparseTest` on a cofinal sequence of grids.
  Failure would persist on every sufficiently large grid. Neither the
  grid size nor the normalized budget is bounded a priori.

### Direct cases and a counterexample outside Euclidean geometry

For at most three sites the existing comparison proves the sparse test.
[`GeoRateForest`](GeoRateForest.lean) handles supports mapped to directed
forest edges by a site coloring. Each child is unique and levels strictly
increase. An edge following another must have length at most half the
total width or at most the preceding edge length. Put each child on a
line on the side of its parent with more room. The available distance
is at least both half the interval and the preceding edge length.
In particular every support of size at least two can have an exclusive
site, with arbitrary overlaps elsewhere. These proofs do not use grid points.

The [Hamming square](GeoFourMetric.lean) is a cut metric with unit sides
and diagonals of length two, impossible in a real inner product space.
For every positive $r$ the [repeated Clifford network](GeoRateCounterRun.lean)
[batches its wires](GeoRateCounterSchedule.lean) and [encodes them](GeoRateCounterEncode.lean)
without additional selector bits beyond $r$. At $n=517r$ and $k=r$,
normalized capacities are $(1034r,1034r,1034r,1034r,517r,517r)$.
Diagonal demands $(9r,512r)$ cost $1042r$ against $(n+k)\delta=1036r$.
At tolerance $1/259$ the threshold is $1040r$. Reducing to $(8r+1,512r)$
gives a [minimal excessive demand with an actual comparison](GeoRateCounter.lean).

The [Python helper](../src/arithmetic_tensor_geometry/rate_obstruction.py)
checks the strict fixed-constant price inequality. For rational
$(T-B)/\delta-k=p/q$, compare $2^p$ and $M^q$. Powers of two are
handled exactly. For large exponents, refine rigorous intervals for
$\log_2 M$ until the sign is determined. Unless $M$ is a power of two,
unique factorization rules out equality with a rational number.
The returned witness requires a separate modular comparison.

## Modular spectral spaces (v0.8.13)

This release constructs the two-point model, gives finite tests for
extending a modular point, and connects Euclidean spectral spaces to
the normalized grid condition. All tensors use the dyadic representatives
and the two simultaneous errors of [ModOrder](ModOrder.lean).

### From a cut to a space

[ModularMatrix](ModularMatrix.lean) proves that on two sites the modular
order is exactly comparison of matrix ranks over the rationals.
[ModularRankMono](ModularRankMono.lean) groups the local maps of an
arbitrary cut into two maps, preserving the copy count and both errors.
Pinning unused coordinates prevents overcounting. Together with
[products](ModularRankProduct.lean), [direct sums](ModularRankSum.lean)
and the [rank formula for diagonals](ModularCutValue.lean), this gives
[cutPoint](ModularPointCut.lean) for every nontrivial bipartition.
[ModularPair](ModularPair.lean) proves uniqueness on Bool.

For any normalized point, [diagonal restrictions](ModularDiagonal.lean)
and [gluing](ModularGlue.lean) imply monotonicity of the binary diagonal
price and subadditivity for overlapping supports. [ModularMetric](ModularMetric.lean)
builds the pseudometric, its separation quotient, and the transport bound
for diagonal prices. [Insertion of a trivial axis](ModularInsert.lean)
preserves the modular order. The [upper](ModularInsertLaws.lean) and
[lower](ModularCollapse.lean) bounds on direct sums agree when the extra
site coincides with an old one. [Deleting that duplicate](ModularQuotient.lean)
retains a modular point and induces an isometry of the metric quotients.

[ModularSpace](ModularSpace.lean) stores the exponentiated value $2^H$
on every finite list of locations. Its value on a zero tensor is zero.
A nonconstant placement uses a single point and a single positive scale
for all its tensors. The scale is recovered from the full diagonal.
Compatibility is expressed by key bijections that commute with choosing
the coordinates in any set of locations. This includes insertion of a
trivial axis. [ModularTwoSpace](ModularTwoSpace.lean) constructs this
structure on every two-point metric space, using the cut rank raised
to the endpoint distance. [ModularRankZero](ModularRankZero.lean)
handles constant placements, empty axes and zero tensors.

### A finite obstruction to inserting a point

The argument follows the [segment insertion lemma](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L1144-L1210).
[ModularBounds](ModularBounds.lean) sandwiches every evaluation between
zero and the number of basis keys, with lower bound one for nonzero
tensors. [ModularCompact](ModularCompact.lean) proves compactness in
the product topology by closedness of all the point laws. Failure to
realize a prescription yields finitely many tests and a uniform relative
gap, even for an infinite prescription.

For a list of positive requests $f_i$, form the product with a common
exponent $e$. Its variants double or delete one exponent. By choosing
integer multiplicities, [ModularAmplify](ModularAmplify.lean) and
[ModularSeparation](ModularSeparation.lean) produce two tensors $X,Y$
such that every modular point has $\Phi(X)<\Phi(Y)$, whereas the
formal requested values satisfy $f(X)>2f(Y)$. This is equivalent to
failure of the prescription. The factor two pays for rounding.
The list can be required to include any given finite set of marks.

[ModularSegment](ModularSegment.lean) marks both new wires exactly
once and prescribes the old values on all trivially extended nonzero
tensors. For $0\le\rho\le1$, [ModularRounding](ModularRounding.lean)
replaces bundles of sizes $u,v$ by $\lceil\rho u+(1-\rho)v\rceil$
wires on the old segment. The balanced product keeps its price. Each
supply term gains at most a factor two. Summed over a word, the rounded
budgets cover its smaller total bundle.

[ModularSubdivision](ModularSubdivision.lean) proves insertion from two
explicit premises.

- `ReflectsStrict` turns strict comparison at every modular point into a
  modular comparison of tensors. This direction of the
  [spectral comparison lemma](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L1057-L1094)
  is proved here on Bool. The larger placements remain open.
- `EliminatesSite` transfers such a comparison to the contracted tensors
  on the old sites. This requires actual dyadic maps, with bounds on
  heights and both errors. Only the budget and price estimates above
  have been discharged.

Under the resulting subdivision property, [ModularInterval](ModularInterval.lean)
realizes all distances and all nonempty subset widths of any finite
subset of the unit interval simultaneously. The ambient labels may
also include the endpoints. This is a finite existence statement.

### Connection to the grid problem

[ModularSeed](ModularSeed.lean) proves `GridPoint 0` unconditionally.
[ModularGrid](ModularGrid.lean) proves for each fixed grid that exact
calibration is equivalent to simultaneous approximation of all the
normalized logarithmic prices to every positive tolerance. A finite
selection of tolerances does not suffice for this argument.

[ModularLine](ModularLine.lean) bounds the price on a line by its span
plus one additive error for each successive edge. [ModularFlat](ModularFlat.lean)
proves the diagonal law on collinear supports in any given modular
Euclidean space, including repeated positions. It also rules out
using a single cut for any injective placement of three or more sites.
For arbitrarily large dimensions, existence of a modular space on
Euclidean space and the full diagonal law imply the v0.8.12 grid
hypothesis and hence `UniversalRate`. Existence in arbitrary dimension
and the higher-dimensional diagonal law remain separate inputs.
