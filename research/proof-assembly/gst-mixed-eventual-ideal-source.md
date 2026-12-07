# W04/H02: stronger ideal-generation test closes both full mixed frames

Base 0a413d3d7307959e68d6e84fec4996be7d20ab89. The two large frames
of gst-mixed-residue-source.md were previously proved to carry actual
all-order sources for their prescribed classes. Only the smaller
15-class GENERIC subframe had full generic Hodge coverage. This note
proves complete generic coverage for BOTH large frames, by changing
the degree-generation proof rather than dropping any source.

## 1. General improved criterion

Use the notation of the preceding mixed-source theorem: smooth degree-d
hypersurface of dimension 2k, Jacobian ring R=S/J with socle 2M,
actual independent CI primitive residues P_i in R_M, ideals I_i=(J:P_i),
intersection I, and exact vertical and horizontal rank additivity in
degree d. Each I_i has homogeneous generators of degrees <=d-1.
There is an exact sequence of graded S-modules

    0 -> S/I -> B=direct_sum_i S/I_i -> C -> 0.

Rank additivity in degree d says the diagonal S_d -> B_d is onto,
so C_d=0. Because C is generated in degree zero, C_t=0 for all t>=d.
The long Tor sequence with S/(x_0,...,x_(2k+1)) gives

    Tor_2(C)_t -> Tor_1(S/I)_t -> direct_sum_i Tor_1(S/I_i)_t.

For t>d+1 the first group is zero (the degree-t homological-2 term
of the Koszul complex of C is C_(t-2) tensor wedge^2), and the last
group is zero by the generator degree bound. Hence I is generated
in degrees <=d+1. This holds without the previous, stronger
rank-additivity assumption in degree d-1.

Two sufficient ways to obtain the desired annihilator consequence:

(A) Prove Tor_2(C)_(d+1)=0. Then the same argument gives generation
of I through degree d. Since I contains J, the previous complete
mixed Hodge-space proof applies verbatim.

(B) Even if that group is nonzero, it suffices that for some integer
b with d+1<=b<=M,

    (I/J)_b = R_(b-d) (I/J)_d.                            (1)

Indeed all generators of I have degree <=d+1<=b, so for every t>=b,
I_t=S_(t-b) I_b. Passing to R and applying (1) gives

    (I/J)_M = R_(M-d) (I/J)_d.                            (2)

Any primitive residue P' whose infinitesimal Hodge condition vanishes
on the common source tangent I_d therefore annihilates I_M/J_M in
the perfect socle pairing, since P' (I/J)_d=0 in R. The dimension
of this orthogonal complement is

    dim (S/I)_M = dim B_M = number of source classes,

where M>=d and each CI quotient has socle degree M with dimension one.
The independent P_i span it. Thus the same rational descent and
countable Hodge-locus argument in the preceding proof excludes every
additional rational Hodge direction on a very-general member of the
common marked smooth Hodge locus. This is a full generic source theorem,
not only the existence of cycles for the marked sum.

## 2. Exact modular checks and characteristic-zero lifting

The Fermat decic fourfold has d=10, M=24, R=C[x_0,...,x_5]/(x_i^9).
All cycles and residues of the ONE/TWO frames are defined over the
cyclotomic field with rho primitive twentieth root. Use its local ring
at the prime above 101 defined by rho->32. The residue field is F_101.
The actual pair decompositions remain valid after reduction, and the
Fermat polynomial remains smooth because 101 does not divide 10.
Thus I_i remain complete intersections with the same generator degrees
and Hilbert functions, by the Koszul colon proof (also valid over this
field). In particular each individual quotient degree is free over the
local ring: the rank over the fraction field and the dimension of its
reduction equal the common CI Hilbert function, so the finite module
over the cyclotomic discrete valuation ring has no torsion.
Alternatively, choose an invertible maximal-rank minor of its residue
multiplication matrix over the local ring to obtain the local free
coordinates. The same argument applies to the degree-d stacked kernel,
whose rank was already proved maximal over both fields.

### ONE frame: 1 distribution anchor + 24 planes

Here test (A). Since C_10=0, Tor_2(C)_11 is the cokernel of

    C_8 tensor wedge^3(C^6) -> C_9 tensor wedge^2(C^6).

Its vanishing is equivalent to surjectivity of

    (B_8 tensor wedge^3) direct_sum (S_9 tensor wedge^2)
        -> B_9 tensor wedge^2,                         (3)

where the first map is the Koszul differential, the second is the
diagonal inclusion's image. This equivalence follows by quotienting
out the image of S_9 and noting B_8 surjects onto C_8. It also avoids
any assumption that the dimensions of C_9 agree in both characteristics.
All B_8 and B_9 in (3) have constant free dimensions by the individual
CI Hilbert functions, so modular surjectivity lifts to characteristic zero.

The independent full-size exact test in gst-mixed-koszul-check.py uses
the dual of (3). The annihilator of the image of S_9 in B_9 is the
space of row relations among the individual residue multiplication
row spaces. A relation is a tuple of linear functionals on the
monomials of R_9 with sum zero; the dual of multiplication by x_j
is contraction F -> [e -> F(x_j e)] on R_8. With the three pair-sum
parities and wedge parity, the dual Koszul matrix splits into four
blocks. Exact modular kernel dimensions are zero in every block:

| parity | rank | domain dimension |
|---|---:|---:|
| 001 | 398 | 398 |
| 010 | 384 | 384 |
| 100 | 384 | 384 |
| 111 | 424 | 424 |
| TOTAL | 1590 | 1590 |

The row spaces were computed with explicit residue monomials and exact
rank-one compression for plane multidegrees, as in the preceding checker.
Both incremental integer elimination and the alternative exact modular
kernel algorithm were run. The alternative uses BLAS only as integer
matrix multiplication: every product and sum is an integer with absolute
value <= inner dimension*(101-1)^2 < 2^53, represented exactly in float64;
reduction modulo 101 is exact. No tolerance or numerical rank is used.
This gives modular surjectivity of (3), proving (A) in characteristic zero.

### TWO frame: 2 distribution anchors + 18 planes

For this frame the modular test (A) is not sufficient: its dual rank
is 6354 of 6600, with defect 246. This is a failed modular sufficient
condition, not a proof of nonvanishing over C.
Instead test (B). The degree-10 stacked rank is 2780, so I_10/J_10
has dimension 187. Compute an exact kernel basis and multiply it by
all degree-(b-10) monomials in R. For the comparison dimensions, use
C_b=0 for b>=10, hence

    dim(I/J)_b=dim R_b-2 h_dist(b)-18 h_plane(b),

where h_dist is the Hilbert function of degrees (2,8,4,6,5,5),
h_plane of (1,9,1,9,1,9), and R has degrees (9,9,9,9,9,9).

The independent checker gst-mixed-generated-ideal-check.py verifies:

| degree b | product rank | full intersection dimension |
|---|---:|---:|
| 11 | 996 | 1238 |
| 12 | 2770 | 2770 |

At degree 12 the full target rank is attained. Since the degree-10
kernel has the same dimension in both characteristics, its modular
basis lifts: solve a maximal invertible minor of the stack matrix in
the local cyclotomic ring, expressing pivot columns by free columns.
All other equations follow over the characteristic-zero field and
therefore over the local ring. Reduction gives the kernel basis over
F_101; a change of modular basis does not affect product rank. Thus
the nonzero degree-12 product minor gives rank at least 2770 over C,
with the matching upper bound dim(I/J)_12=2770. This proves (1) at b=12
in characteristic zero, even though the degree-11 modular product test
fails. Formula (2) now applies at M=24. This is an exact eventual-ideal
generation theorem beyond the prior degree-(d-1) surjectivity shortcut.

## 3. Full original native GST orbit on both enlarged families

Both ONE and TWO common loci already had the all-order actual cycle
source property and independent source classes by the degree-10
vertical/horizontal ranks. The new tests establish that on their
very-general members NO additional rational primitive Hodge directions
occur. The precise results are now:

| frame | primitive rational Hodge rank | middle rank including h^2 | moduli dimension lower bound |
|---|---:|---:|---:|
| ONE | 25 | 26 | 722 |
| TWO | 20 | 21 | 187 |

Every primitive basis class is represented by the independently
constructed family of complete-intersection cycles. Other weights are
ambient by Lefschetz. Apply the strict same-X matrix-unit compiler in
universal-strict-converse.md to actual cycle bases and algebraic dual
probes, as in the preceding 15-class proof: one successor word + one
native seed in each weight spans the ENTIRE rational Hodge fiber.
This establishes the original mathematical native orbit law for those
very-general members, not just a prescribed marked subspace. The
universal arbitrary-X source step and its canonical Lean realization
have not been proved, and no GST definition or assumptions were changed.

Reproduction from this directory:

    python gst-mixed-koszul-check.py
    python gst-mixed-koszul-check.py --two
    python gst-mixed-generated-ideal-check.py

Use degree-10 frame checker in the preceding note for its rank tests.
