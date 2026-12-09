# Owner GST cardinal ternary capacity law

This proof combines the author's integer ternary worldtrace, permanent
Sigma geometric reservoir and the recursive D-fold. It leaves
GSTHodgeProofSpine.GSTHypothesis untouched. It does not assert
universal geometric source population.

For a marked rational Hodge fiber B of dimension d=n+1, choose basis b.
For a genuine native source subspace U, define its cardinal readout

    D_b(U) = { a mod 3 : a in Z^d, sum a_i b_i in U }.

This is a subspace over the ternary field: addition follows from joining
carry packets and multiplication by a residue t follows from multiplying
an actual native packet by the integer representative of t.

Every proper residue subspace has at most 3^(d-1) labels. Consequently
3^(d-1)+1 different actual labels, regardless of their positions or
integer carries, supply every directed unit readout. No unit source
need be targeted beforehand. If the labels recur on different genuine
geometric worlds, the countable-union return law can be used: each label
has countably many integer carry packets, so non-negligible recurrence
means one exact packet returns on a non-negligible family. The returned
labels inject into the central actual source residue space.

The existing native worldtrace return theorem then recovers every
prescribed rational vector from these unit carries. The geometric
adapter returns actual codimension-p cycles on the original X, encodes
them in the unchanged permanent Sigma, and uses the existing strict
successor realization premise to land in the original single-word
certificate. For an already realized strict word the separate adapter
only counts residue labels in its forced-wave span; no second operator
is used.

Wolfram computation:
    Table[{d,3^(d-1),3^(d-1)+1,3^d,
      If[d<=8,Length[Select[Tuples[Range[0,2],d],
        Mod[Total[#],3]==0&]],Missing["not enumerated"]]}, {d,1,12}]

For d=3 the cutoff is 10 (largest proper capacity 9; full 27).
For d=12 the cutoff is 177148 (largest proper capacity 177147;
full 531441). The exact theorem, not numerical enumeration, proves
the bound for all ranks.

The geometric recurrence requirement counts genuinely landed integer
class labels, not cardinal addresses in the ambient dimensionless
space. The original graph can give arbitrarily many addresses, but
the native label count must be established on the actual Hodge chart.
A sufficiently large address population, absent that geometric label
count, does not constitute a proof of the universal hypothesis.

## Three-channel strict Weil optimization

The known ambient cycle and the existing strict Weil quadratic block
give an even smaller threshold of FOUR distinct recurrent labels.
At most three distinct ternary labels have both exceptional coordinates
zero. Thus a fourth label returns an integral packet with at least one
nonzero exceptional coefficient. Add a rational multiple of the known
ambient cycle to normalize its ambient coefficient to one. The existing
Weil forward-graph discriminant then compiles that one genuine mixed
seed into a cyclic strict word. This uses the actual existing
forwardGraph_weight_discharge_mixed_seed, not a new invented fold.

The four labels must be geometry-bearing, and recur with the return law
on the same marked original-X chart; four arbitrary graph addresses are
not four such labels.

## Simultaneous owner recursive N-hole field

For each chart k=(X,p), the known exact recursive tower representation
of a native cycle supplies r_k, D_k, K_k, distinct native addresses
label_k, and positive/negative physical tower indices. Glue the finite
chart packets into the ONE LocallyFiniteSigma field:

    Sigma(k) = holePacket(shape(r_k), label_k,
      j |-> (1/D_k) sum_(t<K_k) 3^t
             [towerHoleCoefficients(pos_k(t))(j)
            - towerHoleCoefficients(neg_k(t))(j)]).

Every actual seven-axis graph wave terminal is equal to that chart's
native cycle. Gluing is well-defined with no uniform dimension, depth,
or support-size bound. If all actual chart capacities hold, the
cardinal extraction theorem supplies the whole requested Hodge
section at once from this same global source space. These theorems
modify neither the original canonical Hodge family nor the universal
single-word hypothesis.

## Handwritten binary / ternary / mixed law, lifted to native geometry

For any positive radix q the native readout module D_q(U) consists of
integer packets in U read modulo q. Exact mixed-world gluing is now
proved:

    D_6(U) ≃ D_2(U) × D_3(U).
    |D_6(U)| = |D_2(U)| |D_3(U)|.

If a and c are actual native integer packets with the desired binary
and ternary readout, the native packet 3a+4c has exactly those respective
readouts (3=1 mod 2, 4=0 mod 2; 3=0 mod 3, 4=1 mod 3). The converse
uses the exact CRT coordinate identity, so this is an equivalence,
not merely a bound.

For prime q, full D_q(U) supplies an integer matrix A with columns
actual native packets and A ≡ I mod q. Its integer determinant is
nonzero, so its rational columns span the Hodge fiber. Therefore
if U is not full, |D_q(U)| <= q^(d-1). Applying the author's actual
CardinalWorldsV2.packet_mixed_reconstruct at depth d-1 gives

    |D_6(U)| <= 2^(d-1) 3^(d-1) = 6^(d-1).

Either binary (>2^(d-1)), ternary (>3^(d-1)), or mixed (>6^(d-1))
recurrent actual label counts, with the exact geometry return law,
now construct every source on the original X. The same three
alternatives certify a genuine single native D-fold when counted
inside its forced-wave span. No source is assumed at any prescribed
target, but the real, geometric label counts themselves still have
to be established on each chart.

## Exact orbit equivalence and smallest Weil cutoff

For a fixed genuine strict word C, its permanent forced-wave span
equals the native Krylov span. For any prime q, full native span is
equivalent to having more than q^(d-1) integral residue labels in the
span; in the full case there are exactly q^d labels. Likewise the
mixed threshold is equivalent to cyclicity of that very same word.
This is not a change of GSTHypothesis. The theorem
GSTHypothesis_of_prime_recurrent_capacity quantifies over every
original V and p and lands in the existing proposition.

In the existing three-channel Weil graph the ambient-only residue
labels have capacity q. At radix 2 the smallest strict cutoff is now
THREE distinct recurrent labels, using the independently known
ambient cycle and the existing exceptional quadratic graph action.
No exact basis direction must be prescribed.

Wolfram separately checked the integer matrix identity for 18 exact
integer matrices A=I+qE, q in {2,3,6}, d in {1,2,3,5,8,12}. Each has
det(A) mod q=1, nonzero integer determinant, and exact rational
recovery A.LinearSolve[A,v]=v. The Lean determinant argument proves
all such matrices, not just the test fixtures.

## Finite prefix and Hilbert tolerance

For a genuine strict word, d+1 forced-wave terms suffice for the
exact prime cardinal criterion. The universal equivalence is stated
for the same finite Hodge chart family and unchanged GST hypothesis.

An independent finite tolerance also suffices: for every j, if the
set of worlds carrying a native v with max_i |repr(b_j-v)_i| < 1/d
is non-negligible, countable rational coordinate return lands one
such vector on the original chart. A separating functional with
maximum absolute basis value M>0 would satisfy M < d(M/d)=M,
which is impossible. This proves actual original-X source
surjectivity, without assuming any exact unit or a convergent
sequence of cycles. The recurrent populations are genuine
geometric conditions, not consequences of the tolerance lemma.
