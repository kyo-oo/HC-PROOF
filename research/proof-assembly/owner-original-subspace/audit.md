# Focused Mathbox self-audit of the original-geometry subspace

Base revision 4c1eb199a3fe49719d28aa49ffde8255829d0daa.
Claim: Given any smooth connected projective complex X, construct
a rooted family of actual smooth projective carriers and algebraic
correspondences, commuting with rational Chow/Betti, with unrestricted
finite address capacity, a genuine cyclic fold and prime-power
quotient maps in fixed dimension; recover the SAME root class by
the specified graded reads. This claim is about geometric subspace
and operator realization, not unrestricted source birth.

| Obligation | Evidence | Verdict |
|---|---|---|
| Same original scheme before class choice | Trivial summands give sections; orbit copies identified by the actual ambient maps | Passed |
| Diagonal cyclic action free on orbit centers | prime l>M; distinct eigenvalues for every nonidentity power; incidence over distinct and equal pairs separately | Passed |
| Uniform dimension and all-weight degree | M>2n, c=M+1-n, s=n+1-p in [1,c-1] | Passed |
| Exact two projective bundle reads | lines convention c(E)s(E)=1; push powers and projection formula | Passed using standard projective bundle theorem |
| Exceptional shift/sign | self-intersection -h, read -q_* d_s j^*, ambient read zero for s>0 | Passed using standard blowup/self-intersection formula |
| Actual strict fold inside rational chart | graph of lifted cyclic automorphism; no mixing roots | Passed |
| Cross-weight switching | scalar diagonal or blocks only; different root grades need specified genuine maps | Passed with stated grading restriction |
| Quotient compression and expansion | quotient étale at center, toric resolution leaves this locus unchanged; graph and transpose supported there on exceptional sectors | Passed using standard quotient, toric resolution and proper graph calculus |
| Full carrier identity of compiled matrices | only the sector projector is identity on the sector | Passed |
| Raw native cycles vs Chow equivalence | every rational Chow class has a finite cycle representative; raw equality not inferred | Passed with stated scope |
| Source birth from geometry alone | (10) and (11) preserve the exact original native residual | Not established |
| Strict original-X Lean landing | general Chow correspondence not automatically a reduced left-finite letter; use the branch's separate mathematical strict converse after full sources | Conditional on sources and the stated mathematical converse; not a kernel proof of geometry |

Computational audit: check.py exhausts the displayed finite parameter
ranges for arithmetic Chern duals (6929), cyclic spectral powers
(2044), projective addresses (24150), jets (297), defect convolutions
(180), Vandermonde coefficients (650), quotient ladders (76).
The independent Wolfram check.wl uses exact integer matrix identities
and polynomial series; returned four True and terminal coefficient 1.
The incidence lemma, generic choices of embedding, blowup formula,
toric resolutions, and source existence are not proved by this
finite arithmetic verification. No claim of independent peer review.

External leaves: the standard projective bundle, blowup, projection,
self-intersection and cycle-class naturality theorems, standard
finite quotient and toric fan resolution are stated explicitly in
the geometry notes. They are used mathematically here; no claim
of formal proofs of these external leaves in the branch was made.

Strongest exact source criterion on the new carrier:
D_(Z_a)^(n+1) = l^a sum_p D_X^p; an independent strict bound
D_(Z_a)^(n+1)<l^a forces every root defect to be zero. Alternatively
one actual carrier cycle with a correct component read, or a native
modular window at every depth, gives the requested original root cycle.
There is no derived universal strict bound yet. The universal GST
target is not replaced by the geometric subspace theorem.
