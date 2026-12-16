# Self-review: finite-coefficient source birth and geometric landing

Base revision: 4f1730bec6c42a8019a12adfb21853fd3253515e.
Scope: this new companion lane; the existing canonical GST target,
implication and active assembly are unchanged.

## Claim and verdict

The actual higher-twist geometric source packet is constructed
for smooth original X using the owner's genuine carrier and
explicit signed jet/unit operations, conditional only on named
classical comparison/localization leaves. At a first obstruction,
an actual lower-twist supported batch with a terminal precision
budget, or with sufficient joint Bockstein recycling, gives
ordinary rational cycles on X. The Lean companion proves the
algebraic laws under typed input maps.

Primary verdict on the UNIVERSAL GST hypothesis: incomplete.
In particular this work does not claim the first descent,
geometric support cost or universal dark-charge recycling.
The high-twist lift and conditional landing are separate
mathematical statements and must not be merged into an
unconditional ordinary Chow surjectivity theorem.

## Dependency and obligations

| Leaf | Kind | Result |
|---|---|---|
| Original root-preserving carrier C and rho | prior geometric construction | inherited, not re-proved in this audit |
| Positive signed jets over arbitrary commutative ring, unit terminal decoding | owner Lean | passed |
| Localization, unit product Gysin and residue sign/grades | classical higher Chow, direct derivation | conditional on named external theorem; sign and absolute degrees checked |
| Norm-residue comparison at degree=twist=2p | external theorem | conditional external leaf; no literature lookup run here |
| Mod-m projection-chain support dimension | cycle definition, direct argument | passed as mathematical derivation |
| Proper-support resolution, purity/weights/strictness, finite rational Hodge projection | classical Hodge-theoretic geometry | conditional external leaves, not Lean formalized |
| Divisor class return at q=1 | Lefschetz (1,1) | standard external input |
| Return q=p-1 at first obstruction | minimality induction on n or p; proper supports | passed conditional on preceding geometry |
| Coefficient lifting and carry, scaled and variable-unit triangular landing | new Lean | passed |
| Generic field criterion and integral generic symbol lifts | comparison/Gersten/norm residue and coefficient exactness | conditional external leaves |
| Exact generic height, exact trace cost, Bockstein extension and joint charge recycling | new Lean | passed |
| Nodal vanishing sphere exact sequence and Smith exponent/rank budget | smoothing topology plus integer algebra | conditional on named topological leaves; no saturation assumed |
| Sufficient geometric first-step hits or adequate common charge rank for all roots | no proof or premise introduced in active target | not addressed by high-twist comparison; open |

Adversarial checks:
* All jet formulas work at prime powers, not just fields.
  Only the final invertible minor operates over a prime field.
* Finite coefficient CH at higher degree is not ordinary CH;
  no assertion of integral lifting before the Bockstein step.
* The whole higher packet may not have a Bott inverse. A
  lower class with the same realization is enough; first-step
  generic criterion tests exactly that specified realization.
* Full-order generic read kills every finite-cover precision
  budget by restriction/corestriction. Prime-unit covers cannot
  make a nonzero read disappear.
* Abstract two-term complex with multiplication ell^nu attains
  the complete Bockstein cost. The projector example shows
  denominator cost can be sharp. Primitive lattice vectors
  alone do not guarantee saturation.
* Coincident charges can yield rank gain even if each chosen
  witness individually fails; the quotient uses actual dark
  support classes, not arbitrary freely declared charge cancels.
* An infinite tower of variable-open modular vanishing does
  not imply a rational support. Integral generic cohomology
  is torsion-free, not assumed free or reduced.
* No assertion that absolute mass, cardinality or ambient
  rationality alone controls genuine support degree.

## Executable evidence

Run lake build GSTOwnerMatchingWaveBirthLib and the workflow
finite checks. The current new module prints the axioms of its
substantive declarations; only standard Lean foundational
axioms occur. Python check.py runs exact finite arithmetic and
chain/lattice countermodels; Wolfram check.wl independently
checks 48 determinant valuations and 432 jet matrix cases.
Neither finite test enumerates geometric varieties or proves
a universal source theorem.

The classical external geometry has not been independently
literature-audited in this round, and the self-review is not
independent referee verification. No changes to GSTHypothesis,
the original reduction, or the meaning of ordinary algebraic
cycle membership were used to obtain the new results.
