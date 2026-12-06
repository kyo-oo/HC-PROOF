# Classical toolbox — 270 theorem and technique entries

Known theorems are stated with their scope; conjectures and open principles remain hypotheses. This is a research inventory compiled from established mathematical knowledge and repository context, not a fresh literature verification.

## Hodge theory

| ID | Theorem / technique | Usable payload | Boundary |
|---|---|---|---|
| C001 | Hodge decomposition | H^k(X,C)=direct sum H^{a,b}, a+b=k, on compact Kähler X | Only identifies type; no cycle construction |
| C002 | Hodge symmetry and rational structure | Conjugation exchanges H^{a,b}, rational Hodge classes are rational vectors in H^{p,p} | Complex diagonal type alone is not rationality |
| C003 | Hodge theorem for harmonic representatives | Every de Rham class has unique harmonic representative for compact metric; Kähler Laplacian preserves type | Harmonic forms need not be integration currents |
| C004 | Kähler identities | Lefschetz operators and Laplacians commute appropriately | Analytic operator preservation is not native cycle realization |
| C005 | Hard Lefschetz | L^{n-k}:H^k→H^{2n-k} is an isomorphism for k≤n | Inverse is Hodge-theoretic, not automatically an algebraic correspondence |
| C006 | Lefschetz decomposition | H^k decomposes into L^j primitive pieces | Separates known lower weights from primitive residual |
| C007 | Hodge–Riemann bilinear relations | Primitive real (p,p) middle pairing has sign (-1)^p and is definite | Provides nonzero self-period, not algebraicity |
| C008 | Poincaré duality | Perfect pairing complementary degrees on smooth projective X | A topological dual is not automatically a Chow cycle |
| C009 | Semisimplicity of polarizable rational Hodge structures | Hodge substructures admit Hodge complements; surjections lift rational Hodge classes | Complement projector need not be algebraic |
| C010 | Lefschetz (1,1) theorem | Rational degree-two Hodge classes are divisor classes | Closes codimension one, not higher codimension by itself |
| C011 | Weak Lefschetz | Smooth ample divisor restriction iso below its middle, injective at middle | Does not preserve a middle primitive target in an ordinary smooth divisor |
| C012 | Generalized weak Lefschetz via affine complements | Restriction in degrees below divisor dimension for arbitrary ample Cartier divisor on smooth projective X | Middle and higher degree need localization/duality |
| C013 | Gysin and projection formula | ∫_X α f_*β=∫_Y f^*α β, with Tate degree shift | Require actual proper map and correct dimension |
| C014 | Künneth theorem | Decompose rational cohomology of product into tensor factors | Cross Hodge classes may be new unknown sources |
| C015 | Universal coefficient theorem | Relate integral, rational and finite-coefficient cohomology; torsion matters | Only compare mod q after excluding bad primes |
| C016 | de Rham–Betti comparison | Algebraic de Rham cohomology equals singular C cohomology for smooth complex varieties | Comparison does not make de Rham form algebraic-cycle class |
| C017 | Dolbeault isomorphism | H^{a,b} ≅ H^b(X,Ω^a) | Sheaf cohomology class is not a coherent sheaf |
| C018 | Hodge-to-de Rham degeneration | E1 degenerates for smooth proper complex X | Filtration splitting need not preserve rational lattice |
| C019 | ddbar lemma | Exact closed pure-type forms have ddbar potentials on compact Kähler X under standard hypotheses | Potentials are analytic, not algebraic cycles |
| C020 | Polarized Hodge morphisms and Tate twists | Maps shift type exactly according to codimension/relative dimension | Check variance before composing GST maps |

## Algebraic geometry

| ID | Theorem / technique | Usable payload | Boundary |
|---|---|---|---|
| C021 | Bertini smoothness | General basepoint-free linear-system member smooth on smooth complex X | Fixed-base singularities need separate analysis |
| C022 | Bertini irreducibility | General member irreducible when system has appropriate non-pencil image and base conditions | Integral surface cut counterexample persists |
| C023 | Serre vanishing and global generation | Coherent F(mH) generated and higher cohomology vanishes for m≫0 | Does not create E with prescribed Chern class |
| C024 | Serre criterion R1+S2 | Normality of hypersurfaces smooth in codimension one and CM | Normal is not necessarily smooth or factorial |
| C025 | Projective dimension theorem | Intersection of projective subvarieties has lower dimension bound | Can force existence of points, not target period |
| C026 | Krull height theorem | r equations have expected codimension at most r under standard assumptions | Equality requires regularity/transversality |
| C027 | Generic smoothness (char 0) | Dominant morphism from smooth variety smooth over dense open where appropriate | Never assert special fibers smooth |
| C028 | Fiber dimension theorem | Generic relative dimension and upper semicontinuity for proper maps | Need actual family, not parameter count only |
| C029 | Chevalley constructibility | Images of constructible sets by finite-type morphisms constructible | Constructible is not necessarily closed |
| C030 | Proper maps are closed | Proper relative cycle parameter image closed | Degree or Hilbert profile must be fixed |
| C031 | Stein factorization | Proper map factors with connected fibers then finite map | Generic connectedness does not imply birationality |
| C032 | Zariski Main Theorem | Quasi-finite separated finite-type maps factor as open then finite | Proper plus quasi-finite implies finite |
| C033 | Miracle flatness | CM source, regular base, expected equidimensional fibers imply flatness | Generic flatness alone insufficient for strict native fibers |
| C034 | Generic flatness | Finite-type morphism/ coherent sheaves flat over dense open of integral base | Does not cover exceptional strata |
| C035 | Flattening stratification | Finite-type coherent family admits Hilbert-polynomial stratification under projectivity | Control bounded profiles, not all profiles globally finite |
| C036 | Noether normalization | Finite map from affine variety to affine space of same dimension | Cannot assume map flat or smooth everywhere |
| C037 | Projective linear projection | Integral projective m-fold admits finite surjection to P^m by suitable embedding | Native right fiber degrees need exact calculation |
| C038 | Resolution of singularities | Projective resolution over C, isomorphism on smooth open | Does not preserve all cohomology without comparing weights |
| C039 | Embedded resolution / principalization | Resolve ideal into invertible divisor on smooth modification | Exceptional pushdown must be computed |
| C040 | Weak factorization | Birational maps between smooth complete varieties factor into blowups/down of smooth centers (char 0) | Not a proof that residual classes disappear under blowup |
| C041 | Chow lemma | Proper morphism admits projective alteration/modification in appropriate forms | Check proper vs projective and degree |
| C042 | Nagata compactification | Separated finite-type morphism compactifies under standard noetherian hypotheses | Boundary may carry obstruction |
| C043 | Hartogs / extension on normal varieties | Functions extend past codimension≥2 under normality | Vector bundles/cycles do not automatically extend |
| C044 | Nakai–Moishezon criterion | Ample iff positive top intersections on every integral subvariety (projective) | Nonample does not imply detector |
| C045 | Kleiman criterion | Ample classes interior of dual cone of curves (projective setting) | Cone of curves may not control higher cycles |
| C046 | Seshadri constants | Quantify blowup nef/ample thresholds by point multiplicity | Useful for ruling out low-density packets |
| C047 | Kodaira lemma for big divisors | Big class decomposes rationally as ample plus effective | Effective support may already be inherited |
| C048 | Basepoint-free theorem (MMP) | Nef divisor semiample under klt and positivity hypotheses | Not unconditional for arbitrary line bundle |
| C049 | Mori cone/contraction theorem | K-negative extremal rays have rational curves and contractions under hypotheses | Only specific negative cones; no generic Hodge source |
| C050 | Lefschetz hyperplane theorem for fundamental groups | High-dimensional smooth ample inclusions control π1 | Useful for local systems; not cycle class surjectivity |

## Intersection theory

| ID | Theorem / technique | Usable payload | Boundary |
|---|---|---|---|
| C051 | Chow localization exact sequence | CH_k(Z)→CH_k(X)→CH_k(U)→0 | Dim Z<k makes left term zero, powerful rank reduction |
| C052 | Proper pushforward and flat pullback | Actual cycles with dimension and multiplicity conventions | Native reduced-fiber operator may differ from flat pullback |
| C053 | Refined Gysin maps | Regular embeddings give refined intersection/cycle maps | Excess intersections require correction |
| C054 | Projection formula in Chow | f_*(f^*a·b)=a·f_*b under appropriate operations | Not free for arbitrary singular maps |
| C055 | Excess intersection formula | Correction by top/excess Chern class when intersection is not transverse | Potential source from genuine excess, not synthetic defect |
| C056 | Self-intersection formula | i^*i_*a=c_top(N_i)a for regular immersion | Only on genuine regular embedding |
| C057 | Projective bundle formula | CH(P(E)) decomposes using tautological class and CH(base) | Additional classes are inherited, not new zero-origin sources |
| C058 | Blowup formula for Chow and cohomology | Smooth center codim c contributes shifted CH/H of center | Hodge descent may use lower codimension; exceptional-only source insufficient |
| C059 | Segre classes and normal cones | Exceptional divisor push captures scheme-theoretic multiplicities and base-ideal contribution | Local cone dimension and global period both matter |
| C060 | Deformation to normal cone | Construct refined Gysin and specialization via flat family | No algebraicity from merely analytic deformation |
| C061 | Chow moving lemma | On smooth quasi-projective X can move cycles to meet given cycles properly | Does not move arbitrary Hodge class |
| C062 | Bézout / degree bounds | Proper intersections multiply degrees; residual effective components bounded | Improper intersection needs residual accounting |
| C063 | Thom–Porteous formula | Expected rank-drop cycle class is determinantal Schur polynomial in Chern classes | Transversality and actual algebraic bundle required |
| C064 | Eagon–Northcott theorem | Expected maximal-minor ideals have CM resolutions | Useful finite-flat realization; not arbitrary rank loci |
| C065 | Chern class Whitney sum formula | c(E)=c(K)c(Q) for exact algebraic bundle sequence | Topological equality alone not algebraic origin |
| C066 | Splitting principle | Compute Chern identities after flag bundle pullback | Algebraic splitting usually not globally on X |
| C067 | Chern character and Newton identities | ch_j rational polynomial in Chern classes; log total Chern coefficients | Interpolate only actual E |
| C068 | Grothendieck–Riemann–Roch | ch(f_!E)Td(Y)=f_*(ch(E)Td(X)) for smooth proper setting | Can transport K0 sources; cannot produce missing E |
| C069 | Hirzebruch–Riemann–Roch | χ(E)=∫ch(E)Td(X) | Euler numbers may not identify class uniquely |
| C070 | Leading Chern character of coherent sheaf | For Z codim p, ch_i(O_Z)=0 i<p, ch_p=[Z] | Requires actual subscheme |
| C071 | Chow rational equivalence and cycle class | Rational equivalence maps to equal Betti cycle classes | Reverse false generally |
| C072 | Numerical vs homological equivalence | Numerical equivalence tests all complementary algebraic cycles | Equality conjectural generally; don't assume D |
| C073 | Specialization of Chow groups | Actual cycles specialize in suitable flat/proper families | Preserve marked class/numerical profile |
| C074 | Algebraic equivalence implies homological equivalence | Betti class constant along connected proper cycle families | Countably many families, not one universal bound |
| C075 | Chow–Künneth projectors in known families | Algebraic projectors for curves, cellular varieties and other proven cases | General algebraic Künneth conjecture remains open |

## Vector bundles

| ID | Theorem / technique | Usable payload | Boundary |
|---|---|---|---|
| C076 | Resolution by locally free sheaves | Coherent sheaf on smooth quasi-projective X has finite locally free resolution | Virtual class only represents already algebraic data |
| C077 | K0 localization / devissage | Relate K-theory of closed support, open and ambient | Topological K0 comparison not surjective in Hodge part by theorem |
| C078 | Topological rational Chern character | K^0_top(X)⊗Q ≅ H^even(X,Q) for finite CW | Topological bundle need not admit algebraic structure |
| C079 | Atiyah–Hirzebruch spectral sequence | Compute topological K-theory from ordinary cohomology with higher differentials | Integral Hodge obstructions may not address rational HC |
| C080 | Algebraic K-theory gamma filtration | Relate graded K0 rationally to Chow via Chern character on smooth X | Requires algebraic K0 input |
| C081 | Quillen localization / Gersten resolution | Higher K groups provide support residues for regular schemes | Check Gersten hypotheses and residue degrees |
| C082 | Atiyah class | Obstruction to holomorphic connection, traces of powers give Chern character | Atiyah classes are not arbitrary prescribed (p,p) forms |
| C083 | Kodaira–Spencer deformation theory | First-order deformation via Ext; obstructions in Ext^2 in standard settings | First-order vanishing not global unobstructedness |
| C084 | Kuranishi theory | Analytic deformation space governed by obstruction equations | Actual holomorphic/algebraic sheaf still needed |
| C085 | Semiregularity maps | Certain embedded obstructions map to Hodge-theoretic obstruction spaces | Injectivity special; cannot assume all cycles deform |
| C086 | Serre duality | Perfect Ext/cohom pairing with canonical bundle | Trace readout needs actual object pairing |
| C087 | GAGA | Analytic coherent sheaves/morphisms on projective complex variety algebraize | Continuous/smooth bundles excluded |
| C088 | Kobayashi–Hitchin correspondence | Polystable holomorphic bundles admit Hermitian–Einstein metrics and converses under conditions | Not existence for arbitrary prescribed Chern classes |
| C089 | Bogomolov inequality | Discriminant positivity constraints for slope-semistable bundles | Cannot prescribe arbitrary ch via stability without existence |
| C090 | Donaldson–Uhlenbeck–Yau | Hermitian–Einstein equivalence for stable holomorphic bundles | Analytic connection must satisfy integrability; no arbitrary Hodge lift |
| C091 | Moduli of stable sheaves (bounded fixed Hilbert polynomial) | Projective semistable moduli and universal/quasi-universal families under hypotheses | Nonemptiness/target Chern data is separate |
| C092 | Derived Fourier–Mukai transform | Kernel in D^b gives actual K0/cohom transform with Todd correction | Kernel must exist algebraically, not merely Hodge-linear map |
| C093 | Orlov representability | Fully faithful functors under appropriate smooth projective hypotheses have FM kernels | Does not realize arbitrary rational Hodge isometry |
| C094 | HKR theorem | Hochschild (co)homology decomposes into differential-form/polyvector cohomology in char 0 | Todd twists for product/mukai compatibility |
| C095 | Cyclic/periodic cyclic homology comparison | Connect dg categories with de Rham and filtrations in smooth proper cases | Noncommutative Hodge conjecture is not established generally |

## Variation

| ID | Theorem / technique | Usable payload | Boundary |
|---|---|---|---|
| C096 | Ehresmann fibration theorem | Proper smooth submersion gives differentiable locally trivial family | Topological transport not algebraic source |
| C097 | Gauss–Manin connection | Flat transport of cohomology in smooth proper family | Hodge type may vary |
| C098 | Griffiths transversality | Derivative of Hodge filtration drops at most one step | Necessary period constraint, not Chow deformation |
| C099 | Cattani–Deligne–Kaplan Hodge locus theorem | Hodge loci of integral flat classes are countable union of algebraic subsets | May be isolated; not family of cycles |
| C100 | Deligne global invariant cycle theorem | Monodromy invariant classes extend from suitable total-space compactification | Extension class not automatically algebraic |
| C101 | Local invariant cycle theorem | Proper degeneration invariants arise from special fiber under hypotheses | Relative affine torsors/singularities need separate treatment |
| C102 | Leray spectral sequence | Compute cohomology from sheaves R^j f_*Q | Differentials and constructibility matter |
| C103 | Deligne degeneration for smooth proper Kähler maps | Leray degenerates under standard smooth proper setting | Not arbitrary singular morphism |
| C104 | Picard–Lefschetz formula | Nodal vanishing cycle gives transvection/difference with sign | Actual local groups differ from global transport |
| C105 | Lefschetz pencil construction | Generic pencil with smooth base and ordinary critical fibers for high embedding | Individual node relations can be independent |
| C106 | Milnor fibration and bouquet theorem | Isolated hypersurface singularity has vanishing homology in middle with Milnor number | Milnor rank not equal target period rank |
| C107 | Vanishing/nearby cycles exact triangle | Compare special fiber, limit, local vanishing cohomology | Correct MHS shifts and local/global map essential |
| C108 | Schmid nilpotent orbit theorem | Asymptotics of polarized VHS near unipotent boundary | Does not identify limit as algebraic cycle |
| C109 | Clemens–Schmid sequence | Relate special and limit cohomology for semistable degeneration | Exact weight comparison, not automatic rational cycle lift |
| C110 | Semistable reduction / alterations | After suitable base change resolve boundary to semistable degeneration in standard settings | Track degrees, monodromy and original-X return |
| C111 | Deligne mixed Hodge structures | Functorial MHS on complex algebraic cohomology, strictness of filtrations | Pure image into singular cohomology survives top-weight comparison |
| C112 | Weight spectral sequence from hyperresolution | Top-weight cohom of proper singular variety injects into resolution data | Need actual proper hyperresolution and degree |
| C113 | Admissible normal functions / extensions | Normal function corresponds to certain VHS extension with Hodge structure | Nontrivial global class need not have local singularity |
| C114 | Algebraicity of zero loci of admissible normal functions | Under admissibility, zero locus algebraic in algebraic setting | Zero-locus theorem does not force singular point |
| C115 | Infinitesimal invariant of normal functions | Detect nontrivial variation with derivative modulo Hodge conditions | Vanishing/nonvanishing not equivalent to algebraic-cycle existence |
| C116 | Griffiths residue / Jacobian ring | For smooth hypersurface, primitive Hodge pieces from graded Jacobian ring | Complex dimension isn't rational Tate rank |
| C117 | Noether–Lefschetz theorem | Generic hypersurface/appropriate family has minimal Picard, exceptional algebraic loci | Special loci need actual class transport; higher codim generalized version not automatic |
| C118 | Noether–Lefschetz transversality | Period derivative and multiplication maps bound locus dimensions under hypotheses | Dimension count not universal cycle birth |

## Singular geometry

| ID | Theorem / technique | Usable payload | Boundary |
|---|---|---|---|
| C119 | Beilinson–Bernstein–Deligne decomposition theorem | Proper map of complex algebraic varieties splits suitable derived pushforward into intersection complexes | Summands not automatically algebraic correspondences |
| C120 | Relative hard Lefschetz | For projective maps relative ample class gives perverse cohomology isomorphisms | Inverse may not be represented by native correspondence |
| C121 | Intersection cohomology duality | Perfect pairing on projective pure-dimensional pseudomanifold with IH | Compare ordinary restriction with IH before using |
| C122 | Semismall decomposition / intersection forms | Relevant strata and nondegenerate local intersection forms control summands | Local relevant strata still need original target coupling |
| C123 | Artin affine vanishing | Constructible sheaf cohomology above support dimension vanishes on affine complex variety | Ordinary vs perverse normalization must be checked |
| C124 | Proper base change | Fiber cohomology stalks of Rf_* and compatible pullbacks | Flatness/transversality for Gysin comparison separate |
| C125 | Verdier duality | Proper trace obtained by dualizing pullback on oriented spaces | Degree shifts and compact supports essential |
| C126 | Alexander duality / localization | Complement and closed subset cohomology/homology exact sequences | Coniveau support is not guaranteed by Hodge type |
| C127 | Gysin sequence of circle bundle | Compute link cohomology of cone via Euler class | Local ruling difference requires global extension |
| C128 | Morse lemma with parameters | Ordinary nodes have smooth local discriminant branches and critical values | Independent values may exceed parameter dimension |
| C129 | Stratified topological triviality | Proper algebraic family admits finite stratification with topological local systems | Fixed degree needed for finite many kernels |
| C130 | Thom isotopy lemma | Proper stratified submersion is locally topologically trivial | Not algebraic movement of cycles |

## Analytic geometry

| ID | Theorem / technique | Usable payload | Boundary |
|---|---|---|---|
| C131 | Wirtinger inequality | Complex p-dimensional tangent planes calibrated by ω^p/p! | Equality pointwise for actual complex tangent; limit may diffuse |
| C132 | Federer–Fleming compactness | Integral currents with uniform mass and boundary mass precompact flatly | Denominators/normalization can destroy integrality |
| C133 | Lower semicontinuity of mass | Weak/current limit has mass ≤ liminf | Zero normalized deficit doesn't force algebraic concentration |
| C134 | Calibrated current regularity | Calibrated integral currents minimize mass locally | Need exact calibrated integrality; not every positive current integral |
| C135 | Harvey–Shiffman theorem | Positive closed rectifiable currents of correct type under hypotheses give holomorphic chains | Diffuse nonrectifiable currents excluded |
| C136 | King theorem on currents | Positive closed integer rectifiable currents of suitable bidimension represent complex analytic cycles | Integer rectifiability is substantive |
| C137 | Siu decomposition theorem | Positive closed (p,p) current decomposes divisorial/analytic components with generic Lelong numbers plus residual according to bidimension | Diffuse remainder can retain target class |
| C138 | Siu analyticity of Lelong upper sets | Lelong superlevel sets of closed positive currents analytic | Nonzero Lelong density for target is missing |
| C139 | Demailly regularization | Approximate positive closed (1,1) currents by currents with analytic singularities under hypotheses | Higher codim naive analogue invalid |
| C140 | Bishop compactness | Volume-bounded analytic cycles have convergent subsequences under compactness hypotheses | Uniform degree/volume is needed |
| C141 | Chow theorem | Closed complex analytic subset of projective space is algebraic | Requires actual analytic subset, not current/form |
| C142 | Fubini–Study metric and Chern–Weil | Compute characteristic forms from connections | Chern–Weil of smooth bundle not algebraic sheaf |
| C143 | Donaldson approximately holomorphic sections | High powers on symplectic manifold give symplectic submanifolds under hypotheses | Approximate holomorphic is not holomorphic; growing degree |
| C144 | Bochner formulas | Curvature estimates control harmonic forms on special metrics | No arbitrary primitive Hodge vanishing |
| C145 | Heat kernel / Green operator | Analytic Hodge projection, solution of Laplacian on complement | Kernel not automatically algebraic |
| C146 | L^2 estimates / Hörmander | Solve dbar with curvature positivity on Stein/Kähler spaces under hypotheses | Global projective algebraization needs GAGA/extension |
| C147 | Oka–Grauert principle | Topological complex bundles over Stein have holomorphic realizations under standard hypotheses | Stein holomorphic does not extend to projective algebraic |
| C148 | Serre–Swan theorem | Topological vector bundles ↔ finitely generated projective C(X)-modules for compact spaces | Ring of continuous functions is not coordinate ring |
| C149 | Remmert proper mapping theorem | Proper analytic image is analytic | Need proper holomorphic map and positive dimensional images |
| C150 | Baire category / uncountability | Countable union of proper closed algebraic subsets cannot cover irreducible complex variety | Dense countable subset alone not enough |

## Motives and arithmetic

| ID | Theorem / technique | Usable payload | Boundary |
|---|---|---|---|
| C151 | Tannakian formalism | Tensor category and fiber functor reconstruct group, invariants classify tensors | Motivic vs Hodge group equality not automatic |
| C152 | Mumford–Tate group characterization | Rational Hodge tensors are invariants of MT group | Invariance does not imply algebraic cycle |
| C153 | First fundamental theorem for Sp/O invariants | Tensor invariants generated by contractions in specified representations | Actual algebraic contractions and rational descent needed |
| C154 | Schur–Weyl duality | Tensor powers split via commuting symmetric group/general linear actions | Projectors from actual permutations useful, no new initial vector |
| C155 | CM character decomposition | Over splitting field torus weights and invariant monomials characterized by relations | Galois descent and real algebraic sources for primitive relations |
| C156 | Gordan lemma / Hilbert basis | Rational polyhedral semigroup finitely generated | Finite primitive source list does not prove them |
| C157 | Galois descent / trace | Descend invariant linear operations and algebraic cycles with finite extension trace | Need field of definition and actual cycle before trace |
| C158 | Cayley–Hamilton theorem | Polynomial in invertible operator yields inverse when constant nonzero | Geometric inverse only if polynomial of actual operations |
| C159 | Chinese remainder theorem for polynomials | Extract coprime primary blocks by polynomial projectors | Cannot create missing component from zero seed |
| C160 | Burnside density / double commutant | Irreducible complex matrix algebra full; rational division algebra caveats | Irreducibility of actual algebraic action must be proved |
| C161 | Jacobson density theorem | Simple module endomorphism algebra yields density over commuting division ring | Not a geometric generation theorem |
| C162 | Albert classification | Possible endomorphism algebras of simple polarized abelian varieties | Hodge group may be smaller than Lefschetz group |
| C163 | Rosati involution and polarization | Adjoint relation, positivity of Rosati trace | Use actual endomorphisms and correct degree comparison |
| C164 | Poincaré complete reducibility | Abelian subvariety yields complementary abelian variety up to isogeny | No splitting of arbitrary primitive Hodge tensor |
| C165 | Lefschetz divisors on abelian varieties | Divisor Hodge classes algebraic, span Lefschetz algebra | Exceptional Weil directions outside divisor span |
| C166 | Theorem of the square/cube on abelian varieties | Line-bundle formulas under addition/isogenies | Computes divisor classes only |
| C167 | Algebraicity of Hodge isometries of projective K3 surfaces (Buskin) | Rational Hodge isometries realized by algebraic correspondences | K3-specific; arbitrary endomorphism decomposition must be justified |
| C168 | Kuga–Satake construction | Associate abelian Hodge structure to polarized K3-type Hodge structure via Clifford algebra | Algebraicity of comparison correspondence not universal theorem |
| C169 | Deligne absolute Hodge classes on abelian varieties | Hodge classes remain Hodge under embeddings in specified setting | Absolute Hodge does not imply algebraic generally |
| C170 | Known Hodge results for abelian fourfolds | Use only exact proved subfamilies/theorem hypotheses from literature | Do not extrapolate a discriminant-one result to arbitrary type or dimension without verification |
| C171 | Tate conjecture (OPEN in general) | Would identify Galois-invariant ℓ-adic classes with algebraic cycles | Not permitted as established universal premise |
| C172 | Standard conjectures B, C, D (OPEN in general) | Algebraic Lefschetz inverse, Künneth projectors, numerical=homological | Use only known cases or explicitly prove needed instance |
| C173 | Mumford–Tate conjecture (OPEN in general) | Would relate ℓ-adic monodromy and Hodge group | Does not alone supply algebraicity |
| C174 | Generalized Hodge conjecture (OPEN) | Hodge coniveau implies geometric coniveau | Cannot assume support existence to prove ordinary HC |
| C175 | Variational Hodge conjecture (OPEN) | Algebraic class staying Hodge deforms in families under proposed conditions | Exactly an unresolved source transport input |
| C176 | Bloch–Beilinson / Murre conjectures (OPEN generally) | Filtration/projector predictions for Chow groups | Research targets, not proof leaves |
| C177 | Kimura finite-dimensional motives / nilpotence | Numerically trivial endomorphisms nilpotent for known finite-dimensional motives | Finite-dimensionality not known for arbitrary variety |
| C178 | Voevodsky nilpotence for smash-nilpotent cycles / algebraic equivalence | Certain algebraically trivial cycles smash-nilpotent | Not all homologically trivial cycles |
| C179 | Bloch–Srinivas decomposition of diagonal | Small CH_0 support implies diagonal decomposition with support | Hypothesis special, not universal |
| C180 | Roitman theorem | Torsion of CH_0 relates to Albanese in char 0 | Does not give all higher cycle classes |
| C181 | Abel–Jacobi map | Homologically trivial cycles give intermediate Jacobian invariants | Surjectivity/algebraic representability special |
| C182 | Deligne cohomology exact sequence | Separates Hodge classes and intermediate Jacobian extension | A Deligne class need not be algebraic |
| C183 | Beilinson regulator | Algebraic K-theory to Deligne/absolute Hodge cohomology | Universal regulator surjectivity not known |
| C184 | Comparison of étale and singular cohomology over C | Finite coefficient cohomology matches under proper comparison | Mod q rank at fixed degree not finite-field Tate conjecture |
| C185 | Smooth proper base change in étale cohomology | Preserves ℓ-adic cohomology under smooth proper reduction | Specialization algebraicity may not lift |
| C186 | Weil conjectures / weights | Frobenius eigenvalues on finite-field cohomology have weights | Weight does not prove Tate |
| C187 | Tate theorem for divisors on abelian varieties over finite fields | Known finite-field codim-one algebraicity | Higher codim and complex lifting distinct |
| C188 | Chebotarev density | Detect Galois representations via Frobenius density conditions | Not algebraicity criterion by itself |
| C189 | Riemann existence theorem | Finite topological covers of smooth quasi-projective C variety algebraize | Global étale cover need not produce local fixed-point-free fiber |

## Topology and algebra

| ID | Theorem / technique | Usable payload | Boundary |
|---|---|---|---|
| C190 | Singular homology exact sequences of pairs | Relative chains, boundary maps and primitive quotient | Chains not algebraic cycles by default |
| C191 | Excision and Mayer–Vietoris | Glue cohomological/topological local calculations | Genuine opens and maps needed |
| C192 | Cellular cohomology / affine paving | Cellular varieties' cohomology generated by algebraic cell closures under appropriate paving | Special geometry only |
| C193 | Thom isomorphism and orientation | Cohom with support in regular normal bundle identified with shifted support | Orientation not a global Hodge period |
| C194 | Serre spectral sequence | Fiber bundle cohomology from base plus local systems | Differentials and extensions can be nontrivial |
| C195 | Poincaré–Lefschetz duality | Relative compact-support and ordinary duality with boundary | Do not confuse topological cycle with algebraic |
| C196 | Borsuk–Ulam / odd-degree arguments | Antipodal continuous maps have topological obstructions | No automatic algebraicity of resulting zero set |
| C197 | Transversality theorem | Smooth generic sections transverse, produce ordinary manifolds | Smooth submanifold is not complex algebraic |
| C198 | Whitney stratification | Compatible smooth strata for algebraic/analytic sets | Topological stratification not cycle source |
| C199 | Finite-dimensional rank-nullity | Annihilator, quotient, rank equivalences | Only proves span after actual vectors constructed |
| C200 | Gram determinant / Cauchy–Binet | Nonzero determinant witnesses independent channels | Do not postulate determinant from Hodge dual basis |
| C201 | Krylov cyclic-vector criterion | Minimal polynomial degree equals dimension iff some cyclic vector for given matrix | Requires actual realized T and native seed |
| C202 | Hankel moment determinant | Observable sequence yields nondegeneracy and cyclicity with correct pairing | Moments require true cycle-class data |
| C203 | Neumann series / strict perturbation | Operator norm <1 guarantees invertibility | Approximation must be of actual native sources |
| C204 | Smith normal form | Integral lattice indices, kernel and rank over good primes | Torsion, prime exclusions and denominators explicit |
| C205 | Symplectic transvection generation | Connected spanning nonorthogonality packet generates Sp over suitable prime fields (prove exact version) | Global monodromy not simultaneous local geometry |
| C206 | Jordan and rational canonical forms | Primary and nilpotent blocks, cyclicity structure | Synthetic graph spectrum is not actual geometry |
| C207 | Finite-field polynomial zero bound | Nonzero polynomial has bounded zero proportion over sufficiently large field | Cannot transfer modular solutions at unbounded degree to Q |
| C208 | Hilbert Nullstellensatz | Algebraic ideals and complex zero loci correspond via radical | Nonzero linear period not mere ideal solvability |
| C209 | Gröbner bases / elimination | Exact polynomial ideal/rank computation on explicit algebraic family | Finite input family only |
| C210 | Effective Nullstellensatz / degree estimates | Can bound certificates for specified polynomial equations | No general algebraic-cycle degree bound for HC |
| C211 | Noetherian induction | Finite stratification by repeatedly shrinking closed exceptional locus | Countably many distinct cycle degrees remain possible |
| C212 | Finite intersection of subspaces | Arbitrary intersection of subspaces in finite dimension equals finite sub-intersection | Does not identify geometric witnesses |
| C213 | Hilbert polynomial and Riemann–Roch asymptotics | Dimensions of high twists; compare node budgets | Parameter counts alone cannot force special dependence |
| C214 | Random/high-dimensional incidence dimension counting | Independent jet evaluations and expected codimension for general sections | Must prove independence; special configurations evade bound |
| C215 | Resultants/discriminants | Algebraic conditions for singularity, common roots, rank drop | Discriminant membership not detector |
| C216 | Matroid circuits | Minimal linear dependency support, circuit vectors and rank | Combinatorial support alone cannot localize on X |
| C217 | Polar decomposition / singular values | Quantitative approximation and residual norm control | Analytic matrix factor does not lift to native cycles |
| C218 | Rational approximation and bounded-denominator gap | Exact threshold for rounding integral lattice vectors | Need actual source, uniform denominator |
| C219 | Trace pairings in finite separable extensions | Nondegenerate trace, base-change degree formulas | Field trace vs reduced fiber multiplicity distinction |
| C220 | Artin–Wedderburn / central simple algebras | Decompose semisimple algebra, matrix units over division rings | Only after actual algebra closed under composition |

## Special varieties

| ID | Theorem / technique | Usable payload | Boundary |
|---|---|---|---|
| C221 | Lefschetz theorem for projective space / products | Hyperplane powers generate cohomology, Künneth products algebraic | No automatic cross primitive direction for arbitrary factors |
| C222 | Grassmannian Schubert calculus | Algebraic cells and Schubert classes give cohomological basis | Restriction to subvariety can leave primitive directions |
| C223 | Smooth quadric rulings | Two middle ruling classes on even quadrics, swap graph can be geometric | One family of data, not all varieties |
| C224 | Projective bundle and blowup Hodge descent | Algebraicity follows for appropriate base/center if theirs known | Needs actual lower-dimensional source |
| C225 | Products of curves with full symplectic Hodge group | Invariant theory can generate Hodge tensors from diagonal/divisor contractions in specified generic cases | Special curves can have exceptional tensors |
| C226 | CM elliptic powers | Character decomposition and actual graph/isogeny divisor classes | General CM abelian powers need primitive character sources |
| C227 | Cubic fourfold Hodge conjecture (known case) | Middle rational Hodge classes are algebraic in this family | Not arbitrary fourfold; use exact theorem only when verified |
| C228 | Unirational/uniruled/rationally connected geometry | Can constrain CH_0, rational curves, fibration maps under assumptions | Unirationality alone not universal higher-codim HC |
| C229 | Quadric fibration decomposition | Discriminant covers and ruling local systems encode extra cohomology in proven settings | Need actual global cycles and base Hodge control |
| C230 | Algebraic correspondences on surfaces | Divisor theorem, diagonal, graphs, top cycles and product rules | Products of surfaces can have cross unknown Hodge tensors |

## Singular support refinements

| ID | Theorem / technique | Usable payload | Boundary |
|---|---|---|---|
| C231 | Grothendieck parafactoriality (SGA 2) | A local complete intersection regular in codimension at most three is locally factorial under the usual normality and dimension hypotheses | Isolated nodes in dimension at least four do not yield Weil divisor defect; distinct from higher-codimension detector |
| C232 | Thomas nodal hypersurface criterion | Analyze the branch-cited equivalence between Hodge algebraicity and suitable nodal hyperplane detection in sufficiently ample embeddings | Criterion is not a theorem producing detectors unconditionally; check degree quantifiers and p=1 exception |
| C233 | Green–Griffiths normal-function singularity program | Relates nontrivial singularities of admissible normal functions from primitive Hodge classes to Hodge algebraicity in appropriate universal hyperplane setting | Existence of target-bearing singularity is the problem, not an established source |
| C234 | Nearby-cycle polarizations and monodromy weight filtration | For polarized VHS with unipotent monodromy, primitive pieces of limit mixed Hodge structure admit polarizations with N-shifted pairings | Local Tate vectors need actual global marked period and comparison |
| C235 | Local class group of threefold node | Ordinary split quadric node has local ruling distinction in class group; blowup exceptional P1×P1 has two rulings | Analytic local divisor need not globalize to an algebraic Weil divisor |
| C236 | Local cohomology and formal functions | Compute support obstructions and completion of higher direct images in proper setting | Formal extension does not automatically imply global algebraic source |
| C237 | Grothendieck existence theorem | On proper schemes over complete noetherian base, compatible coherent sheaves on infinitesimal neighborhoods algebraize | Need actual all-order system, appropriate base and properness |
| C238 | Artin approximation | Formal solutions of finite-type equations can be approximated by algebraic/étale solutions under hypotheses | Finite-order approximation not arbitrary global existence |
| C239 | Algebraic space of deformations / algebraization | Effectivity and representability criteria for deformation functors under finite-type conditions | Obstruction and nonemptiness separate from representability |
| C240 | Grothendieck–Lefschetz Picard theorem | In suitable smooth ample hyperplane ranges Picard group recovered from ambient variety | Shows Cartier divisors on deep cuts may have only ambient periods |
| C241 | Cayley–Bacharach theorems | For suitable complete intersections linked residual point sets satisfy constrained evaluation relations | Can construct dependencies of nodes, not automatically marked Hodge evaluation |
| C242 | Castelnuovo–Mumford regularity | Regularity yields generation and higher vanishing bounds and controls syzygies | Uniform bound needs actual bounded family, no universal detector from regularity |
| C243 | Jacobian criterion and jet evaluation | Smoothness and rank of singular locus from local polynomial derivatives | Need interpolation across global parameter variety |
| C244 | Hilbert–Burch theorem | Codimension-two perfect ideals admit Hilbert–Burch matrices; minors construct determinantal schemes | Only applicable when grade and perfectness assumptions hold |
| C245 | Buchsbaum–Rim complexes | Resolutions of appropriate determinantal module situations | Exactness depends on grade; algebraic construction not arbitrary rank model |

## Cycle geometry refinements

| ID | Theorem / technique | Usable payload | Boundary |
|---|---|---|---|
| C246 | Residual intersection theory | Extract residual subschemes via colon ideals and compute classes under proper residual hypotheses | The residual of algebraic classes remains algebraic; cannot introduce nonzero target solely by subtracting known zero periods |
| C247 | Fulton's localized Chern classes | Localized characteristic classes on zero locus of section refine ambient Chern cycle | Source requires actual section and nonzero push from support |
| C248 | Fulton–MacPherson bivariant theory | Compatible proper pushes, flat pulls and refined intersections with degree shifts | Defines actual operations, not free inverse map |
| C249 | Operational Chow cohomology | Cohomological intersection operations on singular spaces defined by functoriality | Operational classes need algebraic source/nonzero readout |
| C250 | Aluffi Segre and Chern–Schwartz–MacPherson methods | Characteristic classes of singular schemes and constructible functions via algebraic data | May give target-sensitive singular corrections only from actual geometry |
| C251 | Hilbert scheme tangent and obstruction spaces | Tangent Hom(I_Z,O_Z) with deformation obstructions under standard hypotheses | Nonempty scheme or tangent space cannot realize arbitrary marked period |
| C252 | Chow variety and Hilbert–Chow morphism | Parameterize effective cycles of fixed dimension and degree; Hilbert–Chow under appropriate setup | No coverage of arbitrary rational Hodge class merely from properness |
| C253 | Grauert semicontinuity and cohomology base change | Compare fiber cohom/dimensions on actual proper coherent families | Rank bounds do not produce desired sheaf or cycle |
| C254 | de Cataldo–Migliorini Hilbert scheme of points decomposition | For smooth surface, motivic incidence decomposition by partitions in rational Chow setting | Product incidence detects only tensor channels available at the given partition lengths |
| C255 | Hilbert schemes of smooth surfaces (Fogarty) | Hilbert scheme of points on smooth surface smooth of expected dimension and irreducibility for connected integral surface | Does not settle high-power exceptional K3 Hodge tensors |
| C256 | Nakajima operators on Hilbert schemes | Incidence correspondences generate Heisenberg action on cohomology of Hilbert schemes of points of surfaces | Requires algebraic incidence classes, not arbitrary Hodge primitive on products |
| C257 | Hodge conjecture for varieties of dimension at most three | Lefschetz (1,1), hard Lefschetz and top-degree geometry cover all rational Hodge weights | Higher-dimensional fibration reduction must produce nonzero descending period |
| C258 | Chow transfer by generically finite dominant map | For degree d proper generically finite map between smooth projective equal-dimensional X,Y, f_* f^*=d on rational cohomology | Need source theorem on Y; pull of primitive may remain unresolved |
| C259 | Algebraic cobordism and projective generators | Oriented cohomology theory generated by smooth projective maps with formal group law | Map to Chow does not generate arbitrary Betti Hodge class |
| C260 | Chow envelope descent | Suitable proper envelopes allow descent of algebraic cycle classes with exact sequence | An envelope does not automatically resolve missing Hodge source |

## Analytic and sheaf refinements

| ID | Theorem / technique | Usable payload | Boundary |
|---|---|---|---|
| C261 | Koszul resolution for a regular section | Regular zero schemes represented by alternating exterior powers in K0; leading Chern class exact | Cannot infer regular holomorphic section exists from topological class |
| C262 | Monads and Beilinson-type resolutions on projective space | Use exceptional collections to resolve actual coherent sheaves and compute K0 | Restriction to X cannot generate primitive Chern directions solely from ambient sheaves |
| C263 | Hartshorne–Serre construction in codimension two | Under local complete intersection and determinant/cohomological conditions construct bundle with given codim-two zero locus | Starts from a given subscheme; reverse existence is not automatic |
| C264 | Cartan theorems A and B | Coherent analytic sheaves on Stein spaces generated by global sections and higher cohomology vanishes | Affine/Stein to projective extension still needs algebraic control |
| C265 | Grauert direct image theorem | Proper analytic direct images of coherent analytic sheaves coherent | Analytic maps must be proper to use GAGA on projective target |
| C266 | Uhlenbeck compactness | Bounded Yang–Mills curvature sequences admit subsequential gauge limits under precise hypotheses; bubbling may concentrate | Holomorphic integrability, dimension singularities, lost Chern charge must be demonstrated |
| C267 | Tian gauge-theoretic concentration | In applicable Kähler Yang–Mills settings bubbling loci have calibrated/analytic structure and characteristic charge | Need actual sequence of connections and exact target pairing, no generic rational HC statement |
| C268 | Complex Plateau / Harvey–Lawson boundary theory | Under geometric moment and regularity hypotheses boundaries can be complex analytic chains | Arbitrary topological chain not automatically satisfies complex boundary conditions |
| C269 | Poincaré–Lelong formula | Curvature and divisor current related for meromorphic sections of holomorphic line bundles | Higher wedge products involve singular current intersections; divisorial powers cannot detect primitive by themselves |
| C270 | Deformation of complex structures and Newlander–Nirenberg | Integrability of almost complex structures characterized by Nijenhuis tensor | Changing complex structure of X cannot prove algebraicity on original X without genuine return |

