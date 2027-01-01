# Quanta-Flux on the original variety

The earlier S construction reproduced signed programs from a supplied orbit. A sign change by itself could leave the cycle class unchanged. This construction uses the two rectangles in `GSTSPhysicalFlux.lean` and tests the candidate classes themselves.

## One polynomial for a reduced cycle

For any finite set S of points of coheight p, `reduced_bank` realizes the cycle with multiplicity one precisely on S as the grade-p cycle of one homogeneous Jacobian pulse.

* For positive p, the common pencil of `actual_original_X_bank_encoder` has a baseline parameter outside every marked parameter. Its stalk length at each marked point is one. The existing global screen controls the other grade-p points.
* At p = 0, `finite_prime_zero_mask` sums separators at the unselected primes. At a selected prime every summand vanishes. At an unselected prime precisely its own separator survives. `actual_zero_grade_mask` lifts this affine value to one homogeneous section and computes the resulting local field lengths at all generic components. This works even for the empty mask.

## One physical decision for two class tests

Fix a linear class read L and any two subspaces P and Q of its codomain. If P misses a native class, some point cycle a escapes P by the compact packet formula. Use the same argument for Q to get b. If a test contains the entire native range, that test imposes no restriction. The empty grade uses the empty pulse.

For distinct points the three candidates are a, a+b, b. In the only case where neither single works, L(a) belongs to Q and L(b) belongs to P. If L(a+b) belonged to P, subtracting L(b) would put L(a) in P. The same argument in Q subtracts L(a). Thus the union escapes both tests. The union has its own single homogeneous realization by `pair_pulse`. Repeating the same point uses one atom without doubling it.

The final switch compares only those three candidates on each test. It keeps the current exponent if the current branch escapes every test that some branch escapes. On failure it tries k + 3^n and then k + 2·3^n. The theorem `local_iff` proves that this three-way comparison suffices for the entire native image once the candidate points have been chosen.

The point selection is noncomputable. Lean uses classical choice over genuine scheme points. The construction is an existence proof and supplies no terminating search for the first such point in an arbitrary scheme.

## The reserve and its stopping test

At height n+1 the lower exponent is recovered by reduction modulo 3^n. `past_succ` proves that the reserve adds exactly the class of the emitted cycle. It starts at zero. In `run`, P is this reserve and Q can change with the height and the retained exponent. The first time the emitted class belongs to the past, the past already equals the entire native image. If that image has finite dimension d, `saturate` reaches it by step d, including d = 0.

In `class_run` the map is the actual cycle-class field of the supplied Stage 2G data and Q is the kernel of a prescribed detector. The selected pulse is silent exactly when every native cycle is silent. No finiteness assumption enters that statement.

## Remaining geometric obligations

The native image is a measured output. The independent rational Hodge fiber remains defined by the bigrading. A detector could see a Hodge class and vanish on all native cycles unless the geometry excludes this possibility. This module does not eliminate that case. The evolving sequence of genuine cycles also needs a single licensed correspondence word whose powers generate the requested fiber.

Reproduce with `python3 scripts/gst-proof/import-map.py` followed by `lake build GSTSNativeFlux`. See the axiom reports for `reduced_bank`, `three_branches`, `native_field`, `run`, `saturate` and `class_run`.
