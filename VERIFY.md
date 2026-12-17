# Verification

Use Lean 4.36.0 and mathlib v4.36.0. In a Lake project pinned to those versions, copy the three lean/ source files to its root. Fetch the matching Mathlib build with lake exe cache get if needed. From the project root, use lean -o DendricDescent.olean DendricDescent.lean, then put that root on LEAN_PATH and run lean DendricExtensionGraph.lean. Use lake env lean FirstCrossing.lean for its Mathlib imports. The printed axiom reports cover only abstract finite-window descent, graph-walk propagation and discrete first-crossing lemmas. This does not formalize the arithmetic theorem, Subspace Theorem, or full AR specialization.

Compile the PDF with tectonic --only-cached --untrusted paper.tex once the bundle is cached.