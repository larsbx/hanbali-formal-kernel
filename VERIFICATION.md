# Initial verification

- Upstream: larsbx/usul-al-fiqh-deontic-circuits at exact revision
  6df5be0b5d12bd36a0696a9052fc90b9b08e28e9, formal/lean.
- Lean: 4.34.1, commit 5045d0056413266e57c625dcd7c365b10e377c52.
- Locally retrieved the pinned imports and their recursive dependencies; compiled
  those 14 jobs successfully. Also verified against a separately retrieved,
  hash-checked upstream source tree.
- A copy of this package using a local path to the same pinned upstream tree
  built successfully with `lake build` (19 jobs). Both source files then
  rechecked with `lake env lean -DwarningAsError=true`.
- 16 exact executable synthetic fixtures (the 16 `example` declarations) test
  source shape, conflicting and concordant alternatives, malformed evidence,
  contested and rejected evidence, cross-version keys, and scoped defaults.
- The 14 reported theorems contain no `sorryAx` or `Classical.choice`;
  their only reported axioms are standard Lean `propext` and (for the two
  selection soundness results) `Quot.sound`.
- Retest the committed Git dependency and hosted CI after repository bootstrap.
  The local path substitution is not part of the committed lakefile.
- The wider upstream umbrella build has an independently observed, unrelated
  failure in `Usul.Cat.FactorCount`; the shared kernel imports selected modules
  outside that failing module's dependency closure.

The verification is mathematical and computational for the explicitly defined
finite workflow. It does not authenticate historical citations, establish
coverage of legal exceptions, determine a relied-upon school position, classify
an actual transaction or worship act, or certify a legal conclusion.
