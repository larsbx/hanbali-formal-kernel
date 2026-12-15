# Hanbali formal kernel

Source-aware, finite research scaffolding for the Hanbali formalization programme.
This is **not** a fatwa engine; every substantive interpretation, attestation and
coverage claim requires an independently reviewed, source-bound justification.

## Canonical base

This package imports the existing [Islamic Deontic Algebra](https://github.com/larsbx/usul-al-fiqh-deontic-circuits/tree/6df5be0b5d12bd36a0696a9052fc90b9b08e28e9/formal/lean)
at commit `6df5be0b5d12bd36a0696a9052fc90b9b08e28e9`, in its `formal/lean` Lake package.
The Lean toolchain is 4.34.1. It reuses the actual `Usul.Hukm`, `Usul.IDA.Constraint`,
`Usul.IDA.Key`, `Usul.IDA.Judgment.SourceRef`, `Scope`, `Provenance`, record and
registry validation, and imports the existing typed derivation and authority/context
admission modules. Upstream `Usul.Domain` expresses `ibada` and `ada`; the separate
`Option` records whether classification has been established. No competing ruling
carrier, order, source digest shape or registry semantics is introduced.

## Checked finite workflow

- Guard tri-state conjunction is commutative and associative; satisfaction requires
  satisfaction of both operands, while an unknown is not a verified negative.
- A default-permission **candidate** requires certified finite coverage, satisfied
  guards and classified scope. The worship branch additionally requires explicit
  attested authorization. This output is not a ruling, contract validity, acceptance
  of a proof or registry admission.
- Coverage and scope are now computed from versioned receipts rather than accepted as free labels. A finite coverage receipt must have nonzero version, duplicate-free canonical rule and exception lists, and literal declared/replayed equality. A scope receipt must have nonzero version, an explicit domain, at least one source-reference shape, and no malformed source-reference shapes.
- Editorial candidates retain their original source references and review status.
  Malformed, disputed or unreviewed evidence prevents selection; disagreeing attested
  values are conflicts; no eligible evidence is unresolved. All input records are
  retained. This is equality-consensus within an already fixed inquiry, not a
  general precedence algorithm or a vote.
- `resolveAt` rejects mixing distinct complete upstream keys (including profile
  version). Existing IDA constraint refinement and registry admission remain the
  required path for actual legal judgments.

Here, “attested” and “certified” are input labels, not automatically established
properties. Shape-checking a digest does not authenticate bytes. The coverage
assumption cannot prove the source corpus exhaustive; interpretation selection and
scope classification require further work.

## Reproduce

```sh
lake build
```

`KernelChecks.lean` contains exact synthetic positive and adversarial controls and
axiom reports. There are no historical text attestations in these fixtures. The
current implementation imports selected upstream modules rather than the entire
`Usul` umbrella, because the latter includes an unrelated FactorCount module
outside this kernel's dependency closure.

## Next obligations

1. Bind canonical source bytes and editorial attestations to independently checked
   IDA registries, including rejected/revoked and stale-snapshot controls.
2. Bind the executable finite-coverage and versioned-scope receipt schemas to independently produced corpus and interpretation artifacts; prove their canonical enumeration producers complete for each explicitly delimited domain.
3. Require comparable question and interpretation profile keys; implement precedence
   as an externally evidenced rule relation, preserving incomparable alternatives.
4. Supply independent replay controls and explicit source-to-interpretation
   correspondence for each domain before claiming a substantive legal theorem.
