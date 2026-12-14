import HanbaliFormalKernel

namespace Hanbali.KernelChecks
open Hanbali

/- Synthetic sources, not authenticated historical evidence. -/
def sampleRef : SourceRef :=
  ⟨1, List.replicate 32 0, 100, 8, 12, List.replicate 32 0⟩

def a : Candidate Nat := ⟨1, sampleRef, .attested⟩
def b : Candidate Nat := ⟨2, sampleRef, .attested⟩
def c : Candidate Nat := ⟨1, sampleRef, .attested⟩
def malformed : Candidate Nat := { a with source := { sampleRef with passageEnd := 101 } }
def disputed : Candidate Nat := { b with status := .contested }
def rejected : Candidate Nat := { b with status := .rejected }

def completeCoverage : FiniteCoverageReceipt Nat Nat :=
  { version := 1
    declaredRules := [10, 20]
    replayedRules := [10, 20]
    declaredExceptions := [30]
    replayedExceptions := [30] }

def duplicateCoverage : FiniteCoverageReceipt Nat Nat :=
  { completeCoverage with replayedRules := [10, 10, 20] }

def missingExceptionCoverage : FiniteCoverageReceipt Nat Nat :=
  { completeCoverage with replayedExceptions := [] }

def zeroVersionCoverage : FiniteCoverageReceipt Nat Nat :=
  { completeCoverage with version := 0 }

def classifiedScope : ScopeClassificationReceipt :=
  { version := 1, domain := some .ada, sources := [sampleRef] }

def emptySourceScope : ScopeClassificationReceipt :=
  { version := 1, domain := some .ada, sources := [] }

def unclassifiedScope : ScopeClassificationReceipt :=
  { version := 1, domain := none, sources := [sampleRef] }

example : sampleRef.WellFormed := by decide
example : completeCoverage.Valid := by decide
example : verifyCoverage completeCoverage = .certified := by decide
example : verifyCoverage duplicateCoverage = .incomplete := by decide
example : verifyCoverage missingExceptionCoverage = .incomplete := by decide
example : verifyCoverage zeroVersionCoverage = .incomplete := by decide
example : classifiedScope.Valid := by decide
example : verifiedDomain classifiedScope = some .ada := by decide
example : verifiedDomain emptySourceScope = none := by decide
example : verifiedDomain unclassifiedScope = none := by decide
example : defaultDecisionWithReceipts completeCoverage classifiedScope
    .satisfied .absent = .candidatePermitted := by decide
example : defaultDecisionWithReceipts missingExceptionCoverage classifiedScope
    .satisfied .absent = .pending := by decide
example : defaultDecisionWithReceipts completeCoverage emptySourceScope
    .satisfied .absent = .pending := by decide
example : resolveCandidates [a, b] = .conflict [a, b] := by decide
example : resolveCandidates [b, a] = .conflict [b, a] := by decide
example : resolveCandidates [a, c] = .selected 1 [a, c] := by decide
example : resolveCandidates [a, malformed] = .unresolved [a, malformed] := by decide
example : resolveCandidates [a, disputed] = .unresolved [a, disputed] := by decide
example : resolveCandidates [a, rejected] = .selected 1 [a, rejected] := by decide
example : resolveCandidates [rejected] = .unresolved [rejected] := by decide
example : resolveAt Usul.IDA.Key.zero
    [({ Usul.IDA.Key.zero with version := 1 }, a)] = none := by decide
example : defaultDecision (some .ada) .certified .satisfied .absent = .candidatePermitted := by decide
example : defaultDecision (some .ada) .incomplete .satisfied .absent = .pending := by decide
example : defaultDecision (some .ada) .certified .unknown .absent = .pending := by decide
example : defaultDecision (some .ada) .certified .blocked .absent = .guardBlocks := by decide
example : defaultDecision (some .ibada) .certified .satisfied .absent = .requiresAuthorization := by decide
example : defaultDecision (some .ibada) .certified .satisfied .attested = .candidatePermitted := by decide
example : defaultDecision none .certified .satisfied .attested = .pending := by decide

#print axioms andGuard_assoc
#print axioms andGuard_satisfied_iff
#print axioms incomplete_not_permitted
#print axioms unclassified_not_permitted
#print axioms worship_requires_explicit_authorization
#print axioms permit_requires_certified_satisfied_domain
#print axioms verifyCoverage_certified_iff
#print axioms verifyCoverage_incomplete_iff
#print axioms verifiedDomain_ne_none_iff
#print axioms receipt_permit_requires_valid
#print axioms guard_blocker
#print axioms resolve_retains_inputs
#print axioms resolution_review_required
#print axioms selected_exact
#print axioms disagreement_not_selected
#print axioms resolution_empty
#print axioms resolveAt_mismatch
#print axioms no_ruling_not_mubah

end Hanbali.KernelChecks
