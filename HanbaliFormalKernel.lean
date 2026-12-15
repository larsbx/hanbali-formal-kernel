import Usul.Typing.IDAAdmission
import Usul.Typing.IDADerivation

/-!
Shared finite, source-aware scaffolding. Existing Islamic Deontic Algebra
types and admission semantics are imported, not transcribed. Outputs
below are research workflow decisions, not a fiqh judgement or authority
to admit an IDA record. All status/coverage assertions are external inputs.
-/

namespace Hanbali

abbrev Hukm := Usul.Hukm
abbrev Constraint := Usul.IDA.Constraint
abbrev SourceRef := Usul.IDA.Judgment.SourceRef
abbrev Provenance := Usul.IDA.Judgment.Provenance
abbrev Scope := Usul.IDA.Judgment.Scope
abbrev Judgment := Usul.IDA.Judgment.Record
abbrev JudgmentRegistry := Usul.IDA.Judgment.Registry
abbrev JudgmentRequest := Usul.IDA.Judgment.Request
abbrev JudgmentOutcome := Usul.IDA.Judgment.Outcome
abbrev validateJudgment := Usul.IDA.Judgment.validate

/-- Editorial evidence status is not the upstream registry admission status. -/
inductive EvidenceStatus where
  | unreviewed | attested | contested | rejected
  deriving DecidableEq, Repr

/-- Unknown is not false. Satisfied means every specified guard passed,
not that the guard list is complete. -/
inductive GuardState where
  | unknown | blocked | satisfied
  deriving DecidableEq, Repr

/-- Coverage is about an explicitly delimited and reviewed finite rule set.
The certificate's semantic adequacy is a separate obligation. -/
inductive Coverage where
  | incomplete | certified
  deriving DecidableEq, Repr

inductive AuthorizationEvidence where
  | unresolved | absent | attested
  deriving DecidableEq, Repr

def andGuard : GuardState → GuardState → GuardState
  | .blocked, _ | _, .blocked => .blocked
  | .unknown, _ | _, .unknown => .unknown
  | .satisfied, .satisfied => .satisfied

theorem andGuard_comm (a b : GuardState) : andGuard a b = andGuard b a := by
  cases a <;> cases b <;> rfl

theorem andGuard_assoc (a b c : GuardState) :
    andGuard (andGuard a b) c = andGuard a (andGuard b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem andGuard_satisfied_iff (a b : GuardState) :
    andGuard a b = .satisfied ↔ a = .satisfied ∧ b = .satisfied := by
  cases a <;> cases b <;> decide

/-- Workflow status only: it cannot be cast as an upstream Hukm. -/
inductive DefaultDecision where
  | pending
  | guardBlocks
  | requiresAuthorization
  | candidatePermitted
  deriving DecidableEq, Repr

/--
A classified, fully covered and guard-satisfied finite evaluation can
propose permission by default for `ada`, or propose it for `ibada` when
there is explicit attested authorization. Unresolved authorization,
unreviewed coverage or unclassified domain does not propose permission.
No case asserts a final taklifi ruling or contractual validity.
-/
def defaultDecision (domain : Option Usul.Domain) (coverage : Coverage)
    (guards : GuardState) (authorization : AuthorizationEvidence) : DefaultDecision :=
  match domain, coverage, guards, authorization with
  | _, _, .blocked, _ => .guardBlocks
  | some .ada, .certified, .satisfied, .absent => .candidatePermitted
  | some .ada, .certified, .satisfied, .attested => .candidatePermitted
  | some .ibada, .certified, .satisfied, .attested => .candidatePermitted
  | some .ibada, .certified, .satisfied, .absent => .requiresAuthorization
  | _, _, _, _ => .pending

theorem incomplete_not_permitted (domain : Option Usul.Domain)
    (guards : GuardState) (authorization : AuthorizationEvidence) :
    defaultDecision domain .incomplete guards authorization ≠ .candidatePermitted := by
  cases domain with
  | none => cases guards <;> cases authorization <;> decide
  | some d => cases d <;> cases guards <;> cases authorization <;> decide

theorem unclassified_not_permitted (coverage : Coverage)
    (guards : GuardState) (authorization : AuthorizationEvidence) :
    defaultDecision none coverage guards authorization ≠ .candidatePermitted := by
  cases coverage <;> cases guards <;> cases authorization <;> decide

theorem worship_requires_explicit_authorization (coverage : Coverage)
    (guards : GuardState) (authorization : AuthorizationEvidence)
    (h : defaultDecision (some .ibada) coverage guards authorization = .candidatePermitted) :
    authorization = .attested := by
  cases coverage <;> cases guards <;> cases authorization <;> simp_all [defaultDecision]

theorem guard_blocker (domain : Option Usul.Domain) (coverage : Coverage)
    (authorization : AuthorizationEvidence) :
    defaultDecision domain coverage .blocked authorization = .guardBlocks := rfl

theorem permit_requires_certified_satisfied_domain
    (domain : Option Usul.Domain) (coverage : Coverage) (guards : GuardState)
    (authorization : AuthorizationEvidence)
    (h : defaultDecision domain coverage guards authorization = .candidatePermitted) :
    coverage = .certified ∧ guards = .satisfied ∧ domain ≠ none := by
  cases domain with
  | none => exact False.elim (unclassified_not_permitted coverage guards authorization h)
  | some d => cases d <;> cases coverage <;> cases guards <;> cases authorization <;>
    simp_all [defaultDecision]

/--
Executable finite-coverage receipt. The two ordered lists on each side are
canonical enumerations supplied by distinct stages. Certification requires a
nonzero schema version, duplicate-free enumerations and literal equality.
This checks finite replay completeness only; it does not establish that the
declared universe is jurisprudentially complete.
-/
structure FiniteCoverageReceipt (Rule Exception : Type) where
  version : Nat
  declaredRules : List Rule
  replayedRules : List Rule
  declaredExceptions : List Exception
  replayedExceptions : List Exception
  deriving DecidableEq, Repr

def FiniteCoverageReceipt.Valid {Rule Exception : Type}
    [DecidableEq Rule] [DecidableEq Exception]
    (receipt : FiniteCoverageReceipt Rule Exception) : Prop :=
  receipt.version ≠ 0 ∧
  receipt.declaredRules.Nodup ∧ receipt.replayedRules.Nodup ∧
  receipt.declaredExceptions.Nodup ∧ receipt.replayedExceptions.Nodup ∧
  receipt.declaredRules = receipt.replayedRules ∧
  receipt.declaredExceptions = receipt.replayedExceptions

instance finiteCoverageValidDecidable {Rule Exception : Type}
    [DecidableEq Rule] [DecidableEq Exception]
    (receipt : FiniteCoverageReceipt Rule Exception) : Decidable receipt.Valid := by
  unfold FiniteCoverageReceipt.Valid
  infer_instance

def verifyCoverage {Rule Exception : Type}
    [DecidableEq Rule] [DecidableEq Exception]
    (receipt : FiniteCoverageReceipt Rule Exception) : Coverage :=
  if receipt.Valid then .certified else .incomplete

theorem verifyCoverage_certified_iff {Rule Exception : Type}
    [DecidableEq Rule] [DecidableEq Exception]
    (receipt : FiniteCoverageReceipt Rule Exception) :
    verifyCoverage receipt = .certified ↔ receipt.Valid := by
  simp [verifyCoverage]

theorem verifyCoverage_incomplete_iff {Rule Exception : Type}
    [DecidableEq Rule] [DecidableEq Exception]
    (receipt : FiniteCoverageReceipt Rule Exception) :
    verifyCoverage receipt = .incomplete ↔ ¬ receipt.Valid := by
  simp [verifyCoverage]

/--
Versioned classification receipt. A usable classification needs a nonzero
schema version, an explicit domain, at least one source reference, and only
well-formed source-reference shapes. Well-formedness is not authentication.
-/
structure ScopeClassificationReceipt where
  version : Nat
  domain : Option Usul.Domain
  sources : List SourceRef
  deriving DecidableEq, Repr

def ScopeClassificationReceipt.Valid (receipt : ScopeClassificationReceipt) : Prop :=
  receipt.version ≠ 0 ∧ receipt.domain ≠ none ∧ receipt.sources ≠ [] ∧
  receipt.sources.all (fun source => decide source.WellFormed) = true

instance scopeClassificationValidDecidable
    (receipt : ScopeClassificationReceipt) : Decidable receipt.Valid := by
  unfold ScopeClassificationReceipt.Valid
  infer_instance

def verifiedDomain (receipt : ScopeClassificationReceipt) : Option Usul.Domain :=
  if receipt.Valid then receipt.domain else none

theorem verifiedDomain_ne_none_iff (receipt : ScopeClassificationReceipt) :
    verifiedDomain receipt ≠ none ↔ receipt.Valid := by
  constructor
  · intro h
    by_cases hv : receipt.Valid
    · exact hv
    · simp [verifiedDomain, hv] at h
  · intro hv
    simpa [verifiedDomain, hv] using hv.2.1

/--
The default workflow consumes computed receipt results rather than free
`Coverage.certified` or an unverified domain. It still yields only a workflow
candidate and cannot authenticate the receipt sources.
-/
def defaultDecisionWithReceipts {Rule Exception : Type}
    [DecidableEq Rule] [DecidableEq Exception]
    (coverage : FiniteCoverageReceipt Rule Exception)
    (scope : ScopeClassificationReceipt)
    (guards : GuardState) (authorization : AuthorizationEvidence) : DefaultDecision :=
  defaultDecision (verifiedDomain scope) (verifyCoverage coverage) guards authorization

theorem receipt_permit_requires_valid {Rule Exception : Type}
    [DecidableEq Rule] [DecidableEq Exception]
    (coverage : FiniteCoverageReceipt Rule Exception)
    (scope : ScopeClassificationReceipt)
    (guards : GuardState) (authorization : AuthorizationEvidence)
    (h : defaultDecisionWithReceipts coverage scope guards authorization =
      .candidatePermitted) :
    coverage.Valid ∧ scope.Valid := by
  have required := permit_requires_certified_satisfied_domain
    (verifiedDomain scope) (verifyCoverage coverage) guards authorization h
  exact ⟨(verifyCoverage_certified_iff coverage).mp required.1,
    (verifiedDomain_ne_none_iff scope).mp required.2.2⟩

/-- Candidate metadata for one externally fixed question, not an admitted ruling. -/
structure Candidate (α : Type) where
  value : α
  source : SourceRef
  status : EvidenceStatus
  deriving DecidableEq, Repr

/-- Keep all inputs, including rejected and unresolved candidates. -/
inductive Outcome (α : Type) where
  | unresolved (inputs : List (Candidate α))
  | selected (value : α) (inputs : List (Candidate α))
  | conflict (inputs : List (Candidate α))
  deriving DecidableEq, Repr

def Outcome.inputs {α : Type} : Outcome α → List (Candidate α)
  | .unresolved xs | .conflict xs | .selected _ xs => xs

def candidateAttested {α : Type} (x : Candidate α) : Bool :=
  decide (x.status = .attested ∧ x.source.WellFormed)

/-- Invalid source shape on even rejected records must remain visible for review. -/
def needsReview {α : Type} (x : Candidate α) : Bool :=
  decide (¬ x.source.WellFormed ∨ x.status = .unreviewed ∨ x.status = .contested)

/--
Compute equality-consensus only over an explicitly pregrouped inquiry.
There is no majority vote or tarjih; unreviewed, contested, malformed
or absent evidence yields unresolved, and disagreement yields conflict.
All inputs are retained. This does not admit or authenticate anything.
-/
def resolveCandidates {α : Type} [DecidableEq α] (xs : List (Candidate α)) : Outcome α :=
  if xs.any needsReview then .unresolved xs
  else match xs.filter candidateAttested with
    | [] => .unresolved xs
    | x :: rest =>
      if rest.all (fun y => decide (y.value = x.value)) then .selected x.value xs
      else .conflict xs

theorem resolve_retains_inputs {α : Type} [DecidableEq α] (xs : List (Candidate α)) :
    (resolveCandidates xs).inputs = xs := by
  unfold resolveCandidates
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

theorem resolution_review_required {α : Type} [DecidableEq α] (xs : List (Candidate α))
    (h : xs.any needsReview = true) : resolveCandidates xs = .unresolved xs := by
  simp [resolveCandidates, h]

theorem resolution_empty {α : Type} [DecidableEq α] :
    resolveCandidates ([] : List (Candidate α)) = .unresolved [] := rfl

/-- Selection requires an eligible witness and agreement of all eligible candidates.
No numeric preference score or input ordering can replace agreement. -/
theorem selected_exact {α : Type} [DecidableEq α] (xs : List (Candidate α))
    (value : α) (inputs : List (Candidate α))
    (h : resolveCandidates xs = .selected value inputs) :
    inputs = xs ∧ xs.any needsReview = false ∧
      (∃ x, x ∈ xs ∧ candidateAttested x = true ∧ x.value = value) ∧
      (∀ x ∈ xs, candidateAttested x = true → x.value = value) := by
  cases hr : xs.any needsReview
  · cases hf : xs.filter candidateAttested with
    | nil => simp [resolveCandidates, hr, hf] at h
    | cons head tail =>
      cases ha : tail.all (fun y => decide (y.value = head.value))
      · simp [resolveCandidates, hr, hf, ha] at h
      · simp [resolveCandidates, hr, hf, ha] at h
        rcases h with ⟨rfl, rfl⟩
        have hm : head ∈ xs.filter candidateAttested := by simp [hf]
        have hp := List.mem_filter.mp hm
        refine ⟨rfl, rfl, ⟨head, hp.1, hp.2, rfl⟩, ?_⟩
        intro x hx hAtt
        have hm' : x ∈ xs.filter candidateAttested := List.mem_filter.mpr ⟨hx, hAtt⟩
        rw [hf] at hm'
        rcases List.mem_cons.mp hm' with eq | ht
        · rw [eq]
        · exact of_decide_eq_true ((List.all_eq_true.mp ha) x ht)
  · simp [resolveCandidates, hr] at h

/-- Two distinct eligible candidate values cannot be silently normalized to a selection. -/
theorem disagreement_not_selected {α : Type} [DecidableEq α] (xs : List (Candidate α))
    (a b : Candidate α) (ha : a ∈ xs) (hb : b ∈ xs)
    (aa : candidateAttested a = true) (ab : candidateAttested b = true)
    (hne : a.value ≠ b.value) (value : α) (inputs : List (Candidate α)) :
    resolveCandidates xs ≠ .selected value inputs := by
  intro h
  have hs := (selected_exact xs value inputs h).2.2.2
  exact hne ((hs a ha aa).trans (hs b hb ab).symm)

/-- Resolve generic equality-consensus only within matching complete upstream keys.
A mismatch is an explicit result, not a juridical conflict. -/
def resolveAt {α : Type} [DecidableEq α] (inquiry : Usul.IDA.Key)
    (rows : List (Usul.IDA.Key × Candidate α)) : Option (Outcome α) :=
  if rows.all (fun row => decide (row.1 = inquiry))
  then some (resolveCandidates (rows.map Prod.snd))
  else none

theorem resolveAt_mismatch {α : Type} [DecidableEq α] (inquiry : Usul.IDA.Key)
    (rows : List (Usul.IDA.Key × Candidate α))
    (h : rows.all (fun row => decide (row.1 = inquiry)) = false) :
    resolveAt inquiry rows = none := by
  simp [resolveAt, h]

/-- Keep the established ruling-set intersection and key checking unchanged. -/
abbrev combine := Usul.IDA.combine

theorem no_ruling_not_mubah :
    Usul.IDA.Input.noRuling ≠ .known (Usul.IDA.Constraint.singleton .mubah) :=
  Usul.IDA.unknown_ne_mubah

end Hanbali
