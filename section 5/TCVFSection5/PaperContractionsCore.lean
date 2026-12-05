module

public import TCVFSection5.StandardContractions

/-! Pseudo standard contractions with a certificate on each actual head lift. -/

public section

noncomputable section

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Fam" => RetainedFieldFamily M₀ S
local notation "Pt" => fun (n : ℕ) (I : Type) => PreparationPoint O (Fin n) I

variable {n k d : ℕ}

/-- A tagged head whose lift on each unary fiber is a pseudo special covariant bijection
over the base with the tail coordinates named. -/
structure PseudoContractionHead (A : Fam (n + 1) k) where
  toTagged : TaggedHeadContractionData A
  srcArity : ℕ
  dstArity : ℕ
  src : Fin srcArity ≃ A.tags
  dst : Fin dstArity ≃ toTagged.target.tags
  special : ∀ a : Fin n → K,
    IsSpecialCovariant
      (SortedStructure.termGenerated M₀ (centerAssignment O hO.out P S a))
      .pseudo (headFiber (numberedFamily A src) a) (fun p =>
        let q := numberedMap src dst toTagged.liftPoint (Fin.cons (p.1 0) a, p.2)
        (fun _ => q.1 0, q.2))

/-- A certified pseudo run, indexed by its source, terminal family, and composite. -/
inductive PaperContractionRun : {n k d : ℕ} → (A : Fam n k) → (B : Fam 0 d) →
    (Pt n A.tags → Pt n B.tags) → Prop
  | done {k : ℕ} (A : Fam 0 k) : PaperContractionRun A A id
  | next {n k d : ℕ} {A : Fam (n + 1) k} {C : Fam 0 d}
      (head : PseudoContractionHead A) {g : Pt n head.toTagged.target.tags → Pt n C.tags}
      (tail : PaperContractionRun head.toTagged.target C g) :
      PaperContractionRun A C (consLift head.toTagged.liftPoint g)

namespace PaperContractionRun

/-- Erase each certificate, preserving the actual composite. -/
theorem toRun {A : Fam n k} {B : Fam 0 d} {f} (h : PaperContractionRun A B f) :
    ContractionRun .pseudo A B f := by
  induction h with
  | done A => exact .done A
  | next H _ ih => exact .next (.pseudo H.toTagged) ih

/-- Forget the certificates and composite to obtain a first-paper run. -/
theorem toTaggedRun {A : Fam n k} {B : Fam 0 d} {f} (h : PaperContractionRun A B f) :
    TaggedHeadContractionRun A B := by
  induction h with
  | done A => exact .done A
  | next H _ ih => exact .next H.toTagged ih

end PaperContractionRun

/-- A pseudo standard contraction satisfying Definition 5.13's head condition. -/
structure StandardContraction.IsPaper {A : Fam n k} {σ : Equiv.Perm (Fin n)}
    (C : StandardContraction .pseudo A σ) : Prop where
  run : PaperContractionRun (A.permuteVF σ) C.terminal C.lift

/-- A pseudo standard contraction together with its head certificates. -/
abbrev PaperStandardContraction (A : Fam n k) (σ : Equiv.Perm (Fin n)) :=
  {C : StandardContraction .pseudo A σ // C.IsPaper}

namespace PaperStandardContraction

/-- Forget the head certificates. The terminal family, numbering and lift are retained. -/
@[expose] def toStandardContraction {A : Fam n k} {σ : Equiv.Perm (Fin n)}
    (C : PaperStandardContraction A σ) : StandardContraction .pseudo A σ := C.val

/-- Build the numbered standard contraction directly from a certified run. -/
@[expose] def ofRun {A : Fam n k} {σ : Equiv.Perm (Fin n)} {B : Fam 0 (k + n)} {f}
    (start : IsRVHeadStart A) (run : PaperContractionRun (A.permuteVF σ) B f) :
    PaperStandardContraction A σ :=
  ⟨{
    headStart := start
    properDomain := fun h => nomatch h
    terminal := B
    lift := f
    run := run.toRun
    arity := Nat.card B.tags
    tags := (@Finite.equivFin B.tags B.finiteTags).symm }, ⟨run⟩⟩

end PaperStandardContraction

end IntegrationTCVF.Section5
