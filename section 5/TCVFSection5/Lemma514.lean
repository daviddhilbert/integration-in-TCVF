module

public import TCVFSection5.Lemma514Heads
public import TCVFSection5.Lemma514Preparation

/-!
# Lemma 5.14: proper standard contractions exist

A proper invariant pair `(A, ω)` admits a proper standard contraction of its form graph, with the
given head start, in every order.
-/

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
attribute [local instance] Preorder.topology

variable {n m k : ℕ}

private theorem properInvariant_permuteVF (A : Fam n k) (h : IsProperInvariant O A.carrier)
    (σ : Equiv.Perm (Fin n)) : IsProperInvariant O (A.permuteVF σ).carrier := by
  let q (p : Pt n A.tags) := (p.1 ∘ σ.symm, p.2)
  refine ⟨?_, isDoublyBoundedRV_mono h.doublyBounded ?_, ?_⟩
  · obtain ⟨γ, hγ, hb⟩ := (isBoundedVF_iff _).mp h.bounded
    refine (isBoundedVF_iff _).mpr ⟨γ, hγ, ?_⟩
    rintro _ ⟨p, hp, rfl⟩ i
    have hi := hb _ ⟨q p, hp, rfl⟩ (σ i)
    change O.valuation (p.1 (σ.symm (σ i))) ≤ γ at hi
    simpa only [Equiv.symm_apply_apply] using hi
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨q p, hp, rfl⟩
  · obtain ⟨γ, hγ, hrad⟩ := h.radius
    exact ⟨γ, hγ, fun t => isInvariant_iff.mpr fun a b hab =>
      (isInvariant_iff.mp (hrad t)) _ _ (fun i => hab (σ.symm i))⟩

private theorem exists_properContractionRun
    (head : ∀ {n k} (A : Fam (n + 1) k), IsProperInvariant O A.carrier →
      ∃ (B : Fam n (k + 1)) (f : Pt (n + 1) A.tags → Pt (n + 1) B.tags),
        Nonempty (ProperContractionHead A B f))
    (A : Fam n k) (hA : IsProperInvariant O A.carrier) :
    ∃ (B : Fam 0 (k + n)) (f : Pt n A.tags → Pt n B.tags), ContractionRun .proper A B f := by
  have anyLength {n k : ℕ} (A : Fam n k) (hA : IsProperInvariant O A.carrier) :
      ∃ (d : ℕ) (B : Fam 0 d) (f : Pt n A.tags → Pt n B.tags), ContractionRun .proper A B f := by
    induction n generalizing k with
    | zero => exact ⟨k, A, id, .done A⟩
    | succ n ih =>
      obtain ⟨B, f, ⟨H⟩⟩ := head A hA
      obtain ⟨d, C, g, tail⟩ := ih B H.targetProper
      exact ⟨d, C, consLift f g, .next (.proper H) tail⟩
  obtain ⟨d, B, f, run⟩ := anyLength A hA
  have hd := run.selected_count
  subst d
  exact ⟨B, f, run⟩

namespace ContractionPair

variable (A : ContractionPair S n m k)

/-- Lemma 5.14. A proper invariant pair admits a proper standard contraction of its
form graph with the given head start, in every order. -/
theorem lemma_5_14 {F : OrderedFieldTerms L} (Icov : CovarianceInputs (L := L) O P F)
    (Pin : PreparationInputs S) (pts : BaseVFPoints S)
    (hp : IsProperInvariantPair (L := L) (P := P) A.carrier A.form) (order : Equiv.Perm (Fin n)) :
    Nonempty (StandardContraction .proper A.graphFamily order) := by
  cases n with
  | zero =>
    exact ⟨{
      headStart := A.graphFamily_headStart
      properDomain := fun _ => hp.isProperInvariant_formGraph Icov
      terminal := A.graphFamily.permuteVF order
      lift := id
      run := .done _
      arity := m + 1
      tags := Equiv.refl _
    }⟩
  | succ n =>
    have hA := hp.isProperInvariant_formGraph Icov
    obtain ⟨B, f, run⟩ := exists_properContractionRun
      (fun A hA => exists_properContractionHead Icov Pin pts A hA)
      (A.graphFamily.permuteVF order) (properInvariant_permuteVF _ hA order)
    let _ := B.finiteTags
    obtain ⟨r, ⟨e⟩⟩ := Finite.exists_equiv_fin B.tags
    exact ⟨{
      headStart := A.graphFamily_headStart
      properDomain := fun _ => hA
      terminal := B
      lift := f
      run := run
      arity := r
      tags := e.symm
    }⟩

end ContractionPair

end IntegrationTCVF.Section5
