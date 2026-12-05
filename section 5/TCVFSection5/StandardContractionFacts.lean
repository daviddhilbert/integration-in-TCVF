module

public import TCVFSection5.ContractionComparison
public import TCVFSection5.BlowupCongruence
public import TCVFSection5.KernelGenerators
public import TCVFSection5.Lemma516FinalGluing
import TCVFSection5.Corollary517FibersAndSlices
import TCVFSection4.LiftRegularLocus
import all TCVFSection5.BlowupCongruence
import all TCVFSection5.KernelGenerators

/-!
# Dimension and boundedness of standard contractions and blowups
-/

public section

noncomputable section

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section3 IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

attribute [local instance] Preorder.topology

private theorem not_vfDimLT_lift_of_nonempty (I : MuVFInputs S) {d : ℕ}
    (U : MuRVObject M₀ S d) (hU : U.carrier.Nonempty) :
    ¬ VFDimLT (MuRVObject.lift U).carrier d := by
  intro h
  obtain ⟨t, ht⟩ := hU
  let a : U.carrier := ⟨t, ht⟩
  let V := {b : Fin d → K | rv O ∘ b = U.label a}
  obtain ⟨c, hc, hsmall⟩ := exists_small_of_vfRegularity I.reg
  have hOpen : IsOpen V := (isClopen_rv_tuple_fiber hc hsmall (U.nonzero a)).2
  choose b hb using fun i => rv_surjective O (U.label a i)
  have hbV : b ∈ V := funext hb
  have hsub : V ⊆ sortedFiber (mixedTuple '' (MuRVObject.lift U).carrier) t := by
    intro x hx
    exact ⟨mixedPoint x t, (MuRVObject.mem_lift_iff U _).mpr ⟨ht, hx.symm⟩, rfl⟩
  have hInt := IntegrationTCVF.Section3.interior_fiber_eq_empty_of_vfDimLT h t
  exact Set.not_nonempty_iff_eq_empty.mpr hInt
    ⟨b, interior_mono hsub (hOpen.interior_eq.symm ▸ hbV)⟩

private theorem ContractionPair.measured_nonempty_iff_not_vfDimLT_sharp
    {n m k : ℕ} (A : ContractionPair S n m k) {kind : SpecialKind} {σ : Equiv.Perm (Fin n)}
    (C : StandardContraction kind A.graphFamily σ) (I : MuVFInputs S) :
    (A.measured C).carrier.Nonempty ↔ ¬ VFDimLT A.sharp.carrier (n + k) := by
  obtain ⟨F, hRange, _⟩ := A.lift_hom C I
  let f := F.toEssential
  change f.range = (MuRVObject.lift (A.measured C)).carrier at hRange
  constructor
  · intro hC hA
    have h := I.toVFDimensionInputs.vfDimLT_of_equivalent f.range_definable f.domain_definable
      ⟨f.symm.equiv, f.symm.definable⟩ (hA.mono f.domain_subset)
    exact not_vfDimLT_lift_of_nonempty I (A.measured C) hC (hRange ▸ h)
  · intro hA
    by_contra hC
    have hDom : f.domain = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro x hx
      let y := f.equiv ⟨x, hx⟩
      exact hC ⟨_, (ObjectLift.tag (A.measured C).toRVObject
        ⟨y.val, f.range_subset y.property⟩).property⟩
    have h := f.domain_small
    rw [hDom, Set.sdiff_empty] at h
    exact hA h

private theorem ContractionPair.sharp_small_iff_projection_empty
    {n m k : ℕ} (A : ContractionPair S n m k) (I : MuVFInputs S) :
    VFDimLT A.sharp.carrier (n + k) ↔ interior (Prod.fst '' A.carrier) = ∅ := by
  let G := toSorted A.graphFamily.carrier
  have hDef : SortedDefinableOver M₀ S.carrier G := A.graph
  have hProj : {a : Fin n → K | ∃ t : Fin (m + 1) → RV0 O, mixedPoint a t ∈ G} =
      Prod.fst '' A.carrier := by
    ext a
    constructor
    · rintro ⟨t, ht⟩
      change (a, t) ∈ formGraph A.form '' A.carrier at ht
      obtain ⟨p, hp, he⟩ := ht
      exact ⟨p, hp, congrArg Prod.fst he⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(formGraph A.form p).2, p, hp, rfl⟩
  obtain ⟨c, hc, hsmall⟩ := exists_small_of_vfRegularity I.reg
  have hFib (t : Fin (m + 1) → RV0 O) :
      (interior (sortedFiber (mixedTuple '' A.sharp.carrier) t)).Nonempty ↔
      (interior (sortedFiber (mixedTuple '' G) t)).Nonempty := by
    let e := Fin.appendHomeomorph (X := K) n k
    let V := {b : Fin k → K | rv O ∘ b = t ∘ A.graphFamily.select}
    let W : Set (Fin (n + k) → K) := sortedFiber (mixedTuple '' A.sharp.carrier) t
    change (interior W).Nonempty ↔ (interior (sortedFiber (mixedTuple '' G) t)).Nonempty
    have hV : e ⁻¹' W = sortedFiber (mixedTuple '' G) t ×ˢ V := by
      ext p
      change (e p, t) ∈ mixedTuple '' A.sharp.carrier ↔
        (p.1, t) ∈ mixedTuple '' G ∧ rv O ∘ p.2 = t ∘ A.graphFamily.select
      refine (IntegrationTCVF.Section4.mem_mixedTuple_image_iff (D := A.sharp.carrier) (e p) t).trans ?_
      rw [IntegrationTCVF.Section4.mem_mixedTuple_image_iff (D := G)]
      change ((Fin.append p.1 p.2 ∘ Fin.castAdd k, t) ∈ A.graphFamily.carrier ∧
        rv O ∘ Fin.append p.1 p.2 ∘ Fin.natAdd n = t ∘ A.graphFamily.select) ↔
        (p.1, t) ∈ A.graphFamily.carrier ∧ rv O ∘ p.2 = t ∘ A.graphFamily.select
      simp only [Function.comp_def, Fin.append_left, Fin.append_right]
    have hPre : (e ⁻¹' interior W).Nonempty ↔ (interior W).Nonempty := by
      exact ⟨fun ⟨p, hp⟩ => ⟨e p, hp⟩, fun ⟨x, hx⟩ => ⟨e.symm x, by simpa using hx⟩⟩
    rw [← hPre, e.preimage_interior, hV, interior_prod_eq, Set.prod_nonempty_iff]
    refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
    obtain ⟨a, ha⟩ := h
    have ha' : a ∈ sortedFiber (mixedTuple '' G) t := interior_subset ha
    have ht : (a, t) ∈ A.graphFamily.carrier :=
      (IntegrationTCVF.Section4.mem_mixedTuple_image_iff (D := G) a t).mp ha'
    have hOpen : IsOpen V := (isClopen_rv_tuple_fiber hc hsmall
      (A.graphFamily_headStart.2 (a, t) ht)).2
    rw [hOpen.interior_eq]
    choose b hb using fun i => rv_surjective O (t (A.graphFamily.select i))
    exact ⟨b, funext hb⟩
  constructor
  · intro hA
    have hG : VFDimLT G n := by
      apply vfDimLT_of_interior_fiber
      intro t
      rw [← Set.not_nonempty_iff_eq_empty, ← hFib t,
        IntegrationTCVF.Section3.interior_fiber_eq_empty_of_vfDimLT hA t]
      simp
    rw [← hProj]
    exact corollary517_interior_fieldProjection I.toVFDimensionInputs hDef hG
  · intro hP
    apply vfDimLT_of_interior_fiber
    intro t
    rw [← Set.not_nonempty_iff_eq_empty, hFib t]
    have hsub : sortedFiber (mixedTuple '' G) t ⊆ Prod.fst '' A.carrier := by
      rw [← hProj]
      intro a ha
      exact ⟨t, (IntegrationTCVF.Section4.mem_mixedTuple_image_iff a t).mp ha⟩
    exact Set.not_nonempty_iff_eq_empty.mpr
      (Set.eq_empty_of_subset_empty (hP ▸ interior_mono hsub))

/-- The top-degree measured component is nonempty exactly when the source has full field
dimension. Dimension takes the value `⊥` on an empty source. -/
theorem ContractionPair.measured_nonempty_iff {n m k : ℕ} (A : ContractionPair S n m k)
    {kind : SpecialKind} {σ : Equiv.Perm (Fin n)} (C : StandardContraction kind A.graphFamily σ)
    (I : MuVFInputs S) :
    (A.measured C).carrier.Nonempty ↔
      projectionDimensionWithBot (Prod.fst '' A.carrier) = (n : WithBot ℕ) := by
  classical
  have hDim : projectionDimensionWithBot (Prod.fst '' A.carrier) = (n : WithBot ℕ) ↔
      HasInteriorProjection (k := n) (Prod.fst '' A.carrier) ∧
        projectionDimension (Prod.fst '' A.carrier) ≤ n := projectionDimensionWithBot_eq_coe_iff
  rw [A.measured_nonempty_iff_not_vfDimLT_sharp C I, A.sharp_small_iff_projection_empty I,
    ← Set.not_nonempty_iff_eq_empty, not_not, hDim, has_full_projection_iff]
  refine ⟨fun h => ⟨h, projectionDimension_le_iff.mpr ?_⟩, And.left⟩
  intro j _ hj
  exact (Nat.not_lt_of_ge (Nat.le_of_lt_succ j.isLt) hj).elim

/-- The inclusion of doubly bounded objects induces an injection on the degreewise class semigroup. -/
theorem dbToLevel_injective (I : RVAlgebraInputs S) (k : ℕ) :
    Function.Injective (dbToLevel (S := S) k) := by
  intro x y h
  obtain ⟨U, rfl⟩ := dbClass_surjective I k x
  obtain ⟨V, rfl⟩ := dbClass_surjective I k y
  rw [dbToLevel_lpcls, dbToLevel_lpcls] at h
  exact (muRVdb_lpcls_eq_iff I).2 ((muRV_lpcls_eq_iff I).1 h)

/-- If deleting a label coordinate leaves finite fibers, the RV dimension is below the degree. -/
theorem finiteDelete_rvDim_lt (I : RVAlgebraInputs S) {d : ℕ}
    (U : MuRVObject M₀ S (d + 1)) (j : Fin (d + 1)) (hj : FiniteDelete U j) :
    RVDimLT O U.carrier (d + 1) :=
  finiteDelete_small I U j hj

/-- An annular aperture on a doubly bounded object has a positive uniform lower value bound. -/
theorem Aperture.annular_lower_bound (I : ContractionComparisonInputs S)
    {k : ℕ} {U : MuRVObject M₀ S k} (hU : U.IsDoublyBounded) (t : Aperture U) (ht : t.IsAnnular) :
    ∃ γ : O.ValueGroup, γ ≠ 0 ∧ ∀ x, γ ≤ unsignedValue O (t.point x) :=
  Aperture.annular_lower_bound516 I hU t ht

end IntegrationTCVF.Section5
