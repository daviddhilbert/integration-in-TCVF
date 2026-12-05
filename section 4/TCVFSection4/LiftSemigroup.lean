module

public import TCVFSection4.FormGraph
import TCVFSection3.LevelPlusGraded
public import Section5.LiftClassHom

/-!
# Corollary 4.28 · The lifting map on Grothendieck semigroups

* `MuVFObject.exists_isomorphic_lift`: every object of `μVF[k]` is isomorphic to the lift of an
  object of `μRV[k]` (Lemma 4.18 with one piece).
* `MuRVObject.lift_restrict_isomorphic`, `MuRVObject.lpcls_lift_split`: the lift of a restriction
  is the restriction of the lift, so the classes of lifts add up over cuts.
* `exists_liftLevel_of_iso`: given that isomorphic objects have lifts with the same class, the
  lifting map induces a surjective homomorphism `K₊ μRV[k] → K₊ μVF[k]`.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section4

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3 FirstOrder
  FirstOrder.Language Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

attribute [local instance] Preorder.topology

/-- An additive map into a degree-wise Grothendieck semigroup is surjective when every class of an
object is in its image. -/
theorem levelPlus_surjective {C D : GradedScissors.{u}} {k : ℕ}
    (f : C.LevelPlus k →+ D.LevelPlus k) (h : ∀ B : D.Obj k, ∃ x, f x = D.lpcls B) :
    Function.Surjective f := by
  apply AddMonoidHom.mrange_eq_top.mp
  apply top_le_iff.mp
  rw [← GradedScissors.LevelPlus.closure_lpcls (C := D) k]
  exact AddSubmonoid.closure_le.mpr (Set.range_subset_iff.mpr h)

/-- **Every object of `μVF[k]` is isomorphic to the lift of an object of `μRV[k]`** (Lemma 4.18
with the single piece `A`). -/
theorem MuVFObject.exists_isomorphic_lift {S : SortedSubstructure M₀} {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := K) F) (Idim : MuVFInputs S)
    (Pin : PreparationInputs (L := L) (P := P) S) {k : ℕ} (𝒜 : MuVFObject M₀ S k) :
    ∃ U : MuRVObject M₀ S k, 𝒜.Isomorphic (MuRVObject.lift U) := by
  obtain ⟨_, _, _, -, -, -, h⟩ := MuVFObject.exists_lift_pieces hF Idim Pin 𝒜 (ι := Unit)
    (fun _ => 𝒜.carrier) (fun _ => 𝒜.definable) (fun _ => subset_rfl)
  obtain ⟨U, Φ, -⟩ := h ()
  exact ⟨U, ⟨MuVFObject.Hom.comp Idim (MuVFObject.Hom.refl Idim 𝒜) Φ⟩⟩

/-! ### Lifts of restrictions -/

/-- The points of the lift of `U` above a definable set `A` of `RV`-points. -/
abbrev liftAbove {S : SortedSubstructure M₀} {k : ℕ} (U : MuRVObject M₀ S k)
    (A : Set (Fin U.arity → RV0 O)) :
    Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin (MuRVObject.lift U).rvArity))) :=
  {x | x ∈ (MuRVObject.lift U).carrier ∧ (x .rv : Fin U.arity → RV0 O) ∈ A}

theorem sortedDefinableOver_liftAbove {S : SortedSubstructure M₀} {k : ℕ} (U : MuRVObject M₀ S k)
    {A : Set (Fin U.arity → RV0 O)} (hA : isRVSet M₀ S A) :
    SortedDefinableOver M₀ S.carrier (liftAbove U A) := by
  have h := ((MixedPred.of_set (MuRVObject.lift U).definable).and
    (mixedPred_of_isRVSet (I := Fin k) hA id)).to_set
  have e : liftAbove U A = {x | mixedPoint (x .vf) (x .rv) ∈ (MuRVObject.lift U).carrier ∧
      x .rv ∘ id ∈ A} := by
    ext x
    exact and_congr (by rw [mixedPoint_eta]) Iff.rfl
  rw [e]
  exact h

/-- The formed lift carrier restricts by the underlying object's tag cut. -/
theorem liftAbove_eq_restrictTags_carrier {S : SortedSubstructure M₀} {k : ℕ}
    (U : RVObject M₀ S k) {A : Set (Fin U.arity → RV0 O)} (hA : isRVSet M₀ S A)
    (hAU : A ⊆ U.carrier) :
    Section4.liftAbove (RVObject.withUnitForm U) A =
      ObjectLift.carrier (ObjectLift.restrictTags U hAU hA) :=
  (GeneralizedEuler.Section5.lift_restrictTags_carrier U hAU hA).symm

/-- The forms on the two lift carriers agree when both evaluate the form at the same tag. -/
theorem liftAbove_form_heq {S : SortedSubstructure M₀} {k : ℕ}
    (U : RVObject M₀ S k) {A : Set (Fin U.arity → RV0 O)} (hA : isRVSet M₀ S A)
    (hAU : A ⊆ U.carrier) {W : Type*} (ω : U.carrier → W) :
    HEq (fun x : Section4.liftAbove (RVObject.withUnitForm U) A =>
        ω (ObjectLift.tag U ⟨x.val, x.property.1⟩))
      (fun y : ObjectLift.carrier (ObjectLift.restrictTags U hAU hA) =>
        ω ⟨_, hAU (ObjectLift.tag _ y).property⟩) := by
  have hc := Section4.liftAbove_eq_restrictTags_carrier U hA hAU
  refine Function.hfunext (congrArg (fun D : Set _ => ↥D) hc) fun x y hxy => ?_
  have hval := (Subtype.heq_iff_coe_eq (fun z => Iff.of_eq (congrArg (z ∈ ·) hc))).mp hxy
  exact heq_of_eq (congrArg ω (Subtype.ext
    ((ObjectLift.tag_val U ⟨x.val, x.property.1⟩).trans
      ((congrArg (fun z => z .rv) hval).trans (ObjectLift.tag_val _ y).symm))))

/-- Restricting a lift to a set of tags gives the lift of the restricted object. -/
theorem MuRVObject.restrict_lift_eq {S : SortedSubstructure M₀} {k : ℕ}
    (U : MuRVObject M₀ S k) {A : Set (Fin U.arity → RV0 O)} (hA : isRVSet M₀ S A)
    (hAU : A ⊆ U.carrier) :
    Section4.MuVFObject.restrict (Section4.MuRVObject.lift U) (Section4.liftAbove U A)
      (Section4.sortedDefinableOver_liftAbove U hA) (fun _ hx => hx.1) =
        Section4.MuRVObject.lift (U.restrict A hA hAU) := by
  unfold Section4.MuVFObject.restrict IntegrationTCVF.Section3.MuVFObject.restrict
    Section4.MuRVObject.lift
  exact (MuVFObject.mk.injEq ..).mpr
    ⟨rfl, heq_of_eq (Section4.liftAbove_eq_restrictTags_carrier U.toRVObject hA hAU),
      Section4.liftAbove_form_heq U.toRVObject hA hAU U.form⟩

/-- Disjoint cuts of the tag set give disjoint cuts covering the lift. -/
theorem liftAbove_cut {S : SortedSubstructure M₀} {k : ℕ} (U : MuRVObject M₀ S k)
    {A B : Set (Fin U.arity → RV0 O)} (hdisj : Disjoint A B) (hunion : A ∪ B = U.carrier) :
    Disjoint (Section4.liftAbove U A) (Section4.liftAbove U B) ∧
      Section4.liftAbove U A ∪ Section4.liftAbove U B = (Section4.MuRVObject.lift U).carrier := by
  refine ⟨Set.disjoint_left.mpr fun x hxA hxB => Set.disjoint_left.mp hdisj hxA.2 hxB.2, ?_⟩
  ext x
  refine ⟨fun hx => hx.elim (fun h => h.1) (fun h => h.1), fun hx => ?_⟩
  have hxU := ((Section4.MuRVObject.mem_lift_iff U x).mp hx).1
  rw [← hunion] at hxU
  exact hxU.elim (fun h => Or.inl ⟨hx, h⟩) (fun h => Or.inr ⟨hx, h⟩)

/-- **The lift of a restriction is the restriction of the lift** to the points above the
restricted set, as objects of `μVF[k]` up to isomorphism (the identity). -/
theorem MuRVObject.lift_restrict_isomorphic {S : SortedSubstructure M₀} (Idim : MuVFInputs S)
    {k : ℕ} (U : MuRVObject M₀ S k) (A : Set (Fin U.arity → RV0 O)) (hA : isRVSet M₀ S A)
    (hAU : A ⊆ U.carrier) :
    (MuRVObject.lift (U.restrict A hA hAU)).Isomorphic
      (MuVFObject.restrict (MuRVObject.lift U) (liftAbove U A)
        (sortedDefinableOver_liftAbove U hA) fun _ hx => hx.1) := by
  rw [Section4.MuRVObject.restrict_lift_eq U hA hAU]
  exact ⟨MuVFObject.Hom.refl Idim _⟩

/-! ### The lifting map on `K₊ μRV[k]` -/

/-- The lift of an empty object is empty. -/
theorem MuRVObject.lift_carrier_eq_empty {S : SortedSubstructure M₀} {k : ℕ}
    (U : MuRVObject M₀ S k) (h : U.carrier = ∅) : (MuRVObject.lift U).carrier = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun x hx => by
    obtain ⟨hx', -⟩ := (MuRVObject.mem_lift_iff U x).mp hx
    rw [h] at hx'
    exact hx'

/-- **`μL` is additive on cuts**: the class of the lift of `U` is the sum of the classes of the
lifts of its restrictions to a definable set `A` and to its complement. -/
theorem MuRVObject.lpcls_lift_split {S : SortedSubstructure M₀} (Idim : MuVFInputs S) {k : ℕ}
    (U : MuRVObject M₀ S k) {A B : Set (Fin U.arity → RV0 O)} (hA : isRVSet M₀ S A)
    (hB : isRVSet M₀ S B) (hAU : A ⊆ U.carrier) (hBU : B ⊆ U.carrier) (hdisj : Disjoint A B)
    (hunion : A ∪ B = U.carrier) :
    (muVFLevels O L P S).lpcls (MuRVObject.lift U) =
      (muVFLevels O L P S).lpcls (MuRVObject.lift (U.restrict A hA hAU)) +
        (muVFLevels O L P S).lpcls (MuRVObject.lift (U.restrict B hB hBU)) := by
  obtain ⟨hdisj', hcov⟩ := Section4.liftAbove_cut U hdisj hunion
  exact GradedScissors.lpcls_eq_add ⟨Section4.liftAbove U A, Section4.liftAbove U B,
    Section4.sortedDefinableOver_liftAbove U hA, Section4.sortedDefinableOver_liftAbove U hB,
    fun _ hx => hx.1, fun _ hx => hx.1, hdisj', hcov,
    (Section4.MuRVObject.lift_restrict_isomorphic Idim U A hA hAU).map (MuVFObject.Hom.symm Idim),
    (Section4.MuRVObject.lift_restrict_isomorphic Idim U B hB hBU).map (MuVFObject.Hom.symm Idim)⟩

/-- **Corollary 4.28** (first half), given that isomorphic objects of `μRV[k]` have lifts with the
same class: the lifting map induces a homomorphism of Grothendieck semigroups
`K₊ μRV[k] → K₊ μVF[k]`, `[U] ↦ [μL U]`, and it is surjective. -/
theorem exists_liftLevel_of_iso {S : SortedSubstructure M₀} {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := K) F) (Idim : MuVFInputs S)
    (Pin : PreparationInputs (L := L) (P := P) S) {k : ℕ}
    (hlift : ∀ U V : MuRVObject M₀ S k, U.Isomorphic V →
      (muVFLevels O L P S).lpcls (MuRVObject.lift U) =
        (muVFLevels O L P S).lpcls (MuRVObject.lift V)) :
    ∃ φ : (muRV M₀ S).LevelPlus k →+ (muVFLevels O L P S).LevelPlus k,
      (∀ U, φ ((muRV M₀ S).lpcls U) = (muVFLevels O L P S).lpcls (MuRVObject.lift U)) ∧
      Function.Surjective φ := by
  refine ⟨GradedScissors.LevelPlus.lift (fun U => (muVFLevels O L P S).lpcls (MuRVObject.lift U))
      hlift (fun U V W h => ?_) (fun U h => GradedScissors.lpcls_eq_zero
        (C := muVFLevels O L P S) (MuRVObject.lift_carrier_eq_empty U h)),
    GradedScissors.LevelPlus.lift_lpcls (C := muRV M₀ S) _ _ _ _,
    levelPlus_surjective _ fun 𝒜 => ?_⟩
  · obtain ⟨A, B, hA, hB, hAU, hBU, hdisj, hunion, hV, hW⟩ := h
    rw [MuRVObject.lpcls_lift_split Idim U hA hB hAU hBU hdisj hunion, hlift _ _ hV, hlift _ _ hW]
  · obtain ⟨U, hU⟩ := MuVFObject.exists_isomorphic_lift hF Idim Pin 𝒜
    exact ⟨(muRV M₀ S).lpcls U, (GradedScissors.LevelPlus.lift_lpcls (C := muRV M₀ S) _ _ _ _
      U).trans (GradedScissors.lpcls_eq_of_iso hU).symm⟩

end IntegrationTCVF.Section4
