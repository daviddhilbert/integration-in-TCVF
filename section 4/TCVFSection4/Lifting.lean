module

public import TCVFSection4.SpecialMorphisms
public import TCVFSection3.DoublyBoundedRV
public import TCVFSection3.LevelSemigroups
public import TCVFSection3.VFSemirings
public import Section5.LiftFieldObjects
public import Section5.FieldClassPartitions

/-!
# Definition 4.16 · Lifting maps

The lift `μL(U, ω) = (L U, L ω)` of an object `(U, f, ω)` of `μRV[k]` (`MuRVObject.lift`): its set
of points is the first paper's lift `L U = ⋃ f(u)^♯ × u` (`ObjectLift.carrier`, with the first
paper's `liftFieldObject` for the dimension and the finite fibers), and `L ω` is `ω` read at the
`RV`-coordinates.

The Grothendieck semigroups `K₊ μVF[k]` are those of Section 3's degree-wise presentations
(`GradedScissors.LevelPlus`) for the presentation `muVFLevels`: objects of `μVF[k]`, their
isomorphisms, empty objects and cuts into two definable parts (`MuVFObject.restrict`).

The note after Definition 4.16: for an object with doubly bounded labels and doubly bounded
coordinates, `L U` is proper invariant and doubly bounded (`MuRVObject.isProperInvariant_lift`).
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

/-! ### Relations with one `RV`-value -/

/-- A relation between the points `(a, t)` of `VF^k × RV^m` and `RV`-tuples, given by a definable
relation between the coordinates. -/
theorem definableRelation_rv_of_mixedPred {S : SortedSubstructure M₀} {k m : ℕ} {J : Type}
    {Q : (Fin k → K) → (Fin m → RV0 O) → (J → RV0 O) → Prop}
    (h : MixedPred (O := O) (J := L) (P := P) S (I := Fin k) (R := Fin m ⊕ J)
      (fun v t => Q v (t ∘ Sum.inl) (t ∘ Sum.inr))) :
    DefinableRelation M₀ S.carrier
      (fun (a : SortedAssignment (CanonicalSort O) (MixedVariables k (Fin m)))
        (b : SortedAssignment (CanonicalSort O) (RVVariables J)) => Q (a .vf) (a .rv) (b .rv)) := by
  let ρ : ∀ s, VRVars (Fin k) (Fin m ⊕ J) s →
      SumVariables (MixedVariables k (Fin m)) (RVVariables J) s
    | .vf => Sum.inl
    | .rv => id
  exact SortedDefinableOver.pullback_relabel h ρ

/-- A relation between the points `(a, t)` of `VF^k × RV^m` and one `RV`-value, given by a
definable relation between the coordinates. -/
theorem definableRelation_of_mixedPred_rv {S : SortedSubstructure M₀} {k m : ℕ}
    {Q : (Fin k → K) → (Fin m → RV0 O) → RV0 O → Prop}
    (h : MixedPred (O := O) (J := L) (P := P) S (I := Fin k) (R := Fin m ⊕ Fin 1)
      (fun v t => Q v (t ∘ Sum.inl) (t (Sum.inr 0)))) :
    DefinableRelation M₀ S.carrier
      (fun (a : SortedAssignment (CanonicalSort O) (MixedVariables k (Fin m)))
        (b : SortedAssignment (CanonicalSort O) (RVVariables (Fin 1))) =>
          Q (a .vf) (a .rv) (b .rv 0)) :=
  Section4.definableRelation_rv_of_mixedPred (Q := fun v t s => Q v t (s 0)) h

/-- Conversely, such a definable relation gives a definable relation between the coordinates. -/
theorem mixedPred_of_definableRelation_rv {S : SortedSubstructure M₀} {k m : ℕ} {J : Type}
    {Rel : SortedAssignment (CanonicalSort O) (MixedVariables k (Fin m)) →
      SortedAssignment (CanonicalSort O) (RVVariables J) → Prop}
    (h : DefinableRelation M₀ S.carrier Rel) :
    MixedPred (O := O) (J := L) (P := P) S (I := Fin k) (R := Fin m ⊕ J)
      (fun v t => Rel (mixedPoint v (t ∘ Sum.inl)) (fun s => match s with
        | .vf => PEmpty.elim
        | .rv => t ∘ Sum.inr)) := by
  let ρ : ∀ s, SumVariables (MixedVariables k (Fin m)) (RVVariables J) s →
      VRVars (Fin k) (Fin m ⊕ J) s
    | .vf => Sum.elim id PEmpty.elim
    | .rv => id
  have h' := SortedDefinableOver.pullback_relabel h ρ
  unfold MixedPred
  convert h' using 1
  ext x
  change _ ↔ Rel (fun s => (fun s => x s ∘ ρ s) s ∘ Sum.inl)
    (fun s => (fun s => x s ∘ ρ s) s ∘ Sum.inr)
  have e₁ : (fun s => (fun s => x s ∘ ρ s) s ∘ Sum.inl) =
      mixedPoint (x .vf) (x .rv ∘ Sum.inl) := by
    funext s
    cases s <;> rfl
  have e₂ : (fun s => (fun s => x s ∘ ρ s) s ∘ Sum.inr) =
      (fun s => match s with
        | .vf => PEmpty.elim
        | .rv => x .rv ∘ Sum.inr : SortedAssignment (CanonicalSort O) (RVVariables J)) := by
    funext s
    cases s
    · funext i
      exact i.elim
    · rfl
  rw [e₁, e₂]
  rfl

/-- A set of `RV`-tuples definable as a relation without field coordinates. -/
theorem isRVSet_of_mixedPred {S : SortedSubstructure M₀} {W : Type} {D : Set (W → RV0 O)}
    (h : MixedPred (O := O) (J := L) (P := P) S (I := Empty) (R := W) (fun _ t => t ∈ D)) :
    isRVSet M₀ S D := by
  let ρ : ∀ s, VRVars Empty W s → RVVariables W s
    | .vf => Empty.elim
    | .rv => id
  exact SortedDefinableOver.pullback_relabel h ρ

/-! ### Restrictions of objects of `μVF[k]` -/

/-- The restriction of an object of `μVF[k]` to a definable subset of its points. -/
@[expose]
def MuVFObject.restrict {S : SortedSubstructure M₀} {k : ℕ} (A : MuVFObject M₀ S k)
    (D : Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin A.rvArity))))
    (hD : SortedDefinableOver M₀ S.carrier D) (hDA : D ⊆ A.carrier) :
    MuVFObject M₀ S k :=
  IntegrationTCVF.Section3.MuVFObject.restrict A D hD hDA

/-- The identity on a definable subset with small complement is an essential bijection. -/
@[expose]
def restrictionEssentialBijection {S : SortedSubstructure M₀} {k r : ℕ}
    {A D : Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r)))}
    (hD : SortedDefinableOver M₀ S.carrier D) (hDA : D ⊆ A)
    (hsmall : VFDimLT (A \ D) k) : EssentialBijection (M := M₀) (S := S) k A D :=
  { domain := D
    range := D
    domain_subset := hDA
    range_subset := subset_rfl
    domain_definable := hD
    range_definable := hD
    domain_small := hsmall
    range_small := by rw [Set.sdiff_self]; exact vfDimLT_empty k
    equiv := Equiv.refl D
    definable := ((DefinableRelation.diagonal (M := M₀) (A := S.carrier)).inter_left hD).congr
      fun _ _ => ⟨fun ⟨h, ha⟩ => ⟨ha, h⟩, fun ⟨ha, h⟩ => ⟨h, ha⟩⟩ }

/-- The identity essential bijection on a restriction has Jacobian one at generic points. -/
theorem restrictionEssentialBijection_jacobianOne {S : SortedSubstructure M₀}
    (reg : VFRegularity S) {k r : ℕ}
    {A D : Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r)))}
    (hD : SortedDefinableOver M₀ S.carrier D) (hDA : D ⊆ A)
    (hsmall : VFDimLT (A \ D) k) :
    Section4.EssentialBijection.JacobianOne
      (Section4.restrictionEssentialBijection hD hDA hsmall) := by
  let F := Section4.restrictionEssentialBijection hD hDA hsmall
  obtain ⟨N, hN, hNk, hreg⟩ := reg F
  refine ⟨N, hN, hNk, fun x hx => ?_⟩
  have hx' := hreg x hx
  obtain ⟨Dm, hDm, hJ⟩ := EssentialBijection.hasVFJacobian_of_isRegularAt F hx'
  obtain ⟨⟨U, hU, hxU, hval⟩, -⟩ := hx'
  have h1 : Dm.det = 1 := jacobian_eq_one_of_eqOn_id hU hxU (fun a' ha' => by
      obtain ⟨h, -⟩ := hval a' ha'
      rw [F.vfPart_of_mem h]
      rfl) ⟨Dm, fun i j => hDm.hasOrderDerivativeAt_partial j i, rfl⟩
  exact ⟨Dm.det, hJ, by simp [h1]⟩

/-- **An object of `μVF[k]` is isomorphic to its restriction to a definable subset whose
complement has `VF`-dimension less than `k`**: the identity of the subset is an essential
bijection, with Jacobian `1` at its regular points. -/
@[expose]
def MuVFObject.restrictHom {S : SortedSubstructure M₀} (reg : VFRegularity S) {k : ℕ}
    (A : MuVFObject M₀ S k)
    (D : Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin A.rvArity))))
    (hD : SortedDefinableOver M₀ S.carrier D) (hDA : D ⊆ A.carrier)
    (hsmall : VFDimLT (A.carrier \ D) k) : A.Hom (MuVFObject.restrict A D hD hDA) :=
  ⟨Section4.restrictionEssentialBijection hD hDA hsmall,
    Section4.EssentialBijection.JacobianOne.preserves
      (Section4.restrictionEssentialBijection_jacobianOne reg hD hDA hsmall)
      (rv O) (map_one (rv O)) (fun _ => rfl)⟩

/-! ### The Grothendieck semigroups `K₊ μVF[k]` -/

variable (O L P) in
/-- The degree-wise presentation of the categories `μVF[k]`: objects, isomorphisms, empty objects
and cuts into two disjoint definable parts, as for Section 3's `muRV`. Only these enter the
Grothendieck semigroups `K₊ μVF[k] = (muVFLevels S).LevelPlus k`; products of objects of `μVF` are
not used, and the product relation of this presentation is empty. -/
@[expose]
def muVFLevels (S : SortedSubstructure M₀) : GradedScissors :=
  { IntegrationTCVF.Section3.muVF S with IsProduct := fun _ _ _ => False }

/-! ### The lifting map -/

/-- Pull back a definable form graph along the tag of a lifted point. -/
theorem definable_liftFormGraph {S : SortedSubstructure M₀} {k : ℕ} (U : RVObject M₀ S k)
    {W : Type*} (ρ : RV0 O → W) (ω : U.carrier → W)
    (hω : isRVSet M₀ S {t : Fin U.arity ⊕ Fin 1 → RV0 O |
      ∃ x : U.carrier, x.val = t ∘ Sum.inl ∧ ρ (t (Sum.inr 0)) = ω x}) :
    DefinableRelation M₀ S.carrier
      (fun (a : SortedAssignment (CanonicalSort O) (MixedVariables k (Fin U.arity)))
        (b : SortedAssignment (CanonicalSort O) (RVVariables (Fin 1))) =>
        ∃ ha : a ∈ ObjectLift.carrier U, ρ (b .rv 0) = ω (ObjectLift.tag U ⟨a, ha⟩)) := by
  have hD := ((MixedPred.of_set (ObjectLift.definable U)).comap id Sum.inl).and
    (mixedPred_of_isRVSet hω id)
  refine (Section4.definableRelation_of_mixedPred_rv
    (Q := fun v t s => mixedPoint v t ∈ ObjectLift.carrier U ∧
      ∃ x : U.carrier, x.val = t ∧ ρ s = ω x) hD).congr fun a b => ?_
  rw [mixedPoint_eta]
  constructor
  · rintro ⟨ha, x, hx, hb⟩
    exact ⟨ha, hb.trans (congrArg ω (Subtype.ext
      (hx.trans (ObjectLift.tag_val U ⟨a, ha⟩).symm)))⟩
  · rintro ⟨ha, hb⟩
    exact ⟨ha, _, ObjectLift.tag_val U ⟨a, ha⟩, hb⟩

/-- **Definition 4.16**: the lift `μL(U, ω) = (L U, L ω)` of an object `(U, f, ω)` of `μRV[k]`,
with `L U = ⋃ f(u)^♯ × u` (the first paper's `ObjectLift.carrier`) and `L ω(a, u) = ω(u)`. -/
@[expose]
def MuRVObject.lift {S : SortedSubstructure M₀} {k : ℕ} (U : MuRVObject M₀ S k) :
    MuVFObject M₀ S k where
  rvArity := U.arity
  carrier := ObjectLift.carrier U.toRVObject
  definable := ObjectLift.definable U.toRVObject
  dimension := (liftFieldObject U.toRVObject).dimension
  finiteFibers := (liftFieldObject U.toRVObject).finiteFibers
  form x := U.form (ObjectLift.tag U.toRVObject x)
  form_ne_zero _ := U.form_ne_zero _
  form_graph := Section4.definable_liftFormGraph U.toRVObject id U.form (by
    have h := U.form_graph
    have he : rvGraph (X := CanonicalSort O) (J := Fin 1) (fun x _ => U.form x) =
        {a | ∃ x : U.carrier, x.val = a .rv ∘ Sum.inl ∧ a .rv (Sum.inr 0) = U.form x} := by
      ext a
      exact exists_congr fun _ => and_congr_right fun _ =>
        ⟨fun h => (congrFun h 0).symm,
          fun h => funext fun i => Fin.fin_one_eq_zero i ▸ h.symm⟩
    rw [he] at h
    exact h)

theorem MuRVObject.mem_lift_iff {S : SortedSubstructure M₀} {k : ℕ} (U : MuRVObject M₀ S k)
    (x : SortedAssignment (CanonicalSort O) (MixedVariables k (Fin U.arity))) :
    x ∈ (MuRVObject.lift U).carrier ↔
      ∃ h : x .rv ∈ U.carrier, U.label ⟨x .rv, h⟩ = rv O ∘ x .vf := by
  have e : (canonicalStructure (L := L) O hO.out P).rvMap = rv O :=
    funext (canonicalStructure_rvMap (L := L) O hO.out P)
  change (∃ u : U.carrier, u.val = x .rv ∧ U.label u = _ ∘ x .vf) ↔ _
  rw [e]
  exact ⟨fun ⟨u, hu, hl⟩ => ⟨hu ▸ u.2, by rw [← hl]; congr 1; exact Subtype.ext hu.symm⟩,
    fun ⟨h, hl⟩ => ⟨⟨_, h⟩, rfl, hl⟩⟩

/-! ### The note after Definition 4.16 -/

/-- The labels of a doubly bounded object of `RV[k]` have values in `[δ, δ⁻¹]` for some `δ`. -/
theorem RVObject.exists_label_bound {S : SortedSubstructure M₀} {k : ℕ} {U : RVObject M₀ S k}
    (hU : RVObject.IsDoublyBounded U) : ∃ δ : O.ValueGroup, δ ≠ 0 ∧ ∀ x j,
      δ ≤ unsignedValue O (U.label x j) ∧ unsignedValue O (U.label x j) ≤ δ⁻¹ := by
  obtain ⟨γ, hγ⟩ := hU
  refine ⟨((Additive.toMul γ)⁻¹ : O.ValueGroupˣ), Units.ne_zero _, fun x j => ?_⟩
  have h := abs_le.mp (hγ x j)
  rw [← signedLabel_snd (U.nonzero x j), ← Units.val_inv_eq_inv_val, inv_inv]
  refine ⟨Units.val_le_val.mpr ?_, Units.val_le_val.mpr ?_⟩
  · have h1 := h.1
    rwa [← ofMul_toMul γ, ← ofMul_inv, Additive.ofMul_le] at h1
  · have h2 := h.2
    rwa [← ofMul_toMul γ, Additive.ofMul_le] at h2

/-- **The note after Definition 4.16**: the lift of an object of `RV[k]` whose labels and
coordinates are doubly bounded is proper invariant and doubly bounded. -/
theorem MuRVObject.isProperInvariant_lift {S : SortedSubstructure M₀} {k : ℕ}
    (U : MuRVObject M₀ S k) (hU : MuRVObject.IsDoublyBounded U)
    (hc : IsDoublyBoundedRV O U.carrier) :
    IsProperInvariant O (fromSorted (MuRVObject.lift U).carrier) ∧
      IsDoublyBoundedVF O (Prod.fst '' fromSorted (MuRVObject.lift U).carrier) := by
  obtain ⟨δ, hδ, hb⟩ := RVObject.exists_label_bound (U := U.toRVObject) hU
  have hmem : ∀ y : (Fin k → K) × (Fin U.arity → RV0 O),
      y ∈ fromSorted (MuRVObject.lift U).carrier ↔
        ∃ h : y.2 ∈ U.carrier, U.label ⟨y.2, h⟩ = rv O ∘ y.1 :=
    fun y => MuRVObject.mem_lift_iff U (mixedPoint y.1 y.2)
  have hval : ∀ y ∈ fromSorted (MuRVObject.lift U).carrier, ∀ j,
      δ ≤ O.valuation (y.1 j) ∧ O.valuation (y.1 j) ≤ δ⁻¹ := fun y hy j => by
    obtain ⟨h, hl⟩ := (hmem y).mp hy
    have := hb ⟨y.2, h⟩ j
    rwa [hl, Function.comp_apply, unsignedValue_rv] at this
  have hdb : IsDoublyBoundedVF O (Prod.fst '' fromSorted (MuRVObject.lift U).carrier) :=
    (isDoublyBoundedVF_iff _).mpr ⟨δ, hδ, fun a ⟨y, hy, he⟩ i => he ▸ hval y hy i⟩
  refine ⟨⟨(isBoundedVF_iff _).mpr ⟨δ⁻¹, inv_ne_zero hδ, fun a ⟨y, hy, he⟩ i =>
      he ▸ (hval y hy i).2⟩, ?_, δ, hδ, fun t => (isInvariant_const_iff hδ).mpr ?_⟩, hdb⟩
  · obtain ⟨ε, hε, hεb⟩ := (isDoublyBoundedRV_iff _).mp hc
    exact (isDoublyBoundedRV_iff _).mpr ⟨ε, hε, fun t ⟨y, hy, he⟩ j =>
      he ▸ hεb y.2 ((hmem y).mp hy).1 j⟩
  · -- an open polydisc of radius `δ` around a point of `L U` lies in its `RV`-polydisc
    intro a ha b hb'
    obtain ⟨h, hl⟩ := (hmem (a, t)).mp ha
    refine (hmem (b, t)).mpr ⟨h, hl.trans (funext fun j => ?_)⟩
    have hj := hval (a, t) ha j
    have ha0 : a j ≠ 0 := fun h0 => hδ (le_antisymm (by simpa [h0] using hj.1) zero_le)
    exact ((rv_eq_rv_iff_valuation O ha0).mpr
      (by simpa using (hb' j).trans_le hj.1)).symm

end IntegrationTCVF.Section4
