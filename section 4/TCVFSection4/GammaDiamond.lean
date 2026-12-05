module

public import TCVFSection4.DiamondCategories
public import TCVFSection4.GammaLevels
public import TCVFSection4.ContinuousSpecial
import TCVFSection4.ChainContinuity
import TCVFSection4.ContinuousCenters
import TCVFSection4.CovariantRestriction
import TCVFSection4.PreparationUnimodular
public import TCVFSection4.GammaFormLifts
import TCVFSection4.Proposition413Core
import TCVFSection3.DegreeZeroCategories
import TCVFSection2.AdjustC1Derived
import TCVFSection2.FiberContinuity
import Section3.CriticalFamilies
import all Section2.SignedValue
import all TCVFSection4.FormGraph

/-!
# The categories `μΓVF^◇[k]` and Lemma 4.30

Definition 4.26 for `Γ`-valued forms: an object of `μΓVF[k]` is proper invariant if its points form
a proper invariant set and its signed form is constant on the open polydiscs of one radius (at fixed
`RV`-coordinates), with doubly bounded values (`MuGammaVFObject.IsProperInvariantObject`); a
`GammaDiamondStep` is a continuous proper covariant relatively unary morphism of `μΓVF[k]` (the
form identity read through the signed valuation of the Jacobian).

**Lemma 4.30** (`lemma_4_30`): the forgetful functor `μVF^◇[k] → μΓVF^◇[k]` lifts morphisms up to
the choice of the target form: for a diamond step `f : A → B` of `μΓVF[k]` and a proper invariant
object `A*` of `μVF[k]` over `A`, there are a proper invariant object `B*` over `B` and a diamond
step `A* → B*` of `μVF[k]` (relatively unary in the same coordinate; its map may differ from `f`).
-/

public section

noncomputable section

namespace IntegrationTCVF.Section4

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3 FirstOrder
  FirstOrder.Language Set Filter Topology

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "⊤ₛ" => topSubstructure (L := L) (O := O) (hO := hO.out) (power := P)

attribute [local instance] Preorder.topology

local instance : OrderTopology K := ⟨rfl⟩

/-- The signed form of an object of `μΓVF[k]`, extended by `0` off its points. -/
@[expose]
def MuGammaVFObject.formExt {S : SortedSubstructure M₀} {k : ℕ} (𝒜 : MuGammaVFObject M₀ S k)
    (x : (Fin k → K) × (Fin 𝒜.rvArity → RV0 O)) : WithZero (SignedValueGroup O) :=
  IntegrationTCVF.Section4.extendFormByZero
    (fun y => (𝒜.form y : WithZero (SignedValueGroup O))) x

/-- **Proper invariant objects of `μΓVF[k]`**: proper invariant points, and a signed form constant
on the open polydiscs of one radius at fixed `RV`-coordinates, with doubly bounded values. -/
@[expose]
def MuGammaVFObject.IsProperInvariantObject {S : SortedSubstructure M₀} {k : ℕ}
    (𝒜 : MuGammaVFObject M₀ S k) : Prop :=
  IsProperInvariant O (fromSorted 𝒜.carrier) ∧
    (∃ γ : O.ValueGroup, γ ≠ 0 ∧ ∀ x ∈ fromSorted 𝒜.carrier, ∀ b ∈ openPolydisc O x.1 γ,
      (b, x.2) ∈ fromSorted 𝒜.carrier →
        MuGammaVFObject.formExt 𝒜 (b, x.2) = MuGammaVFObject.formExt 𝒜 x) ∧
    ∃ δ : Additive O.ValueGroupˣ, ∀ x, |Additive.ofMul (𝒜.form x).2| ≤ δ

/-- **Definition 4.26 for `μΓVF[k]`, one morphism**: a continuous proper covariant relatively unary
morphism of `μΓVF[k]`. -/
structure GammaDiamondStep {S : SortedSubstructure M₀} {k : ℕ} (𝒜 ℬ : MuGammaVFObject M₀ S k) where
  map : (Fin k → K) × (Fin 𝒜.rvArity → RV0 O) → (Fin k → K) × (Fin ℬ.rvArity → RV0 O)
  unary : IsUnaryStepOn (O := O) (fromSorted 𝒜.carrier) map
  injOn : InjOn map (fromSorted 𝒜.carrier)
  image : map '' fromSorted 𝒜.carrier = fromSorted ℬ.carrier
  graph : MixedPred (O := O) (J := L) (P := P) S (GraphOn (fromSorted 𝒜.carrier) map)
  cont : ∀ s s', ContinuousOn (fiberMap map s) (fiberDom (fromSorted 𝒜.carrier) map s s')
  covariant : IsProperCovariant (L := L) O P (fromSorted 𝒜.carrier) map
  jacobian : ∃ N, SortedDefinableOver M₀ S.carrier N ∧ VFDimLT N k ∧
    ∀ x ∈ 𝒜.carrier, x ∉ N → ∀ J : K, HasVFJacobianAt (fun a => (map (a, x .rv)).1) (x .vf) J →
      MuGammaVFObject.formExt 𝒜 (x .vf, x .rv) =
        MuGammaVFObject.formExt ℬ (map (x .vf, x .rv)) * signedValuation O hO.out J

private abbrev VFPoint (O : ValuationSubring K) (k r : ℕ) := (Fin k → K) × (Fin r → RV0 O)

/-- On the carrier, the extended signed form agrees with the form of the object. -/
private theorem gammaFormExt_eq {S : SortedSubstructure M₀} {k : ℕ}
    (𝒜 : MuGammaVFObject M₀ S k)
    (x : SortedAssignment (CanonicalSort O) (MixedVariables k (Fin 𝒜.rvArity)))
    (hx : x ∈ 𝒜.carrier) :
    MuGammaVFObject.formExt 𝒜 (x .vf, x .rv) = (𝒜.form ⟨x, hx⟩ : WithZero _) :=
  IntegrationTCVF.Section4.extendFormByZero_eq
    (fun y => (𝒜.form y : WithZero (SignedValueGroup O))) x hx

/-- Form extensions of the signed object are the signed values of the extended RV form. -/
private theorem gammaFormExt_toGamma {S : SortedSubstructure M₀} {k : ℕ}
    (𝒜 : MuVFObject M₀ S k) (x : VFPoint O k 𝒜.rvArity)
    (hx : x ∈ fromSorted 𝒜.carrier) :
    MuGammaVFObject.formExt (MuVFObject.toGamma 𝒜) x =
      signedValue O hO.out (MuVFObject.formExt 𝒜 x) := by
  rcases x with ⟨a, t⟩
  have hm : mixedPoint a t ∈ 𝒜.carrier := hx
  rw [MuVFObject.formExt_of_mem 𝒜 hm]
  exact (gammaFormExt_eq (MuVFObject.toGamma 𝒜) (mixedPoint a t) hm).trans
    (signedLabel_coe O hO.out (𝒜.form_ne_zero _))

/-- Forgetting an RV-valued form preserves proper invariance. -/
theorem MuVFObject.IsProperInvariantObject.toGamma {F : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P F) {S : SortedSubstructure M₀} {k : ℕ}
    {A : MuVFObject M₀ S k} (hA : MuVFObject.IsProperInvariantObject A) :
    MuGammaVFObject.IsProperInvariantObject (IntegrationTCVF.Section4.MuVFObject.toGamma A) := by
  refine ⟨hA.1, ?_, ?_⟩
  · obtain ⟨γ, hγ, hfib⟩ := hA.2.exists_uniform I
    refine ⟨γ, hγ, fun x hx b hb hbx => ?_⟩
    let w := IntegrationTCVF.Section4.formValue (MuVFObject.formExt A)
    have hxw : x.1 ∈ fiberDom (fromSorted A.carrier) w x.2 (w x).2 := ⟨hx, rfl⟩
    obtain ⟨_, _, _, hdom, _⟩ := hfib x.2 (w x).2 ⟨x.1, hxw⟩
    rw [gammaFormExt_toGamma A _ hbx, gammaFormExt_toGamma A _ hx]
    exact congrArg (signedValue O hO.out)
      (congrFun ((isInvariant_const_iff hγ).mp hdom x.1 hxw hb).2 0)
  · obtain ⟨δ, hδ, hbound⟩ := (isDoublyBoundedRV_iff _).mp hA.2.doublyBounded_ran
    refine ⟨Additive.ofMul (Units.mk0 δ hδ)⁻¹, fun x => abs_le.mpr ?_⟩
    let y := (x.val .vf, x.val .rv)
    let w := IntegrationTCVF.Section4.formValue (MuVFObject.formExt A)
    have hy : y ∈ fromSorted A.carrier := (mem_fromSorted_iff x.val).mp x.property
    have h := hbound (w y).2 ⟨w y, ⟨y, hy, rfl⟩, rfl⟩ 0
    change δ ≤ unsignedValue O (MuVFObject.formExt A y) ∧
      unsignedValue O (MuVFObject.formExt A y) ≤ δ⁻¹ at h
    let z : A.carrier := ⟨x.val, x.property⟩
    have hz : MuVFObject.formExt A y = A.form z :=
      IntegrationTCVF.Section4.extendFormByZero_eq A.form z.val z.property
    rw [hz] at h
    refine ⟨Units.val_le_val.mp ((signedLabel_snd (A.form_ne_zero z)).symm ▸ h.1), ?_⟩
    change (signedLabel O hO.out (A.form z)).2 ≤ (Units.mk0 δ hδ)⁻¹
    apply Units.val_le_val.mp
    rw [Units.val_inv_eq_inv_val, signedLabel_snd (A.form_ne_zero z)]
    exact h.2

/-- A diamond step still satisfies the Jacobian identity after taking signed values. -/
@[expose]
def DiamondStep.toGamma {S : SortedSubstructure M₀} {k : ℕ} {A B : MuVFObject M₀ S k}
    (f : DiamondStep A B) : GammaDiamondStep (IntegrationTCVF.Section4.MuVFObject.toGamma A)
      (IntegrationTCVF.Section4.MuVFObject.toGamma B) where
  map := f.map
  unary := f.unary
  injOn := f.injOn
  image := f.image
  graph := f.graph
  cont := f.cont
  covariant := f.covariant
  jacobian := by
    obtain ⟨N, hN, hdim, he⟩ := f.jacobian
    refine ⟨N, hN, hdim, fun x hx hxN J hJ => ?_⟩
    change SortedAssignment (CanonicalSort O) (MixedVariables k (Fin A.rvArity)) at x
    change x ∈ A.carrier at hx
    change MuGammaVFObject.formExt (MuVFObject.toGamma A) (x .vf, x .rv) =
      MuGammaVFObject.formExt (MuVFObject.toGamma B) (f.map (x .vf, x .rv)) *
        signedValuation O hO.out J
    have hx' := (mem_fromSorted_iff x).mp hx
    have hy : f.map (x .vf, x .rv) ∈ fromSorted B.carrier :=
      f.image ▸ mem_image_of_mem f.map hx'
    exact (gammaFormExt_toGamma A _ hx').trans
      ((congrArg (signedValue O hO.out) (he x hx hxN J hJ)).trans
        ((map_mul _ _ _).trans (congrArg₂ (· * ·) (gammaFormExt_toGamma B _ hy).symm
          (IntegrationTCVF.Section4.signedValuation_eq_signedValue_rv hO.out J).symm)))

/-- The extended RV form is nonzero at every carrier point. -/
private theorem gammaDiamond_rvForm_ne_zero {S : SortedSubstructure M₀} {k : ℕ}
    (A : MuVFObject M₀ S k) {x : VFPoint O k A.rvArity}
    (hx : x ∈ fromSorted A.carrier) : MuVFObject.formExt A x ≠ 0 := by
  obtain ⟨a, t⟩ := x
  rw [MuVFObject.formExt_of_mem A (show mixedPoint a t ∈ A.carrier from hx)]
  exact A.form_ne_zero _

/-- The restricted graph of an RV-valued form in the mixed coordinates. -/
private abbrev RVFormGraph {S : SortedSubstructure M₀} {k r : ℕ}
    (A : Set (VFPoint O k r)) (w : VFPoint O k r → RV0 O) :=
  MixedPred S (I := Fin k) (R := Fin r ⊕ Fin 1)
    fun v t => (v, t ∘ Sum.inl) ∈ A ∧ t (.inr 0) = w (v, t ∘ Sum.inl)

/-- A definable nonzero RV form on the carrier of a signed object gives an RV object. -/
private abbrev gammaObjectWithForm {S : SortedSubstructure M₀} {k : ℕ}
    (ℬ : MuGammaVFObject M₀ S k)
    (w : VFPoint O k ℬ.rvArity → RV0 O)
    (hnz : ∀ y ∈ fromSorted ℬ.carrier, w y ≠ 0)
    (hw : RVFormGraph (S := S) (fromSorted ℬ.carrier) w) :
    MuVFObject M₀ S k where
  rvArity := ℬ.rvArity
  carrier := ℬ.carrier
  definable := ℬ.definable
  dimension := ℬ.dimension
  finiteFibers := ℬ.finiteFibers
  form y := w (y.val .vf, y.val .rv)
  form_ne_zero y := hnz _ ((mem_fromSorted_iff y.val).mp y.property)
  form_graph := (definableRelation_of_mixedPred_rv
    (Q := fun v t u => (v, t) ∈ fromSorted ℬ.carrier ∧ u = w (v, t)) hw).congr fun a _ =>
    (and_congr (mem_fromSorted_iff a).symm Iff.rfl).trans (by simp only [exists_prop])

/-- A form with the prescribed signed value forgets to the original signed object. -/
private theorem gammaObjectWithForm_toGamma {S : SortedSubstructure M₀} {k : ℕ}
    (ℬ : MuGammaVFObject M₀ S k) {w : VFPoint O k ℬ.rvArity → RV0 O}
    {hnz : ∀ y ∈ fromSorted ℬ.carrier, w y ≠ 0} {hw}
    (he : ∀ y ∈ fromSorted ℬ.carrier,
      signedValue O hO.out (w y) = MuGammaVFObject.formExt ℬ y) :
    MuVFObject.toGamma (gammaObjectWithForm ℬ w hnz hw) = ℬ := by
  have hform : (fun y : ℬ.carrier => signedLabel O hO.out (w (y.val .vf, y.val .rv))) =
      ℬ.form := by
    funext y
    apply WithZero.coe_injective
    have hy := (mem_fromSorted_iff y.val).mp y.property
    exact (signedLabel_coe O hO.out (hnz _ hy)).trans
      ((he _ hy).trans (gammaFormExt_eq ℬ y.val y.property))
  cases ℬ
  unfold MuVFObject.toGamma gammaObjectWithForm
  exact MuGammaVFObject.mk.injEq _ _ _ _ _ _ _ _ _ _ _ _ _ _ |>.mpr
    ⟨rfl, HEq.rfl, heq_of_eq hform⟩

/-- A definable target form with the prescribed signed values gives a diamond lift. -/
private theorem gammaDiamond_lift_withForm {F : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀} {k : ℕ} (𝒜 : MuVFObject M₀ S k)
    {ℬ : MuGammaVFObject M₀ S k} (hℬ : MuGammaVFObject.IsProperInvariantObject ℬ)
    (g : GammaDiamondStep (MuVFObject.toGamma 𝒜) ℬ)
    (w : VFPoint O k ℬ.rvArity → RV0 O)
    (hnz : ∀ y ∈ fromSorted ℬ.carrier, w y ≠ 0)
    (hw : RVFormGraph (S := S) (fromSorted ℬ.carrier) w)
    (hconst : ∃ γ : O.ValueGroup, γ ≠ 0 ∧ ∀ y ∈ fromSorted ℬ.carrier,
      ∀ b ∈ openPolydisc O y.1 γ, (b, y.2) ∈ fromSorted ℬ.carrier → w (b, y.2) = w y)
    (hvalue : ∀ y ∈ fromSorted ℬ.carrier,
      signedValue O hO.out (w y) = MuGammaVFObject.formExt ℬ y)
    (hjac : ∀ x ∈ fromSorted 𝒜.carrier, ∀ J : K,
      HasVFJacobianAt (fun a => (g.map (a, x.2)).1) x.1 J →
      MuVFObject.formExt 𝒜 x = w (g.map x) * rv O J) :
    ∃ ℬ' : MuVFObject M₀ S k, MuVFObject.IsProperInvariantObject ℬ' ∧
      MuVFObject.toGamma ℬ' = ℬ ∧ Nonempty (DiamondStep 𝒜 ℬ') := by
  let ℬ' : MuVFObject M₀ S k := gammaObjectWithForm ℬ w hnz hw
  have hform : ∀ y ∈ fromSorted ℬ.carrier, MuVFObject.formExt ℬ' y = w y := by
    rintro ⟨b, t⟩ hb
    exact MuVFObject.formExt_of_mem ℬ' hb
  refine ⟨ℬ', IntegrationTCVF.Section4.isProperInvariantObject_of_const I ℬ' hℬ.1 ?_,
    gammaObjectWithForm_toGamma ℬ hvalue, ⟨⟨g.map, g.unary, g.injOn, g.image, g.graph, g.cont,
      g.covariant, ?_⟩⟩⟩
  · obtain ⟨γ, hγ, h⟩ := hconst
    exact ⟨γ, hγ, fun y hy b hb hby => (hform _ hby).trans
      ((h y hy b hb hby).trans (hform y hy).symm)⟩
  · refine ⟨∅, sortedDefinableOver_empty, vfDimLT_empty k, fun x hx _ J hJ => ?_⟩
    have hx' := (mem_fromSorted_iff x).mp hx
    have hy : g.map (x .vf, x .rv) ∈ fromSorted ℬ.carrier :=
      g.image ▸ mem_image_of_mem g.map hx'
    exact (hjac _ hx' J hJ).trans (congrArg (· * rv O J) (hform _ hy).symm)

/-- The signed forms agree at every point of a field-fixed step. -/
private theorem gammaDiamond_fieldFixed_forms {F : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P F) {S : SortedSubstructure M₀} {k : ℕ}
    {A B : MuGammaVFObject M₀ S k} (hA : MuGammaVFObject.IsProperInvariantObject A)
    (hB : MuGammaVFObject.IsProperInvariantObject B) (f : GammaDiamondStep A B)
    (hfix : FieldFixedOn (O := O) (fromSorted A.carrier) f.map)
    {x : VFPoint O k A.rvArity} (hx : x ∈ fromSorted A.carrier) :
    MuGammaVFObject.formExt A x = MuGammaVFObject.formExt B (f.map x) := by
  obtain ⟨c, hc0, hc⟩ := I.section2.nontrivial
  obtain ⟨γ, hγ, hunif⟩ := f.covariant.exists_uniform I
  have hxD : x.1 ∈ fiberDom (fromSorted A.carrier) f.map x.2 (f.map x).2 := ⟨hx, rfl⟩
  obtain ⟨_, _, _, hdom, _⟩ := hunif x.2 (f.map x).2 ⟨x.1, hxD⟩
  obtain ⟨α, hα, hαf⟩ := hA.2.1
  obtain ⟨β, hβ, hβf⟩ := hB.2.1
  obtain ⟨N, _, hN, hJac⟩ := f.jacobian
  let δ := min γ (min α β)
  have hδ : δ ≠ 0 := (lt_min (zero_lt_iff.mpr hγ)
    (lt_min (zero_lt_iff.mpr hα) (zero_lt_iff.mpr hβ))).ne'
  let U := openPolydisc O x.1 δ
  have hopen : IsOpen U := isOpen_openPolydisc hc0 hc _ hδ
  have hxU : x.1 ∈ U := mem_openPolydisc_self hδ _
  have hUdom (a) (ha : a ∈ U) := (isInvariant_const_iff hγ).mp hdom x.1 hxD
    (openPolydisc_mono _ (min_le_left _ _) ha)
  obtain ⟨a, haU, haN⟩ : ∃ a ∈ U, mixedPoint a x.2 ∉ N := by
    by_contra! h
    have hi := IntegrationTCVF.Section4.interior_fiber_eq_empty_of_vfDimLT hN x.2
    have hs : U ⊆ sortedFiber (mixedTuple '' N) x.2 := fun b hb =>
      ⟨mixedPoint b x.2, h b hb, rfl⟩
    simpa only [hi, mem_empty_iff_false] using (interior_maximal hs hopen) hxU
  have ha : (a, x.2) ∈ fromSorted A.carrier := (hUdom a haU).1
  have hy : f.map x ∈ fromSorted B.carrier := f.image ▸ mem_image_of_mem _ hx
  have hya : f.map (a, x.2) ∈ fromSorted B.carrier := f.image ▸ mem_image_of_mem _ ha
  have haJac : HasVFJacobianAt (fun b => (f.map (b, x.2)).1) a 1 :=
    ⟨1, fun i j => hasOrderDerivativeAt_partial_congr hopen haU
      (fun b hb => (hfix (b, x.2) (hUdom b hb).1).symm)
      (by simpa [Matrix.one_apply] using hasOrderDerivativeAt_update_coord a i j), Matrix.det_one⟩
  have he := hJac (mixedPoint a x.2) ha haN 1 haJac
  change MuGammaVFObject.formExt A (a, x.2) =
    MuGammaVFObject.formExt B (f.map (a, x.2)) * signedValuation O hO.out 1 at he
  rw [map_one, mul_one] at he
  have hfa : f.map (a, x.2) = (a, (f.map x).2) :=
    Prod.ext (hfix (a, x.2) ha) (hUdom a haU).2
  have hβa : a ∈ openPolydisc O (f.map x).1 β :=
    hfix x hx ▸ openPolydisc_mono _ ((min_le_right _ _).trans (min_le_right _ _)) haU
  exact (hαf x hx a (openPolydisc_mono _
    ((min_le_right _ _).trans (min_le_left _ _)) haU) ha).symm.trans
    (he.trans (hfa ▸ hβf _ hy a hβa (hfa ▸ hya)))

/-- The Jacobian of a map fixing the other coordinates equals its diagonal partial derivative. -/
private theorem gammaDiamond_relUnary_jacobian {k : ℕ} {i : Fin k}
    {U : Set (Fin k → K)} (hU : IsOpen U) {a : Fin k → K} (ha : a ∈ U)
    {g : (Fin k → K) → Fin k → K} (hg : ∀ b ∈ U, ∀ j, j ≠ i → g b j = b j)
    {J : K} (hJ : HasVFJacobianAt g a J) :
    HasOrderDerivativeAt (fun r => g (Function.update a i r) i) (a i) J := by
  obtain ⟨D, hD, rfl⟩ := hJ
  rw [IntegrationTCVF.Section4.det_eq_diag_of_row i (D := D)]
  · exact hD i i
  · intro j l hj
    let q : (Fin k → K) → Fin k → K := fun b _ => b j
    have hq : EqOn (fun b => fun _ : Fin k => g b j) q U := fun b hb =>
      funext fun _ => hg b hb j hj
    have hd := hasOrderDerivativeAt_partial_congr hU ha hq (i := j) (hD j l)
    simpa only [Matrix.one_apply] using
      hd.unique (IntegrationTCVF.Section4.hasOrderDerivativeAt_update_coord a j l)

/-- Off a definable set of smaller dimension the unary partial has the prescribed signed value. -/
private theorem gammaDiamond_relUnary_generic {F : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P F) {S : SortedSubstructure M₀}
    (Idim : MuVFInputs S) {k : ℕ} {𝒜 ℬ : MuGammaVFObject M₀ S k}
    (h𝒜 : MuGammaVFObject.IsProperInvariantObject 𝒜) (f : GammaDiamondStep 𝒜 ℬ)
    (i : Fin k) (hi : RelativelyUnaryOn (O := O) i (fromSorted 𝒜.carrier) f.map) :
    ∃ N, SortedDefinableOver M₀ S.carrier N ∧ VFDimLT N k ∧
      ∀ x ∈ 𝒜.carrier, x ∉ N → ∃ d : K,
        HasOrderDerivativeAt (fun r => (f.map (Function.update (x .vf) i r, x .rv)).1 i)
          (x .vf i) d ∧ MuGammaVFObject.formExt 𝒜 (x .vf, x .rv) =
          MuGammaVFObject.formExt ℬ (f.map (x .vf, x .rv)) * signedValuation O hO.out d := by
  obtain ⟨N, hN, hNk, hjac⟩ :=
    IntegrationTCVF.Section4.diamond_regular_jacobian Idim (signedValuation O hO.out)
      𝒜.definable ℬ.definable f.injOn f.image f.graph f.jacobian
  refine ⟨N, hN, hNk, fun x hx hxN => ?_⟩
  obtain ⟨J, -, hJmap, hlaw⟩ := hjac ⟨x, hx⟩ hxN
  obtain ⟨c, hc0, hc⟩ := I.section2.nontrivial
  obtain ⟨γ, hγ, hrad⟩ := h𝒜.1.radius
  have hxA : x .vf ∈ vfFiber (fromSorted 𝒜.carrier) (x .rv) := (mem_fromSorted_iff x).mp hx
  exact ⟨J, gammaDiamond_relUnary_jacobian ((hrad (x .rv)).isOpen hO.out hc0 hc hγ)
    hxA (fun a ha j hj => hi (a, x .rv) ha j hj) hJmap,
    hlaw⟩

/-- A definable form locally constant on the field fibers has a common constancy radius. -/
private theorem gammaDiamond_form_const {F : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀} {k r : ℕ}
    {B : Set (VFPoint O k r)} (hB : IsProperInvariant O B)
    {w : VFPoint O k r → RV0 O}
    (hw : RVFormGraph (S := S) B w)
    (hloc : ∀ y ∈ B, ∃ γ : O.ValueGroup, γ ≠ 0 ∧ ∀ b ∈ openPolydisc O y.1 γ,
      (b, y.2) ∈ B → w (b, y.2) = w y) :
    ∃ γ : O.ValueGroup, γ ≠ 0 ∧ ∀ y ∈ B, ∀ b ∈ openPolydisc O y.1 γ,
      (b, y.2) ∈ B → w (b, y.2) = w y := by
  by_cases hk : k = 0
  · subst k
    exact ⟨1, one_ne_zero, fun y _ b _ _ => congrArg (fun a => w (a, y.2))
      (Subsingleton.elim b y.1)⟩
  let : NeZero k := ⟨hk⟩
  have hF := I.section2.terms
  let Φ (t : Fin r → RV0 O) (D : Set (Fin k → K)) : Prop :=
    D ⊆ vfFiber B t ∧ ∀ a ∈ D, ∀ b ∈ D, w (a, t) = w (b, t)
  have hBdef : MixedPred ⊤ₛ (fun v t => (v, t) ∈ B) := by
    refine (IntegrationTCVF.Section4.MixedPred.toTop
      ((MixedPred.comap hw (I' := Fin k ⊕ Empty) Sum.inl id).exists_mixed
        (Y := Empty) (Z := Fin 1))).congr fun _ _ => ?_
    rename_i v t
    exact ⟨fun ⟨_, _, h, _⟩ => h, fun h => ⟨Empty.elim, fun _ => w (v, t), h, rfl⟩⟩
  have heq : MixedPred ⊤ₛ (I := Fin k ⊕ Fin k) (R := Fin r)
      (fun v t => (v ∘ Sum.inl, t) ∈ B ∧ (v ∘ Sum.inr, t) ∈ B ∧
        w (v ∘ Sum.inl, t) = w (v ∘ Sum.inr, t)) := by
    have h := (MixedPred.comap hw (I' := (Fin k ⊕ Fin k) ⊕ Empty) (Sum.inl ∘ Sum.inl) id).and
      (MixedPred.comap hw (Sum.inl ∘ Sum.inr) id)
    refine (IntegrationTCVF.Section4.MixedPred.toTop
      (h.exists_mixed (Y := Empty) (Z := Fin 1))).congr fun v t => ?_
    constructor
    · rintro ⟨_, z, ⟨ha, hza⟩, hb, hzb⟩
      exact ⟨ha, hb, hza.symm.trans hzb⟩
    · rintro ⟨ha, hb, he⟩
      exact ⟨Empty.elim, fun _ => w (v ∘ Sum.inl, t), ⟨ha, rfl⟩, hb, he⟩
  let W := (Fin k ⊕ Unit) ⊕ (Fin k ⊕ Fin k)
  have hInside (j : Fin k → W) : MixedPred ⊤ₛ (I := W) (R := Fin r)
      (fun v _ => (v ∘ j) ∈
        openPolydisc O (v ∘ Sum.inl ∘ Sum.inl) (O.valuation (v (.inl (.inr ()))))) :=
    MixedPred.iInter fun i =>
      mixedPred_val_sub_lt_val hF I.section2.curve _ _ _
  have hΦ : MixedPred ⊤ₛ (I := Fin k ⊕ Unit) (R := Fin r)
      (fun v t => Φ t (openPolydisc O (v ∘ Sum.inl) (O.valuation (v (.inr ()))))) := by
    have h := (hInside (Sum.inr ∘ Sum.inl)).imp
      ((hInside (Sum.inr ∘ Sum.inr)).imp (heq.comap (I' := W) Sum.inr id))
    refine ((IntegrationTCVF.Section4.mixedPred_polydisc_subset I hBdef).and
      h.forall_vf).congr fun v t => ?_
    constructor
    · rintro ⟨hsub, he⟩
      exact ⟨hsub, fun a ha b hb => (he (Sum.elim a b) ha hb).2.2⟩
    · rintro ⟨hsub, he⟩
      exact ⟨hsub, fun x ha hb => ⟨hsub ha, hsub hb, he _ ha _ hb⟩⟩
  obtain ⟨δ, hδ, hBδ⟩ := hB.radius
  obtain ⟨c, hc0, hc⟩ := I.section2.nontrivial
  obtain ⟨γ, hγ, h⟩ := IntegrationTCVF.Section4.exists_uniform_radius I hBdef
    (fun t => (hBδ t).isClosed hO.out hc0 hc hδ) hB.bounded hB.doublyBounded Φ
    (fun _ _ _ hD hsub => ⟨hsub.trans hD.1, fun a ha b hb => hD.2 a (hsub ha) b (hsub hb)⟩)
    (fun _ a G hG => ⟨iUnion₂_subset fun γ hγ => (hG γ hγ).1, fun b hb c hc => by
      obtain ⟨β, hβ, hb⟩ := mem_iUnion₂.mp hb
      obtain ⟨γ, hγ, hc⟩ := mem_iUnion₂.mp hc
      rcases le_total β γ with h | h
      · exact (hG γ hγ).2 b (openPolydisc_mono a h hb) c hc
      · exact (hG β hβ).2 b hb c (openPolydisc_mono a h hc)⟩)
    hΦ (fun y hy => by
      obtain ⟨ρ, hρ, hloc⟩ := hloc y hy
      have hsub : openPolydisc O y.1 (min δ ρ) ⊆ vfFiber B y.2 := fun b hb =>
        (isInvariant_const_iff hδ).mp (hBδ y.2) y.1 hy
          (openPolydisc_mono _ (min_le_left _ _) hb)
      refine ⟨min δ ρ, (lt_min (zero_lt_iff.mpr hδ) (zero_lt_iff.mpr hρ)).ne', hsub, ?_⟩
      intro a ha b hb
      exact (hloc a (openPolydisc_mono _ (min_le_right _ _) ha) (hsub ha)).trans
        (hloc b (openPolydisc_mono _ (min_le_right _ _) hb) (hsub hb)).symm)
    (fun _ _ _ hD _ => hD.1)
  exact ⟨γ, hγ, fun y hy b hb _ => (h y hy).2 b hb y.1 (mem_openPolydisc_self hγ _)⟩

/-- A step with definable Jacobian leading term lifts when the transported form is locally
constant and its signed value is the prescribed target form. -/
private theorem gammaDiamond_lift_withJacobian {F : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀} {k : ℕ} (A' : MuVFObject M₀ S k)
    {B : MuGammaVFObject M₀ S k} (hB : MuGammaVFObject.IsProperInvariantObject B)
    (f : GammaDiamondStep (MuVFObject.toGamma A') B)
    (d : VFPoint O k A'.rvArity → RV0 O)
    (hd0 : ∀ x ∈ fromSorted A'.carrier, d x ≠ 0)
    (hd : RVFormGraph (S := S) (fromSorted A'.carrier) d)
    (hvalue : ∀ x ∈ fromSorted A'.carrier,
      MuGammaVFObject.formExt (MuVFObject.toGamma A') x =
        MuGammaVFObject.formExt B (f.map x) * signedValue O hO.out (d x))
    (hjac : ∀ x ∈ fromSorted A'.carrier, ∀ J : K,
      HasVFJacobianAt (fun a => (f.map (a, x.2)).1) x.1 J → rv O J = d x)
    (hloc : ∀ x ∈ fromSorted A'.carrier, ∃ γ : O.ValueGroup, γ ≠ 0 ∧
      ∀ y ∈ fromSorted A'.carrier, (f.map y).2 = (f.map x).2 →
        (f.map y).1 ∈ openPolydisc O (f.map x).1 γ →
        MuVFObject.formExt A' y / d y = MuVFObject.formExt A' x / d x) :
    ∃ B' : MuVFObject M₀ S k, MuVFObject.IsProperInvariantObject B' ∧
      MuVFObject.toGamma B' = B ∧ Nonempty (DiamondStep A' B') := by
  classical
  let A := fromSorted A'.carrier
  let T := fromSorted B.carrier
  have himage : f.map '' A = T := f.image
  have hf : BijOn f.map A T := himage ▸ f.injOn.bijOn_image
  let g := Function.invFunOn f.map A
  have hgMem {y} (hy : y ∈ T) : g y ∈ A := Function.invFunOn_mem (hf.surjOn hy)
  have hgEq {y} (hy : y ∈ T) : f.map (g y) = y := Function.invFunOn_eq (hf.surjOn hy)
  have hgf {x} (hx : x ∈ A) : g (f.map x) = x := f.injOn.leftInvOn_invFunOn hx
  let q x := MuVFObject.formExt A' x / d x
  let w y := q (g y)
  have hnz : ∀ y ∈ T, w y ≠ 0 := fun _ hy =>
    rv_div_ne_zero (gammaDiamond_rvForm_ne_zero A' (hgMem hy)) (hd0 _ (hgMem hy))
  have hw : RVFormGraph (S := S) T w := by
    let W := (Fin B.rvArity ⊕ Fin 1) ⊕ (Fin A'.rvArity ⊕ Fin 2)
    have hv := f.graph.comap (I' := Fin k ⊕ Fin k) (R' := W)
      (Sum.elim Sum.inr Sum.inl) (Sum.elim (Sum.inr ∘ Sum.inl) (Sum.inl ∘ Sum.inl))
    have h1 := MixedPred.comap hd (I' := Fin k ⊕ Fin k) (R' := W)
      Sum.inr (Sum.elim (Sum.inr ∘ Sum.inl) (fun _ => .inr (.inr 0)))
    have h2 := (MuVFObject.mixedPred_formExt A').comap (I' := Fin k ⊕ Fin k) (R' := W)
      Sum.inr (Sum.elim (Sum.inr ∘ Sum.inl) (fun _ => .inr (.inr 1)))
    have h3 := mixedPred_of_isRVSet (I := Fin k ⊕ Fin k) (isRVSet_mul (S := S) 0 1 2)
      (![.inr (.inr 0), .inl (.inr 0), .inr (.inr 1)] : Fin 3 → W)
    refine ((hv.and (h1.and (h2.and h3))).exists_mixed).congr fun v t => ?_
    constructor
    · rintro ⟨a, s, ⟨ha, he⟩, ⟨_, hd⟩, ⟨_, hs⟩, hp⟩
      change (a, s ∘ Sum.inl) ∈ A at ha
      change f.map (a, s ∘ Sum.inl) = (v, t ∘ Sum.inl) at he
      change s (.inr 0) = d (a, s ∘ Sum.inl) at hd
      change s (.inr 1) = MuVFObject.formExt A' (a, s ∘ Sum.inl) at hs
      change s (.inr 1) = s (.inr 0) * t (.inr 0) at hp
      rw [← he]
      refine ⟨hf.mapsTo ha, ?_⟩
      have hprod : t (.inr 0) * d (a, s ∘ Sum.inl) = MuVFObject.formExt A' (a, s ∘ Sum.inl) := by
        rw [mul_comm (G := RV0 O), ← hd, ← hp, hs]
      exact ((eq_div_iff (hd0 _ ha)).mpr hprod).trans (congrArg q (hgf ha)).symm
    · rintro ⟨hy, hw⟩
      let x := g (v, t ∘ Sum.inl)
      have hx := hgMem hy
      refine ⟨x.1, Sum.elim x.2 ![d x, MuVFObject.formExt A' x],
        ⟨hx, hgEq hy⟩, ⟨hx, rfl⟩, ⟨hx, rfl⟩, ?_⟩
      change MuVFObject.formExt A' x = d x * t (.inr 0)
      change t (.inr 0) = MuVFObject.formExt A' x / d x at hw
      exact ((eq_div_iff (hd0 _ hx)).mp hw).symm.trans (mul_comm (G := RV0 O) _ _)
  refine gammaDiamond_lift_withForm I A' hB f w hnz hw
    (gammaDiamond_form_const I hB.1 hw ?_) ?_ ?_
  · intro y hy
    obtain ⟨γ, hγ, h⟩ := hloc _ (hgMem hy)
    refine ⟨γ, hγ, fun b hb hby => ?_⟩
    exact h _ (hgMem hby)
      ((congrArg Prod.snd (hgEq hby)).trans (congrArg Prod.snd (hgEq hy)).symm)
      (by simpa only [hgEq hby, hgEq hy] using hb)
  · intro y hy
    let x := g y
    have hx := hgMem hy
    have hprod : signedValue O hO.out (MuVFObject.formExt A' x) =
        MuGammaVFObject.formExt B y * signedValue O hO.out (d x) :=
      (gammaFormExt_toGamma A' x hx).symm.trans ((hvalue x hx).trans
        (congrArg (fun z => MuGammaVFObject.formExt B z * signedValue O hO.out (d x)) (hgEq hy)))
    change signedValue O hO.out (MuVFObject.formExt A' x / d x) = _
    calc
      _ = signedValue O hO.out (MuVFObject.formExt A' x) / signedValue O hO.out (d x) :=
        map_div₀ (signedValue O hO.out) _ _
      _ = _ := (congrArg (· / signedValue O hO.out (d x)) hprod).trans
        (mul_div_cancel_right₀ _ ((map_ne_zero _).mpr (hd0 _ hx)))
  · intro x hx J hJ
    change MuVFObject.formExt A' x = q (g (f.map x)) * rv O J
    rw [hgf hx, hjac x hx J hJ]
    exact (div_mul_cancel₀ (G₀ := RV0 O) _ (hd0 x hx)).symm

/-- A function locally constant on source field fibers remains locally constant after transport
by a continuous proper covariant bijection. -/
private theorem gammaDiamond_transport_local_const {F : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P F) {S : SortedSubstructure M₀}
    {k : ℕ} {A B : MuGammaVFObject M₀ S k} (f : GammaDiamondStep A B)
    {W : Type*} (q : VFPoint O k A.rvArity → W)
    (hloc : ∀ x ∈ fromSorted A.carrier, ∃ γ : O.ValueGroup, γ ≠ 0 ∧
      ∀ z ∈ openPolydisc O x.1 γ, (z, x.2) ∈ fromSorted A.carrier → q (z, x.2) = q x) :
    ∀ x ∈ fromSorted A.carrier, ∃ γ : O.ValueGroup, γ ≠ 0 ∧
      ∀ y ∈ fromSorted A.carrier, (f.map y).2 = (f.map x).2 →
        (f.map y).1 ∈ openPolydisc O (f.map x).1 γ → q y = q x := by
  intro x hx
  obtain ⟨c, hc0, hc⟩ := I.section2.nontrivial
  let C := fromSorted A.carrier
  let s := x.2
  let t := (f.map x).2
  have hxdom : x.1 ∈ fiberDom C f.map s t := by
    obtain ⟨a, t⟩ := x
    exact ⟨hx, rfl⟩
  obtain ⟨hdom, hran⟩ := IntegrationTCVF.Section4.diamond_fibers_clopen I f.covariant s t
  have hinj : InjOn (fiberMap f.map s) (fiberDom C f.map s t) :=
    fun a ha b hb he => congrArg Prod.fst (f.injOn ha.1 hb.1 (Prod.ext he (ha.2.trans hb.2.symm)))
  obtain ⟨δ, hδ, hbd⟩ := (isBoundedVF_iff _).mp f.covariant.bounded_dom
  have hDbd : IsBoundedVF O (fiberDom C f.map s t) :=
    (isBoundedVF_iff _).mpr ⟨δ, hδ, fun a ha => hbd a ⟨(a, s), ha.1, rfl⟩⟩
  obtain ⟨e, he⟩ := exists_homeomorph_fiber_of_graphOn I (MixedPred.toTop f.graph) s t
    (f.cont s t) hinj hdom.isClosed hDbd
  obtain ⟨α, hα, hαq⟩ := hloc x hx
  have hU := isOpen_image_inter_of_homeomorph e he hran.isOpen
    (isOpen_openPolydisc hc0 hc x.1 hα)
  obtain ⟨β, hβ, hβU⟩ := exists_openPolydisc_subset hc0 hc hU
    (show (f.map x).1 ∈ _ from ⟨x.1, ⟨hxdom, mem_openPolydisc_self hα _⟩,
      congrArg (fun p => (f.map p).1) (Prod.eta x)⟩)
  refine ⟨β, hβ, fun y hy hyt hyU => ?_⟩
  obtain ⟨a, ⟨ha, haU⟩, hay⟩ := hβU hyU
  exact (congrArg q (f.injOn hy ha.1 (Prod.ext hay.symm (hyt.trans ha.2.symm)))).trans
    (hαq a haU ha.1)

/-- A field-fixed diamond step lifts by transporting the RV form along the same map. -/
private theorem gammaDiamond_fieldFixed {F : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀} {k : ℕ} {A B : MuGammaVFObject M₀ S k}
    (hA : MuGammaVFObject.IsProperInvariantObject A)
    (hB : MuGammaVFObject.IsProperInvariantObject B) (f : GammaDiamondStep A B)
    (hfix : FieldFixedOn (O := O) (fromSorted A.carrier) f.map)
    (A' : MuVFObject M₀ S k) (hA' : MuVFObject.IsProperInvariantObject A')
    (hover : MuVFObject.toGamma A' = A) :
    ∃ B' : MuVFObject M₀ S k, MuVFObject.IsProperInvariantObject B' ∧
      MuVFObject.toGamma B' = B ∧ Nonempty (DiamondStep A' B') := by
  subst A
  have hdef' := ((MixedPred.of_set A'.definable).comap id Sum.inl).and
    (mixedPred_rv_eq_param (S := S) (I := Fin k) (R := Fin A'.rvArity ⊕ Fin 1)
      (.inr 0) 1 one_mem_base)
  refine gammaDiamond_lift_withJacobian I A' hB f (fun _ => 1)
    (fun _ _ => WithZero.coe_ne_zero) hdef' (fun x hx => ?_) (fun x hx J hJ => ?_) ?_
  · simpa only [map_one, mul_one] using gammaDiamond_fieldFixed_forms I hA hB f hfix hx
  · let : OrderTopology K := ⟨rfl⟩
    obtain ⟨c, hc0, hc⟩ := I.section2.nontrivial
    obtain ⟨δ, hδ, hδA⟩ := hA'.1.radius
    rw [jacobian_eq_one_of_eqOn_id (isOpen_openPolydisc hc0 hc x.1 hδ)
      (mem_openPolydisc_self hδ _) (fun a ha => hfix (a, x.2)
        ((isInvariant_const_iff hδ).mp (hδA x.2) x.1 hx ha)) hJ, map_one]
  · apply gammaDiamond_transport_local_const I f
    obtain ⟨γ, hγ, hfib⟩ := hA'.2.exists_uniform I
    intro x hx
    let w := formValue (MuVFObject.formExt A')
    have hxw : x.1 ∈ fiberDom (fromSorted A'.carrier) w x.2 (w x).2 := ⟨hx, rfl⟩
    obtain ⟨_, _, _, hdom, _⟩ := hfib x.2 (w x).2 ⟨x.1, hxw⟩
    exact ⟨γ, hγ, fun b hb _ => congrArg (· / (1 : RV0 O))
      (congrFun ((isInvariant_const_iff hγ).mp hdom x.1 hxw hb).2 0)⟩

/-- A relatively unary step with a definable continuous partial of the prescribed signed
value lifts by dividing the source form by the leading term of that partial. -/
private theorem gammaDiamond_lift_withContinuousPartial {F : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀} {k : ℕ} (A' : MuVFObject M₀ S k)
    (hA' : MuVFObject.IsProperInvariantObject A') {B : MuGammaVFObject M₀ S k}
    (hB : MuGammaVFObject.IsProperInvariantObject B)
    (g : GammaDiamondStep (MuVFObject.toGamma A') B)
    (i : Fin k) (hi : RelativelyUnaryOn (O := O) i (fromSorted A'.carrier) g.map)
    (d : VFPoint O k A'.rvArity → K)
    (hd : MixedPred S (I := Fin k ⊕ Unit) (R := Fin A'.rvArity)
      (fun v t => (v ∘ Sum.inl, t) ∈ fromSorted A'.carrier ∧ v (.inr ()) = d (v ∘ Sum.inl, t)))
    (hder : ∀ x ∈ fromSorted A'.carrier,
      HasOrderDerivativeAt (fun r => (g.map (Function.update x.1 i r, x.2)).1 i) (x.1 i) (d x))
    (hcont : ∀ s t, ContinuousOn (fun a => d (a, s)) (fiberDom (fromSorted A'.carrier) g.map s t))
    (hsign : ∀ x ∈ fromSorted A'.carrier,
      MuGammaVFObject.formExt (MuVFObject.toGamma A') x =
        MuGammaVFObject.formExt B (g.map x) * signedValuation O hO.out (d x)) :
    ∃ B' : MuVFObject M₀ S k, MuVFObject.IsProperInvariantObject B' ∧
      MuVFObject.toGamma B' = B ∧ Nonempty (DiamondStep A' B') := by
  let A := fromSorted A'.carrier
  have hnz : ∀ x ∈ A, d x ≠ 0 := by
    intro x hx hz
    have he := (gammaFormExt_toGamma A' x hx).symm.trans (hsign x hx)
    rw [hz, map_zero, mul_zero, map_eq_zero] at he
    exact gammaDiamond_rvForm_ne_zero A' hx he
  have hd' : RVFormGraph (S := S) A (fun x => rv O (d x)) := by
    refine (((MixedPred.comap hd id Sum.inl).and
      (mixedPred_rv_eq (S := S) (Sum.inr ()) (Sum.inr 0))).exists_vf (Y := Unit)).congr
        fun v t => ?_
    exact ⟨fun ⟨_, ⟨ha, he⟩, hr⟩ => ⟨ha, hr.trans (congrArg (rv O) he)⟩,
      fun ⟨ha, hr⟩ => ⟨fun _ => d (v, t ∘ Sum.inl), ⟨ha, rfl⟩, hr⟩⟩
  refine gammaDiamond_lift_withJacobian I A' hB g (fun x => rv O (d x))
    (fun x hx => (map_ne_zero (rv O)).mpr (hnz x hx)) hd'
    (fun x hx => (hsign x hx).trans (congrArg (MuGammaVFObject.formExt B (g.map x) * ·)
      (signedValuation_eq_signedValue_rv hO.out (d x)))) ?_ ?_
  · intro x hx J hJ
    obtain ⟨c, hc0, hc⟩ := I.section2.nontrivial
    obtain ⟨γ, hγ, hrad⟩ := hA'.1.radius
    have hJ' := gammaDiamond_relUnary_jacobian ((hrad x.2).isOpen hO.out hc0 hc hγ)
      (show x.1 ∈ vfFiber A x.2 from hx) (fun b hb j hj => hi (b, x.2) hb j hj) hJ
    exact congrArg (rv O) (hJ'.unique (hder x hx))
  · apply gammaDiamond_transport_local_const I g
    intro x hx
    obtain ⟨c, hc0, hc⟩ := I.section2.nontrivial
    let s := x.2
    let t := (g.map x).2
    let D := fiberDom A g.map s t
    have hxD : x.1 ∈ D := ⟨hx, rfl⟩
    have hD := (IntegrationTCVF.Section4.diamond_fibers_clopen I g.covariant s t).1.isOpen
    have hrv : ∀ᶠ b in 𝓝 x.1, rv O (d (b, s)) = rv O (d x) :=
      ((hcont s t).continuousAt (hD.mem_nhds hxD)).tendsto.eventually
        (GeneralizedEuler.Section3.eventually_rv_eq O hO.out (abs_pos.mpr hc0)
          (by rwa [valuation_abs]) (hnz x hx))
    let ω := formValue (MuVFObject.formExt A')
    have hxω : x.1 ∈ fiberDom A ω s (ω x).2 := ⟨hx, rfl⟩
    have hωdom := (IntegrationTCVF.Section4.diamond_fibers_clopen I hA'.2 s (ω x).2).1.isOpen
    have hform : ∀ᶠ b in 𝓝 x.1, MuVFObject.formExt A' (b, s) = MuVFObject.formExt A' x := by
      filter_upwards [hωdom.mem_nhds hxω] with b hb
      exact congrFun hb.2 0
    obtain ⟨ρ, hρ, hρsub⟩ := exists_openPolydisc_subset_of_mem_nhds hc0 hc (hform.and hrv)
    exact ⟨ρ, hρ, fun b hb _ => congrArg₂ (· / ·) (hρsub hb).1 (hρsub hb).2⟩

/-- Extending a map by zero off its domain gives a definable total map agreeing on its domain. -/
private theorem gammaDiamond_total_map {F : OrderedFieldTerms L} {S : SortedSubstructure M₀}
    (hF : InterpretsOrderedFieldTerms (A := K) F) {k k' r r' : ℕ}
    {A : Set ((Fin k → K) × (Fin r → RV0 O))}
    {g : (Fin k → K) × (Fin r → RV0 O) → (Fin k' → K) × (Fin r' → RV0 O)}
    (hg : MixedPred (O := O) (J := L) (P := P) S (GraphOn A g)) :
    ∃ g' : (Fin k → K) × (Fin r → RV0 O) → (Fin k' → K) × (Fin r' → RV0 O),
      EqOn g' g A ∧ MixedPred (O := O) (J := L) (P := P) S (GraphOn A g') ∧
        MapDefinable (L := L) (P := P) g' := by
  classical
  let g' := fun x => if x ∈ A then g x else (0, 0)
  have he : EqOn g' g A := fun _ hx => ite_eq_left hx
  refine ⟨g', he, hg.congr (fun v t => and_congr_right fun h => by rw [he h]), ?_⟩
  have hA := IntegrationTCVF.Section4.mixedPred_graph_domain hg
  have hzv := MixedPred.iInter fun i : Fin k' => MixedPred.eq_zero hF (S := S)
    (I := Fin k ⊕ Fin k') (R := Fin r ⊕ Fin r') (.inr i)
  have hzr := MixedPred.iInter fun j : Fin r' => mixedPred_rv_eq_param (S := S)
    (I := Fin k ⊕ Fin k') (R := Fin r ⊕ Fin r') (.inr j) 0 zero_mem_base
  refine MixedPred.toTop ((hg.or ((MixedPred.comap hA Sum.inl Sum.inl).not.and (hzv.and hzr))).congr
    fun v t => ?_)
  by_cases hx : (v ∘ Sum.inl, t ∘ Sum.inl) ∈ A
  · simp [GraphOn, g', hx]
  · simp [GraphOn, g', hx, Prod.ext_iff, funext_iff, eq_comm]

/-- A continuous definable bijection with the fiber domains and ranges of a proper covariant
map admits a proper covariant totalization. -/
private theorem gammaDiamond_total_proper_covariant {F : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀} {k k' r r' : ℕ}
    {A : Set (VFPoint O k r)}
    {B : Set (VFPoint O k' r')}
    {f g : VFPoint O k r → VFPoint O k' r'}
    (hf : IsProperCovariant (L := L) O P A f)
    (hg : MixedPred S (GraphOn A g))
    (hAi : IsProperInvariant O A) (hBi : IsProperInvariant O B)
    (hgB : g '' A = B) (hinj : InjOn g A)
    (hcont : ∀ s s', ContinuousOn (fiberMap g s) (fiberDom A g s s'))
    (hdom : ∀ s s', fiberDom A g s s' = fiberDom A f s s')
    (hran : ∀ s s', fiberRan A g s s' = fiberRan A f s s') :
    ∃ g' : VFPoint O k r → VFPoint O k' r',
      EqOn g' g A ∧ MixedPred S (GraphOn A g') ∧
        IsProperCovariant (L := L) O P A g' := by
  have hF := I.section2.terms
  obtain ⟨g', he, hg', hmap⟩ := gammaDiamond_total_map hF hg
  have hA := IntegrationTCVF.Section4.mixedPred_graph_domain hg
  have hde s t := (IntegrationTCVF.Section4.diamond_fiber_eqOn he s t).1
  have hfe s t := (IntegrationTCVF.Section4.diamond_fiber_eqOn he s t).2.1
  have hre s t := (IntegrationTCVF.Section4.diamond_fiber_eqOn he s t).2.2
  refine ⟨g', he, hg', IntegrationTCVF.Section4.isProperCovariant_of_bijective I
    (MixedPred.toTop hA) hmap hAi hBi (he.image_eq.trans hgB) (hinj.congr he.symm)
    (fun s t => hde s t ▸ (hcont s t).congr (hfe s t)) ?_ ?_⟩
  · intro s t
    rw [hde, hdom]
    exact (IntegrationTCVF.Section4.diamond_fibers_clopen I hf s t).1.isOpen
  · intro s t
    rw [hre, hran]
    exact (IntegrationTCVF.Section4.diamond_fibers_clopen I hf s t).2.isOpen

/-- A base-definable unary repair preserving the field fiber domains and ranges gives a lift. -/
private theorem gammaDiamond_lift_of_repair {F : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀} {k : ℕ} (A' : MuVFObject M₀ S k)
    (hA' : MuVFObject.IsProperInvariantObject A') {B : MuGammaVFObject M₀ S k}
    (hB : MuGammaVFObject.IsProperInvariantObject B)
    (f : GammaDiamondStep (MuVFObject.toGamma A') B) (i : Fin k)
    (g : VFPoint O k A'.rvArity → VFPoint O k B.rvArity)
    (d : VFPoint O k A'.rvArity → K)
    (hi : RelativelyUnaryOn (O := O) i (fromSorted A'.carrier) g)
    (hinj : InjOn g (fromSorted A'.carrier)) (himage : g '' fromSorted A'.carrier =
      fromSorted B.carrier)
    (hg : MixedPred S (GraphOn (fromSorted A'.carrier) g))
    (hgc : ∀ s t, ContinuousOn (fiberMap g s) (fiberDom (fromSorted A'.carrier) g s t))
    (hdom : ∀ s t, fiberDom (fromSorted A'.carrier) g s t = fiberDom
      (fromSorted A'.carrier) f.map s t)
    (hran : ∀ s t, fiberRan (fromSorted A'.carrier) g s t = fiberRan
      (fromSorted A'.carrier) f.map s t)
    (hd : MixedPred S (I := Fin k ⊕ Unit) (R := Fin A'.rvArity)
      (fun v t => (v ∘ Sum.inl, t) ∈ fromSorted A'.carrier ∧ v (.inr ()) = d (v ∘ Sum.inl, t)))
    (hder : ∀ x ∈ fromSorted A'.carrier,
      HasOrderDerivativeAt (fun r => (g (Function.update x.1 i r, x.2)).1 i) (x.1 i) (d x))
    (hdc : ∀ s t, ContinuousOn (fun a => d (a, s)) (fiberDom (fromSorted A'.carrier) g s t))
    (hsign : ∀ x ∈ fromSorted A'.carrier,
      MuGammaVFObject.formExt (MuVFObject.toGamma A') x =
        MuGammaVFObject.formExt B (g x) * signedValuation O hO.out (d x)) :
    ∃ B' : MuVFObject M₀ S k, MuVFObject.IsProperInvariantObject B' ∧
      MuVFObject.toGamma B' = B ∧ Nonempty (DiamondStep A' B') := by
  let A := fromSorted A'.carrier
  obtain ⟨g', he, hg', hcov⟩ := gammaDiamond_total_proper_covariant I (A := A) f.covariant hg
    hA'.1 hB.1 himage hinj hgc hdom hran
  have hi' : RelativelyUnaryOn (O := O) i A g' :=
    fun x hx j hj => (congrArg (fun y => y.1 j) (he hx)).trans (hi x hx j hj)
  have hde s t := (IntegrationTCVF.Section4.diamond_fiber_eqOn he s t).1
  have hcont s t : ContinuousOn (fiberMap g' s) (fiberDom A g' s t) :=
    (hde s t).symm ▸ (hgc s t).congr (IntegrationTCVF.Section4.diamond_fiber_eqOn he s t).2.1
  obtain ⟨c, hc0, hc⟩ := I.section2.nontrivial
  obtain ⟨γ, hγ, hrad⟩ := hA'.1.radius
  have hder' (x) (hx : x ∈ A) :
      HasOrderDerivativeAt (fun r => (g' (Function.update x.1 i r, x.2)).1 i) (x.1 i) (d x) :=
    hasOrderDerivativeAt_partial_congr ((hrad x.2).isOpen hO.out hc0 hc hγ)
      (show x.1 ∈ vfFiber A x.2 from hx) (fun a ha => congrArg Prod.fst (he ha).symm) (hder x hx)
  have hsign' (x) (hx : x ∈ A) :
      MuGammaVFObject.formExt (MuVFObject.toGamma A') x =
        MuGammaVFObject.formExt B (g' x) * signedValuation O hO.out (d x) :=
    (hsign x hx).trans (congrArg (fun y => MuGammaVFObject.formExt B y *
      signedValuation O hO.out (d x)) (he hx).symm)
  let G : GammaDiamondStep (MuVFObject.toGamma A') B :=
    ⟨g', Or.inl ⟨i, hi'⟩, hinj.congr he.symm, (he.image_eq.trans himage),
      hg', hcont, hcov, ⟨∅, sortedDefinableOver_empty, vfDimLT_empty k, fun x hx _ J hJ => by
        have hx' := (mem_fromSorted_iff x).mp hx
        have hxi : x .vf ∈ vfFiber A (x .rv) := hx'
        have hpart := gammaDiamond_relUnary_jacobian ((hrad _).isOpen hO.out hc0 hc hγ)
          hxi (fun a ha j hj => hi' (a, x .rv) ha j hj) hJ
        exact (hsign' _ hx').trans (congrArg (MuGammaVFObject.formExt B (g' (x .vf, x .rv)) * ·)
          (congrArg (signedValuation O hO.out) ((hder' _ hx').unique hpart)))⟩⟩
  exact gammaDiamond_lift_withContinuousPartial I A' hA' hB G i hi' d hd hder'
    (fun s t => (hde s t).symm ▸ hdc s t) hsign'

/-- The matched field domains and ranges are definable in the two RV labels. -/
private theorem gammaDiamond_mixedPred_fibers {S : SortedSubstructure M₀} {k : ℕ}
    {A B : MuGammaVFObject M₀ S k} (f : GammaDiamondStep A B) :
    MixedPred (S := S) (fun a t => a ∈
      fiberDom (fromSorted A.carrier) f.map (t ∘ Sum.inl) (t ∘ Sum.inr)) ∧
    MixedPred (S := S) (fun b t => b ∈
      fiberRan (fromSorted A.carrier) f.map (t ∘ Sum.inl) (t ∘ Sum.inr)) := by
  refine ⟨f.graph.exists_vf.congr (fun a t => ?_),
    ((f.graph.comap (Sum.elim Sum.inr Sum.inl) id).exists_vf).congr (fun b t => ?_)⟩
  · exact ⟨fun ⟨_, ha, he⟩ => ⟨ha, congrArg Prod.snd he⟩,
      fun ⟨ha, he⟩ => ⟨(f.map (a, t ∘ Sum.inl)).1, ha, Prod.ext rfl he⟩⟩
  · exact ⟨fun ⟨a, ha, he⟩ => ⟨a, ⟨ha, congrArg Prod.snd he⟩, congrArg Prod.fst he⟩,
      fun ⟨a, ⟨ha, ht⟩, hb⟩ => ⟨a, ha, Prod.ext hb ht⟩⟩

/-- A definable set with empty interior has only finitely many first-coordinate slices with
nonempty interior. -/
private theorem gammaDiamond_finite_interior_slices {F : OrderedFieldTerms L}
    {power : E → RV0 O → RV0 O} (I : CovarianceInputs (L := L) O power F)
    {n : ℕ} {A : Set (Fin (n + 1) → K)}
    (hA : letI := convexStructure O L; Def (convexLanguage L) A)
    (hAi : interior A = ∅) :
    {a : K | (interior {z : Fin n → K | Fin.cons a z ∈ A}).Nonempty}.Finite := by
  classical
  let := convexStructure O L
  let H := I.section2.curve
  let X : Set (Unit ⊕ Fin (n + 1) → K) := {u |
    0 < u (.inr (Fin.last n)) ∧ ∀ z : Fin n → K,
      (∀ i, |z i - u (.inr i.castSucc)| < u (.inr (Fin.last n))) →
        Fin.cons (u (.inl ())) z ∈ A}
  let B : Set K := {a | ∃ v : Fin (n + 1) → K, Sum.elim (fun _ => a) v ∈ X}
  have hXdef : Def (convexLanguage L) X := by
    let τ : Fin (n + 1) → (Unit ⊕ Fin (n + 1)) ⊕ Fin n :=
      Fin.cons (.inl (.inl ())) Sum.inr
    have hpre := hA.preimage τ
    have hbox := def_iInter fun i : Fin n => def_abs_sub_lt H
      (Sum.inr i : (Unit ⊕ Fin (n + 1)) ⊕ Fin n) (.inl (.inr i.castSucc))
      (.inl (.inr (Fin.last n)))
    have hq := (Def.union' (Set.Definable.compl hbox) hpre).forall_coords
    have hp : Def (convexLanguage L) {v : Unit ⊕ Fin (n + 1) → K |
        0 < v (.inr (Fin.last n))} :=
      H.def_lt (isDefTerm_const 0) (isDefTerm_coord _)
    refine hp.inter' ?_
    obtain ⟨φ, hφ⟩ := hq
    refine ⟨φ, ?_⟩
    rw [← hφ]
    ext v
    simp only [mem_ofPred_eq, mem_compl_iff, Sum.elim_inl, Sum.elim_inr,
      τ, Fin.comp_cons, ← imp_iff_not_or]
    rfl
  have hBdef : Def (convexLanguage L) {w : Unit → K | w () ∈ B} := hXdef.exists_coords
  have hBid : Def (convexLanguage L) {w : Fin 1 ⊕ Fin 1 → K |
      w (.inl 0) ∈ B ∧ id (w (.inl 0)) = w (.inr 0)} := by
    have h1 := hBdef.preimage (fun _ : Unit => (.inl 0 : Fin 1 ⊕ Fin 1))
    have h2 := def_rel₂ (R := (· = ·))
      (def_eq_diagonal (L' := convexLanguage L) (K := K))
      (isDefTerm_coord (L' := convexLanguage L) (Sum.inl (0 : Fin 1)))
      (isDefTerm_coord (L' := convexLanguage L) (Sum.inr (0 : Fin 1)))
    exact h1.inter' h2
  have hBfin : B.Finite := by
    by_contra hBinf
    obtain ⟨m, D, hcov, hD⟩ := I.section2.mono B id (graph_relation I.section2 hBid)
    have hBsub : B ⊆ ⋃ j, D j := fun x hx => mem_iUnion.mpr (hcov x hx).exists
    obtain ⟨j, hj⟩ : ∃ j, (D j).Infinite := by
      by_contra! hfin
      exact hBinf ((Set.finite_iUnion hfin).subset hBsub)
    obtain ⟨p, hp, q, hq, hpq⟩ := hj.nontrivial.exists_lt
    have hconv : (D j).OrdConnected := by
      obtain ⟨-, lo, hi, -, -, heq⟩ := (hD j).2.1
      rw [heq]
      exact valuativeInterval_ordConnected lo hi
    have hIB : Ioo p q ⊆ B := fun x hx =>
      (hD j).1 (hconv.out hp hq ⟨hx.1.le, hx.2.le⟩)
    have hIdef : Def (convexLanguage L) {v : Unit → K | v () ∈ Ioo p q} := by
      exact (H.def_lt (isDefTerm_const p) (isDefTerm_coord ())).inter'
        (H.def_lt (isDefTerm_coord ()) (isDefTerm_const q))
    obtain ⟨g, hg, hgX⟩ := H.choice (Ioo p q) X hIdef hXdef hIB
    have hcoord (j : Fin (n + 1)) : ∃ N : Set K, N.Finite ∧
        ∀ x ∈ Ioo p q, x ∉ N → ContinuousAt (fun a => g a j) x :=
      exists_finite_not_continuousAt I.section2 (def_coordinate_graph def_eq_diagonal hg j)
    choose N hNfin hNcont using hcoord
    obtain ⟨a, ha, haN⟩ : (Ioo p q \ ⋃ j, N j).Nonempty :=
      ((Set.Ioo_infinite hpq).sdiff (Set.finite_iUnion hNfin)).nonempty
    have hcont (j : Fin (n + 1)) : ContinuousAt (fun b => g b j) a :=
      hNcont j a ha fun hm => haN (mem_iUnion.mpr ⟨j, hm⟩)
    let w : Fin (n + 1) → K := Fin.cons a (fun i => g a i.castSucc)
    have hhead : Continuous (fun y : Fin (n + 1) → K => y 0) := continuous_apply 0
    have hgc (j : Fin (n + 1)) : ContinuousAt (fun y : Fin (n + 1) → K => g (y 0) j) w :=
      ContinuousAt.comp (f := fun y : Fin (n + 1) → K => y 0) (x := w)
        (hcont j) hhead.continuousAt
    have hI : ∀ᶠ y : Fin (n + 1) → K in 𝓝 w, y 0 ∈ Ioo p q :=
      hhead.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds ha)
    have hbox (i : Fin n) : ∀ᶠ y : Fin (n + 1) → K in 𝓝 w,
        |y i.succ - g (y 0) i.castSucc| < g (y 0) (Fin.last n) :=
      (((continuous_apply i.succ).continuousAt.sub (hgc i.castSucc)).abs).eventually_lt
        (hgc _) (by simpa [w] using (hgX a ha).1)
    have hw : w ∈ interior A := mem_interior_iff_mem_nhds.mpr <| by
      filter_upwards [hI, eventually_all.mpr hbox] with y hy hbox
      rw [← Fin.cons_self_tail y]
      exact (hgX (y 0) hy).2 (Fin.tail y) hbox
    simp [hAi] at hw
  refine hBfin.subset ?_
  rintro a ⟨z, hz⟩
  obtain ⟨r, hr, hbox⟩ := IntegrationTCVF.Section2.exists_box_subset
    (mem_interior_iff_mem_nhds.mp hz)
  let v : Fin (n + 1) → K := Fin.lastCases r z
  refine ⟨v, ?_⟩
  simp only [X, mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr, v, Fin.lastCases_last,
    Fin.lastCases_castSucc]
  exact ⟨hr, fun y hy => hbox hy⟩

/-- Nonempty interior of a fiber is a definable condition on its field and RV parameters. -/
private theorem gammaDiamond_mixedPred_nonempty_interior {F : OrderedFieldTerms L}
    {P : E → RV0 O → RV0 O} {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}
    (hF : InterpretsOrderedFieldTerms (A := K) F) {I R : Type} {n : ℕ}
    {Q : (I ⊕ Fin n → K) → (R → RV0 O) → Prop}
    (hQ : MixedPred S Q) :
    MixedPred S (I := I) (R := R) (fun v t =>
      (interior {z : Fin n → K | Q (Sum.elim v z) t}).Nonempty) := by
  let X := I ⊕ Fin (n + 1)
  let d : X := .inr (Fin.last n)
  let ι : I ⊕ Fin n → X ⊕ Fin n := Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr
  have hbox : MixedPred S (I := X ⊕ Fin n) (R := R) (fun v _ =>
      ∀ i : Fin n, |v (.inr i) - v (.inl (.inr i.castSucc))| < v (.inl d)) :=
    MixedPred.iInter fun i => (MixedPred.abs_sub_lt hF (.inr i)
      (.inl (.inr i.castSucc)) (.inl d)).congr fun _ _ => by rw [abs_sub_lt_iff]
  have h := ((hbox.imp (hQ.comap ι id)).forall_vf (I := X) (Y := Fin n))
  refine (((MixedPred.pos hF d).and h).exists_vf (I := I) (Y := Fin (n + 1))).congr
    fun v t => ?_
  have hι (c : Fin (n + 1) → K) (z : Fin n → K) :
      Sum.elim (Sum.elim v c) z ∘ ι = Sum.elim v z := by
    funext i
    cases i <;> rfl
  simp only [hι, d, Sum.elim_inl, Sum.elim_inr, Function.comp_id]
  constructor
  · rintro ⟨c, hc, h⟩
    refine ⟨c ∘ Fin.castSucc, mem_interior_iff_mem_nhds.mpr ?_⟩
    exact Filter.mem_of_superset (box_mem_nhds _ hc) h
  · rintro ⟨z, hz⟩
    obtain ⟨r, hr, hbox⟩ := IntegrationTCVF.Section2.exists_box_subset
      (mem_interior_iff_mem_nhds.mp hz)
    exact ⟨Fin.lastCases r z, by simpa using hr, fun y hy =>
      hbox (by simpa only [mem_ofPred_eq, Fin.lastCases_last, Fin.lastCases_castSucc] using hy)⟩

/-- A disc that meets the bad set is replaced by a point below its second bad point. -/
private def gammaDiscSelection (O : ValuationSubring K) (γ : O.ValueGroup) (B : Set K)
    (e a b : K) : Prop :=
  (b = a ∧ ¬ (B ∩ openDisc O a γ).Nonempty) ∨
    ∃ m u, IsLeast (B ∩ openDisc O a γ) m ∧
      IsLeast (insert (m + e) (B ∩ Ioi m)) u ∧ u - b = b - m

omit hO in
/-- The replacement relation gives a unique point. -/
private theorem gammaDiscSelection_unique {γ : O.ValueGroup} {B : Set K} {e a b b' : K}
    (h : gammaDiscSelection O γ B e a b) (h' : gammaDiscSelection O γ B e a b') : b = b' := by
  rcases h with ⟨rfl, hn⟩ | ⟨m, u, hm, hu, hb⟩ <;>
    rcases h' with ⟨rfl, hn'⟩ | ⟨m', u', hm', hu', hb'⟩
  · rfl
  · exact (hn ⟨_, hm'.1⟩).elim
  · exact (hn' ⟨_, hm.1⟩).elim
  · rw [← hm.unique hm'] at hu' hb'
    rw [← hu.unique hu'] at hb'
    linarith

/-- The unique replacement lies in the same disc and avoids the bad set. -/
private theorem gammaDiscSelection_spec {γ : O.ValueGroup} {B : Set K} {e a b : K}
    (he : 0 < e) (heγ : O.valuation e < γ) (h : gammaDiscSelection O γ B e a b) :
    b ∈ openDisc O a γ ∧ b ∉ B := by
  rcases h with ⟨rfl, hn⟩ | ⟨m, u, hm, hu, hb⟩
  · have ha := mem_openDisc_center O (ne_of_gt (zero_le.trans_lt heγ)) b
    exact ⟨ha, fun hB => hn ⟨b, hB, ha⟩⟩
  · have hmu : m < u := by
      rcases hu.1 with (rfl | ⟨_, h⟩)
      · exact lt_add_of_pos_right _ he
      · exact h
    have hum : u ≤ m + e := hu.2 (mem_insert _ _)
    have hmb : m < b := by linarith
    have hbu : b < u := by linarith
    have hme : m + e ∈ openDisc O m γ := by
      change O.valuation (m + e - m) < γ
      rwa [add_sub_cancel_left]
    have hmem : b ∈ openDisc O a γ := by
      rw [← openDisc_change_center O hm.1.2]
      exact (valuativeDisc_ordConnected O hO.out m (Iio γ)
        (fun _ _ hx hy => hx.trans_lt hy)).out
          (mem_openDisc_center O (ne_of_gt (zero_le.trans_lt heγ)) m) hme
          ⟨hmb.le, hbu.le.trans hum⟩
    exact ⟨hmem, fun hB => hbu.not_ge (hu.2 (mem_insert_of_mem _ ⟨hB, hmb⟩))⟩

/-- The mixed graph of a total replacement in the first field coordinate. -/
private abbrev HeadGraph {S : SortedSubstructure M₀} {X R : Type}
    (ρ : (X → K) → (R → RV0 O) → K → K) :=
  MixedPred S (I := (X ⊕ Unit) ⊕ Unit) (R := R) fun v t =>
    v (.inr ()) = ρ (v ∘ Sum.inl ∘ Sum.inl) t (v (.inl (.inr ())))

/-- A definable family of finite bad sets admits a definable replacement which avoids the bad set
and is constant on the discs meeting it. -/
private theorem gammaDiamond_exists_disc_avoidance {F : OrderedFieldTerms L}
    {S : SortedSubstructure M₀}
    (hF : InterpretsOrderedFieldTerms (A := K) F) {d e : K} (hd : d ∈ S.carrier .vf)
    (heS : e ∈ S.carrier .vf) (he : 0 < e) (heγ : O.valuation e < O.valuation d)
    {I R : Type} {B : (I → K) → (R → RV0 O) → Set K}
    (hB : MixedPred S (I := I ⊕ Unit) (R := R)
      (fun v t => v (.inr ()) ∈ B (v ∘ Sum.inl) t)) (hfin : ∀ z t, (B z t).Finite) :
    ∃ ρ : (I → K) → (R → RV0 O) → K → K,
      HeadGraph (S := S) ρ ∧
      (∀ z t a, ρ z t a ∈ openDisc O a (O.valuation d) ∧ ρ z t a ∉ B z t) ∧
      (∀ z t a, ¬ (B z t ∩ openDisc O a (O.valuation d)).Nonempty → ρ z t a = a) ∧
      ∀ z t a b, (B z t ∩ openDisc O a (O.valuation d)).Nonempty →
        b ∈ openDisc O a (O.valuation d) → ρ z t b = ρ z t a := by
  classical
  have hsel (z : I → K) (t : R → RV0 O) (a : K) :
      ∃ b, gammaDiscSelection O (O.valuation d) (B z t) e a b := by
    by_cases hn : (B z t ∩ openDisc O a (O.valuation d)).Nonempty
    · obtain ⟨m, hm, hml⟩ := exists_min_image _ id
        ((hfin z t).subset inter_subset_left) hn
      obtain ⟨u, hu, hul⟩ := exists_min_image _ id
        (((hfin z t).subset inter_subset_left).insert (m + e)) ⟨_, mem_insert _ _⟩
      exact ⟨(m + u) / 2, Or.inr ⟨m, u, ⟨hm, hml⟩, ⟨hu, hul⟩, by ring⟩⟩
    · exact ⟨a, Or.inl ⟨rfl, hn⟩⟩
  choose ρ hρ using hsel
  refine ⟨ρ, ?_, fun z t a => gammaDiscSelection_spec he heγ (hρ z t a), ?_, ?_⟩
  · let X := (I ⊕ Unit) ⊕ Unit
    let Y := X ⊕ (Unit ⊕ Unit)
    let z : I → X := Sum.inl ∘ Sum.inl
    let a : X := .inl (.inr ())
    let b : X := .inr ()
    let m : Y := .inr (.inl ())
    let u : Y := .inr (.inr ())
    have hnear {V : Type} (j : I → V) (x y : V) :
        MixedPred S (I := V) (R := R)
          (fun v t => v y ∈ B (v ∘ j) t ∩ openDisc O (v x) (O.valuation d)) :=
      (MixedPred.comap hB (Sum.elim j (fun _ => y)) id).and
        (IntegrationTCVF.Section4.mixedPred_mem_openDisc_param hF hd x y)
    have hnone : MixedPred S (I := X) (R := R)
        (fun v t => ¬ (B (v ∘ z) t ∩ openDisc O (v a) (O.valuation d)).Nonempty) :=
      ((hnear (Sum.inl ∘ z) (Sum.inl a) (Sum.inr ())).exists_vf).not.congr
        fun v t => not_congr
          ⟨fun ⟨w, hw⟩ => ⟨w (), hw⟩, fun ⟨x, hx⟩ => ⟨fun _ => x, hx⟩⟩
    have hleast : MixedPred S (I := Y) (R := R) (fun v t => IsLeast (B (v ∘ Sum.inl ∘ z) t ∩
          openDisc O (v (.inl a)) (O.valuation d)) (v m)) :=
      IntegrationTCVF.Section4.mixedPred_isLeast hF
        (hnear (V := Y ⊕ Unit) (Sum.inl ∘ Sum.inl ∘ z) (.inl (.inl a)) (Sum.inr ())) m
    have hcand {V : Type} (j : I → V) (x y : V) :
        MixedPred S (I := V) (R := R)
          (fun v t => v y ∈ insert (v x + e) (B (v ∘ j) t ∩ Ioi (v x))) := by
      let Q : Set K := {e}
      have hQ : Q ⊆ S.carrier .vf := by simpa [Q] using heS
      let ee : Q := ⟨e, rfl⟩
      let σ : (convexLanguage L).Term (Q ⊕ Fin 2) :=
        cSub F.toFieldTerms (.var (.inr 0)) (.var (.inr 1))
      have heq : MixedPred S (I := V) (R := R) (fun v _ => v y = v x + e) := by
        refine (mixedPredS_eq_term hF hQ σ (.var (.inl ee)) ![y, x]).congr fun v t => ?_
        let := convexStructure O L
        change σ.realize (Sum.elim Subtype.val (v ∘ ![y, x])) = e ↔ _
        rw [show σ = cSub F.toFieldTerms (.var (.inr 0)) (.var (.inr 1)) from rfl,
          realize_cSub (O := O) hF.toInterpretsFieldTerms]
        change v y - v x = e ↔ v y = v x + e
        constructor <;> intro hh <;> linarith
      exact heq.or ((MixedPred.comap hB (Sum.elim j (fun _ => y)) id).and (MixedPred.lt_vf hF x y))
    have hsmall : MixedPred S (I := Y) (R := R)
        (fun v t => IsLeast (insert (v m + e) (B (v ∘ Sum.inl ∘ z) t ∩ Ioi (v m))) (v u)) :=
      IntegrationTCVF.Section4.mixedPred_isLeast hF
        (hcand (V := Y ⊕ Unit) (Sum.inl ∘ Sum.inl ∘ z) (.inl m) (.inr ())) u
    have hmid : MixedPred S (I := Y) (R := R) (fun v _ => v u - v (.inl b) = v (.inl b) - v m) := by
      let Q : Set K := ∅
      let σ (i j : Fin 3) : (convexLanguage L).Term (Q ⊕ Fin 3) :=
        cSub F.toFieldTerms (.var (.inr i)) (.var (.inr j))
      refine (mixedPredS_eq_term hF (empty_subset _) (σ 0 1) (σ 1 2)
        ![u, .inl b, m]).congr fun v t => ?_
      let := convexStructure O L
      simp only [σ, realize_cSub (O := O) hF.toInterpretsFieldTerms]
      rfl
    have hex := (hleast.and (hsmall.and hmid)).exists_vf (I := X) (Y := Unit ⊕ Unit)
    refine (((MixedPred.eq_vf b a).and hnone).or hex).congr fun v t => ?_
    have hh : (_ ∨ ∃ w : Unit ⊕ Unit → K, _) ↔ gammaDiscSelection O (O.valuation d)
        (B (v ∘ z) t) e (v a) (v b) :=
      or_congr_right ⟨fun ⟨w, hw⟩ => ⟨w (.inl ()), w (.inr ()), hw⟩,
        fun ⟨m, u, hw⟩ => ⟨Sum.elim (fun _ => m) (fun _ => u), hw⟩⟩
    exact hh.trans
      ⟨fun h => gammaDiscSelection_unique h (hρ _ _ _), fun h => h.symm ▸ hρ _ _ _⟩
  · intro z t a hn
    exact gammaDiscSelection_unique (hρ z t a) (Or.inl ⟨rfl, hn⟩)
  · intro z t a b hn hb
    rcases hρ z t a with ⟨_, hna⟩ | ⟨m, u, hm, hu, hmid⟩
    · exact (hna hn).elim
    · apply gammaDiscSelection_unique (hρ z t b)
      refine Or.inr ⟨m, u, ?_, hu, hmid⟩
      rwa [openDisc_change_center O hb]

private abbrev FieldFamily (X R : Type) (n : ℕ) :=
  (X → K) → (R → RV0 O) → (Fin (n + 1) → K) → K

private abbrev SetFamily (X R : Type) (n : ℕ) :=
  (X → K) → (R → RV0 O) → Set (Fin (n + 1) → K)

private def mixedFamilySet {S : SortedSubstructure M₀} {X R : Type} {n : ℕ}
    (A : SetFamily (K := K) (O := O) X R n) : Prop :=
  MixedPred S (I := X ⊕ Fin (n + 1)) (R := R) (fun v t => v ∘ Sum.inr ∈ A (v ∘ Sum.inl) t)

private def mixedFamilyGraph {S : SortedSubstructure M₀} {X R : Type} {n : ℕ}
    (A : SetFamily (K := K) (O := O) X R n) (f : FieldFamily (K := K) (O := O) X R n) :
    Prop :=
  MixedPred S (I := (X ⊕ Fin (n + 1)) ⊕ Unit) (R := R)
    (fun v t => v ∘ Sum.inl ∘ Sum.inr ∈ A (v ∘ Sum.inl ∘ Sum.inl) t ∧
      v (.inr ()) = f (v ∘ Sum.inl ∘ Sum.inl) t (v ∘ Sum.inl ∘ Sum.inr))

section FamilyContinuity

/-- A finite family of scalar maps continuous after freezing the first coordinate has a definable
family of finite sets containing the first coordinates of all fiber discontinuities. -/
private theorem gammaDiamond_exists_continuity_bad_set {F : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀} {X R H : Type} [Finite H] {n : ℕ}
    {Y : SetFamily (K := K) (O := O) X R n}
    {f : H → FieldFamily (K := K) (O := O) X R n}
    (hY : mixedFamilySet (S := S) Y)
    (hg : ∀ j, mixedFamilyGraph (S := S) Y (f j))
    (hcont : ∀ j z t a, ContinuousOn (fun y => f j z t (Fin.cons a y))
      {y | Fin.cons a y ∈ Y z t}) :
    ∃ B : (X → K) → (R → RV0 O) → Set K,
      MixedPred S (I := X ⊕ Unit) (R := R) (fun v t => v (.inr ()) ∈ B (v ∘ Sum.inl) t) ∧
      (∀ z t, (B z t).Finite) ∧
      ∀ j z t y, y ∈ Y z t → y 0 ∉ B z t → ContinuousWithinAt (f j z t) (Y z t) y := by
  have hF := I.section2.terms
  classical
  let B (z : X → K) (t : R → RV0 O) : Set K :=
    {a | ∃ y ∈ Y z t, y 0 = a ∧ ∃ j, ¬ ContinuousWithinAt (f j z t) (Y z t) y}
  refine ⟨B, ?_, ?_, ?_⟩
  · let ρ : X ⊕ Fin (n + 1) → (X ⊕ Unit) ⊕ Fin (n + 1) :=
      Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr
    have hc := MixedPred.iInter fun j =>
      IntegrationTCVF.Section4.mixedPred_scalarContinuousWithinAt hF
        (fun _ _ => Subset.rfl) hY hY (hg j)
    have heq := MixedPred.eq_vf (S := S) (I := (X ⊕ Unit) ⊕ Fin (n + 1))
      (R := R) (Sum.inr 0) (Sum.inl (Sum.inr ()))
    refine ((MixedPred.comap hY ρ id).and (heq.and (hc.comap ρ id).not)).exists_vf.congr
      fun v t => ?_
    simp only [B, ρ, mem_ofPred_eq, not_forall, Sum.elim_inl, Sum.elim_inr, Function.comp_id]
    exact exists_congr fun y => and_congr_right fun hy =>
      and_congr_right fun _ => exists_congr fun j => not_congr (and_iff_right hy)
  · intro z t
    choose C hC _ hCc using fun j => lemma_2_38 I.section2
      (A := Y z t) (f := f j z t) (IntegrationTCVF.Section4.def_scalarFiberGraph I (hg j) z t)
      (hcont j z t)
    refine (Set.finite_iUnion hC).subset ?_
    rintro a ⟨y, hy, rfl, j, hnot⟩
    by_contra ha
    have havoid : y 0 ∉ C j := fun hm => ha (mem_iUnion.mpr ⟨j, hm⟩)
    apply hnot
    refine (hCc j y ⟨hy, havoid⟩).mono_of_mem_nhdsWithin ?_
    have hopen : IsOpen {w : Fin (n + 1) → K | w 0 ∉ C j} :=
      (hC j).isClosed.isOpen_compl.preimage
        (continuous_apply 0 : Continuous (fun w : Fin (n + 1) → K => w 0))
    exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds havoid))
  · intro j z t y hy hnot
    by_contra hn
    exact hnot ⟨y, hy, rfl, j, hn⟩

private theorem mixedFamily_replace_first {S : SortedSubstructure M₀} {X R U : Type} {n : ℕ}
    {φ : (X → K) → (R → RV0 O) → (Fin (n + 1) → K) → (U → K) → Prop}
    (hφ : MixedPred S
      (I := (X ⊕ Fin (n + 1)) ⊕ U) (R := R)
      (fun v t => φ (v ∘ Sum.inl ∘ Sum.inl) t (v ∘ Sum.inl ∘ Sum.inr) (v ∘ Sum.inr)))
    {ρ : (X → K) → (R → RV0 O) → K → K}
    (hρ : HeadGraph (S := S) ρ) :
    MixedPred S (I := (X ⊕ Fin (n + 1)) ⊕ U) (R := R)
      (fun v t => let a := v ∘ Sum.inl ∘ Sum.inr
        φ (v ∘ Sum.inl ∘ Sum.inl) t
          (Fin.cons (ρ (v ∘ Sum.inl ∘ Sum.inl) t (a 0)) (Fin.tail a)) (v ∘ Sum.inr)) := by
  let W := (X ⊕ Fin (n + 1)) ⊕ U
  let ix : X → W ⊕ Unit := Sum.inl ∘ Sum.inl ∘ Sum.inl
  let ia : Fin (n + 1) → W ⊕ Unit := Sum.inl ∘ Sum.inl ∘ Sum.inr
  let iu : U → W ⊕ Unit := Sum.inl ∘ Sum.inr
  let ir : W ⊕ Unit := .inr ()
  let j : Fin (n + 1) → W ⊕ Unit := Fin.cons ir (ia ∘ Fin.succ)
  refine ((MixedPred.comap hρ (Sum.elim (Sum.elim ix (fun _ => ia 0)) (fun _ => ir)) id).and
    (hφ.comap (Sum.elim (Sum.elim ix j) iu) id)).exists_vf.congr fun v t => ?_
  let a : Fin (n + 1) → K := v ∘ Sum.inl ∘ Sum.inr
  let z : X → K := v ∘ Sum.inl ∘ Sum.inl
  have hj (w : Unit → K) : Sum.elim v w ∘ j = Fin.cons (w ()) (Fin.tail a) := by
    funext k
    refine Fin.cases ?_ (fun l => ?_) k <;> simp [j, ia, ir, Fin.tail, a]
  change (∃ w : Unit → K, w () = ρ z t (a 0) ∧
    φ z t (Sum.elim v w ∘ j) (v ∘ Sum.inr)) ↔
      φ z t (Fin.cons (ρ z t (a 0)) (Fin.tail a)) (v ∘ Sum.inr)
  simp only [hj]
  exact ⟨fun ⟨w, e, hw⟩ => e ▸ hw, fun h => ⟨fun _ => _, rfl, h⟩⟩

/-- Substituting a definable head-coordinate map in a scalar graph preserves definability when
the head-coordinate map sends its domain into itself. -/
private theorem gammaDiamond_repaired_scalar_graph {S : SortedSubstructure M₀} {X R : Type}
    {n : ℕ} {Y : SetFamily (K := K) (O := O) X R n}
    {f : FieldFamily (K := K) (O := O) X R n}
    {ρ : (X → K) → (R → RV0 O) → K → K}
    (hY : mixedFamilySet (S := S) Y)
    (hg : mixedFamilyGraph (S := S) Y f)
    (hρ : HeadGraph (S := S) ρ)
    (hm : ∀ z t, MapsTo (fun y => Fin.cons (ρ z t (y 0)) (Fin.tail y)) (Y z t) (Y z t)) :
    mixedFamilyGraph (S := S) Y (fun z t a => f z t (Fin.cons (ρ z t (a 0)) (Fin.tail a))) := by
  have h := mixedFamily_replace_first (φ := fun z t a y => a ∈ Y z t ∧ y () = f z t a) hg hρ
  refine ((MixedPred.comap hY Sum.inl id).and h).congr
    fun _ _ => ⟨fun ⟨hy, _, he⟩ => ⟨hy, he⟩, fun ⟨hy, he⟩ => ⟨hy, hm _ _ hy, he⟩⟩

/-- A definable invariant family admits a first-coordinate replacement which makes the given maps
continuous on each whole fiber. -/
private theorem gammaDiamond_exists_first_coordinate_repair {F : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀} {X R H : Type} [Finite H] {n : ℕ}
    {d e : K} (hd : d ∈ S.carrier .vf) (heS : e ∈ S.carrier .vf) (he : 0 < e)
    (heγ : O.valuation e < O.valuation d)
    {Y : SetFamily (K := K) (O := O) X R n}
    {f : H → FieldFamily (K := K) (O := O) X R n}
    (hY : mixedFamilySet (S := S) Y)
    (hg : ∀ j, mixedFamilyGraph (S := S) Y (f j))
    (hcont : ∀ j z t a, ContinuousOn (fun y => f j z t (Fin.cons a y))
      {y | Fin.cons a y ∈ Y z t})
    (hinv : ∀ z t, IsInvariant O (fun _ : Fin (n + 1) => O.valuation d) (Y z t)) :
    ∃ ρ : (X → K) → (R → RV0 O) → K → K,
      HeadGraph (S := S) ρ ∧
      (∀ z t a, ρ z t a ∈ openDisc O a (O.valuation d)) ∧
      (∀ j, mixedFamilyGraph (S := S) Y
        (fun z t a => f j z t (Fin.cons (ρ z t (a 0)) (Fin.tail a)))) ∧
      ∀ j z t, ContinuousOn
        (fun y => f j z t (Fin.cons (ρ z t (y 0)) (Fin.tail y))) (Y z t) := by
  have hF := I.section2.terms
  obtain ⟨B, hB, hBfin, hgood⟩ := gammaDiamond_exists_continuity_bad_set I hY hg hcont
  obtain ⟨ρ, hρ, hspec, hfix, hconst⟩ :=
    gammaDiamond_exists_disc_avoidance hF hd heS he heγ hB hBfin
  have hm (z t) : MapsTo (fun y => Fin.cons (ρ z t (y 0)) (Fin.tail y)) (Y z t) (Y z t) := by
    intro y hy
    refine (isInvariant_iff.mp (hinv z t) y _ fun i => Fin.cases ?_ (fun k => ?_) i).mp hy
    · have hh : SameClass O (O.valuation d) (ρ z t (y 0)) (y 0) := Or.inl (hspec z t (y 0)).1
      exact hh.symm
    · exact Or.inr rfl
  refine ⟨ρ, hρ, fun z t a => (hspec z t a).1,
    fun j => gammaDiamond_repaired_scalar_graph hY (hg j) hρ hm, ?_⟩
  obtain ⟨c, hc0, hc⟩ := I.section2.nontrivial
  have hd0 : O.valuation d ≠ 0 := ne_of_gt (zero_le.trans_lt heγ)
  intro j z t y hy
  let A := Y z t
  let G := {w : Fin (n + 1) → K | w 0 ∈ openDisc O (y 0) (O.valuation d)}
  have hyG : y ∈ G := mem_openDisc_center O hd0 _
  have hG : G ∈ 𝓝 y := ((isOpen_openDisc hO.out hc0 hc _ hd0).preimage
    (continuous_apply 0)).mem_nhds hyG
  by_cases hhit : (B z t ∩ openDisc O (y 0) (O.valuation d)).Nonempty
  · have htail : Continuous (Fin.tail : (Fin (n + 1) → K) → Fin n → K) :=
      continuous_pi fun i => continuous_apply i.succ
    have hmem : MapsTo (fun w => Fin.tail w) (A ∩ G)
        {w | Fin.cons (ρ z t (y 0)) w ∈ A} := by
      rintro w ⟨hwA, hwG⟩
      have h : Fin.cons (ρ z t (w 0)) (Fin.tail w) ∈ A := hm z t hwA
      rwa [hconst z t (y 0) (w 0) hhit hwG] at h
    have hcomp : ContinuousOn (fun w => f j z t (Fin.cons (ρ z t (y 0)) (Fin.tail w))) (A ∩ G) :=
      (hcont j z t (ρ z t (y 0))).comp htail.continuousOn hmem
    have hd := (continuousWithinAt_inter hG).mp (hcomp y ⟨hy, hyG⟩)
    refine hd.congr_of_eventuallyEq_of_mem ?_ hy
    filter_upwards [mem_nhdsWithin_of_mem_nhds hG (t := A)] with w hw
    rw [hconst z t (y 0) (w 0) hhit hw]
  · have hyB : y 0 ∉ B z t := fun h => hhit ⟨_, h, hyG⟩
    refine (hgood j z t y hy hyB).congr_of_eventuallyEq_of_mem ?_ hy
    filter_upwards [mem_nhdsWithin_of_mem_nhds hG (t := A)] with w hw
    have hh : ¬ (B z t ∩ openDisc O (w 0) (O.valuation d)).Nonempty :=
      openDisc_change_center O hw ▸ hhit
    rw [hfix z t (w 0) hh, Fin.cons_self_tail]

end FamilyContinuity

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
/-- Replacing the first coordinate commutes with updating the last coordinate. -/
private theorem gammaDiamond_replace_first_update_last {n : ℕ} (ρ : K → K)
    (a : Fin (n + 2) → K) (b : K) :
    Fin.cons (ρ (Function.update a (Fin.last (n + 1)) b 0))
        (Fin.tail (Function.update a (Fin.last (n + 1)) b)) =
      Function.update (Fin.cons (ρ (a 0)) (Fin.tail a)) (Fin.last (n + 1)) b := by
  obtain ⟨p, a, rfl⟩ := Fin.exists_cons a
  have h : Fin.last (n + 1) = (Fin.last n).succ := rfl
  simp only [h, ← Fin.cons_update, Fin.cons_zero, Fin.tail_cons]

section UnaryAnalytic

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [TopologicalSpace K]
  [OrderTopology K] {O : ValuationSubring K}

private theorem gammaDiamond_derivative_nonneg_of_strictMono {f : K → K} {x d l u : K}
    (hm : StrictMonoOn f (Ioo l u)) (hx : x ∈ Ioo l u)
    (hd : HasOrderDerivativeAt f x d) : 0 ≤ d := by
  have ht : Tendsto (fun t => (f (x + t) - f x) / t) (𝓝[>] 0) (𝓝 d) :=
    (hasOrderDerivAt_iff_hasOrderDerivativeAt.mpr hd).mono_left
      (nhdsWithin_mono _ fun _ ht => ne_of_gt ht)
  apply ge_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hx.2)] with t ht
  have hxt : x + t ∈ Ioo l u := ⟨by linarith [ht.1, hx.1], by linarith [ht.2]⟩
  exact div_nonneg (sub_nonneg.mpr (hm hx hxt (lt_add_of_pos_right x ht.1)).le) ht.1.le

private theorem gammaDiamond_derivative_nonpos_of_strictAnti {f : K → K} {x d l u : K}
    (hm : StrictAntiOn f (Ioo l u)) (hx : x ∈ Ioo l u)
    (hd : HasOrderDerivativeAt f x d) : d ≤ 0 := by
  have ht : Tendsto (fun t => (f (x + t) - f x) / t) (𝓝[>] 0) (𝓝 d) :=
    (hasOrderDerivAt_iff_hasOrderDerivativeAt.mpr hd).mono_left
      (nhdsWithin_mono _ fun _ ht => ne_of_gt ht)
  apply le_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hx.2)] with t ht
  have hxt : x + t ∈ Ioo l u := ⟨by linarith [ht.1, hx.1], by linarith [ht.2]⟩
  exact div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (hm hx hxt (lt_add_of_pos_right x ht.1)).le) ht.1.le

variable {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O} {F : OrderedFieldTerms L} {hO : IsOrderConvex O}

/-- Near a point where the derivatives have one signed value off a finite set, the secants have
that signed value, the map is strictly monotone, and it has the intermediate value property. -/
private theorem gammaDiamond_local_signed_quotients (I : Section2Inputs K L O hO P F)
    {A : Set K} (hA : IsOpen A) {f : K → K}
    (hf : letI := convexStructure O L
      Def (convexLanguage L) {w : Fin 1 ⊕ Fin 1 → K |
        w (.inl 0) ∈ A ∧ f (w (.inl 0)) = w (.inr 0)})
    (hcont : ContinuousOn f A) (hinj : InjOn f A) {a l u d : K}
    (ha : a ∈ Ioo l u) (hsub : Ioo l u ⊆ A) (hd : d ≠ 0)
    {N : Set K} (hN : N.Finite)
    (hD : ∀ x ∈ Ioo l u, x ∉ N → ∀ e, HasOrderDerivativeAt f x e →
      signedValuation O hO e = signedValuation O hO d) :
    ∃ ε, 0 < ε ∧ Ioo (a - ε) (a + ε) ⊆ Ioo l u ∧ HasIVTOn f (Ioo (a - ε) (a + ε)) ∧
      (StrictMonoOn f (Ioo (a - ε) (a + ε)) ∨ StrictAntiOn f (Ioo (a - ε) (a + ε))) ∧
      (∀ x ∈ Ioo (a - ε) (a + ε), ∀ y ∈ Ioo (a - ε) (a + ε),
        O.valuation (f y - f x) = O.valuation (y - x) * O.valuation d) ∧
      ∀ x ∈ Ioo (a - ε) (a + ε), ∀ y ∈ Ioo (a - ε) (a + ε), x ≠ y →
        signedValuation O hO ((f y - f x) / (y - x)) = signedValuation O hO d := by
  obtain ⟨M, hM, hMgood⟩ := exists_finite_nonC1 I hf hinj
  let B := (N ∪ M) \ {a}
  have hB : B.Finite := (hN.union hM).sdiff
  have hne : a ∈ Bᶜ := fun h => h.2 rfl
  have hJ : Ioo l u ∩ Bᶜ ∈ 𝓝 a :=
    inter_mem (Ioo_mem_nhds ha.1 ha.2) (hB.isClosed.isOpen_compl.mem_nhds hne)
  obtain ⟨l', u', ha', hsub'⟩ := mem_nhds_iff_exists_Ioo_subset.mp hJ
  have hxN {x : K} (hx : x ∈ Ioo l' u') (hxa : x ≠ a) : x ∉ N :=
    fun hn => (hsub' hx).2 ⟨Or.inl hn, hxa⟩
  have hxM {x : K} (hx : x ∈ Ioo l' u') (hxa : x ≠ a) : x ∉ M :=
    fun hm => (hsub' hx).2 ⟨Or.inr hm, hxa⟩
  have hval x (hx : x ∈ Ioo l' u') hxa e (h : HasOrderDerivativeAt f x e) :
      O.valuation e = O.valuation d :=
    ((signedValuation_eq_iff O hO _ _).mp (hD x (hsub' hx).1 (hxN hx hxa) e h)).2
  obtain ⟨ε, hε, hJ', _, hivt, hmono, hQ⟩ :=
    local_quotient_data I hA hf hcont hinj (hsub ha) ha'
      (fun _ hx => hsub (hsub' hx).1) hval
  obtain ⟨b, hb⟩ := exists_between (lt_add_of_pos_right a hε)
  have hbJ : b ∈ Ioo (a - ε) (a + ε) := ⟨(sub_lt_self a hε).trans hb.1, hb.2⟩
  obtain ⟨e, he⟩ := (hMgood b (hsub (hsub' (hJ' hbJ)).1) (hxM (hJ' hbJ) hb.1.ne')).1
  obtain ⟨hsign, hve⟩ := (signedValuation_eq_iff O hO _ _).mp
    (hD b (hsub' (hJ' hbJ)).1 (hxN (hJ' hbJ) hb.1.ne') e he)
  have he0 : e ≠ 0 := (map_ne_zero O.valuation).mp (hve.trans_ne ((map_ne_zero _).mpr hd))
  refine ⟨ε, hε, fun _ hx => (hsub' (hJ' hx)).1, hivt, hmono, hQ, ?_⟩
  intro x hx y hy hxy
  apply (signedValuation_eq_iff O hO _ _).mpr
  refine ⟨?_, by rw [map_div₀, hQ x hx y hy, mul_comm,
    mul_div_cancel_right₀ _ ((map_ne_zero _).mpr (sub_ne_zero.mpr hxy.symm))]⟩
  rcases hmono with hm | hm
  · rw [← hsign, sign_pos
      (lt_of_le_of_ne (gammaDiamond_derivative_nonneg_of_strictMono hm hbJ he) he0.symm)]
    apply sign_pos
    rcases lt_or_gt_of_ne hxy with hxy | hyx
    · exact div_pos (sub_pos.mpr (hm hx hy hxy)) (sub_pos.mpr hxy)
    · exact div_pos_of_neg_of_neg (sub_neg.mpr (hm hy hx hyx)) (sub_neg.mpr hyx)
  · rw [← hsign, sign_neg
      (lt_of_le_of_ne (gammaDiamond_derivative_nonpos_of_strictAnti hm hbJ he) he0)]
    apply sign_neg
    rcases lt_or_gt_of_ne hxy with hxy | hyx
    · exact div_neg_of_neg_of_pos (sub_neg.mpr (hm hx hy hxy)) (sub_pos.mpr hxy)
    · exact div_neg_of_pos_of_neg (sub_pos.mpr (hm hy hx hyx)) (sub_neg.mpr hyx)

omit [OrderTopology K] in
private theorem gammaDiamond_def_secant_curve (I : Section2Inputs K L O hO P F)
    {A : Set K} {f : K → K}
    (hf : letI := convexStructure O L
      Def (convexLanguage L) {w : Fin 1 ⊕ Fin 1 → K |
        w (.inl 0) ∈ A ∧ f (w (.inl 0)) = w (.inr 0)})
    {a ε : K} (hA : ∀ t ∈ Ioo 0 ε, a + t ∈ A) :
    letI := convexStructure O L
    Def (convexLanguage L) (curveGraph (Ioo 0 ε)
      (fun t (_ : Fin 1) => (f (a + t) - f a) / t)) := by
  let := convexStructure O L
  let V := (Unit ⊕ Fin 1) ⊕ Fin 2
  let t : V := .inl (.inl ())
  let z : V := .inl (.inr 0)
  let x : V := .inr 0
  let y : V := .inr 1
  let H := I.curve
  have hx : Def (convexLanguage L) {v : V → K | v x - a = v t} :=
    def_rel₂ (R := (· = ·)) def_eq_diagonal (H.isDefTerm_sub
      (isDefTerm_coord x) (isDefTerm_const a)) (isDefTerm_coord t)
  have hy : Def (convexLanguage L) {v : V → K | v x ∈ A ∧ f (v x) = v y} :=
    hf.preimage_comp (Sum.elim (fun _ => x) (fun _ => y))
  have hdom : Def (convexLanguage L) {v : V → K | v t ∈ Ioo 0 ε} :=
    (H.def_lt (isDefTerm_const 0) (isDefTerm_coord t)).inter
      (H.def_lt (isDefTerm_coord t) (isDefTerm_const ε))
  have hz : Def (convexLanguage L) {v : V → K | v y - f a = v z * v t} :=
    def_rel₂ (R := (· = ·)) def_eq_diagonal
      (H.isDefTerm_sub (isDefTerm_coord y) (isDefTerm_const (f a)))
      (IsDefTerm.comp₂ (F := (· * ·)) (def_mul_of_terms F I.terms).toConvex
        (isDefTerm_coord z) (isDefTerm_coord t))
  convert ((hdom.inter (hx.inter (hy.inter hz))).exists_of_finite (β := Fin 2)) using 1
  ext v
  simp only [curveGraph, mem_ofPred_eq, mem_inter_iff, t, z, x, y, V, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨ht, he⟩
    refine ⟨![a + v (.inl ()), f (a + v (.inl ()))], ht, by simp, ⟨hA _ ht, rfl⟩, ?_⟩
    have he' := congrFun he 0
    change (f (a + v (.inl ())) - f a) / v (.inl ()) = v (.inr 0) at he'
    exact (div_eq_iff ht.1.ne').mp he'
  · rintro ⟨w, ht, hx, ⟨_, hy⟩, hz⟩
    refine ⟨ht, funext fun j => ?_⟩
    have hx' : a + v (.inl ()) = w 0 := by linarith
    have hj : j = 0 := Fin.fin_one_eq_zero j
    rw [hx', hy, hj]
    exact (div_eq_iff ht.1.ne').mpr hz

/-- Convergence of the right secants at a point. -/
private abbrev RightSecant {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [TopologicalSpace K] (f : K → K) (a d : K) : Prop :=
  Tendsto (fun t => (f (a + t) - f a) / t) (𝓝[>] 0) (𝓝 d)

/-- The right limit of a definable secant curve of one nonzero signed value exists and has
that signed value. -/
private theorem gammaDiamond_exists_signed_secant_limit (I : Section2Inputs K L O hO P F)
    {A : Set K} {f : K → K}
    (hf : letI := convexStructure O L
      Def (convexLanguage L) {w : Fin 1 ⊕ Fin 1 → K |
        w (.inl 0) ∈ A ∧ f (w (.inl 0)) = w (.inr 0)})
    {a ε d : K} (hε : 0 < ε) (hd : d ≠ 0) (hA : ∀ t ∈ Ioo 0 ε, a + t ∈ A)
    (hQ : ∀ t ∈ Ioo 0 ε,
      signedValuation O hO ((f (a + t) - f a) / t) = signedValuation O hO d) :
    ∃ e, Tendsto (fun t => (f (a + t) - f a) / t) (𝓝[>] 0) (𝓝 e) ∧
      signedValuation O hO e = signedValuation O hO d := by
  let := convexStructure O L
  obtain ⟨c, hc0, hc⟩ := I.nontrivial
  let q (t : K) := (f (a + t) - f a) / t
  have hδ : O.valuation d ≠ 0 := (map_ne_zero O.valuation).mpr hd
  have hval t ht : O.valuation (q t) = O.valuation d :=
    ((signedValuation_eq_iff O hO _ _).mp (hQ t ht)).2
  have hbound : IsOrderBounded ((fun t (_ : Fin 1) => q t) '' Ioo 0 ε) := by
    refine ⟨|d / c|, ?_⟩
    rintro _ ⟨t, ht, rfl⟩ j
    apply (abs_lt_abs_of_valuation_lt hO ?_).le
    rw [hval t ht, map_div₀]
    exact (lt_div_iff₀ (pos_iff_ne_zero.mpr ((map_ne_zero _).mpr hc0))).mpr
      (mul_lt_of_lt_one_right (pos_iff_ne_zero.mpr hδ) hc)
  obtain ⟨g, hg⟩ := I.curve.limit_zero ε hε _ (gammaDiamond_def_secant_curve I hf hA) hbound
  use g 0
  have hT : Tendsto q (𝓝[>] (0 : K)) (𝓝 (g 0)) := (continuous_apply 0).tendsto g |>.comp hg
  refine ⟨hT, ?_⟩
  have ht : ∀ᶠ t in 𝓝[>] (0 : K), t ∈ Ioo 0 ε := Ioo_mem_nhdsGT hε
  have hg0 : g 0 ≠ 0 := by
    intro he
    obtain ⟨z, hz0, hz⟩ := exists_valuation_lt hc0 hc hδ
    have hs : ∀ᶠ t in 𝓝[>] (0 : K), q t ∈ Ioo (-|z|) |z| :=
      hT.eventually (he.symm ▸ Ioo_mem_nhds (neg_lt_zero.mpr (abs_pos.mpr hz0)) (abs_pos.mpr hz0))
    obtain ⟨t, ht, hs⟩ := (ht.and hs).exists
    have h := (valuation_le_of_abs_le_abs O hO (abs_lt.mpr hs).le).trans_lt hz
    rw [hval t ht] at h
    exact (lt_irrefl (O.valuation d)) h
  obtain ⟨t, htm, hte⟩ := (ht.and (hT.eventually
    (GeneralizedEuler.Section3.eventually_rv_eq O hO (abs_pos.mpr hc0)
      (by rwa [valuation_abs]) hg0))).exists
  rw [signedValuation_eq_signedValue_rv hO (g 0), ← hte, ← signedValuation_eq_signedValue_rv]
  exact hQ t htm

omit [LinearOrder K] [IsStrictOrderedRing K] [TopologicalSpace K] [OrderTopology K] in
private theorem openDisc_rev {γ : O.ValueGroup} {p q : K} (h : q ∈ openDisc O p γ) :
    p ∈ openDisc O q γ := by
  change O.valuation (p - q) < γ
  rw [← neg_sub, Valuation.map_neg]
  exact h

section Patches

variable (O)

/-- A patch consists of the centered open discs whose radii satisfy the chosen condition. -/
private def gammaDiamondPatch (Q : K → O.ValueGroup → Prop) (a : K) : Set K :=
  {x | ∃ ρ, ρ ≠ 0 ∧ Q a ρ ∧ x ∈ openDisc O a ρ}

variable {O} {Q : K → O.ValueGroup → Prop}

omit [LinearOrder K] [IsStrictOrderedRing K] [TopologicalSpace K] [OrderTopology K] in
/-- A patch is the union of its admissible discs. -/
private theorem gammaDiamond_patch_eq_iUnion (a : K) :
    gammaDiamondPatch O Q a = ⋃ r ∈ {ρ | ρ ≠ 0 ∧ Q a ρ}, openDisc O a r := by
  ext x
  simp only [gammaDiamondPatch, mem_ofPred_eq, mem_iUnion₂]
  exact ⟨fun ⟨r, hr, hQ, hx⟩ => ⟨r, ⟨hr, hQ⟩, hx⟩,
    fun ⟨r, ⟨hr, hQ⟩, hx⟩ => ⟨r, hr, hQ, hx⟩⟩

/-- Every union of nonempty open discs with one center is clopen. -/
private theorem gammaDiamond_isClopen_patch (hO : IsOrderConvex O) {c : K}
    (hc0 : c ≠ 0) (hc : O.valuation c < 1) (a : K) :
    IsClopen (gammaDiamondPatch O Q a) := by
  refine ⟨?_, (IntegrationTCVF.Section4.gammaDiamond_patch_eq_iUnion a) ▸ ?_⟩
  · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    by_cases hxa : x = a
    · subst x
      exact Filter.univ_mem' fun x ⟨r, hr, hQ, _⟩ =>
        hx ⟨r, hr, hQ, mem_openDisc_center O hr a⟩
    · have hval : O.valuation (x - a) ≠ 0 := (map_ne_zero _).mpr (sub_ne_zero.mpr hxa)
      have hD : openDisc O x (O.valuation (x - a)) ∈ 𝓝 x :=
        (isOpen_openDisc hO hc0 hc _ hval).mem_nhds (mem_openDisc_center O hval _)
      refine mem_of_superset hD fun y hy ⟨r, hr, hQ, hyr⟩ => hx ⟨r, hr, hQ, ?_⟩
      change O.valuation (y - x) < O.valuation (x - a) at hy
      have heq : O.valuation (y - a) = O.valuation (x - a) := by
        simpa only [add_comm (x - a), sub_add_sub_cancel] using O.valuation.map_add_eq_of_lt_left hy
      change O.valuation (y - a) < r at hyr
      change O.valuation (x - a) < r
      simpa only [heq] using hyr
  · exact isOpen_biUnion fun r hr => isOpen_openDisc hO hc0 hc a hr.1

omit [LinearOrder K] [IsStrictOrderedRing K] [TopologicalSpace K] [OrderTopology K] in
/-- Centered patches that exclude one another's centers are disjoint. -/
private theorem gammaDiamond_disjoint_patch {a b : K}
    (ha : ∀ ρ, Q a ρ → b ∉ openDisc O a ρ)
    (hb : ∀ ρ, Q b ρ → a ∉ openDisc O b ρ) :
    Disjoint (gammaDiamondPatch O Q a) (gammaDiamondPatch O Q b) := by
  rw [Set.disjoint_left]
  rintro x ⟨r, hr, hQr, hxr⟩ ⟨s, hs, hQs, hxs⟩
  rcases le_total r s with hrs | hsr
  · exact hb s hQs (openDisc_subset_of_mem hxs hrs (openDisc_rev hxr))
  · exact ha r hQr (openDisc_subset_of_mem hxr hsr (openDisc_rev hxs))

omit [LinearOrder K] [IsStrictOrderedRing K] [TopologicalSpace K] [OrderTopology K] in
/-- Equality of images on the constituent discs implies equality of images on a patch. -/
private theorem gammaDiamond_image_patch {f g : K → K} {a : K}
    (h : ∀ r, r ≠ 0 → Q a r → f '' openDisc O a r = g '' openDisc O a r) :
    f '' gammaDiamondPatch O Q a = g '' gammaDiamondPatch O Q a := by
  simp only [IntegrationTCVF.Section4.gammaDiamond_patch_eq_iUnion, image_iUnion₂]
  exact iUnion_congr fun r => iUnion_congr fun hr => h r hr.1 hr.2

/-- A finite family of disjoint clopen patches can be replaced by affine maps with matching
images. The new derivative is given by the slopes on the patches and by the old derivative
elsewhere. -/
private theorem gammaDiamond_adjust_clopen {A : Set K} {f d₀ : K → K} {ι : Type*} [Finite ι]
    (a d : ι → K) (D : ι → Set K) (hcl : ∀ i, IsClopen (D i)) (hsub : ∀ i, D i ⊆ A)
    (hdisj : Pairwise fun i j => Disjoint (D i) (D j)) (hd : ∀ i, d i ≠ 0)
    (hinj : InjOn f A) (himg : ∀ i, f '' D i = (fun x => f (a i) + d i * (x - a i)) '' D i)
    (hder : ∀ x ∈ A, x ∉ (⋃ i, D i) →
      HasOrderDerivativeAt f x (d₀ x) ∧ ContinuousAt d₀ x) :
    ∃ g e : K → K, BijOn g A (f '' A) ∧
      (∀ i, ∀ x ∈ D i, g x = f (a i) + d i * (x - a i) ∧ e x = d i) ∧
      (∀ x, x ∉ (⋃ i, D i) → g x = f x ∧ e x = d₀ x) ∧
      (∀ x ∈ A, HasOrderDerivativeAt g x (e x)) ∧ ContinuousOn e A := by
  classical
  let W := ⋃ i, D i
  let aff (i : ι) (x : K) := f (a i) + d i * (x - a i)
  let g (x : K) := if hx : ∃ i, x ∈ D i then aff hx.choose x else f x
  let e (x : K) := if hx : ∃ i, x ∈ D i then d hx.choose else d₀ x
  have hon i x (hx : x ∈ D i) : g x = aff i x ∧ e x = d i := by
    have h : ∃ j, x ∈ D j := ⟨i, hx⟩
    have he : h.choose = i := by
      by_contra hne
      exact Set.disjoint_left.mp (hdisj hne) h.choose_spec hx
    simp only [g, e, dite_eq_left h, he, and_self]
  have hoff x (hx : x ∉ W) : g x = f x ∧ e x = d₀ x := by
    have hn : ¬ ∃ i, x ∈ D i := fun h => hx (mem_iUnion.mpr h)
    simp only [g, e, dite_eq_right hn, and_self]
  have hpiece (i : ι) : BijOn g (D i) (f '' D i) := by
    have hi : Function.Injective (aff i) := fun x y he => by
      have hs : x - a i = y - a i := mul_left_cancel₀ (hd i) (add_left_cancel he)
      exact sub_left_injective hs
    rw [himg i]
    exact hi.injOn.bijOn_image.congr (fun x hx => (hon i x hx).1.symm)
  have hWsub : W ⊆ A := iUnion_subset hsub
  have hWbij : BijOn g W (f '' W) := by
    change BijOn g (⋃ i, D i) (f '' (⋃ i, D i))
    rw [image_iUnion]
    refine bijOn_iUnion hpiece ?_
    intro x hx y hy he
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hy
    by_cases hij : i = j
    · subst j
      exact (hpiece i).injOn hi hj he
    · exact (Set.disjoint_left.mp ((hdisj hij).image hinj (hsub i) (hsub j))
        ((hpiece i).mapsTo hi) (he ▸ (hpiece j).mapsTo hj)).elim
  have hoffbij : BijOn g (A \ W) (f '' (A \ W)) :=
    (hinj.mono sdiff_subset).bijOn_image.congr (fun x hx => (hoff x hx.2).1.symm)
  have hbij : BijOn g A (f '' A) := by
    rw [← union_sdiff_cancel hWsub, image_union]
    apply hWbij.union hoffbij
    have hd := disjoint_sdiff_right.image hinj hWsub sdiff_subset
    rintro x (hx | hx) y (hy | hy) he
    · exact hWbij.injOn hx hy he
    · exact (Set.disjoint_left.mp hd (hWbij.mapsTo hx) (he ▸ hoffbij.mapsTo hy)).elim
    · exact (Set.disjoint_left.mp hd (hWbij.mapsTo hy) (he ▸ hoffbij.mapsTo hx)).elim
    · exact hoffbij.injOn hx hy he
  refine ⟨g, e, hbij, hon, hoff, ?_⟩
  have hW : IsClosed W := isClosed_iUnion_of_finite fun i => (hcl i).1
  suffices ∀ x ∈ A, HasOrderDerivativeAt g x (e x) ∧ ContinuousAt e x from
    ⟨fun x hx => (this x hx).1, fun x hx => (this x hx).2.continuousWithinAt⟩
  intro x hx
  by_cases hw : x ∈ W
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hw
    have hNhds := (hcl i).2.mem_nhds hi
    refine ⟨?_, (continuousAt_const (y := d i)).congr ?_⟩
    · rw [(hon i x hi).2, ← hasOrderDerivAt_iff_hasOrderDerivativeAt]
      apply hasOrderDerivAt_of_eventuallyEq_affine (c := f (a i)) (e := a i)
      filter_upwards [hNhds] with y hy
      exact (hon i y hy).1
    · filter_upwards [hNhds] with y hy
      exact (hon i y hy).2.symm
  · have hNhds := hW.isOpen_compl.mem_nhds (show x ∈ Wᶜ from hw)
    obtain ⟨hD, hC⟩ := hder x hx hw
    refine ⟨?_, hC.congr ?_⟩
    · rw [(hoff x hw).2, ← hasOrderDerivAt_iff_hasOrderDerivativeAt]
      refine (hasOrderDerivAt_iff_hasOrderDerivativeAt.mpr hD).congr_of_eventuallyEq ?_
      filter_upwards [hNhds] with y hy
      exact (hoff y hy).1.symm
    · filter_upwards [hNhds] with y hy
      exact (hoff y hy).2.symm

end Patches

/-- The points at which a unary map has no continuously varying derivative. -/
private def gammaDiamondNonC1 (A : Set K) (f : K → K) : Set K :=
  {x ∈ A | ¬ ((∃ e, HasOrderDerivativeAt f x e) ∧ ContinuousAt (derivFun f) x)}

/-- A repair disc stays within the source and target radii, excludes other exceptional
centers, and has the same image under the original map and the affine replacement. -/
private def gammaDiamondRepairRadius {A N : Set K} (f : K → K)
    (q : K → WithZero (SignedValueGroup O)) (r s : O.ValueGroup) (a d : K)
    (ρ : O.ValueGroup) : Prop :=
  openDisc O a ρ ⊆ A ∧ ρ ≤ r ∧
    (∀ b ∈ N, b ∈ openDisc O a ρ → b = a) ∧
    (∀ x ∈ openDisc O a ρ, q x = q a ∧ f x ∈ openDisc O (f a) s) ∧
    f '' openDisc O a ρ = openDisc O (f a) (ρ * O.valuation d)

/-- The union of the admissible repair discs for the specified slope. -/
private abbrev repairPatch (A B : Set K) (f : K → K)
    (q : K → WithZero (SignedValueGroup O)) (r s : O.ValueGroup) (a d : K) :=
  gammaDiamondPatch O (fun b ρ => gammaDiamondRepairRadius (A := A) (N := B) f q r s b d ρ) a

/-- A point in a repair patch with its center and right secant slope. -/
private abbrev repairWitness (A B : Set K) (f : K → K)
    (q : K → WithZero (SignedValueGroup O)) (r s : O.ValueGroup) (x a d : K) : Prop :=
  a ∈ B ∧ a ∈ A ∧ RightSecant f a d ∧ x ∈ repairPatch A B f q r s a d

/-- A unary continuous definable injection with locally constant prescribed signed derivative
off a finite set has a bijective repair with continuous derivative. The repair is determined
by the right secant limits and the unions of the admissible repair discs. -/
private theorem gammaDiamond_adjust_unary (I : Section2Inputs K L O hO P F)
    {A : Set K} (hA : IsOpen A) {f : K → K}
    (hf : letI := convexStructure O L
      Def (convexLanguage L) {w : Fin 1 ⊕ Fin 1 → K |
        w (.inl 0) ∈ A ∧ f (w (.inl 0)) = w (.inr 0)})
    (hcont : ContinuousOn f A) (hinj : InjOn f A)
    {N : Set K} (hN : N.Finite) {q : K → WithZero (SignedValueGroup O)}
    (hq0 : ∀ a ∈ A, q a ≠ 0)
    (hder : ∀ a ∈ A, a ∉ N → ∀ e, HasOrderDerivativeAt f a e →
      signedValuation O hO e = q a)
    {r s : O.ValueGroup} (hr : r ≠ 0) (hs : s ≠ 0)
    (hq : ∀ a ∈ A, ∀ᶠ x in 𝓝 a, q x = q a) :
    let B := (A ∩ N) ∪ gammaDiamondNonC1 A f
    ∃ d g e : K → K,
      (∀ a ∈ B, RightSecant f a (d a)) ∧
      BijOn g A (f '' A) ∧
      (∀ a ∈ B, ∀ x ∈ repairPatch A B f q r s a (d a),
        g x = f a + d a * (x - a) ∧ e x = d a) ∧
      (∀ x, (∀ a ∈ B, x ∉ repairPatch A B f q r s a (d a)) →
        g x = f x ∧ e x = derivFun f x) ∧
      (∀ x ∈ A, HasOrderDerivativeAt g x (e x) ∧ signedValuation O hO (e x) = q x ∧
        g x ∈ openDisc O (f x) s) ∧ ContinuousOn e A := by
  classical
  dsimp only
  let B := (A ∩ N) ∪ gammaDiamondNonC1 A f
  obtain ⟨c, hc0, hc⟩ := I.nontrivial
  have : DenselyOrdered O.ValueGroup := denselyOrdered_valueGroup
    (fun x hx => exists_mul_self_eq_of_isOMinimal F I.terms I.omin hx) hc0 hc
  obtain ⟨M, hM, hMgood⟩ := exists_finite_nonC1 I hf hinj
  have hB : B.Finite := (hN.inter_of_right A).union (hM.subset fun x hx => by
    by_contra h
    exact hx.2 (hMgood x hx.1 h))
  have hBA : B ⊆ A := fun _ h => h.elim And.left And.left
  have hloc a (ha : a ∈ B) :
      ∃ d, RightSecant f a d ∧
        signedValuation O hO d = q a ∧
        ∃ ρ, ρ ≠ 0 ∧ gammaDiamondRepairRadius (A := A) (N := B) f q r s a d ρ := by
    have haA := hBA ha
    obtain ⟨v, hv⟩ := GeneralizedEuler.Section2.signedValuation_surjective O hO (q a)
    have hv0 : v ≠ 0 := (map_ne_zero (signedValuation O hO)).mp (hv.trans_ne (hq0 a haA))
    obtain ⟨l, u, hau, hIoo⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      (inter_mem (hA.mem_nhds haA) (hq a haA))
    obtain ⟨ε, hε, hsub, hivt, hmono, hQ, hQs⟩ :=
      gammaDiamond_local_signed_quotients I hA hf hcont hinj hau
        (fun x hx => (hIoo hx).1) hv0 hN
        (fun x hx hxN e hd => (hder x (hIoo hx).1 hxN e hd).trans ((hIoo hx).2.trans hv.symm))
    have haε : a ∈ Ioo (a - ε) (a + ε) := ⟨sub_lt_self a hε, lt_add_of_pos_right a hε⟩
    have hat {t : K} (ht : t ∈ Ioo 0 ε) : a + t ∈ Ioo (a - ε) (a + ε) :=
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hRsec t (ht : t ∈ Ioo 0 ε) :
        signedValuation O hO ((f (a + t) - f a) / t) = signedValuation O hO v := by
      simpa only [add_sub_cancel_left] using
        (hQs a haε (a + t) (hat ht) (lt_add_of_pos_right a ht.1).ne)
    obtain ⟨d, hT, hd⟩ := gammaDiamond_exists_signed_secant_limit I hf hε hv0
      (fun _ ht => (hIoo (hsub (hat ht))).1) hRsec
    have hdv := ((signedValuation_eq_iff O hO _ _).mp hd).2
    let U := Ioo (a - ε) (a + ε) ∩ (B \ {a})ᶜ
    have hU : U ∈ 𝓝 a :=
      inter_mem (isOpen_Ioo.mem_nhds haε) (hB.sdiff.isClosed.isOpen_compl.mem_nhds (by simp))
    have hFnhds : f ⁻¹' openDisc O (f a) s ∈ 𝓝 a :=
      (hcont.continuousAt (hA.mem_nhds haA)).preimage_mem_nhds
        ((isOpen_openDisc hO hc0 hc _ hs).mem_nhds (mem_openDisc_center O hs _))
    obtain ⟨l', u', ha', hIoo'⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem hU hFnhds)
    obtain ⟨τ, hτ, hτsub⟩ := exists_openDisc_subset_of_isOpen hO isOpen_Ioo ha'
    have hmin0 := (lt_min (pos_iff_ne_zero.mpr hτ) (pos_iff_ne_zero.mpr hr)).ne'
    refine ⟨d, hT, hd.trans hv, min τ r, hmin0, ?_⟩
    have hmin {x : K} (hx : x ∈ openDisc O a (min τ r)) :
        x ∈ U ∩ f ⁻¹' openDisc O (f a) s :=
      hIoo' (hτsub (openDisc_mono' a (min_le_left _ _) hx))
    have hJ : openDisc O a (min τ r) ⊆ Ioo (a - ε) (a + ε) :=
      fun _ hx => (hmin hx).1.1
    refine ⟨(fun x hx => (hIoo (hsub (hJ hx))).1), min_le_right _ _, ?_, ?_, ?_⟩
    · intro b hb hdisc
      by_contra hne
      exact (hmin hdisc).1.2 ⟨hb, hne⟩
    · exact fun x hx => ⟨(hIoo (hsub (hJ hx))).2, (hmin hx).2⟩
    · rw [hdv]
      exact image_openDisc_eq_of_quotients hO ((map_ne_zero _).mpr hv0) hQ hmono hivt hmin0 hJ
  choose! d hd using hloc
  let Q (a : K) := gammaDiamondRepairRadius (A := A) (N := B) f q r s a (d a)
  let D (a : B) := gammaDiamondPatch O Q a
  have hDsub (a : B) : D a ⊆ A := by
    rintro x ⟨ρ, hp, hR, hx⟩
    exact hR.1 hx
  have hDb (a : B) : (a : K) ∈ D a := by
    obtain ⟨ρ, hρ, hQ⟩ := (hd a a.2).2.2
    exact ⟨ρ, hρ, hQ, mem_openDisc_center O hρ _⟩
  have hDdisj : Pairwise fun a b : B => Disjoint (D a) (D b) := by
    intro a b hab
    refine gammaDiamond_disjoint_patch (Q := Q) ?_ ?_
    · exact fun _ hR hx => hab (Subtype.ext ((hR.2.2.1 b b.2 hx).symm))
    · exact fun _ hR hx => hab (Subtype.ext (hR.2.2.1 a a.2 hx))
  have hd₀ (a : B) : d a ≠ 0 := (map_ne_zero _).mp ((hd a a.2).2.1.trans_ne (hq0 a (hBA a.2)))
  have hDimg (a : B) : f '' D a = (fun x => f a + d a * (x - a)) '' D a := by
    apply gammaDiamond_image_patch
    intro ρ _ hR
    rw [hR.2.2.2.2, image_openDisc_affine (hd₀ a)]
  have hgood x (hx : x ∈ A) (hn : x ∉ ⋃ a, D a) :
      x ∉ N ∧ HasOrderDerivativeAt f x (derivFun f x) ∧ ContinuousAt (derivFun f) x := by
    have hxB : x ∉ B := fun hb => hn (mem_iUnion.mpr ⟨⟨x, hb⟩, hDb ⟨x, hb⟩⟩)
    have hh : (∃ e, HasOrderDerivativeAt f x e) ∧ ContinuousAt (derivFun f) x := by
      by_contra hn
      exact hxB (Or.inr ⟨hx, hn⟩)
    exact ⟨fun hn => hxB (Or.inl ⟨hx, hn⟩), derivFun_spec hh.1, hh.2⟩
  have : Finite B := hB.to_subtype
  obtain ⟨g, e, hbij, hon, hoff, heg, hec⟩ :=
    gammaDiamond_adjust_clopen (A := A) (f := f) (d₀ := derivFun f) Subtype.val
      (fun a : B => d a) D (fun _ => gammaDiamond_isClopen_patch hO hc0 hc _) hDsub
      hDdisj hd₀ hinj hDimg (fun x hx hn => (hgood x hx hn).2)
  refine ⟨d, g, e, fun a ha => (hd a ha).1, hbij, fun a ha => hon ⟨a, ha⟩, ?_, ?_, hec⟩
  · intro x hx
    refine hoff x (fun hn => ?_)
    obtain ⟨a, ha⟩ := mem_iUnion.mp hn
    exact hx a a.2 ha
  · intro x hx
    refine ⟨heg x hx, ?_⟩
    by_cases h : x ∈ ⋃ a, D a
    · obtain ⟨a, ⟨ρ, hρ, hR, hor⟩⟩ := mem_iUnion.mp h
      have hxD : x ∈ D a := ⟨ρ, hρ, hR, hor⟩
      have hD := hon a x hxD
      have heq : q x = q a := (hR.2.2.2.1 x hor).1
      have hfa : f x ∈ openDisc O (f a) s := (hR.2.2.2.1 x hor).2
      refine ⟨hD.2 ▸ (hd a a.2).2.1.trans heq.symm, ?_⟩
      have hgD : g x ∈ f '' openDisc O a ρ := by
        rw [hR.2.2.2.2, ← image_openDisc_affine (hd₀ a), hD.1]
        exact mem_image_of_mem _ hor
      obtain ⟨y, hy, hGy⟩ := hgD
      rw [openDisc_change_center O hfa, ← hGy]
      exact (hR.2.2.2.1 y hy).2
    · have hEq := hoff x h
      rw [hEq.1, hEq.2]
      exact ⟨hder x hx (hgood x hx h).1 _ (hgood x hx h).2.1, mem_openDisc_center O hs _⟩

end UnaryAnalytic

section UnaryDefinability

/-- The mixed graph of a scalar family on its unary domains. -/
private abbrev UnaryGraph {S : SortedSubstructure M₀} {I R : Type}
    (A : (I → K) → (R → RV0 O) → Set K)
    (f : (I → K) → (R → RV0 O) → K → K) :=
  MixedPred S (I := (I ⊕ Unit) ⊕ Unit) (R := R) fun v t =>
    v (.inl (.inr ())) ∈ A (v ∘ Sum.inl ∘ Sum.inl) t ∧
      f (v ∘ Sum.inl ∘ Sum.inl) t (v (.inl (.inr ()))) = v (.inr ())

/-- Membership in a family of unary sets. -/
private abbrev UnarySet {S : SortedSubstructure M₀} {I R : Type}
    (A : (I → K) → (R → RV0 O) → Set K) :=
  MixedPred S (I := I ⊕ Unit) (R := R) fun v t => v (.inr ()) ∈ A (v ∘ Sum.inl) t

private theorem gammaDiamond_tendsto_right_iff {A : Set K} {f : K → K} {a d : K}
    (hA : A ∈ 𝓝 a) :
    RightSecant f a d ↔
      ∀ ε > 0, ∃ u > a, ∀ b ∈ Ioo a u, b ∈ A →
        (f b - f a - d * (b - a)) ^ 2 < (ε * (b - a)) ^ 2 := by
  let q (t : K) := (f (a + t) - f a) / t
  have he {b ε : K} (hb : a < b) (hε : 0 < ε) :
      |q (b - a) - d| < ε ↔ (f b - f a - d * (b - a)) ^ 2 < (ε * (b - a)) ^ 2 := by
    have hp : 0 < b - a := sub_pos.mpr hb
    have hq : q (b - a) - d = (f b - f a - d * (b - a)) / (b - a) := by
      dsimp [q]
      rw [add_sub_cancel]
      field_simp
    rw [hq, sq_lt_sq, abs_div, abs_of_pos hp, div_lt_iff₀ hp, abs_of_pos (mul_pos hε hp)]
  constructor
  · intro h ε hε
    have hq : ∀ᶠ t in 𝓝[>] 0, q t ∈ Ioo (d - ε) (d + ε) :=
      h.eventually (Ioo_mem_nhds (sub_lt_self _ hε) (lt_add_of_pos_right _ hε))
    obtain ⟨δ, hδ, hsub⟩ := (nhdsGT_basis (0 : K)).mem_iff.mp hq
    refine ⟨a + δ, lt_add_of_pos_right a hδ, ?_⟩
    intro b hb _
    have ht := hsub (show b - a ∈ Ioo 0 δ from ⟨sub_pos.mpr hb.1, by linarith [hb.2]⟩)
    apply (he hb.1 hε).mp
    exact abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · intro h
    have h' : Continuous (fun t : K => a + t) := continuous_const.add continuous_id
    have hT : Tendsto (fun t : K => a + t) (𝓝 0) (𝓝 a) := by
      simpa only [add_zero] using h'.tendsto 0
    have hfa : ∀ᶠ t in 𝓝[>] (0 : K), a + t ∈ A :=
      (hT.mono_left nhdsWithin_le_nhds).eventually hA
    refine (nhds_basis_Ioo_pos d).tendsto_right_iff.mpr fun ε hε => ?_
    obtain ⟨u, hu, hh⟩ := h ε hε
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hu), hfa] with t ht hta
    have htu : a + t ∈ Ioo a u := ⟨lt_add_of_pos_right a ht.1, by linarith [ht.2]⟩
    have hq := abs_lt.mp ((he htu.1 hε).mpr (hh _ htu hta))
    rw [add_sub_cancel_left] at hq
    exact ⟨by linarith [hq.1], by linarith [hq.2]⟩

variable {F : OrderedFieldTerms L}

/-- Quantify the error bound for a secant using a definable graph for its endpoint values. -/
private theorem gammaDiamond_mixedPred_secant_formula {I R : Type} {S : SortedSubstructure M₀}
    {A : (I → K) → (R → RV0 O) → Set K}
    {f : (I → K) → (R → RV0 O) → K → K}
    (hf : UnaryGraph (S := S) A f)
    {Q : K → K → Prop} {D : K → K → K → Prop}
    {B : K → K → K → K → K → K → Prop}
    (hQ : MixedPred (S := S) (R := R) (I := ((I ⊕ Unit) ⊕ Unit) ⊕ Unit)
      (fun v _ => Q (v (.inl (.inl (.inr ())))) (v (.inr ()))))
    (hD : MixedPred (S := S) (R := R) (I := Fin 3)
      (fun v _ => D (v 0) (v 1) (v 2)))
    (hB : MixedPred (S := S) (R := R) (I := Fin 6)
      (fun v _ => B (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)))
    (hF : InterpretsOrderedFieldTerms (A := K) F) :
    MixedPred (S := S) (R := R) (I := (I ⊕ Unit) ⊕ Unit)
      (fun v t =>
        let z := v ∘ Sum.inl ∘ Sum.inl
        let a := v (.inl (.inr ()))
        a ∈ A z t ∧ ∀ ε > 0, ∃ δ, Q a δ ∧ ∀ b, D a δ b → b ∈ A z t →
          B a b (v (.inr ())) ε (f z t a) (f z t b)) := by
  let X := (I ⊕ Unit) ⊕ Unit
  let X₀ := X ⊕ Unit
  let X₁ := X₀ ⊕ Unit
  let X₂ := X₁ ⊕ Unit
  let W := X₂ ⊕ (Unit ⊕ Unit)
  let ι : X → W := Sum.inl ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl
  let a := ι (.inl (.inr ()))
  let d := ι (.inr ())
  let y₀ : W := .inl (.inl (.inl (.inr ())))
  let ε : W := .inl (.inl (.inr ()))
  let δ : W := .inl (.inr ())
  let b : W := .inr (.inl ())
  let y : W := .inr (.inr ())
  have hf₁ := MixedPred.comap hf (Sum.elim (Sum.elim (ι ∘ Sum.inl ∘ Sum.inl) (fun _ => b))
    (fun _ => y)) id
  have he := (((hD.comap ![a, δ, b] id).and hf₁).imp
    (MixedPred.comap hB ![a, b, d, ε, y₀, y] id)).forall_vf (Y := Unit ⊕ Unit)
  have hδ := ((hQ.comap (Sum.map (Sum.inl ∘ Sum.inl) id) id).and he).exists_vf (Y := Unit)
  have hε := ((MixedPred.pos hF (.inr () : X₁)).imp hδ).forall_vf (Y := Unit)
  have hf₀ := MixedPred.comap hf (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr : X → X₀) id
  refine (hf₀.and hε).exists_vf.congr fun v t => ?_
  let z := v ∘ Sum.inl ∘ Sum.inl
  let av := v (.inl (.inr ()))
  let dv := v (.inr ())
  change (∃ w : Unit → K, (av ∈ A z t ∧ f z t av = w ()) ∧
    ∀ ε : Unit → K, 0 < ε () → ∃ δ : Unit → K, Q av (δ ()) ∧
      ∀ w' : Unit ⊕ Unit → K, (D av (δ ()) (w' (.inl ())) ∧ w' (.inl ()) ∈ A z t ∧
        f z t (w' (.inl ())) = w' (.inr ())) →
          B av (w' (.inl ())) dv (ε ()) (w ()) (w' (.inr ()))) ↔ _
  constructor
  · rintro ⟨w, ⟨ha, hw⟩, h⟩
    refine ⟨ha, fun ε hε => ?_⟩
    obtain ⟨δ, hδ, hsub⟩ := h (fun _ => ε) hε
    refine ⟨δ (), hδ, fun b hb hba => ?_⟩
    have h := hsub (Sum.elim (fun _ => b) (fun _ => f (v ∘ Sum.inl ∘ Sum.inl) t b))
      ⟨hb, hba, rfl⟩
    simpa only [← hw, Sum.elim_inl, Sum.elim_inr] using h
  · rintro ⟨ha, h⟩
    refine ⟨fun _ => f (v ∘ Sum.inl ∘ Sum.inl) t (v (.inl (.inr ()))), ⟨ha, rfl⟩, ?_⟩
    intro ε hε
    obtain ⟨δ, hδ, hsub⟩ := h (ε ()) hε
    refine ⟨fun _ => δ, hδ, fun w ⟨hb, hba, hy⟩ => ?_⟩
    exact hy ▸ hsub _ hb hba

private theorem gammaDiamond_mixedPred_secantSquare {I R : Type} {S : SortedSubstructure M₀}
    (hF : InterpretsOrderedFieldTerms (A := K) F) (a b d ε y₀ y : I) :
    MixedPred S (R := R) (fun v _ =>
      (v y - v y₀ - v d * (v b - v a)) ^ 2 < (v ε * (v b - v a)) ^ 2) := by
  simpa only [pow_two] using
    IntegrationTCVF.Section4.mixedPred_increment_sq_lt (S := S) (R := R) hF ε b a y y₀ d

/-- At points of an open unary fiber, taking the right limit of the secants of a mixed
definable graph is a mixed definable relation. -/
private theorem gammaDiamond_mixedPred_right_secant {I R : Type} {S : SortedSubstructure M₀}
    (hF : InterpretsOrderedFieldTerms (A := K) F)
    {A : (I → K) → (R → RV0 O) → Set K}
    {f : (I → K) → (R → RV0 O) → K → K}
    (hopen : ∀ z t, IsOpen (A z t))
    (hf : UnaryGraph (S := S) A f) :
    MixedPred S (I := (I ⊕ Unit) ⊕ Unit) (R := R)
      (fun v t => let z := v ∘ Sum.inl ∘ Sum.inl
        v (.inl (.inr ())) ∈ A z t ∧
          RightSecant (f z t) (v (.inl (.inr ()))) (v (.inr ()))) :=
  (gammaDiamond_mixedPred_secant_formula hf (Q := (· < ·))
    (D := fun a u b => b ∈ Ioo a u)
    (B := fun a b d ε y₀ y => (y - y₀ - d * (b - a)) ^ 2 < (ε * (b - a)) ^ 2)
    (MixedPred.lt_vf (I := ((I ⊕ Unit) ⊕ Unit) ⊕ Unit) hF (.inl (.inl (.inr ()))) (.inr ()))
    ((MixedPred.lt_vf hF (0 : Fin 3) 2).and (MixedPred.lt_vf hF 2 1))
    (gammaDiamond_mixedPred_secantSquare hF (0 : Fin 6) 1 2 3 4 5) hF).congr fun _ t =>
    and_congr_right fun ha =>
      (gammaDiamond_tendsto_right_iff ((hopen _ t).mem_nhds ha)).symm

private theorem gammaDiamond_deriv_iff {A : Set K} {f : K → K} {a d : K} (hA : A ∈ 𝓝 a) :
    HasOrderDerivativeAt f a d ↔
      ∀ ε > 0, ∃ δ > 0, ∀ b ∈ A, b ≠ a → |b - a| < δ →
        (f b - f a - d * (b - a)) ^ 2 < (ε * (b - a)) ^ 2 := by
  have he {b ε : K} (hb : b ≠ a) (hε : 0 < ε) :
      |(f b - f a) / (b - a) - d| < ε ↔
        (f b - f a - d * (b - a)) ^ 2 < (ε * (b - a)) ^ 2 := by
    have hp : b - a ≠ 0 := sub_ne_zero.mpr hb
    have H : (f b - f a) / (b - a) - d = (f b - f a - d * (b - a)) / (b - a) := by
      field_simp
    rw [H, sq_lt_sq, abs_div, div_lt_iff₀ (abs_pos.mpr hp), abs_mul, abs_of_pos hε]
  rw [hasOrderDerivativeAt_iff]
  constructor
  · intro hh ε hε
    obtain ⟨δ, hδ, h⟩ := hh ε hε
    refine ⟨δ, hδ, fun b _ hb ht => (he hb hε).mp ?_⟩
    simpa only [add_sub_cancel] using h _ (sub_ne_zero.mpr hb) ht
  · intro hh ε hε
    obtain ⟨δ, hδ, h⟩ := hh ε hε
    obtain ⟨s, hs, hsub⟩ := (nhds_basis_Ioo_pos a).mem_iff.mp hA
    refine ⟨min δ s, lt_min hδ hs, fun t ht hsmall => ?_⟩
    have htA : a + t ∈ A := hsub (by
      obtain ⟨h₁, h₂⟩ := abs_lt.mp (hsmall.trans_le (min_le_right δ s))
      exact ⟨by linarith, by linarith⟩)
    have hta : a + t ≠ a := by simpa using ht
    have hbound := h (a + t) htA hta (by
      simpa only [add_sub_cancel_left] using hsmall.trans_le (min_le_left δ s))
    exact (by simpa only [add_sub_cancel_left] using (he hta hε).mpr hbound)

/-- The ordinary derivative on open unary fibers of a mixed definable map is mixed definable. -/
private theorem gammaDiamond_mixedPred_derivative {I R : Type} {S : SortedSubstructure M₀}
    (hF : InterpretsOrderedFieldTerms (A := K) F)
    {A : (I → K) → (R → RV0 O) → Set K}
    {f : (I → K) → (R → RV0 O) → K → K}
    (hopen : ∀ z t, IsOpen (A z t))
    (hf : UnaryGraph (S := S) A f) :
    MixedPred S (I := (I ⊕ Unit) ⊕ Unit) (R := R)
      (fun v t => v (.inl (.inr ())) ∈ A (v ∘ Sum.inl ∘ Sum.inl) t ∧
        HasOrderDerivativeAt (f (v ∘ Sum.inl ∘ Sum.inl) t)
          (v (.inl (.inr ()))) (v (.inr ()))) := by
  refine (gammaDiamond_mixedPred_secant_formula hf (Q := fun _ δ => 0 < δ)
    (D := fun a δ b => b ≠ a ∧ |b - a| < δ)
    (B := fun a b d ε y₀ y => (y - y₀ - d * (b - a)) ^ 2 < (ε * (b - a)) ^ 2)
    (MixedPred.pos (I := ((I ⊕ Unit) ⊕ Unit) ⊕ Unit) hF (.inr ()))
    (((MixedPred.eq_vf (2 : Fin 3) 0).not.and (MixedPred.abs_sub_lt hF 2 0 1)).congr
      fun _ _ => and_congr_right fun _ => abs_sub_lt_iff.symm)
    (gammaDiamond_mixedPred_secantSquare hF (0 : Fin 6) 1 2 3 4 5) hF).congr fun v t => ?_
  refine and_congr_right fun ha => ?_
  rw [gammaDiamond_deriv_iff ((hopen _ t).mem_nhds ha)]
  exact forall_congr' fun _ => imp_congr_right fun _ =>
    exists_congr fun _ => and_congr_right fun _ =>
      forall_congr' fun _ => by tauto

private theorem gammaDiamond_mixedPred_dom {I R : Type} {S : SortedSubstructure M₀}
    {A : (I → K) → (R → RV0 O) → Set K}
    {f : (I → K) → (R → RV0 O) → K → K}
    (hf : UnaryGraph (S := S) A f) :
    UnarySet (S := S) A :=
  (MixedPred.exists_vf hf).congr fun v t =>
    ⟨fun ⟨_, ha, _⟩ => ha,
      fun ha => ⟨fun _ => f (v ∘ Sum.inl) t (v (.inr ())), ha, rfl⟩⟩

/-- The predicate that a unary derivative exists, restricted to the domain. -/
private theorem gammaDiamond_mixedPred_exists_deriv {S : SortedSubstructure M₀} {I R : Type}
    {A : (I → K) → (R → RV0 O) → Set K} {f : (I → K) → (R → RV0 O) → K → K}
    (hF : InterpretsOrderedFieldTerms (A := K) F) (hopen : ∀ z t, IsOpen (A z t))
    (hf : UnaryGraph (S := S) A f) :
    UnarySet (S := S) (fun z t => {a ∈ A z t | ∃ d, HasOrderDerivativeAt (f z t) a d}) :=
  (gammaDiamond_mixedPred_derivative hF hopen hf).exists_vf.congr fun _ _ =>
    ⟨fun ⟨w, ha, hd⟩ => ⟨ha, w (), hd⟩, fun ⟨ha, d, hd⟩ => ⟨fun _ => d, ha, hd⟩⟩

/-- The derivative, extended by zero at points without a derivative, is mixed definable on
open unary fibers. -/
private theorem gammaDiamond_mixedPred_derivFun {I R : Type} {S : SortedSubstructure M₀}
    (hF : InterpretsOrderedFieldTerms (A := K) F)
    {A : (I → K) → (R → RV0 O) → Set K}
    {f : (I → K) → (R → RV0 O) → K → K}
    (hopen : ∀ z t, IsOpen (A z t))
    (hf : UnaryGraph (S := S) A f) :
    UnaryGraph (S := S) A (fun z t => derivFun (f z t)) := by
  have hD := gammaDiamond_mixedPred_derivative hF hopen hf
  have hdom := IntegrationTCVF.Section4.gammaDiamond_mixedPred_dom hf
  have hex := gammaDiamond_mixedPred_exists_deriv hF hopen hf
  refine (hD.or (((MixedPred.comap hdom Sum.inl id).and (MixedPred.comap hex Sum.inl id).not).and
    (MixedPred.eq_zero hF (.inr ())))).congr fun v t => ?_
  let a := v (.inl (.inr ()))
  let g := f (v ∘ Sum.inl ∘ Sum.inl) t
  let A₀ := A (v ∘ Sum.inl ∘ Sum.inl) t
  change (a ∈ A₀ ∧ HasOrderDerivativeAt g a (v (.inr ()))) ∨
      ((a ∈ A₀ ∧ ¬ (a ∈ A₀ ∧ ∃ d, HasOrderDerivativeAt g a d)) ∧ v (.inr ()) = 0) ↔
      a ∈ A₀ ∧ derivFun g a = v (.inr ())
  by_cases ha : a ∈ A₀
  · by_cases h : ∃ d, HasOrderDerivativeAt g a d
    · simp only [ha, h, true_and, not_true_eq_false, false_and, or_false]
      exact ⟨derivFun_eq, fun he => he ▸ derivFun_spec h⟩
    · have hnone : ¬ HasOrderDerivativeAt g a (v (.inr ())) := fun hd => h ⟨_, hd⟩
      simp [ha, h, hnone, derivFun_eq_zero h, eq_comm]
  · simp [ha]

/-- Continuity within a definable unary domain is a definable condition at the domain's
points, uniformly in the other parameters. -/
private theorem gammaDiamond_mixedPred_continuousWithin {I R : Type} {S : SortedSubstructure M₀}
    (hF : InterpretsOrderedFieldTerms (A := K) F)
    {A : (I → K) → (R → RV0 O) → Set K}
    {f : (I → K) → (R → RV0 O) → K → K}
    (hf : UnaryGraph (S := S) A f) :
    MixedPred S (I := I ⊕ Unit) (R := R) (fun v t => v (.inr ()) ∈ A (v ∘ Sum.inl) t ∧
        ContinuousWithinAt (f (v ∘ Sum.inl) t) (A (v ∘ Sum.inl) t) (v (.inr ()))) := by
  let e := Homeomorph.funUnique (Fin 1) K
  let Y z t := e ⁻¹' A z t
  let g z t := f z t ∘ e
  have hg : MixedPred (J := L) S (I := (I ⊕ Fin 1) ⊕ Unit) (R := R)
      (fun v t => v ∘ Sum.inl ∘ Sum.inr ∈ Y (v ∘ Sum.inl ∘ Sum.inl) t ∧
        v (.inr ()) = g (v ∘ Sum.inl ∘ Sum.inl) t (v ∘ Sum.inl ∘ Sum.inr)) :=
    (MixedPred.comap hf (Sum.map (Sum.map id (fun _ => 0)) id) id).congr
      fun _ _ => and_congr_right fun _ => eq_comm
  have hY : MixedPred (J := L) S (I := I ⊕ Fin 1) (R := R)
      (fun v t => v ∘ Sum.inr ∈ Y (v ∘ Sum.inl) t) :=
    hg.exists_vf.congr fun v t =>
      ⟨fun ⟨_, hy, _⟩ => hy, fun hy => ⟨fun _ => g (v ∘ Sum.inl) t (v ∘ Sum.inr), hy, rfl⟩⟩
  have hc := IntegrationTCVF.Section4.mixedPred_scalarContinuousWithinAt hF
    (fun _ _ => Subset.rfl) hY hY hg
  refine (hc.comap (Sum.map id (fun _ => ())) id).congr fun v t => ?_
  refine and_congr_right fun _ => ?_
  change ContinuousWithinAt (f (v ∘ Sum.inl) t ∘ e) (e ⁻¹' A (v ∘ Sum.inl) t)
      (fun _ => v (.inr ())) ↔ _
  rw [ContinuousWithinAt, ContinuousWithinAt, ← Filter.tendsto_map'_iff,
    e.isEmbedding.map_nhdsWithin_eq, e.image_preimage]
  rfl

private theorem gammaDiamond_existsVF {X R : Type} {S : SortedSubstructure M₀}
    {p : (X → K) → (R → RV0 O) → K → Prop}
    (h : MixedPred S (I := X ⊕ Unit) (fun v t => p (v ∘ Sum.inl) t (v (.inr ())))) :
    MixedPred S (fun v t => ∃ x, p v t x) :=
  h.exists_vf.congr fun _ _ =>
    ⟨fun ⟨w, hw⟩ => ⟨w (), hw⟩, fun ⟨x, hx⟩ => ⟨fun _ => x, hx⟩⟩

private theorem gammaDiamond_forallVF {X R : Type} {S : SortedSubstructure M₀}
    {p : (X → K) → (R → RV0 O) → K → Prop}
    (h : MixedPred S (I := X ⊕ Unit) (fun v t => p (v ∘ Sum.inl) t (v (.inr ())))) :
    MixedPred S (fun v t => ∀ x, p v t x) :=
  h.forall_vf.congr fun _ _ => ⟨fun h x => h (fun _ => x), fun h w => h (w ())⟩

private theorem gammaDiamond_mixedPred_holds {I X R : Type} {S : SortedSubstructure M₀}
    {A : (I → K) → (R → RV0 O) → Set K}
    (hA : UnarySet (S := S) A) (p : I → X) (a : X) :
    MixedPred S (fun v t => v a ∈ A (v ∘ p) t) :=
  (MixedPred.comap hA (Sum.elim p fun _ => a) id).congr fun _ _ => Iff.rfl

private theorem gammaDiamond_mixedPred_graphAt {I X R : Type} {S : SortedSubstructure M₀}
    {A : (I → K) → (R → RV0 O) → Set K}
    {f : (I → K) → (R → RV0 O) → K → K}
    (hf : UnaryGraph (S := S) A f)
    (p : I → X) (a y : X) :
    MixedPred S (fun v t => v a ∈ A (v ∘ p) t ∧ f (v ∘ p) t (v a) = v y) :=
  (MixedPred.comap hf (Sum.elim (Sum.elim p fun _ => a) fun _ => y) id).congr fun _ _ => Iff.rfl

/-- A definable predicate evaluated at the output of a unary graph is definable on its domain. -/
private theorem gammaDiamond_mixedPred_eval {S : SortedSubstructure M₀} {I X R : Type}
    {A : (I → K) → (R → RV0 O) → Set K} {f : (I → K) → (R → RV0 O) → K → K}
    (hf : UnaryGraph (S := S) A f) (j : I → X) (x : X)
    {Q : (X → K) → (R → RV0 O) → K → Prop}
    (hQ : MixedPred S (I := X ⊕ Unit) (fun v t => Q (v ∘ Sum.inl) t (v (.inr ())))) :
    MixedPred S (fun v t => v x ∈ A (v ∘ j) t ∧ Q v t (f (v ∘ j) t (v x))) :=
  (gammaDiamond_existsVF (p := fun v t y =>
    (v x ∈ A (v ∘ j) t ∧ f (v ∘ j) t (v x) = y) ∧ Q v t y)
    ((gammaDiamond_mixedPred_graphAt hf (Sum.inl ∘ j)
    (Sum.inl x) (.inr ())).and hQ)).congr fun v t =>
    ⟨fun ⟨_, ⟨ha, he⟩, h⟩ => ⟨ha, he ▸ h⟩, fun ⟨ha, h⟩ => ⟨f (v ∘ j) t (v x), ⟨ha, rfl⟩, h⟩⟩

private theorem gammaDiamond_mixedPred_valueLE {X R : Type} {S : SortedSubstructure M₀}
    (hF : InterpretsOrderedFieldTerms (A := K) F) (a b : X) :
    MixedPred S (R := R) (fun v _ => O.valuation (v a) ≤ O.valuation (v b)) :=
  (mixedPredS_val_le hF (S := S) (empty_subset (S.carrier .vf))
    (.var (.inr 0)) (.var (.inr 1)) ![a, b]).congr fun _ _ => Iff.rfl

private theorem gammaDiamond_mixedPred_mul {X R : Type} {S : SortedSubstructure M₀}
    (hF : InterpretsOrderedFieldTerms (A := K) F) (a b c : X) :
    MixedPred S (R := R) (fun v _ => v c = v a * v b) :=
  (mixedPredS_eq_term hF (S := S) (empty_subset (S.carrier .vf)) (.var (.inr 2))
    (cMul F.toFieldTerms (.var (.inr 0)) (.var (.inr 1))) ![a, b, c]).congr fun _ _ => by
      simp [realize_cMul (O := O) hF.toInterpretsFieldTerms]

/-- Admissibility of a repair disc is mixed definable when radii are coded by field coordinates. -/
private theorem gammaDiamond_mixedPred_repairRadius {I R : Type} {S : SortedSubstructure M₀}
    (hF : InterpretsOrderedFieldTerms (A := K) F)
    {A B : (I → K) → (R → RV0 O) → Set K}
    {f : (I → K) → (R → RV0 O) → K → K}
    {q : (I → K) → (R → RV0 O) → K → WithZero (SignedValueGroup O)}
    (hf : UnaryGraph (S := S) A f)
    (hB : UnarySet (S := S) B)
    (hq : MixedPred S (I := (I ⊕ Unit) ⊕ Unit) (R := R)
      (fun v t => q (v ∘ Sum.inl ∘ Sum.inl) t (v (.inr ())) =
        q (v ∘ Sum.inl ∘ Sum.inl) t (v (.inl (.inr ()))))) :
    MixedPred S (I := I ⊕ Fin 5) (R := R) (fun v t =>
      v (.inr 0) ∈ A (v ∘ Sum.inl) t ∧
      gammaDiamondRepairRadius (A := A (v ∘ Sum.inl) t) (N := B (v ∘ Sum.inl) t)
        (f (v ∘ Sum.inl) t) (q (v ∘ Sum.inl) t)
        (O.valuation (v (.inr 3))) (O.valuation (v (.inr 4))) (v (.inr 0)) (v (.inr 1))
        (O.valuation (v (.inr 2)))) := by
  let X := I ⊕ Fin 5
  let Y := X ⊕ Fin 2
  let a : Y := .inl (.inr 0)
  let d : Y := .inl (.inr 1)
  let ρ : Y := .inl (.inr 2)
  let r : Y := .inl (.inr 3)
  let s : Y := .inl (.inr 4)
  let c : Y := .inr 0
  let m : Y := .inr 1
  let Z : I → Y := Sum.inl ∘ Sum.inl
  have hcenter := gammaDiamond_mixedPred_graphAt hf Z a c
  have hprod := gammaDiamond_mixedPred_mul (O := O) (P := P) (S := S) (R := R) hF ρ d m
  have hr := gammaDiamond_mixedPred_valueLE (O := O) (P := P) (S := S) (R := R) hF ρ r
  let x : Y ⊕ Unit := .inr ()
  have hnear := IntegrationTCVF.Section4.mixedPredS_val_sub_lt_val hF (S := S) (R := R)
    x (Sum.inl a) (Sum.inl ρ)
  have hexcl := (gammaDiamond_mixedPred_holds hB (Sum.inl ∘ Z) x).imp
    (MixedPred.eq_vf x (Sum.inl a))
  have hqx := hq.comap (Sum.elim (Sum.elim (Sum.inl ∘ Z) fun _ => Sum.inl a) fun _ => x) id
  have hmaps := gammaDiamond_mixedPred_eval hf (Sum.inl ∘ Z) x
    (Q := fun v _ y => y ∈ openDisc O (v (.inl c)) (O.valuation (v (.inl s))))
    (IntegrationTCVF.Section4.mixedPredS_val_sub_lt_val hF (.inr ())
      (Sum.inl (Sum.inl c) : (Y ⊕ Unit) ⊕ Unit) (.inl (.inl s)))
  have hpiece := gammaDiamond_forallVF
    (p := fun v t x => x ∈ openDisc O (v a) (O.valuation (v ρ)) →
      ((x ∈ A (v ∘ Z) t ∧ f (v ∘ Z) t x ∈ openDisc O (v c) (O.valuation (v s))) ∧
        (x ∈ B (v ∘ Z) t → x = v a) ∧ q (v ∘ Z) t x = q (v ∘ Z) t (v a)))
    (hnear.imp (hmaps.and (hexcl.and hqx)))
  let T := (Y ⊕ Unit) ⊕ Unit
  let xx : T := .inr ()
  let yy : T := .inl (.inr ())
  let extend : Y → T := Sum.inl ∘ Sum.inl
  have hnear' := IntegrationTCVF.Section4.mixedPredS_val_sub_lt_val hF (S := S) (R := R)
    xx (extend a) (extend ρ)
  have hfxy := gammaDiamond_mixedPred_graphAt hf (extend ∘ Z) xx yy
  have hsrc : MixedPred S (I := Y ⊕ Unit) (R := R)
      (fun v t => ∃ x, x ∈ openDisc O (v (.inl a)) (O.valuation (v (.inl ρ))) ∧
        x ∈ A (v ∘ Sum.inl ∘ Z) t ∧ f (v ∘ Sum.inl ∘ Z) t x = v (.inr ())) :=
    gammaDiamond_existsVF (hnear'.and hfxy)
  have htar := IntegrationTCVF.Section4.mixedPredS_val_sub_lt_val hF (S := S) (R := R)
    (Sum.inr ()) (Sum.inl c) (Sum.inl m)
  have himage : MixedPred S (I := Y) (R := R) (fun v t =>
      ∀ y, ((∃ x, x ∈ openDisc O (v a) (O.valuation (v ρ)) ∧
          x ∈ A (v ∘ Z) t ∧ f (v ∘ Z) t x = y) →
          y ∈ openDisc O (v c) (O.valuation (v m))) ∧
        (y ∈ openDisc O (v c) (O.valuation (v m)) → ∃ x,
          x ∈ openDisc O (v a) (O.valuation (v ρ)) ∧
          x ∈ A (v ∘ Z) t ∧ f (v ∘ Z) t x = y)) :=
    gammaDiamond_forallVF ((hsrc.imp htar).and (htar.imp hsrc))
  refine ((hcenter.and (hprod.and (hr.and (hpiece.and himage)))).exists_vf).congr fun v t => ?_
  let z : I → K := v ∘ Sum.inl
  let a := v (.inr 0)
  let d := v (.inr 1)
  let ρ := O.valuation (v (.inr 2))
  let r := O.valuation (v (.inr 3))
  let s := O.valuation (v (.inr 4))
  let A₀ := A z t
  let B₀ := B z t
  let F₀ := f z t
  let Q₀ := q z t
  let D := openDisc O a ρ
  change (∃ w : Fin 2 → K, (a ∈ A₀ ∧ F₀ a = w 0) ∧
      w 1 = v (.inr 2) * d ∧ ρ ≤ r ∧
      (∀ x ∈ D, (x ∈ A₀ ∧ F₀ x ∈ openDisc O (w 0) s) ∧
        (x ∈ B₀ → x = a) ∧ Q₀ x = Q₀ a) ∧
      (∀ y, ((∃ x, x ∈ D ∧ x ∈ A₀ ∧ F₀ x = y) →
          y ∈ openDisc O (w 0) (O.valuation (w 1))) ∧
        ((y ∈ openDisc O (w 0) (O.valuation (w 1))) →
          ∃ x, x ∈ D ∧ x ∈ A₀ ∧ F₀ x = y))) ↔
      a ∈ A₀ ∧ gammaDiamondRepairRadius (A := A₀) (N := B₀) F₀ Q₀ r s a d ρ
  constructor
  · rintro ⟨w, ⟨ha, hfa⟩, hm, hr, hpieces, hImg⟩
    have hmval : O.valuation (w 1) = ρ * O.valuation d := by rw [hm, map_mul]
    refine ⟨ha, (fun _ hx => (hpieces _ hx).1.1), hr,
      (fun b hb hx => (hpieces b hx).2.1 hb),
      (fun x hx => ⟨(hpieces x hx).2.2, hfa.symm ▸ (hpieces x hx).1.2⟩), ?_⟩
    rw [hfa, ← hmval]
    ext y
    exact ⟨fun ⟨x, hx, hxy⟩ => (hImg y).1 ⟨x, hx, (hpieces x hx).1.1, hxy⟩,
      fun hy => let ⟨x, hx, _, hxy⟩ := (hImg y).2 hy; ⟨x, hx, hxy⟩⟩
  · rintro ⟨ha, hsub, hr, hex, hC, hImg⟩
    refine ⟨![F₀ a, v (.inr 2) * d], ⟨ha, rfl⟩, rfl, hr, ?_, ?_⟩
    · exact fun x hx => ⟨⟨hsub hx, (hC x hx).2⟩, fun hb => hex x hb hx, (hC x hx).1⟩
    · intro y
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_mul]
      rw [← hImg]
      exact ⟨fun ⟨x, hx, _, he⟩ => ⟨x, hx, he⟩,
        fun ⟨x, hx, he⟩ => ⟨x, hx, hsub hx, he⟩⟩

private theorem gammaDiamond_mixedPred_patchWitness {I R : Type} {S : SortedSubstructure M₀}
    (hF : InterpretsOrderedFieldTerms (A := K) F)
    {A B : (I → K) → (R → RV0 O) → Set K}
    {f : (I → K) → (R → RV0 O) → K → K}
    {q : (I → K) → (R → RV0 O) → K → WithZero (SignedValueGroup O)}
    (hopen : ∀ z t, IsOpen (A z t))
    (hf : UnaryGraph (S := S) A f)
    (hB : UnarySet (S := S) B)
    (hq : MixedPred S (I := (I ⊕ Unit) ⊕ Unit) (R := R)
      (fun v t => q (v ∘ Sum.inl ∘ Sum.inl) t (v (.inr ())) =
        q (v ∘ Sum.inl ∘ Sum.inl) t (v (.inl (.inr ())))))
    {r₀ s₀ : K} (hr : r₀ ∈ S.carrier .vf) (hs : s₀ ∈ S.carrier .vf) :
    MixedPred S (I := I ⊕ Fin 3) (R := R) (fun v t =>
      let z := v ∘ Sum.inl
      let x := v (.inr 0)
      let a := v (.inr 1)
      let d := v (.inr 2)
      repairWitness (A z t) (B z t) (f z t) (q z t)
        (O.valuation r₀) (O.valuation s₀) x a d) := by
  let X := I ⊕ Fin 3
  let Y := X ⊕ Fin 3
  let x : X := .inr 0
  let a : X := .inr 1
  let d : X := .inr 2
  let Z : I → X := Sum.inl
  let ρ : Y := .inr 0
  let r : Y := .inr 1
  let s : Y := .inr 2
  have hrad := (gammaDiamond_mixedPred_repairRadius hF hf hB hq).comap
    (Sum.elim (Sum.inl ∘ Z) ![Sum.inl a, Sum.inl d, ρ, r, s]) id
  have hra : MixedPred S (I := Y) (R := R) (fun v _ => v r = r₀) :=
    SortedDefinableOver.coordinate_eq_parameter (M := M₀) (A := S.carrier)
      (Var := VRVars Y R) .vf r ⟨r₀, hr⟩
  have hsa : MixedPred S (I := Y) (R := R) (fun v _ => v s = s₀) :=
    SortedDefinableOver.coordinate_eq_parameter (M := M₀) (A := S.carrier)
      (Var := VRVars Y R) .vf s ⟨s₀, hs⟩
  have hnz := (MixedPred.eq_zero (O := O) (P := P) (S := S) (R := R) hF ρ).not
  have hdisk := IntegrationTCVF.Section4.mixedPredS_val_sub_lt_val hF (S := S) (R := R)
    (Sum.inl x) (Sum.inl a) ρ
  have hsec := (gammaDiamond_mixedPred_right_secant hF hopen hf).comap
    (Sum.elim (Sum.elim Z fun _ => a) fun _ => d) id
  refine ((gammaDiamond_mixedPred_holds hB Z a).and
    (hsec.and ((hra.and (hsa.and (hnz.and (hdisk.and hrad)))).exists_vf))).congr fun v t => ?_
  let z : I → K := v ∘ Z
  let Q (η s₁ s₂ : K) : Prop :=
    gammaDiamondRepairRadius (A := A z t) (N := B z t) (f z t) (q z t)
      (O.valuation s₁) (O.valuation s₂) (v a) (v d) (O.valuation η)
  refine and_congr Iff.rfl ?_
  change ((v a ∈ A z t ∧ _) ∧ (∃ w : Fin 3 → K,
    w 1 = r₀ ∧ w 2 = s₀ ∧ w 0 ≠ 0 ∧
    v x ∈ openDisc O (v a) (O.valuation (w 0)) ∧ v a ∈ A z t ∧ Q (w 0) (w 1) (w 2))) ↔ _
  constructor
  · rintro ⟨⟨ha, hT⟩, w, hw1, hw2, hw0, hx, _, hQ⟩
    refine ⟨ha, hT, O.valuation (w 0), (map_ne_zero _).mpr hw0, ?_, hx⟩
    simpa only [hw1, hw2] using hQ
  · rintro ⟨ha, hT, ρ, hρ, hQ, hx⟩
    obtain ⟨u, hu⟩ := O.valuation_surjective ρ
    refine ⟨⟨ha, hT⟩, ![u, r₀, s₀], rfl, rfl,
      (map_ne_zero _).mp (hu.trans_ne hρ), ?_, ha, ?_⟩
    · simpa only [Matrix.cons_val_zero, hu] using hx
    · change Q u r₀ s₀
      simpa only [Q, hu] using hQ

private theorem gammaDiamond_convex_slice {I R : Type} {S : SortedSubstructure M₀}
    (Icov : CovarianceInputs (L := L) O P F)
    {A : (I → K) → (R → RV0 O) → Set K}
    {f : (I → K) → (R → RV0 O) → K → K}
    (hf : UnaryGraph (S := S) A f)
    (z : I → K) (t : R → RV0 O) :
    letI := convexStructure O L
    Def (convexLanguage L) {w : Fin 1 ⊕ Fin 1 → K |
      w (.inl 0) ∈ A z t ∧ f z t (w (.inl 0)) = w (.inr 0)} := by
  let := convexStructure O L
  have hD := IntegrationTCVF.Section4.def_fixFiberParams Icov
    (Y := fun z t => {v : Fin 2 → K | v 0 ∈ A z t ∧ f z t (v 0) = v 1})
    (MixedPred.comap hf
      (Sum.elim (Sum.elim Sum.inl (fun _ => Sum.inr 0)) (fun _ => Sum.inr 1)) id) z t
  exact hD.preimage_comp (Fin.cases (Sum.inl (0 : Fin 1)) fun _ => Sum.inr (0 : Fin 1))

private theorem gammaDiamond_mixedPred_affineEq {X R : Type} {S : SortedSubstructure M₀}
    (hF : InterpretsOrderedFieldTerms (A := K) F) (x a d c y : X) :
    MixedPred S (R := R) (fun v _ => v y = v c + v d * (v x - v a)) := by
  refine (mixedPredS_eq_term hF (S := S) (empty_subset (S.carrier .vf))
    (cSub F.toFieldTerms (.var (.inr 4)) (.var (.inr 3)))
    (cMul F.toFieldTerms (.var (.inr 2))
      (cSub F.toFieldTerms (.var (.inr 0)) (.var (.inr 1)))) ![x, a, d, c, y]).congr fun v _ => ?_
  simp only [realize_cSub (O := O) hF.toInterpretsFieldTerms,
    realize_cMul (O := O) hF.toInterpretsFieldTerms]
  change v y - v c = v d * (v x - v a) ↔ _
  exact sub_eq_iff_eq_add.trans (by rw [add_comm (v c)])

set_option maxHeartbeats 1000000 in
/-- The canonical unary repair is mixed definable for a family of open unary fibers. -/
private theorem gammaDiamond_adjust_unary_family {I R : Type} {S : SortedSubstructure M₀}
    (Icov : CovarianceInputs (L := L) O P F)
    {A N : (I → K) → (R → RV0 O) → Set K}
    {f : (I → K) → (R → RV0 O) → K → K}
    {q : (I → K) → (R → RV0 O) → K → WithZero (SignedValueGroup O)}
    (hf : UnaryGraph (S := S) A f)
    (hN : UnarySet (S := S) N)
    (hqMixed : MixedPred S (I := (I ⊕ Unit) ⊕ Unit) (R := R)
      (fun v t => q (v ∘ Sum.inl ∘ Sum.inl) t (v (.inr ())) =
        q (v ∘ Sum.inl ∘ Sum.inl) t (v (.inl (.inr ())))))
    (hopen : ∀ z t, IsOpen (A z t)) (hcont : ∀ z t, ContinuousOn (f z t) (A z t))
    (hinj : ∀ z t, InjOn (f z t) (A z t)) (hNfin : ∀ z t, (N z t).Finite)
    (hq0 : ∀ z t a, a ∈ A z t → q z t a ≠ 0)
    (hder : ∀ z t a, a ∈ A z t → a ∉ N z t → ∀ e, HasOrderDerivativeAt (f z t) a e →
      signedValuation O hO.out e = q z t a)
    (hq : ∀ z t a, a ∈ A z t → ∀ᶠ x in 𝓝 a, q z t x = q z t a)
    {r₀ s₀ : K} (hr : r₀ ∈ S.carrier .vf) (hs : s₀ ∈ S.carrier .vf)
    (hr0 : r₀ ≠ 0) (hs0 : s₀ ≠ 0) :
    ∃ g e : (I → K) → (R → RV0 O) → K → K,
      UnaryGraph (S := S) A g ∧
      UnaryGraph (S := S) A e ∧
      (∀ z t, BijOn (g z t) (A z t) (f z t '' A z t)) ∧
      (∀ z t, ContinuousOn (e z t) (A z t)) ∧
      ∀ z t x, x ∈ A z t → HasOrderDerivativeAt (g z t) x (e z t x) ∧
        signedValuation O hO.out (e z t x) = q z t x ∧
        g z t x ∈ openDisc O (f z t x) (O.valuation s₀) := by
  have hF := Icov.section2.terms
  classical
  let B (z : I → K) (t : R → RV0 O) := (A z t ∩ N z t) ∪ gammaDiamondNonC1 (A z t) (f z t)
  have hA := gammaDiamond_mixedPred_dom hf
  have hd₀ := gammaDiamond_mixedPred_derivFun hF hopen hf
  have hdCont := gammaDiamond_mixedPred_continuousWithin (A := A)
    (f := fun z t => derivFun (f z t)) hF hd₀
  have hdEx := gammaDiamond_mixedPred_exists_deriv hF hopen hf
  have hB : MixedPred S (I := I ⊕ Unit) (R := R) (fun v t => v (.inr ()) ∈ B (v ∘ Sum.inl) t) :=
    ((MixedPred.and hA hN).or (MixedPred.and hA (MixedPred.and hdEx hdCont).not)).congr
      fun v t => by
        let z := v ∘ Sum.inl
        let x := v (.inr ())
        change ((x ∈ A z t ∧ x ∈ N z t) ∨ (x ∈ A z t ∧ ¬
          ((x ∈ A z t ∧ ∃ d, HasOrderDerivativeAt (f z t) x d) ∧
             x ∈ A z t ∧ ContinuousWithinAt (derivFun (f z t)) (A z t) x))) ↔ x ∈ B z t
        by_cases ha : x ∈ A z t
        · have he := continuousWithinAt_iff_continuousAt ((hopen z t).mem_nhds ha)
            (f := derivFun (f z t))
          simp [B, gammaDiamondNonC1, ha, he]
        · simp [B, gammaDiamondNonC1, ha]
  have hex z t := gammaDiamond_adjust_unary Icov.section2 (hopen z t)
    (gammaDiamond_convex_slice Icov hf z t) (hcont z t) (hinj z t) (hNfin z t)
    (hq0 z t) (hder z t) ((map_ne_zero O.valuation).mpr hr0)
    ((map_ne_zero O.valuation).mpr hs0) (hq z t)
  choose d g e hlimit hbij hon hoff hprop hcont_e using hex
  let W z t := repairWitness (A z t) (B z t) (f z t) (q z t)
    (O.valuation r₀) (O.valuation s₀)
  let Patch z t a := repairPatch (A z t) (B z t) (f z t) (q z t)
    (O.valuation r₀) (O.valuation s₀) a (d z t a)
  have hW := gammaDiamond_mixedPred_patchWitness hF hopen hf hB hqMixed hr hs
  have hWeq z t x a l : W z t x a l ↔ a ∈ B z t ∧ l = d z t a ∧ x ∈ Patch z t a := by
    constructor
    · rintro ⟨ha, _, hT, hx⟩
      obtain rfl := tendsto_nhds_unique hT (hlimit z t a ha)
      exact ⟨ha, rfl, hx⟩
    · rintro ⟨ha, rfl, hx⟩
      exact ⟨ha, ha.elim And.left And.left, hlimit z t a ha, hx⟩
  let X := (I ⊕ Unit) ⊕ Unit
  let Y := X ⊕ Fin 2
  let Z : I → X := Sum.inl ∘ Sum.inl
  let x : X := .inl (.inr ())
  let y : X := .inr ()
  let a : Y := .inr 0
  let l : Y := .inr 1
  let ws : I ⊕ Fin 3 → Y := Sum.elim (Sum.inl ∘ Z) ![Sum.inl x, a, l]
  have hWP := (hW.comap ws id).congr
    (Q' := fun v t => W (v ∘ Sum.inl ∘ Z) t (v (.inl x)) (v a) (v l)) fun _ _ => Iff.rfl
  have hCovered := hWP.exists_vf.congr (Q' := fun v t => ∃ a l, W (v ∘ Z) t (v x) a l)
    (fun _ _ => ⟨fun ⟨w, hw⟩ => ⟨w 0, w 1, hw⟩,
      fun ⟨a, l, hw⟩ => ⟨![a, l], hw⟩⟩)
  have hCoverInd z t x : (¬ ∃ a l, W z t x a l) ↔ ∀ a ∈ B z t, x ∉ Patch z t a := by
    simp only [hWeq, not_exists]
    exact ⟨fun h a ha hx => h a (d z t a) ⟨ha, rfl, hx⟩,
      fun h a _ ⟨ha, _, hx⟩ => h a ha hx⟩
  have hEpatch := ((hWP.and (MixedPred.eq_vf l (Sum.inl y))).exists_vf).congr
    (Q' := fun v t => ∃ a l, W (v ∘ Z) t (v x) a l ∧ v y = l) fun v t =>
      ⟨fun ⟨w, hw, he⟩ => ⟨w 0, w 1, hw, he.symm⟩, fun ⟨a, l, hw, he⟩ => ⟨![a, l], hw, he.symm⟩⟩
  let U := Y ⊕ Unit
  let zU : I → U := Sum.inl ∘ Sum.inl ∘ Z
  let xU : U := .inl (.inl x)
  let aU : U := .inl a
  let lU : U := .inl l
  let cU : U := .inr ()
  let yU : U := .inl (.inl y)
  have hgraphA := gammaDiamond_mixedPred_graphAt hf zU aU cU
  have hEq := gammaDiamond_mixedPred_affineEq (O := O) (P := P) (S := S) (R := R)
    hF xU aU lU cU yU
  have hGpatch := (((hWP.comap Sum.inl id).and (hgraphA.and hEq)).exists_vf.exists_vf).congr
    (Q' := fun v t => ∃ a l, W (v ∘ Z) t (v x) a l ∧
      v y = f (v ∘ Z) t a + l * (v x - a)) fun v t => by
      constructor
      · rintro ⟨w, c, hw, ⟨ha, hc⟩, he⟩
        change f (v ∘ Z) t (w 0) = c () at hc
        refine ⟨w 0, w 1, hw, ?_⟩
        change v y = c () + w 1 * (v x - w 0) at he
        rwa [hc]
      · rintro ⟨a, l, hw, he⟩
        exact ⟨![a, l], fun _ => f (v ∘ Z) t a, hw, ⟨hw.2.1, rfl⟩, he⟩
  have hGraph {j old : (I → K) → (R → RV0 O) → K → K}
      {value : (I → K) → (R → RV0 O) → K → K → K → K}
      (hOld : UnaryGraph (S := S) A old)
      (hPatch : MixedPred S (I := X) (fun v t =>
        ∃ a l, W (v ∘ Z) t (v x) a l ∧ v y = value (v ∘ Z) t (v x) a l))
      (hOn : ∀ z t x a l, W z t x a l → j z t x = value z t x a l)
      (hOff : ∀ z t x, (∀ a ∈ B z t, x ∉ Patch z t a) → j z t x = old z t x) :
      UnaryGraph (S := S) A j := by
    refine ((gammaDiamond_mixedPred_holds hA Z x).and
      (hPatch.or (hCovered.not.and hOld))).congr fun v t => and_congr_right fun hx => ?_
    let z := v ∘ Z
    constructor
    · rintro (⟨a, l, hw, he⟩ | ⟨h, _, he⟩)
      · exact (hOn z t _ a l hw).trans he.symm
      · exact (hOff z t _ ((hCoverInd z t _).mp h)).trans he
    · intro he
      by_cases h : ∃ a l, W z t (v x) a l
      · obtain ⟨a, l, hw⟩ := h
        exact Or.inl ⟨a, l, hw, he.symm.trans (hOn z t _ a l hw)⟩
      · exact Or.inr ⟨h, hx, (hOff z t _ ((hCoverInd z t _).mp h)).symm.trans he⟩
  refine ⟨g, e,
    hGraph (value := fun z t x a l => f z t a + l * (x - a)) hf hGpatch ?_
      (fun z t x h => (hoff z t x h).1),
    hGraph (value := fun _ _ _ _ l => l) hd₀ hEpatch ?_ (fun z t x h => (hoff z t x h).2),
    hbij, hcont_e, hprop⟩
  · intro z t x a l hw
    obtain ⟨ha, rfl, hx⟩ := (hWeq z t x a l).mp hw
    exact (hon z t a ha x hx).1
  · intro z t x a l hw
    obtain ⟨ha, rfl, hx⟩ := (hWeq z t x a l).mp hw
    exact (hon z t a ha x hx).2

end UnaryDefinability

section UnaryInduction

private abbrev SignedForm := WithZero (SignedValueGroup O)

private abbrev FormFamily (X R : Type) (n : ℕ) :=
  (X → K) → (R → RV0 O) → (Fin (n + 1) → K) → SignedForm (O := O)

private def mixedFamilyForm {S : SortedSubstructure M₀} {X R : Type} {n : ℕ}
    (A : SetFamily (K := K) (O := O) X R n) (f : FormFamily (K := K) (O := O) X R n) :
    Prop :=
  MixedPred S (I := X ⊕ Fin (n + 1)) (R := R ⊕ Unit)
    (fun v t => v ∘ Sum.inr ∈ A (v ∘ Sum.inl) (t ∘ Sum.inl) ∧
      signedValue O hO.out (t (.inr ())) = f (v ∘ Sum.inl) (t ∘ Sum.inl) (v ∘ Sum.inr))

private def updateLast {n : ℕ} (f : (Fin (n + 1) → K) → K) (a : Fin (n + 1) → K) :=
  Function.update a (Fin.last n) (f a)

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
private theorem updateLast_cons {n : ℕ} {f : (Fin (n + 2) → K) → K}
    (p : K) (a : Fin (n + 1) → K) :
    updateLast f (Fin.cons p a) = Fin.cons p (updateLast (fun b => f (Fin.cons p b)) a) := by
  unfold updateLast
  exact (Fin.cons_update (α := fun _ => K) p a (Fin.last n) (f (Fin.cons p a))).symm

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
/-- A bijection updating only the last coordinate restricts to a bijection on each head slice. -/
private theorem gammaDiamond_bijOn_updateLast_cons {n : ℕ} {f : (Fin (n + 2) → K) → K}
    {A B : Set (Fin (n + 2) → K)} (h : BijOn (updateLast f) A B) (p : K) :
    BijOn (updateLast (fun x => f (Fin.cons p x)))
      {x | Fin.cons p x ∈ A} {x | Fin.cons p x ∈ B} := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    change Fin.cons p (updateLast (fun x => f (Fin.cons p x)) x) ∈ B
    rw [← updateLast_cons]
    exact h.mapsTo hx
  · intro x hx y hy hxy
    have he : updateLast f (Fin.cons p x) =
        updateLast f (Fin.cons p y) := by
      rw [updateLast_cons, updateLast_cons, hxy]
    simpa only [Fin.tail_cons] using congrArg Fin.tail (h.injOn hx hy he)
  · intro y hy
    obtain ⟨x, hx, hxy⟩ := h.surjOn (show Fin.cons p y ∈ B from hy)
    rw [← Fin.cons_self_tail x, updateLast_cons] at hxy
    have hp : x 0 = p := by simpa only [Fin.cons_zero] using congrFun hxy 0
    rw [hp] at hxy
    have hx' : Fin.cons p (Fin.tail x) ∈ A := by rwa [← hp, Fin.cons_self_tail]
    exact ⟨Fin.tail x, hx', by simpa only [Fin.tail_cons] using congrArg Fin.tail hxy⟩

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
/-- Bijections updating only the last coordinate on every head slice assemble into a bijection. -/
private theorem gammaDiamond_bijOn_updateLast_of_cons {n : ℕ} {f : (Fin (n + 2) → K) → K}
    {A B : Set (Fin (n + 2) → K)}
    (h : ∀ p, BijOn (updateLast (fun x => f (Fin.cons p x)))
      {x | Fin.cons p x ∈ A} {x | Fin.cons p x ∈ B}) :
    BijOn (updateLast f) A B := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨p, x, rfl⟩ := Fin.exists_cons x
    rw [updateLast_cons]
    exact (h p).mapsTo hx
  · intro x hx y hy hxy
    obtain ⟨p, x, rfl⟩ := Fin.exists_cons x
    obtain ⟨q, y, rfl⟩ := Fin.exists_cons y
    simp only [updateLast_cons, Fin.cons_inj] at hxy
    obtain ⟨rfl, hxy⟩ := hxy
    exact congrArg (Fin.cons (α := fun _ => K) p) ((h p).injOn hx hy hxy)
  · intro y hy
    obtain ⟨p, y, rfl⟩ := Fin.exists_cons y
    obtain ⟨x, hx, hxy⟩ := (h p).surjOn hy
    exact ⟨Fin.cons p x, hx, by rw [updateLast_cons, hxy]⟩

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem cons_mem_openPolydisc {n : ℕ} {γ : O.ValueGroup}
    {p q : K} (hp : q ∈ openDisc O p γ) {a b : Fin n → K}
    (ha : b ∈ openPolydisc O a γ) : Fin.cons q b ∈ openPolydisc O (Fin.cons p a) γ := by
  rw [mem_openPolydisc] at ha ⊢
  intro i
  refine Fin.cases ?_ (fun j => ha j) i
  exact hp

private structure UnaryFamily {S : SortedSubstructure M₀} (X R : Type) (n : ℕ)
    (γ : O.ValueGroup) where
  A : SetFamily (K := K) (O := O) X R n
  B : SetFamily (K := K) (O := O) X R n
  N : SetFamily (K := K) (O := O) X R n
  f : FieldFamily (K := K) (O := O) X R n
  ω : FormFamily (K := K) (O := O) X R n
  σ : FormFamily (K := K) (O := O) X R n
  defA : mixedFamilySet (S := S) A
  defB : mixedFamilySet (S := S) B
  defN : mixedFamilySet (S := S) N
  defF : mixedFamilyGraph (S := S) A f
  defω : mixedFamilyForm (S := S) A ω
  defσ : mixedFamilyForm (S := S) B σ
  constA : ∀ z t, ∀ a ∈ A z t, ∀ b ∈ openPolydisc O a γ, b ∈ A z t ∧ ω z t b = ω z t a
  constB : ∀ z t, ∀ a ∈ B z t, ∀ b ∈ openPolydisc O a γ, b ∈ B z t ∧ σ z t b = σ z t a
  nzA : ∀ z t, ∀ a ∈ A z t, ω z t a ≠ 0
  nzB : ∀ z t, ∀ a ∈ B z t, σ z t a ≠ 0
  thin : ∀ z t, interior (N z t) = ∅
  bij : ∀ z t, BijOn (updateLast (f z t)) (A z t) (B z t)
  cont : ∀ z t, ContinuousOn (f z t) (A z t)
  deriv : ∀ z t, ∀ a ∈ A z t, a ∉ N z t → ∃ e,
    HasOrderDerivativeAt (fun x => f z t (Function.update a (Fin.last n) x)) (a (Fin.last n)) e ∧
      ω z t a = σ z t (updateLast (f z t) a) * signedValuation O hO.out e

private structure UnaryFamilyRepair {S : SortedSubstructure M₀} {X R : Type} {n : ℕ}
    {γ : O.ValueGroup} (F : UnaryFamily (S := S) X R n γ) where
  g : FieldFamily (K := K) (O := O) X R n
  d : FieldFamily (K := K) (O := O) X R n
  defG : mixedFamilyGraph (S := S) F.A g
  defD : mixedFamilyGraph (S := S) F.A d
  bij : ∀ z t, BijOn (updateLast (g z t)) (F.A z t) (F.B z t)
  contG : ∀ z t, ContinuousOn (g z t) (F.A z t)
  contD : ∀ z t, ContinuousOn (d z t) (F.A z t)
  deriv : ∀ z t, ∀ a ∈ F.A z t,
    HasOrderDerivativeAt (fun x => g z t (Function.update a (Fin.last n) x))
      (a (Fin.last n)) (d z t a) ∧
      F.ω z t a = F.σ z t (updateLast (g z t) a) * signedValuation O hO.out (d z t a)

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem openPolydisc_cons_of_disc {n : ℕ} {γ : O.ValueGroup} (hγ : γ ≠ 0)
    {p q : K} (hp : q ∈ openDisc O p γ) (a : Fin n → K) :
    Fin.cons q a ∈ openPolydisc O (Fin.cons p a) γ :=
  cons_mem_openPolydisc hp (mem_openPolydisc_self hγ _)

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- A polydisc-invariant set has equal slices at nearby head coordinates. -/
private theorem gammaDiamond_cons_eq {n : ℕ} {γ : O.ValueGroup} (hγ : γ ≠ 0)
    {A : Set (Fin (n + 2) → K)}
    (hA : ∀ a ∈ A, ∀ b ∈ openPolydisc O a γ, b ∈ A)
    {p q : K} (hp : q ∈ openDisc O p γ) :
    {a | Fin.cons p a ∈ A} = {a | Fin.cons q a ∈ A} :=
  Set.ext fun a => ⟨fun ha => hA _ ha _ (openPolydisc_cons_of_disc hγ hp a),
    fun ha => hA _ ha _ (openPolydisc_cons_of_disc hγ (openDisc_rev hp) a)⟩

/-- Definability of a family of sets after fixing the first coordinate as a parameter. -/
private theorem mixedFamilySet_cons {S : SortedSubstructure M₀} {X R : Type} {n : ℕ}
    {A : SetFamily (K := K) (O := O) X R (n + 1)} (h : mixedFamilySet (S := S) A) :
    mixedFamilySet (S := S) (n := n)
      (fun z t => {a | Fin.cons (z (.inr ())) a ∈ A (z ∘ Sum.inl) t}) := by
  let ι : Fin (n + 2) → (X ⊕ Unit) ⊕ Fin (n + 1) := Fin.cons (.inl (.inr ())) Sum.inr
  exact (h.comap (Sum.elim (Sum.inl ∘ Sum.inl) ι) id).congr fun v t => by
    change (v ∘ ι ∈ _) ↔ _
    rw [show ι = Fin.cons (.inl (.inr ())) Sum.inr from rfl, Fin.comp_cons]
    rfl

/-- Definability of the inverse parameter substitution, making the first coordinate a variable. -/
private theorem mixedFamilyGraph_uncurry {S : SortedSubstructure M₀} {X R : Type} {n : ℕ}
    {A : SetFamily (K := K) (O := O) X R (n + 1)}
    {f : FieldFamily (K := K) (O := O) (X ⊕ Unit) R n}
    (h : mixedFamilyGraph (S := S)
      (fun z t => {a | Fin.cons (z (.inr ())) a ∈ A (z ∘ Sum.inl) t}) f) :
    mixedFamilyGraph (S := S) A (fun z t a => f (Sum.elim z (fun _ => a 0)) t (Fin.tail a)) := by
  let ι : (X ⊕ Unit) ⊕ Fin (n + 1) → X ⊕ Fin (n + 2) :=
    Sum.elim (Sum.elim Sum.inl (fun _ => .inr 0)) (Sum.inr ∘ Fin.succ)
  refine (h.comap (Sum.map ι id) id).congr fun v t => ?_
  let a := v ∘ Sum.inl ∘ Sum.inr
  let z := v ∘ Sum.inl ∘ Sum.inl
  have hz : (v ∘ Sum.inl ∘ ι ∘ Sum.inl) = Sum.elim z (fun _ => a 0) := by
    funext j
    cases j <;> rfl
  change (Fin.cons (a 0) (Fin.tail a) ∈ A z t ∧ _ = f (v ∘ Sum.inl ∘ ι ∘ Sum.inl) t _) ↔ _
  rw [hz, Fin.cons_self_tail]
  rfl

private theorem mixedFamilyForm_cons {S : SortedSubstructure M₀} {X R : Type} {n : ℕ}
    {A : SetFamily (K := K) (O := O) X R (n + 1)}
    {ω : FormFamily (K := K) (O := O) X R (n + 1)} (h : mixedFamilyForm (S := S) A ω) :
    mixedFamilyForm (S := S) (n := n)
      (fun z t => {a | Fin.cons (z (.inr ())) a ∈ A (z ∘ Sum.inl) t})
      (fun z t a => ω (z ∘ Sum.inl) t (Fin.cons (z (.inr ())) a)) := by
  let ι : Fin (n + 2) → (X ⊕ Unit) ⊕ Fin (n + 1) := Fin.cons (.inl (.inr ())) Sum.inr
  refine (h.comap (Sum.elim (Sum.inl ∘ Sum.inl) ι) id).congr fun v t => ?_
  change (v ∘ ι ∈ _ ∧ _ = ω _ _ (v ∘ ι)) ↔ _
  simp only [ι, Fin.comp_cons]
  rfl

private theorem mixedFamilyGraph_cons {S : SortedSubstructure M₀} {X R : Type} {n : ℕ}
    {A : SetFamily (K := K) (O := O) X R (n + 1)}
    {f : FieldFamily (K := K) (O := O) X R (n + 1)} (h : mixedFamilyGraph (S := S) A f) :
    mixedFamilyGraph (S := S) (n := n)
      (fun z t => {a | Fin.cons (z (.inr ())) a ∈ A (z ∘ Sum.inl) t})
      (fun z t a => f (z ∘ Sum.inl) t (Fin.cons (z (.inr ())) a)) := by
  let ι : Fin (n + 2) → (X ⊕ Unit) ⊕ Fin (n + 1) := Fin.cons (.inl (.inr ())) Sum.inr
  refine (h.comap (Sum.map (Sum.elim (Sum.inl ∘ Sum.inl) ι) id) id).congr fun v t => ?_
  change ((v ∘ Sum.inl) ∘ ι ∈ _ ∧ _ = f _ _ ((v ∘ Sum.inl) ∘ ι)) ↔ _
  simp only [ι, Fin.comp_cons]
  rfl

private theorem gammaDiamond_good_first {T : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P T)
    {S : SortedSubstructure M₀} {X R : Type} {n : ℕ} {d e : K}
    (hd : d ∈ S.carrier .vf) (heS : e ∈ S.carrier .vf) (he : 0 < e)
    (heγ : O.valuation e < O.valuation d)
    (F : UnaryFamily (S := S) X R (n + 1) (O.valuation d)) :
    ∃ ρ : (X → K) → (R → RV0 O) → K → K,
      HeadGraph (S := S) ρ ∧
      (∀ z t a, ρ z t a ∈ openDisc O a (O.valuation d)) ∧
      ∀ z t a, interior {x | Fin.cons (ρ z t a) x ∈ F.N z t} = ∅ := by
  let BAD (z : X → K) (t : R → RV0 O) : Set K :=
    {a | (interior {x | Fin.cons a x ∈ F.N z t}).Nonempty}
  have hbad : MixedPred S (I := X ⊕ Unit) (R := R) (fun v t => v (.inr ()) ∈ BAD (v ∘ Sum.inl) t) :=
    gammaDiamond_mixedPred_nonempty_interior I.section2.terms (mixedFamilySet_cons F.defN)
  obtain ⟨ρ, hρ, hspec, _, _⟩ :=
    gammaDiamond_exists_disc_avoidance I.section2.terms hd heS he heγ hbad
    (fun z t => gammaDiamond_finite_interior_slices I
      (IntegrationTCVF.Section4.def_fixFiberParams I F.defN z t) (F.thin z t))
  exact ⟨ρ, hρ, fun z t a => (hspec z t a).1,
    fun z t a => not_nonempty_iff_eq_empty.mp (hspec z t a).2⟩

private def UnaryFamily.slice {S : SortedSubstructure M₀} {X R : Type} {n : ℕ}
    {γ : O.ValueGroup} (F : UnaryFamily (S := S) X R (n + 1) γ) (hγ : γ ≠ 0)
    (ρ : (X → K) → (R → RV0 O) → K → K)
    (hρ : HeadGraph (S := S) ρ)
    (hnear : ∀ z t a, ρ z t a ∈ openDisc O a γ)
    (hgood : ∀ z t a, interior {x | Fin.cons (ρ z t a) x ∈ F.N z t} = ∅) :
    UnaryFamily (S := S) (X ⊕ Unit) R n γ := by
  let cons (z : X ⊕ Unit → K) (a : Fin (n + 1) → K) : Fin (n + 2) → K :=
    Fin.cons (z (.inr ())) a
  let move := fun (z : X → K) (t : R → RV0 O) (a : Fin (n + 2) → K) =>
    Fin.cons (ρ z t (a 0)) (Fin.tail a)
  let A := fun (z : X ⊕ Unit → K) t => {a | cons z a ∈ F.A (z ∘ Sum.inl) t}
  let B := fun (z : X ⊕ Unit → K) t => {a | cons z a ∈ F.B (z ∘ Sum.inl) t}
  let N := fun (z : X ⊕ Unit → K) t => {a | move (z ∘ Sum.inl) t (cons z a) ∈ F.N (z ∘ Sum.inl) t}
  let f := fun (z : X ⊕ Unit → K) t a => F.f (z ∘ Sum.inl) t (move (z ∘ Sum.inl) t (cons z a))
  have hmove z t (a : Fin (n + 2) → K) : move z t a ∈ openPolydisc O a γ := by
    simpa only [Fin.cons_self_tail] using
      openPolydisc_cons_of_disc hγ (hnear z t (a 0)) (Fin.tail a)
  have hAm z t : MapsTo (move z t) (F.A z t) (F.A z t) :=
    fun a ha => (F.constA z t a ha _ (hmove z t a)).1
  have hN : mixedFamilySet (S := S)
      (fun z t => {a : Fin (n + 2) → K | move z t a ∈ F.N z t}) := by
    have hbase : MixedPred S
        (I := (X ⊕ Fin (n + 2)) ⊕ Empty) (R := R)
        (fun v t => v ∘ Sum.inl ∘ Sum.inr ∈ F.N (v ∘ Sum.inl ∘ Sum.inl) t) :=
      MixedPred.comap F.defN Sum.inl id
    have hr := mixedFamily_replace_first
      (φ := fun z t a (_ : Empty → K) => a ∈ F.N z t) hbase hρ
    exact hr.comap (Sum.elim id Empty.elim) id
  refine ⟨A, B, N, f, (fun z t a => F.ω (z ∘ Sum.inl) t (cons z a)),
    (fun z t a => F.σ (z ∘ Sum.inl) t (cons z a)), mixedFamilySet_cons F.defA,
    mixedFamilySet_cons F.defB, mixedFamilySet_cons hN, ?_, mixedFamilyForm_cons F.defω,
    mixedFamilyForm_cons F.defσ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact mixedFamilyGraph_cons (f := fun z t a => F.f z t (move z t a))
      (gammaDiamond_repaired_scalar_graph F.defA F.defF hρ hAm)
  · intro z t a ha b hb
    exact F.constA _ t _ ha _ (cons_mem_openPolydisc (mem_openDisc_center O hγ _) hb)
  · intro z t a ha b hb
    exact F.constB _ t _ ha _ (cons_mem_openPolydisc (mem_openDisc_center O hγ _) hb)
  · exact fun z t a ha => F.nzA _ t _ ha
  · exact fun z t a ha => F.nzB _ t _ ha
  · exact fun z t => hgood (z ∘ Sum.inl) t (z (.inr ()))
  · intro z t
    dsimp only [A, B, f]
    have hh := hnear (z ∘ Sum.inl) t (z (.inr ()))
    rw [gammaDiamond_cons_eq hγ (fun a ha b hb => (F.constA _ t a ha b hb).1) hh,
      gammaDiamond_cons_eq hγ (fun a ha b hb => (F.constB _ t a ha b hb).1) hh]
    exact gammaDiamond_bijOn_updateLast_cons (F.bij _ _) _
  · intro z t
    let q := ρ (z ∘ Sum.inl) t (z (.inr ()))
    have hcons : Continuous (fun a : Fin (n + 1) → K => Fin.cons (α := fun _ => K) q a) := by
      apply continuous_pi
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [Fin.cons_zero] using
          (continuous_const : Continuous (fun _ : Fin (n + 1) → K => q))
      · simpa only [Fin.cons_succ] using (continuous_apply (A := fun _ : Fin (n + 1) => K) j)
    exact (F.cont _ _).comp hcons.continuousOn fun a ha => hAm _ _ ha
  · intro z t a ha haN
    let p := z (.inr ())
    let q := ρ (z ∘ Sum.inl) t p
    let w := z ∘ Sum.inl
    have ha' : Fin.cons q a ∈ F.A w t := hAm _ _ ha
    obtain ⟨d, hd, he⟩ := F.deriv w t _ ha' haN
    have he' : (fun x => f z t (Function.update a (Fin.last n) x)) =
        (fun x => F.f w t (Function.update (Fin.cons q a) (Fin.last (n + 1)) x)) := by
      funext x
      exact congrArg (F.f w t) (Fin.cons_update (α := fun _ => K) q a (Fin.last n) x)
    refine ⟨d, he'.symm ▸ hd, ?_⟩
    rw [updateLast_cons] at he
    let b := updateLast (f z t) a
    have hb' : Fin.cons q b ∈ F.B w t :=
      (updateLast_cons (f := F.f w t) q a) ▸ (F.bij w t).1 ha'
    have hω := (F.constA w t _ ha _ (openPolydisc_cons_of_disc hγ (hnear w t p) a)).2
    have hσ := (F.constB w t _ hb' _
      (openPolydisc_cons_of_disc hγ (openDisc_rev (hnear w t p)) b)).2
    exact hω.symm.trans (he.trans (congrArg (· * signedValuation O hO.out d) hσ.symm))

private theorem UnaryFamilyRepair.of_slices {T : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P T)
    {S : SortedSubstructure M₀} {X R : Type} {n : ℕ} {u e : K}
    (hu : u ∈ S.carrier .vf) (heS : e ∈ S.carrier .vf) (he : 0 < e)
    (heγ : O.valuation e < O.valuation u)
    (F : UnaryFamily (S := S) X R (n + 1) (O.valuation u))
    (hm : O.valuation u ≠ 0)
    (ρ : (X → K) → (R → RV0 O) → K → K)
    (hρ : HeadGraph (S := S) ρ)
    (hnear : ∀ z t a, ρ z t a ∈ openDisc O a (O.valuation u))
    (hgood : ∀ z t a, interior {x | Fin.cons (ρ z t a) x ∈ F.N z t} = ∅)
    (G : UnaryFamilyRepair (F.slice hm ρ hρ hnear hgood)) :
    Nonempty (UnaryFamilyRepair F) := by
  let H := F.slice hm ρ hρ hnear hgood
  let vf : Bool → FieldFamily (K := K) (O := O) X R (n + 1) := fun j z t a =>
    (if j then G.d else G.g) (Sum.elim z (fun _ => a 0)) t (Fin.tail a)
  have hv (j : Bool) : mixedFamilyGraph (S := S) F.A (vf j) := by
    cases j
    · exact mixedFamilyGraph_uncurry G.defG
    · exact mixedFamilyGraph_uncurry G.defD
  have hvc (j : Bool) (z : X → K) (t : R → RV0 O) (a : K) :
      ContinuousOn (fun x => vf j z t (Fin.cons a x)) {x | Fin.cons a x ∈ F.A z t} := by
    cases j
    · simp only [vf, Bool.false_eq_true, ite_false, Fin.cons_zero, Fin.tail_cons]
      exact G.contG (Sum.elim z (fun _ : Unit => a)) t
    · simp only [vf, ite_true, Fin.cons_zero, Fin.tail_cons]
      exact G.contD (Sum.elim z (fun _ : Unit => a)) t
  have hinv z t : IsInvariant O (fun _ : Fin (n + 2) => O.valuation u) (F.A z t) :=
    (isInvariant_const_iff hm).mpr fun a ha b hb => (F.constA z t a ha b hb).1
  obtain ⟨θ, _, hθ, hdef, hcont⟩ := gammaDiamond_exists_first_coordinate_repair I hu heS
    he heγ F.defA hv hvc hinv
  let g : FieldFamily (K := K) (O := O) X R (n + 1) := fun z t a =>
    vf false z t (Fin.cons (θ z t (a 0)) (Fin.tail a))
  let d : FieldFamily (K := K) (O := O) X R (n + 1) := fun z t a =>
    vf true z t (Fin.cons (θ z t (a 0)) (Fin.tail a))
  refine ⟨⟨g, d, hdef false, hdef true, ?_, hcont false, hcont true, ?_⟩⟩
  · intro z t
    refine gammaDiamond_bijOn_updateLast_of_cons fun p => ?_
    let q := θ z t p
    have ha := gammaDiamond_cons_eq hm (fun a ha b hb => (F.constA z t a ha b hb).1) (hθ z t p)
    have hb := gammaDiamond_cons_eq hm (fun a ha b hb => (F.constB z t a ha b hb).1) (hθ z t p)
    rw [ha, hb]
    change BijOn (updateLast (fun x => g z t (Fin.cons p x))) (H.A (Sum.elim z fun _ => q) t)
      (H.B (Sum.elim z fun _ => q) t)
    simpa only [g, vf, q, Fin.cons_zero, Fin.tail_cons, Bool.false_eq_true, ite_false] using
      G.bij (Sum.elim z (fun _ : Unit => q)) t
  · intro z t a ha
    let q := θ z t (a 0)
    let zq := Sum.elim z (fun _ : Unit => q)
    let aq := Fin.cons q (Fin.tail a)
    have hanear : aq ∈ openPolydisc O a (O.valuation u) := by
      rw [← Fin.cons_self_tail a]
      exact openPolydisc_cons_of_disc hm (hθ z t (a 0)) _
    have hω := F.constA z t a ha aq hanear
    have hAq : Fin.tail a ∈ H.A zq t := hω.1
    obtain ⟨hD, hform⟩ := G.deriv zq t (Fin.tail a) hAq
    have hfun : (fun x => g z t (Function.update a (Fin.last (n + 1)) x)) =
        (fun x => G.g zq t (Function.update (Fin.tail a) (Fin.last n) x)) := by
      funext x
      change vf false z t (Fin.cons
        (θ z t ((Function.update a (Fin.last (n + 1)) x) 0))
        (Fin.tail (Function.update a (Fin.last (n + 1)) x))) = _
      have hgx : Function.update (Fin.cons (α := fun _ => K) (θ z t (a 0)) (Fin.tail a))
          (Fin.last (n + 1)) x =
          Fin.cons (θ z t (a 0)) (Function.update (Fin.tail a) (Fin.last n) x) := by
        rw [show Fin.last (n + 1) = (Fin.last n).succ from by apply Fin.ext; simp]
        exact (Fin.cons_update (α := fun _ => K) _ _ _ _).symm
      rw [gammaDiamond_replace_first_update_last, hgx]
      simp only [vf, Bool.false_eq_true, ite_false, Fin.cons_zero, Fin.tail_cons]
      rfl
    have hlast : a (Fin.last (n + 1)) = Fin.tail a (Fin.last n) := rfl
    refine ⟨by rw [hfun, hlast]; exact hD, ?_⟩
    let b := updateLast (G.g zq t) (Fin.tail a)
    have hbq : Fin.cons q b ∈ F.B z t := (G.bij zq t).1 hAq
    have hσ := (F.constB z t _ hbq _
      (openPolydisc_cons_of_disc hm (openDisc_rev (hθ z t (a 0))) b)).2
    have he : updateLast (g z t) a = Fin.cons (a 0) b := by
      conv_lhs => rw [← Fin.cons_self_tail a]
      rw [updateLast_cons]
      rfl
    rw [he]
    exact hω.2.symm.trans (hform.trans (congrArg (· * signedValuation O hO.out (d z t a))
      hσ.symm))

private def UnaryFamily.quotient {S : SortedSubstructure M₀} {X R : Type}
    {γ : O.ValueGroup} (F : UnaryFamily (S := S) X R 0 γ)
    (z : X → K) (t : R → RV0 O) (a : K) : SignedForm (O := O) :=
  open Classical in
  if (fun _ => a) ∈ F.A z t then
    F.ω z t (fun _ => a) / F.σ z t (fun _ => F.f z t (fun _ => a))
  else 0

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
private theorem updateLast_const (f : (Fin 1 → K) → K) (a : Fin 1 → K) :
    updateLast f a = fun _ => f a := by
  funext i
  rw [Fin.eq_zero i]
  exact Function.update_self (Fin.last 0) (f a) a

private theorem UnaryFamily.quotient_ne_zero {S : SortedSubstructure M₀} {X R : Type}
    {γ : O.ValueGroup} (F : UnaryFamily (S := S) X R 0 γ)
    (z : X → K) (t : R → RV0 O) (a : K) (h : (fun _ => a) ∈ F.A z t) :
    F.quotient z t a ≠ 0 := by
  have hb := (F.bij z t).1 h
  rw [updateLast_const] at hb
  unfold UnaryFamily.quotient
  rw [ite_eq_left h]
  exact div_ne_zero (F.nzA z t _ h) (F.nzB z t _ hb)

private theorem UnaryFamily.mixedQuotient {S : SortedSubstructure M₀} {X R : Type}
    {γ : O.ValueGroup} (F : UnaryFamily (S := S) X R 0 γ) :
    MixedPred S (I := X ⊕ Unit) (R := R ⊕ Unit)
      (fun v t => (fun _ => v (.inr ())) ∈ F.A (v ∘ Sum.inl) (t ∘ Sum.inl) ∧
        signedValue O hO.out (t (.inr ())) =
          F.quotient (v ∘ Sum.inl) (t ∘ Sum.inl) (v (.inr ()))) := by
  let Y := (X ⊕ Unit) ⊕ Unit
  let T := (R ⊕ Unit) ⊕ Fin 2
  let ix : X → Y := Sum.inl ∘ Sum.inl
  let a : Y := .inl (.inr ())
  let b : Y := .inr ()
  let ir : R → T := Sum.inl ∘ Sum.inl
  let r : T := .inl (.inr ())
  let s : T := .inr 0
  let t : T := .inr 1
  have hA := MixedPred.comap F.defω (Sum.elim ix (fun _ => a))
    (Sum.elim ir (fun _ => t))
  have hB := MixedPred.comap F.defσ (Sum.elim ix (fun _ => b))
    (Sum.elim ir (fun _ => s))
  have hf := MixedPred.comap F.defF (Sum.elim (Sum.elim ix fun _ => a) fun _ => b) ir
  have hm := mixedPred_of_isRVSet (I := Y) (isRVSet_mul (S := S) (I := Fin 3) 0 1 2)
    (![r, s, t] : Fin 3 → T)
  refine (((hf.and hA).and hB).and hm).exists_mixed.congr fun v w => ?_
  let z := v ∘ Sum.inl
  let u := w ∘ Sum.inl
  let x := v (.inr ())
  let Ax := (fun _ : Fin 1 => x) ∈ F.A z u
  let y := F.f z u (fun _ => x)
  let Aω := F.ω z u (fun _ => x)
  let Bσ (b : K) := F.σ z u (fun _ => b)
  let sv := signedValue O hO.out
  change (∃ b : Unit → K, ∃ c : Fin 2 → RV0 O,
    (((Ax ∧ b () = y) ∧ Ax ∧ sv (c 1) = Aω) ∧
      ((fun _ => b ()) ∈ F.B z u ∧ sv (c 0) = Bσ (b ()))) ∧
      c 1 = w (.inr ()) * c 0) ↔ Ax ∧ sv (w (.inr ())) = F.quotient z u x
  constructor
  · rintro ⟨b, c, ⟨⟨⟨ha, he⟩, -, hω⟩, hb, hσ⟩, hp⟩
    refine ⟨ha, ?_⟩
    have hσ0 := F.nzB z u _ hb
    have eq := (map_mul sv _ _).symm.trans ((congrArg sv hp).symm.trans hω)
    change sv (w (.inr ())) * sv (c 0) = Aω at eq
    unfold UnaryFamily.quotient
    rw [ite_eq_left ha]
    have hnz : Bσ y ≠ 0 := he ▸ hσ0
    exact (eq_div_iff hnz).mpr ((congrArg (sv (w (.inr ())) * ·)
      (hσ.trans (congrArg Bσ he))).symm.trans eq)
  · rintro ⟨ha, hq⟩
    have hb := (F.bij z u).1 ha
    rw [updateLast_const] at hb
    obtain ⟨b, hbval⟩ :=
      (WithZero.map'_surjective (signedValueUnit_surjective O hO.out)) (Bσ y)
    change sv b = Bσ y at hbval
    refine ⟨fun _ => y, ![b, w (.inr ()) * b], ⟨⟨⟨ha, rfl⟩, ha, ?_⟩, hb, hbval⟩, rfl⟩
    have hσ0 := F.nzB z u _ hb
    unfold UnaryFamily.quotient at hq
    rw [ite_eq_left ha] at hq
    change sv (w (.inr ()) * b) = Aω
    rw [map_mul sv, hbval]
    exact (eq_div_iff hσ0).mp hq

private theorem UnaryFamily.quotientEq {S : SortedSubstructure M₀} {X R : Type}
    {γ : O.ValueGroup} (F : UnaryFamily (S := S) X R 0 γ) :
    MixedPred S (I := (X ⊕ Unit) ⊕ Unit) (R := R)
      (fun v t => F.quotient (v ∘ Sum.inl ∘ Sum.inl) t (v (.inl (.inr ()))) =
        F.quotient (v ∘ Sum.inl ∘ Sum.inl) t (v (.inr ()))) := by
  let Y := (X ⊕ Unit) ⊕ Unit
  let ix : X → Y := Sum.inl ∘ Sum.inl
  let a : Y := .inl (.inr ())
  let b : Y := .inr ()
  have ha := MixedPred.comap F.defA (Sum.elim ix fun _ => a) id
  have hb := MixedPred.comap F.defA (Sum.elim ix fun _ => b) id
  have h := (F.mixedQuotient.comap (I' := Y ⊕ Empty)
    (Sum.inl ∘ Sum.elim ix (fun _ => a)) id).and
    (F.mixedQuotient.comap (Sum.inl ∘ Sum.elim ix (fun _ => b)) id)
  refine ((h.exists_mixed (Y := Empty) (Z := Unit)).or (ha.not.and hb.not)).congr fun v t => ?_
  let z := v ∘ ix
  let A₁ := (fun _ : Fin 1 => v a) ∈ F.A z t
  let A₂ := (fun _ : Fin 1 => v b) ∈ F.A z t
  let q₁ := F.quotient z t (v a)
  let q₂ := F.quotient z t (v b)
  change ((∃ _ : Empty → K, ∃ r : Unit → RV0 O,
    (A₁ ∧ signedValue O hO.out (r ()) = q₁) ∧
    (A₂ ∧ signedValue O hO.out (r ()) = q₂)) ∨ (¬ A₁ ∧ ¬ A₂)) ↔ q₁ = q₂
  constructor
  · rintro (⟨_, _, ⟨_, h₁⟩, _, h₂⟩ | ⟨h₁, h₂⟩)
    · exact h₁.symm.trans h₂
    · change F.quotient z t (v a) = F.quotient z t (v b)
      exact (ite_eq_right h₁).trans (ite_eq_right h₂).symm
  · intro h
    by_cases h₁ : A₁ <;> by_cases h₂ : A₂
    · obtain ⟨r, hr⟩ := (WithZero.map'_surjective (signedValueUnit_surjective O hO.out)) q₁
      exact Or.inl ⟨Empty.elim, fun _ => r, ⟨h₁, hr⟩, h₂, hr.trans h⟩
    · have hz : q₂ = 0 := by exact ite_eq_right h₂
      exact (F.quotient_ne_zero z t _ h₁ (h.trans hz)).elim
    · have hz : q₁ = 0 := by exact ite_eq_right h₁
      exact (F.quotient_ne_zero z t _ h₂ (h.symm.trans hz)).elim
    · exact Or.inr ⟨h₁, h₂⟩

private theorem UnaryFamily.repair_base {T : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P T)
    {S : SortedSubstructure M₀} {X R : Type} {u : K}
    (hu : u ∈ S.carrier .vf) (hu0 : u ≠ 0)
    (F : UnaryFamily (S := S) X R 0 (O.valuation u)) :
    Nonempty (UnaryFamilyRepair F) := by
  obtain ⟨c, hc0, hc⟩ := I.section2.nontrivial
  have hγ := (map_ne_zero O.valuation).mpr hu0
  let p : K → Fin 1 → K := fun x _ => x
  let ψ : (Fin 1 → K) ≃ₜ K := Homeomorph.piUnique (fun _ => K)
  have hp : Continuous p := ψ.symm.continuous
  have hpx (a : Fin 1 → K) : p (a 0) = a := funext fun j => congrArg a (Fin.eq_zero j).symm
  let A z t := p ⁻¹' F.A z t
  let N z t := p ⁻¹' F.N z t
  let f z t x := F.f z t (p x)
  have hAinv z t : IsInvariant O (fun _ : Fin 1 => O.valuation u) (F.A z t) :=
    (isInvariant_const_iff hγ).mpr fun a ha b hb => (F.constA z t a ha b hb).1
  have hopen z t : IsOpen (A z t) := ((hAinv z t).isOpen hO.out hc0 hc hγ).preimage
    hp
  have hcont z t : ContinuousOn (f z t) (A z t) :=
    (F.cont z t).comp hp.continuousOn (fun _ h => h)
  have hinj z t : InjOn (f z t) (A z t) := by
    intro x hx y hy he
    have hh := (F.bij z t).injOn hx hy (by
      simp only [updateLast_const]
      exact congrArg p he)
    exact congrFun hh 0
  have hNdef : MixedPred S (I := X ⊕ Unit) (R := R) (fun v t => v (.inr ()) ∈ N (v ∘ Sum.inl) t) :=
    MixedPred.comap F.defN (Sum.elim Sum.inl (fun _ => Sum.inr ())) id
  have hNfin z t : (N z t).Finite := by
    refine (gammaDiamond_finite_interior_slices I
      (IntegrationTCVF.Section4.def_fixFiberParams I F.defN z t) (F.thin z t)).subset ?_
    intro x hx
    refine ⟨(fun i => Fin.elim0 i), ?_⟩
    rw [(isOpen_discrete _).interior_eq]
    change Fin.cons x (fun i => Fin.elim0 i) ∈ F.N z t
    exact (hpx (Fin.cons x fun i => Fin.elim0 i)) ▸ hx
  have hf : UnaryGraph (S := S) A f :=
    (MixedPred.comap F.defF (Sum.map (Sum.elim Sum.inl (fun _ => Sum.inr ())) id) id).congr
      fun _ _ => and_congr_right fun _ => eq_comm
  have hq z t x (hx : x ∈ A z t) : ∀ᶠ y in 𝓝 x, F.quotient z t y = F.quotient z t x := by
    have hy := (hopen z t).mem_nhds hx
    have hxD := (isOpen_openDisc hO.out hc0 hc _ hγ).mem_nhds
      (mem_openDisc_center O hγ x)
    have hfD := ((hcont z t).continuousAt hy).preimage_mem_nhds
      ((isOpen_openDisc hO.out hc0 hc _ hγ).mem_nhds (mem_openDisc_center O hγ (f z t x)))
    have hB := (F.bij z t).1 hx
    rw [updateLast_const] at hB
    filter_upwards [hy, hxD, hfD] with y hy hxy hfy
    have hω := (F.constA z t (p x) hx (p y) (mem_openPolydisc.mpr fun _ => hxy)).2
    have hσ := (F.constB z t _ hB _ (mem_openPolydisc.mpr fun _ => hfy)).2
    unfold UnaryFamily.quotient
    rw [ite_eq_left (show p y ∈ F.A z t from hy),
      ite_eq_left (show p x ∈ F.A z t from hx)]
    exact congrArg₂ (· / ·) hω hσ
  have hder z t x (hx : x ∈ A z t) (hxN : x ∉ N z t) e
      (hd : HasOrderDerivativeAt (f z t) x e) : signedValuation O hO.out e = F.quotient z t x := by
    obtain ⟨d, hD, he⟩ := F.deriv z t (p x) hx hxN
    have hfun : (fun y => F.f z t (Function.update (p x) (Fin.last 0) y)) = f z t :=
      funext fun y => congrArg (F.f z t) (funext fun j => by rw [Fin.eq_zero j]; simp [p])
    rw [hfun] at hD
    have hb := (F.bij z t).1 hx
    rw [updateLast_const] at hb he
    have hB0 := F.nzB z t _ hb
    rw [hd.unique hD, UnaryFamily.quotient, ite_eq_left (show p x ∈ F.A z t from hx)]
    exact (eq_div_iff hB0).mpr ((mul_comm _ _).trans he.symm)
  obtain ⟨g, d, hg, hd, hb, hdcont, hprop⟩ := gammaDiamond_adjust_unary_family I hf hNdef
    (F.quotientEq.congr fun _ _ => eq_comm) hopen hcont hinj hNfin F.quotient_ne_zero hder hq
    hu hu hu0 hu0
  let g' z t (a : Fin 1 → K) := g z t (a 0)
  let d' z t (a : Fin 1 → K) := d z t (a 0)
  have hgraph {q} (hq : UnaryGraph (S := S) A q) :
      mixedFamilyGraph (S := S) F.A (fun z t a => q z t (a 0)) :=
    (MixedPred.comap hq (Sum.map (Sum.elim Sum.inl (fun _ => Sum.inr 0)) id) id).congr
      fun v t => by
        change (p (v (.inl (.inr 0))) ∈ F.A _ t ∧ q _ t _ = v (.inr ())) ↔ _
        rw [show p (v (.inl (.inr 0))) = v ∘ Sum.inl ∘ Sum.inr from hpx (v ∘ Sum.inl ∘ Sum.inr)]
        exact and_congr_right fun _ => eq_comm
  have hbij (z t) : BijOn (updateLast (g' z t)) (F.A z t) (F.B z t) := by
    have hi : BijOn (fun a : Fin 1 → K => a 0) (F.A z t) (A z t) :=
      ⟨fun a ha => hpx a ▸ ha, fun a _ b _ h =>
        (hpx a).symm.trans ((congrArg p h).trans (hpx b)), fun x hx => ⟨p x, hx, rfl⟩⟩
    have himage : p '' (f z t '' A z t) = F.B z t := by
      simp only [← hi.image_eq, image_image, ← (F.bij z t).image_eq]
      exact image_congr fun a _ => by
        change p (F.f z t (p (a 0))) = updateLast (F.f z t) a
        rw [hpx, updateLast_const]
    have h := (hb z t).comp hi
    rw [← himage]
    have hp' : Function.Injective p := fun _ _ h => congrFun h 0
    exact (hp'.injOn.bijOn_image.comp h).congr fun a _ => (updateLast_const (g' z t) a).symm
  have hdC z t : ContinuousOn (d' z t) (F.A z t) :=
    (hdcont z t).comp (continuous_apply 0).continuousOn fun a ha => hpx a ▸ ha
  have hgC z t : ContinuousOn (g' z t) (F.A z t) := by
    have hgOn : ContinuousOn (g z t) (A z t) := fun x hx =>
      (GeneralizedEuler.Section3.continuousAt_of_hasOrderDerivativeAt
        (hprop z t x hx).1).continuousWithinAt
    exact hgOn.comp (continuous_apply 0).continuousOn (fun a ha => hpx a ▸ ha)
  refine ⟨⟨g', d', hgraph hg, hgraph hd, hbij, hgC, hdC, ?_⟩⟩
  intro z t a ha
  have hx : a 0 ∈ A z t := hpx a ▸ ha
  obtain ⟨hD, hQ, hnear⟩ := hprop z t (a 0) hx
  change O.valuation (g z t (a 0) - f z t (a 0)) < O.valuation u at hnear
  have hb' := (F.bij z t).1 ha
  rw [updateLast_const] at hb' ⊢
  have hσ := (F.constB z t _ hb' (fun _ => g z t (a 0))
    (mem_openPolydisc.mpr fun _ => by simpa only [f, hpx] using hnear)).2
  refine ⟨?_, ?_⟩
  · have hd' : (fun x => g' z t (Function.update a (Fin.last 0) x)) = g z t := by
      funext x
      simp [g']
    rw [hd']
    exact hD
  · rw [UnaryFamily.quotient, ite_eq_left (show p (a 0) ∈ F.A z t from hx)] at hQ
    change signedValuation O hO.out (d z t (a 0)) =
      F.ω z t (p (a 0)) / F.σ z t (fun _ => F.f z t (p (a 0))) at hQ
    rw [hpx] at hQ
    have hnz := F.nzB z t _ hb'
    rw [hσ]
    exact ((eq_div_iff hnz).mp hQ).symm.trans (mul_comm _ _)

private theorem UnaryFamily.repair {T : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P T)
    {S : SortedSubstructure M₀} {X R : Type} {n : ℕ} {u e : K}
    (hu : u ∈ S.carrier .vf) (heS : e ∈ S.carrier .vf) (he : 0 < e)
    (heγ : O.valuation e < O.valuation u)
    (F : UnaryFamily (S := S) X R n (O.valuation u)) :
    Nonempty (UnaryFamilyRepair F) := by
  have hu0 : u ≠ 0 := (map_ne_zero O.valuation).mp (zero_le.trans_lt heγ).ne'
  induction n generalizing X with
  | zero => exact F.repair_base I hu hu0
  | succ n ih =>
    obtain ⟨ρ, hρ, hnear, hgood⟩ := gammaDiamond_good_first I hu heS he heγ F
    have hγ := (map_ne_zero O.valuation).mpr hu0
    obtain ⟨G⟩ := ih (F.slice hγ ρ hρ hnear hgood)
    exact UnaryFamilyRepair.of_slices I hu heS he heγ F hγ ρ hρ hnear hgood G

end UnaryInduction

/-- Membership in the graph of an extended signed form, using an RV representative. -/
private theorem gammaDiamond_mixedPred_formExt {S : SortedSubstructure M₀} {k : ℕ}
    (A : MuGammaVFObject M₀ S k) :
    MixedPred S (I := Fin k) (R := Fin (A.rvArity + 1))
      (fun v t => (v, Fin.init t) ∈ fromSorted A.carrier ∧
        signedValue O hO.out (t (Fin.last _)) = MuGammaVFObject.formExt A (v, Fin.init t)) :=
  (IntegrationTCVF.Section4.mixedPred_extendFormByZero
    (fun x => (A.form x : WithZero _)) (signedValue O hO.out) A.form_graph).comap id
      (Sum.elim Fin.castSucc (fun _ => Fin.last A.rvArity))

/-- A proper invariant signed form factors through a definable, locally constant RV label. -/
private theorem gammaDiamond_rvLabel {F : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P F) {S : SortedSubstructure M₀}
    (Pin : PreparationInputs (L := L) (P := P) S) (pts : BaseVFPoints S)
    {k : ℕ} (A : MuGammaVFObject M₀ S k) (hA : MuGammaVFObject.IsProperInvariantObject A) :
    ∃ (q : ℕ) (label : VFPoint O k A.rvArity → (Fin q → RV0 O)),
      MixedPred S (I := Fin k) (R := Fin A.rvArity ⊕ Fin q)
        (fun v t => (v, t ∘ Sum.inl) ∈ fromSorted A.carrier ∧
          label (v, t ∘ Sum.inl) = t ∘ Sum.inr) ∧
      (∀ x ∈ fromSorted A.carrier, ∀ᶠ b in 𝓝 x.1,
        label (b, x.2) = label x) ∧
      ∀ x ∈ fromSorted A.carrier, ∀ y ∈ fromSorted A.carrier, label x = label y →
        MuGammaVFObject.formExt A x = MuGammaVFObject.formExt A y := by
  let C := fromSorted A.carrier
  have hC : MixedPred S (fun v t => (v, t) ∈ C) := MixedPred.of_set A.definable
  cases k with
  | zero =>
    exact ⟨A.rvArity, Prod.snd, (hC.comap id Sum.inl).and (MixedPred.iInter fun i =>
      MixedPred.eq_rv (Sum.inl i) (Sum.inr i)) |>.congr fun v t =>
        and_congr_right fun _ => ⟨funext, congrFun⟩,
      fun _ _ => Eventually.of_forall fun _ => rfl, fun x _ y _ he =>
        congrArg (MuGammaVFObject.formExt A) (Prod.ext (Subsingleton.elim _ _) he)⟩
  | succ n =>
    let hF := I.section2.terms
    let H := rvHull O C
    have hH := IntegrationTCVF.Section4.mixedPred_rvHull hC
    have hHi := IntegrationTCVF.Section4.isProperInvariant_rvHull hA.1
    let W : Set (VFPoint O (n + 1) (A.rvArity + 1)) :=
      {x | (x.1, Fin.init x.2) ∈ C ∧ signedValue O hO.out (x.2 (Fin.last _)) =
        MuGammaVFObject.formExt A (x.1, Fin.init x.2)}
    have hW : MixedPred S (fun v t => (v, t) ∈ W) := gammaDiamond_mixedPred_formExt A
    obtain ⟨b, hbS, hb0, hbH, hbW⟩ := IntegrationTCVF.Section4.exists_base_point_ne_zero pts hF
      (Φ := fun b => (∀ t, IsInvariant O (fun _ => O.valuation b) (vfFiber H t)) ∧
        ∀ t, IsInvariant O (fun _ => O.valuation b) (vfFiber W t))
      ((IntegrationTCVF.Section4.mixedPred_isInvariant_radius hF hH).and
        (IntegrationTCVF.Section4.mixedPred_isInvariant_radius hF hW)) (by
      obtain ⟨γ, hγ, hγH⟩ := hHi.radius
      obtain ⟨δ, hδ, hδC⟩ := hA.1.radius
      obtain ⟨ε, hε, hεform⟩ := hA.2.1
      obtain ⟨c, hc⟩ := O.valuation_surjective (min γ (min δ ε))
      have hmin := (lt_min (zero_lt_iff.mpr hγ)
        (lt_min (zero_lt_iff.mpr hδ) (zero_lt_iff.mpr hε))).ne'
      refine ⟨c, fun h => hmin (hc.symm.trans (h ▸ map_zero _)), ?_⟩
      rw [hc]
      refine ⟨fun t => (hγH t).mono fun _ => min_le_left _ _, fun t => ?_⟩
      refine (isInvariant_const_iff hmin).mpr fun a ha z hz => ?_
      obtain ⟨haC, haform⟩ := show (a, t) ∈ W from ha
      have hzC := (isInvariant_const_iff hδ).mp (hδC (Fin.init t)) a haC
        (openPolydisc_mono _ ((min_le_right _ _).trans (min_le_left _ _)) hz)
      exact ⟨hzC, haform.trans (hεform _ haC z
        (openPolydisc_mono _ ((min_le_right _ _).trans (min_le_right _ _)) hz) hzC).symm⟩)
    let p := IntegrationTCVF.Section4.boundedPreparation O (n := n + 1) (r := A.rvArity) b
    let J (w : Fin 1 → RV0 O) := {x ∈ C |
      signedValue O hO.out (w 0) = MuGammaVFObject.formExt A x}
    let B (_ : Unit) (w : Fin 1 → RV0 O) := p '' J w
    have hp := (hH.comap Sum.inl Sum.inl).and
      (IntegrationTCVF.Section4.mixedPred_boundedPreparation_graph hF hbS)
    have hH' := IntegrationTCVF.Section4.mixedPred_image hp
    have hHi' := IntegrationTCVF.Section4.isProperInvariant_boundedPreparation_image hb0 hHi hbH
    have hHdb := IntegrationTCVF.Section4.isDoublyBoundedVF_boundedPreparation_image hb0 hHi.bounded
    have hpb := IntegrationTCVF.Section4.rvHull_boundedPreparation_image hb0
      (rvHull_idem O C) hbH
    have hbJ (w : Fin 1 → RV0 O) (t) :
        IsInvariant O (fun _ : Fin (n + 1) => O.valuation b) (vfFiber (J w) t) := by
      have h := hbW (Fin.snoc t (w 0))
      have he : vfFiber (J w) t = vfFiber W (Fin.snoc t (w 0)) := by
        ext a
        simp only [vfFiber, J, W, Set.mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last]
      exact he ▸ h
    have hJB (w : Fin 1 → RV0 O) : J w ⊆ H := fun _ hx =>
      subset_rvHull O C hx.1
    have hBdef (_ : Unit) : MixedPred S (I := Fin (n + 1))
        (R := Fin (A.rvArity + (n + 1)) ⊕ Fin 1)
        (fun v t => (v, t ∘ Sum.inl) ∈ B () (t ∘ Sum.inr)) := by
      let R := (Fin (A.rvArity + (n + 1)) ⊕ Fin 1) ⊕ Fin A.rvArity
      have h1 := (IntegrationTCVF.Section4.mixedPred_boundedPreparation_graph hF
        (n := n + 1) (r := A.rvArity) hbS).comap (R' := R)
        (Sum.elim Sum.inr Sum.inl) (Sum.elim Sum.inr (Sum.inl ∘ Sum.inl))
      have h2 := hW.comap (I' := Fin (n + 1) ⊕ Fin (n + 1)) (R' := R) Sum.inr
        (Fin.lastCases (Sum.inl (Sum.inr 0)) Sum.inr)
      refine (h1.and h2).exists_mixed.congr fun v t => ?_
      change (∃ a s, p (a, s) = (v, t ∘ Sum.inl) ∧
        (a, (Sum.elim t s) ∘ Fin.lastCases (.inl (.inr 0)) Sum.inr) ∈ W) ↔
          (v, t ∘ Sum.inl) ∈ B () (t ∘ Sum.inr)
      have hs (s : Fin A.rvArity → RV0 O) :
          Sum.elim t s ∘ Fin.lastCases (.inl (.inr 0)) Sum.inr = Fin.snoc s (t (.inr 0)) := by
        funext j
        refine Fin.lastCases ?_ (fun j => ?_) j <;> simp
      simp only [hs, W, B, J, Fin.init_snoc, Fin.snoc_last, Set.mem_ofPred_eq]
      exact ⟨fun ⟨a, s, ha, h⟩ => ⟨(a, s), h, ha⟩,
        fun ⟨x, hx, he⟩ => ⟨x.1, x.2, he, hx⟩⟩
    obtain ⟨q, g, _, _, _, _, hg, _, _, _, hBp, _⟩ :=
      IntegrationTCVF.Section4.exists_frozen_chain I Pin pts hH' hHi' hHdb hpb (n + 1) 0
        (by simp) b hbS hb0
        (IntegrationTCVF.Section4.isInvariant_boundedPreparation_image hb0 hbH)
        (by
          rintro _ ⟨y, _, rfl⟩ i
          exact IntegrationTCVF.Section4.le_valuation_boundedPreparation b y i)
        B hBdef (fun _ w => ⟨image_mono (hJB w),
          IntegrationTCVF.Section4.isInvariant_boundedPreparation_image hb0 (hbJ w)⟩)
        (fun _ _ y hy z _ he ht => (Prod.ext (funext fun i => he i (Nat.zero_le _)) ht) ▸ hy)
    have hgCont := IsSpecialCovariantFor.toCont hg (fun _ _ _ hg => hg.2)
    have ⟨hgInv, hgDb⟩ := IsSpecialCovariant.isProperInvariant_image I
      (IsSpecialCovariantFor.toSpecial hg) hHi' hHdb
    let f := (IntegrationTCVF.Section4.regularize O ∘ g) ∘ p
    have hfCont := hgCont.comp (IsContSpecialCovariant.regularize _
      ⟨hgInv, hgDb, hgInv.doublyBounded⟩)
    have hf := IsContProperSpecialCovariant.prepared b hbS hb0 hHi hbH hfCont
    have hCsub : C ⊆ H := subset_rvHull O C
    have hfGraph := (hf.toProper.mixedPred_graph hF hH).and (hC.comap Sum.inl Sum.inl)
    let label (x : VFPoint O (n + 1) A.rvArity) := (f x).2
    refine ⟨n + 1 + q, label, ?_, ?_, ?_⟩
    · refine hfGraph.exists_vf.congr fun v t => ?_
      exact ⟨fun ⟨_, ⟨_, he⟩, hx⟩ => ⟨hx, congrArg Prod.snd he⟩,
        fun ⟨hx, he⟩ => ⟨(f (v, t ∘ Sum.inl)).1,
          ⟨hCsub hx, Prod.ext rfl he⟩, hx⟩⟩
    · obtain ⟨c, hc0, hc⟩ := I.section2.nontrivial
      have hb := (map_ne_zero O.valuation).mpr hb0
      intro x hx
      have h := (IntegrationTCVF.Section4.continuousOn_fiber_prepared I hb0 hHi hbH hfCont
        x.2).2 x.1 (hCsub hx)
      rwa [((hbH x.2).isOpen hO.out hc0 hc hb).nhdsWithin_eq (hCsub hx)] at h
    · intro x hx y hy he
      obtain ⟨s, hs⟩ := exists_signedValue_eq
        (A.form ⟨mixedPoint x.1 x.2, hx⟩)
      let w : Fin 1 → RV0 O := fun _ => s
      have hxJ : x ∈ J w := ⟨hx, hs.trans (gammaFormExt_eq A _ hx).symm⟩
      have hgy : g (p y) ∈ g '' B () w := by
        rw [← hBp () w]
        refine ⟨g (p x), ⟨p x, ⟨x, hxJ, rfl⟩, rfl⟩, Prod.ext ?_ ?_⟩
        · funext j
          change rv O ((g (p x)).1 j) = rv O ((g (p y)).1 j)
          simpa only [label, f, Function.comp_apply, IntegrationTCVF.Section4.regularize,
            Fin.append_left] using congrFun he (Fin.castAdd q j)
        · funext j
          change (g (p x)).2 j = (g (p y)).2 j
          simpa only [label, f, Function.comp_apply, IntegrationTCVF.Section4.regularize,
            Fin.append_right] using congrFun he (Fin.natAdd (n + 1) j)
      obtain ⟨_, ⟨z, hz, rfl⟩, hzy⟩ := hgy
      have hpz : p z ∈ p '' H := ⟨z, hJB w hz, rfl⟩
      have hpy : p y ∈ p '' H := ⟨y, hCsub hy, rfl⟩
      have e := IsSpecialCovariant.injOn (IsSpecialCovariantFor.toSpecial hg) hpz hpy hzy
      have e := IntegrationTCVF.Section4.boundedPreparation_injective b e
      exact hxJ.2.symm.trans (e ▸ hz.2)

/-- Every proper invariant signed VF object has a proper invariant RV form on the same points. -/
theorem MuGammaVFObject.exists_proper_toGamma {F : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P F) {S : SortedSubstructure M₀}
    (Pin : PreparationInputs (L := L) (P := P) S) (pts : BaseVFPoints S)
    (Gin : GammaLiftInputs S) {k : ℕ} (A : MuGammaVFObject M₀ S k)
    (hA : MuGammaVFObject.IsProperInvariantObject A) :
    ∃ B : MuVFObject M₀ S k, MuVFObject.IsProperInvariantObject B ∧
      IntegrationTCVF.Section4.MuVFObject.toGamma B = A := by
  classical
  obtain ⟨q, label, hlabel, hloc, hconst⟩ := gammaDiamond_rvLabel I Pin pts A hA
  let C := fromSorted A.carrier
  let D := label '' C
  have hD : isRVSet M₀ S D := by
    refine IntegrationTCVF.Section4.isRVSet_of_mixedPred
      ((hlabel.comap (I' := Empty ⊕ Fin k) Sum.inr (Sum.elim Sum.inr Sum.inl)).exists_mixed.congr
        fun _ u => ?_)
    exact ⟨fun ⟨a, t, ht, he⟩ => ⟨(a, t), ht, he⟩,
      fun ⟨x, hx, he⟩ => ⟨x.1, x.2, hx, he⟩⟩
  let point (u : D) := Classical.choose u.property
  have hpoint (u : D) : point u ∈ C ∧ label (point u) = u.val :=
    Classical.choose_spec u.property
  let σ (u : D) : SignedValueGroup O :=
    A.form ⟨mixedPoint (point u).1 (point u).2, (hpoint u).1⟩
  have hσ (x : VFPoint O k A.rvArity) (hx : x ∈ C) (u : D) (he : label x = u.val) :
      (σ u : WithZero (SignedValueGroup O)) = MuGammaVFObject.formExt A x :=
    (gammaFormExt_eq A _ (hpoint u).1).symm.trans
      (hconst (point u) (hpoint u).1 x hx ((hpoint u).2.trans he.symm))
  have hΓ := IntegrationTCVF.Section4.mixedPred_extendFormByZero
    (fun x => (A.form x : WithZero (SignedValueGroup O))) (signedValue O hO.out) A.form_graph
  have hσdef : SortedDefinableOver M₀ S.carrier (gammaGraph σ) := by
    rw [IntegrationTCVF.Section3.DegreeZero.gammaGraph_eq]
    have h := (hlabel.comap (I' := Empty ⊕ Fin k) Sum.inr
      (Sum.elim Sum.inr (Sum.inl ∘ Sum.inl))).and
      (hΓ.comap Sum.inr (Sum.elim Sum.inr (Sum.inl ∘ Sum.inr)))
    refine IntegrationTCVF.Section4.isRVSet_of_mixedPred
      (D := {t | ∃ h : t ∘ Sum.inl ∈ D,
        signedValue O hO.out (t (.inr 0)) = (σ ⟨_, h⟩ : WithZero _)})
      (h.exists_mixed.congr fun _ t => ?_)
    constructor
    · rintro ⟨a, s, ⟨hx, he⟩, _, hs⟩
      have h : t ∘ Sum.inl ∈ D := ⟨(a, s), hx, he⟩
      exact ⟨h, hs.trans (hσ (a, s) hx ⟨_, h⟩ he).symm⟩
    · rintro ⟨h, hs⟩
      let u : D := ⟨_, h⟩
      exact ⟨(point u).1, (point u).2, hpoint u, (hpoint u).1,
        hs.trans (hσ (point u) (hpoint u).1 u (hpoint u).2)⟩
  obtain ⟨ω, hωnz, hωform, hωdef⟩ :=
    IntegrationTCVF.Section4.exists_rvForm_of_gammaForm Gin D σ hD hσdef
  let w (x : VFPoint O k A.rvArity) :=
    if hx : x ∈ C then ω ⟨label x, ⟨x, hx, rfl⟩⟩ else 0
  have hw (x : VFPoint O k A.rvArity) (hx : x ∈ C) : w x = ω ⟨label x, ⟨x, hx, rfl⟩⟩ :=
    dite_eq_left hx
  rw [IntegrationTCVF.Section3.DegreeZero.rvGraph_form_eq] at hωdef
  have hωgraph : isRVSet M₀ S {t : Fin q ⊕ Fin 1 → RV0 O |
    ∃ h : t ∘ Sum.inl ∈ D, t (.inr 0) = ω ⟨_, h⟩} := hωdef
  have hwdef : RVFormGraph (S := S) C w := by
    let R := (Fin A.rvArity ⊕ Fin 1) ⊕ Fin q
    have h := (hlabel.comap (I' := Fin k ⊕ Empty) (R' := R) Sum.inl
      (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr)).and
      (mixedPred_of_isRVSet (I := Fin k ⊕ Empty) hωgraph
        (Sum.elim Sum.inr (Sum.inl ∘ Sum.inr)))
    refine h.exists_mixed.congr fun v t => ?_
    change (∃ (_ : Empty → K) (u : Fin q → RV0 O),
      ((v, t ∘ Sum.inl) ∈ C ∧ label (v, t ∘ Sum.inl) = u) ∧
        ∃ hu : u ∈ D, t (.inr 0) = ω ⟨u, hu⟩) ↔
      (v, t ∘ Sum.inl) ∈ C ∧ t (.inr 0) = w (v, t ∘ Sum.inl)
    constructor
    · rintro ⟨_, u, ⟨hx, he⟩, ⟨hu, hr⟩⟩
      exact ⟨hx, hr.trans (by rw [hw _ hx]; exact congrArg ω (Subtype.ext he.symm))⟩
    · rintro ⟨hx, he⟩
      exact ⟨Empty.elim, label (v, t ∘ Sum.inl), ⟨hx, rfl⟩,
        ⟨_, hx, rfl⟩, he.trans (hw _ hx)⟩
  have hnz : ∀ x ∈ C, w x ≠ 0 := fun x hx => hw x hx ▸ hωnz ⟨_, ⟨x, hx, rfl⟩⟩
  let B := gammaObjectWithForm A w hnz hwdef
  refine ⟨B, IntegrationTCVF.Section4.isProperInvariantObject_of_const I B hA.1 ?_,
    gammaObjectWithForm_toGamma A (fun x hx => ?_)⟩
  · obtain ⟨c, hc0, hc⟩ := I.section2.nontrivial
    obtain ⟨γ, hγ, h⟩ := gammaDiamond_form_const I hA.1 hwdef (fun x hx => by
      obtain ⟨δ, hδ, hnear⟩ := IntegrationTCVF.Section4.exists_openPolydisc_subset_of_mem_nhds
        hc0 hc (hloc x hx)
      refine ⟨δ, hδ, fun b hb hbx => (hw _ hbx).trans ?_⟩
      have he : label (b, x.2) = label x := hnear hb
      exact (congrArg ω (Subtype.ext he)).trans (hw _ hx).symm)
    refine ⟨γ, hγ, fun x hx b hb hbx => ?_⟩
    exact (MuVFObject.formExt_of_mem B hbx).trans
      ((h x hx b hb hbx).trans (MuVFObject.formExt_of_mem B hx).symm)
  · let u : D := ⟨label x, ⟨x, hx, rfl⟩⟩
    rw [hw x hx, ← signedLabel_coe O hO.out (hωnz u), hωform u]
    exact hσ x hx u rfl

/-- One positive base point gives an invariance radius for the matched field fibers, the objects
and both signed forms. -/
private theorem gammaDiamond_exists_base_radius {F : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀} (pts : BaseVFPoints S) {k : ℕ}
    {A B : MuGammaVFObject M₀ S k} (hA : MuGammaVFObject.IsProperInvariantObject A)
    (hB : MuGammaVFObject.IsProperInvariantObject B) (f : GammaDiamondStep A B) :
    ∃ e ∈ S.carrier .vf, 0 < e ∧
      (∀ s t,
        IsInvariant O (fun _ => O.valuation e) (fiberDom (fromSorted A.carrier) f.map s t) ∧
        IsInvariant O (fun _ => O.valuation e) (fiberRan (fromSorted A.carrier) f.map s t)) ∧
      (∀ s, IsInvariant O (fun _ => O.valuation e) (vfFiber (fromSorted A.carrier) s)) ∧
      (∀ t, IsInvariant O (fun _ => O.valuation e) (vfFiber (fromSorted B.carrier) t)) ∧
      (∀ x ∈ fromSorted A.carrier, ∀ b ∈ openPolydisc O x.1 (O.valuation e),
        MuGammaVFObject.formExt A (b, x.2) = MuGammaVFObject.formExt A x) ∧
      (∀ y ∈ fromSorted B.carrier, ∀ b ∈ openPolydisc O y.1 (O.valuation e),
        MuGammaVFObject.formExt B (b, y.2) = MuGammaVFObject.formExt B y) := by
  have hF := I.section2.terms
  let C := fromSorted A.carrier
  let D := {x : (Fin k → K) × (Fin (A.rvArity + B.rvArity) → RV0 O) |
    x.1 ∈ fiberDom C f.map (leftPart x.2) (rightPart x.2)}
  let R := {x : (Fin k → K) × (Fin (A.rvArity + B.rvArity) → RV0 O) |
    x.1 ∈ fiberRan C f.map (leftPart x.2) (rightPart x.2)}
  let W (X : MuGammaVFObject M₀ S k) :=
    {x : (Fin k → K) × (Fin (X.rvArity + 1) → RV0 O) |
      (x.1, Fin.init x.2) ∈ fromSorted X.carrier ∧
        signedValue O hO.out (x.2 (Fin.last _)) =
          MuGammaVFObject.formExt X (x.1, Fin.init x.2)}
  let ι := Sum.elim (Fin.castAdd B.rvArity) (Fin.natAdd A.rvArity)
  obtain ⟨hD, hR⟩ := gammaDiamond_mixedPred_fibers f
  have hC : MixedPred S (fun v t => (v, t) ∈ C) :=
    MixedPred.of_set A.definable
  have hT : MixedPred S (fun v t => (v, t) ∈ fromSorted B.carrier) := MixedPred.of_set B.definable
  have hd := mixedPred_isInvariant_radius (A := D) hF (hD.comap id ι)
  have hr := mixedPred_isInvariant_radius (A := R) hF (hR.comap id ι)
  have hwa := mixedPred_isInvariant_radius (A := W A) hF (gammaDiamond_mixedPred_formExt A)
  have hwb := mixedPred_isInvariant_radius (A := W B) hF (gammaDiamond_mixedPred_formExt B)
  have hdef := (MixedPred.pos hF (S := S) (I := Fin 1) (R := Empty) 0).and
    (hd.and (hr.and ((mixedPred_isInvariant_radius hF hC).and
      ((mixedPred_isInvariant_radius hF hT).and (hwa.and hwb)))))
  obtain ⟨γ, hγ, hγF⟩ := f.covariant.exists_uniform I
  obtain ⟨α, hα, hαA⟩ := hA.1.radius
  obtain ⟨β, hβ, hβB⟩ := hB.1.radius
  obtain ⟨ω, hω, hωA⟩ := hA.2.1
  obtain ⟨σ, hσ, hσB⟩ := hB.2.1
  let δ := min γ (min (min α β) (min ω σ))
  have hδ : δ ≠ 0 := (lt_min (zero_lt_iff.mpr hγ)
    (lt_min (lt_min (zero_lt_iff.mpr hα) (zero_lt_iff.mpr hβ))
      (lt_min (zero_lt_iff.mpr hω) (zero_lt_iff.mpr hσ)))).ne'
  have hδγ : δ ≤ γ := min_le_left _ _
  have hδα : δ ≤ α := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδβ : δ ≤ β := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδω : δ ≤ ω := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδσ : δ ≤ σ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hδD (u) : IsInvariant O (fun _ => δ) (vfFiber D u) := by
    refine (isInvariant_const_iff hδ).mpr fun a ha b hb => ?_
    obtain ⟨_, _, _, hdom, _⟩ := hγF (leftPart u) (rightPart u) ⟨a, ha⟩
    exact (isInvariant_const_iff hγ).mp hdom a ha (openPolydisc_mono _ hδγ hb)
  have hδR (u) : IsInvariant O (fun _ => δ) (vfFiber R u) := by
    refine (isInvariant_const_iff hδ).mpr fun a ha b hb => ?_
    obtain ⟨a', ha', _⟩ := show a ∈ fiberRan C f.map (leftPart u) (rightPart u) from ha
    obtain ⟨_, _, _, _, hran⟩ := hγF (leftPart u) (rightPart u) ⟨a', ha'⟩
    exact (isInvariant_const_iff hγ).mp hran a ha (openPolydisc_mono _ hδγ hb)
  have hδA (s) : IsInvariant O (fun _ => δ) (vfFiber C s) := (hαA s).mono fun _ => hδα
  have hδB (t) : IsInvariant O (fun _ => δ) (vfFiber (fromSorted B.carrier) t) :=
    (hβB t).mono fun _ => hδβ
  have hδW (X : MuGammaVFObject M₀ S k) {r : O.ValueGroup} (hr : δ ≤ r)
      (hX : ∀ t, IsInvariant O (fun _ => δ) (vfFiber (fromSorted X.carrier) t))
      (hform : ∀ x ∈ fromSorted X.carrier, ∀ b ∈ openPolydisc O x.1 r,
        (b, x.2) ∈ fromSorted X.carrier →
          MuGammaVFObject.formExt X (b, x.2) = MuGammaVFObject.formExt X x)
      (t) : IsInvariant O (fun _ => δ) (vfFiber (W X) t) := by
    refine (isInvariant_const_iff hδ).mpr fun a ha b hb => ?_
    obtain ⟨ha, he⟩ := show (a, t) ∈ W X from ha
    have hmem := (isInvariant_const_iff hδ).mp (hX (Fin.init t)) a ha hb
    exact ⟨hmem, he.trans (hform _ ha b (openPolydisc_mono _ hr hb) hmem).symm⟩
  obtain ⟨a, ha⟩ := O.valuation_surjective δ
  have ha0 : a ≠ 0 := by intro h; exact hδ (ha.symm.trans (h ▸ map_zero _))
  have hva : O.valuation |a| = δ := (valuation_abs _ _).trans ha
  obtain ⟨e, heS, he0, hED, hER, hEA, hEB, hEWA, hEWB⟩ := exists_base_point pts hdef (by
    refine ⟨fun _ => |a|, abs_pos.mpr ha0, ?_⟩
    rw [hva]
    exact ⟨hδD, hδR, hδA, hδB, hδW A hδω hδA hωA, hδW B hδσ hδB hσB⟩)
  have he : O.valuation (e 0) ≠ 0 := (map_ne_zero _).mpr he0.ne'
  have hform (X : MuGammaVFObject M₀ S k)
      (hX : ∀ t, IsInvariant O (fun _ => O.valuation (e 0)) (vfFiber (W X) t))
      (x) (hx : x ∈ fromSorted X.carrier) (b : Fin k → K)
      (hb : b ∈ openPolydisc O x.1 (O.valuation (e 0))) :
      MuGammaVFObject.formExt X (b, x.2) = MuGammaVFObject.formExt X x := by
    obtain ⟨v, hv⟩ := (WithZero.map'_surjective (signedValueUnit_surjective O hO.out))
      (MuGammaVFObject.formExt X x)
    change signedValue O hO.out v = _ at hv
    let t := Fin.snoc (α := fun _ => RV0 O) x.2 v
    have ht : x.1 ∈ vfFiber (W X) t := by
      simpa [vfFiber, W, t] using And.intro hx hv
    have h := (show (b, t) ∈ W X from (isInvariant_const_iff he).mp (hX t) x.1 ht hb).2
    simpa [t, hv] using h.symm
  refine ⟨e 0, heS 0, he0, fun s t => ?_, hEA, hEB, hform A hEWA, hform B hEWB⟩
  have hd := hED (Fin.append s t)
  have hr := hER (Fin.append s t)
  change IsInvariant O _ (fiberDom C f.map (leftPart (Fin.append s t))
    (rightPart (Fin.append s t))) at hd
  change IsInvariant O _ (fiberRan C f.map (leftPart (Fin.append s t))
    (rightPart (Fin.append s t))) at hr
  simpa only [leftPart_append, rightPart_append] using And.intro hd hr

private def gammaDiamond_unaryFamily {S : SortedSubstructure M₀} {n : ℕ}
    {A B : MuGammaVFObject M₀ S (n + 1)} (f : GammaDiamondStep A B)
    (ρ : Equiv.Perm (Fin (n + 1)))
    (hi : RelativelyUnaryOn (O := O) (ρ (Fin.last n)) (fromSorted A.carrier) f.map)
    {N : Set (SortedAssignment (CanonicalSort O) (MixedVariables (n + 1) (Fin A.rvArity)))}
    (hN : SortedDefinableOver M₀ S.carrier N) (hNk : VFDimLT N (n + 1))
    (hg : ∀ x ∈ A.carrier, x ∉ N → ∃ d : K,
      HasOrderDerivativeAt (fun r => (f.map (Function.update (x .vf) (ρ (Fin.last n)) r, x .rv)).1
        (ρ (Fin.last n))) (x .vf (ρ (Fin.last n))) d ∧
        MuGammaVFObject.formExt A (x .vf, x .rv) =
          MuGammaVFObject.formExt B (f.map (x .vf, x .rv)) * signedValuation O hO.out d)
    {γ : O.ValueGroup} (hγ : γ ≠ 0)
    (hfib : ∀ s t, IsInvariant O (fun _ => γ) (fiberDom (fromSorted A.carrier) f.map s t) ∧
      IsInvariant O (fun _ => γ) (fiberRan (fromSorted A.carrier) f.map s t))
    (hA : ∀ x ∈ fromSorted A.carrier, ∀ b ∈ openPolydisc O x.1 γ,
      MuGammaVFObject.formExt A (b, x.2) = MuGammaVFObject.formExt A x)
    (hB : ∀ x ∈ fromSorted B.carrier, ∀ b ∈ openPolydisc O x.1 γ,
      MuGammaVFObject.formExt B (b, x.2) = MuGammaVFObject.formExt B x) :
    UnaryFamily (S := S) Empty (Fin A.rvArity ⊕ Fin B.rvArity) n γ := by
  classical
  let T := Fin A.rvArity ⊕ Fin B.rvArity
  let C := fromSorted A.carrier
  let D : SetFamily (K := K) (O := O) Empty T n := fun _ t a =>
    a ∘ ρ.symm ∈ fiberDom C f.map (t ∘ Sum.inl) (t ∘ Sum.inr)
  let R : SetFamily (K := K) (O := O) Empty T n := fun _ t a =>
    a ∘ ρ.symm ∈ fiberRan C f.map (t ∘ Sum.inl) (t ∘ Sum.inr)
  let ff : FieldFamily (K := K) (O := O) Empty T n := fun _ t a =>
    (f.map (a ∘ ρ.symm, t ∘ Sum.inl)).1 (ρ (Fin.last n))
  have hmove {z : Empty → K} {t : T → RV0 O} {a : Fin (n + 1) → K} (ha : a ∈ D z t) :
      updateLast (ff z t) a ∘ ρ.symm = (f.map (a ∘ ρ.symm, t ∘ Sum.inl)).1 := by
    apply (ρ.comp_symm_eq _ _).mpr
    apply Function.update_eq_iff.mpr
    refine ⟨rfl, fun j hj => ?_⟩
    have hm : (a ∘ ρ.symm, t ∘ Sum.inl) ∈ C :=
      (show a ∘ ρ.symm ∈ fiberDom C f.map (t ∘ Sum.inl) (t ∘ Sum.inr) from ha).1
    simpa using (hi _ hm (ρ j) (ρ.injective.ne hj)).symm
  have hRanB {t : T → RV0 O} {v : Fin (n + 1) → K}
      (hv : v ∈ fiberRan C f.map (t ∘ Sum.inl) (t ∘ Sum.inr)) :
      (v, t ∘ Sum.inr) ∈ fromSorted B.carrier := by
    obtain ⟨a, ⟨ha, htag⟩, hv⟩ := hv
    rw [← f.image]
    exact ⟨(a, t ∘ Sum.inl), ha, Prod.ext hv htag⟩
  obtain ⟨hD, hR⟩ := gammaDiamond_mixedPred_fibers f
  let E₁ (X : MuGammaVFObject M₀ S (n + 1)) (s : Fin X.rvArity → RV0 O)
      (a : Fin (n + 1) → K) := MuGammaVFObject.formExt X (a ∘ ρ.symm, s)
  have hForm (X : MuGammaVFObject M₀ S (n + 1)) (j : Fin X.rvArity → T)
      {Y : SetFamily (K := K) (O := O) Empty T n} (hY : mixedFamilySet (S := S) Y)
      (hmem : ∀ z t a, a ∈ Y z t → (a ∘ ρ.symm, t ∘ j) ∈ fromSorted X.carrier) :
      mixedFamilyForm (S := S) Y (fun _ t => E₁ X (t ∘ j)) := by
    let η : Fin (X.rvArity + 1) → T ⊕ Unit := Fin.lastCases (.inr ()) (Sum.inl ∘ j)
    refine ((MixedPred.comap hY id Sum.inl).and
      ((gammaDiamond_mixedPred_formExt X).comap (Sum.inr ∘ ρ.symm) η)).congr fun v t => ?_
    have hη : Fin.init (t ∘ η) = t ∘ Sum.inl ∘ j :=
      funext fun i => by simp [η, Fin.init]
    have hlast : (t ∘ η) (Fin.last X.rvArity) = t (.inr ()) := by simp [η]
    rw [hη, hlast, Function.comp_id]
    exact and_congr_right fun h => and_iff_right (hmem _ _ _ h)
  have hD' : mixedFamilySet (S := S) D := hD.comap (Sum.inr ∘ ρ.symm) id
  have hR' : mixedFamilySet (S := S) R := hR.comap (Sum.inr ∘ ρ.symm) id
  have hconst (X : MuGammaVFObject M₀ S (n + 1)) (j : Fin X.rvArity → T)
      {Y : SetFamily (K := K) (O := O) Empty T n}
      (hmem : ∀ z t a, a ∈ Y z t → (a ∘ ρ.symm, t ∘ j) ∈ fromSorted X.carrier)
      (hinv : ∀ z t a, a ∈ Y z t → ∀ b ∈ openPolydisc O a γ, b ∈ Y z t)
      (hval : ∀ x ∈ fromSorted X.carrier, ∀ b ∈ openPolydisc O x.1 γ,
        MuGammaVFObject.formExt X (b, x.2) = MuGammaVFObject.formExt X x) :
      ∀ z t a, a ∈ Y z t → ∀ b ∈ openPolydisc O a γ,
        b ∈ Y z t ∧ E₁ X (t ∘ j) b = E₁ X (t ∘ j) a :=
    fun z t a ha b hb => ⟨hinv z t a ha b hb, hval _ (hmem z t a ha) _ (fun i => hb (ρ.symm i))⟩
  have hDm (z t a) (ha : a ∈ D z t) : (a ∘ ρ.symm, t ∘ Sum.inl) ∈ C :=
    (show a ∘ ρ.symm ∈ fiberDom C f.map (t ∘ Sum.inl) (t ∘ Sum.inr) from ha).1
  have hnz (X : MuGammaVFObject M₀ S (n + 1)) {x : (Fin (n + 1) → K) × (Fin X.rvArity → RV0 O)}
      (hx : x ∈ fromSorted X.carrier) : MuGammaVFObject.formExt X x ≠ 0 :=
    fun he => WithZero.coe_ne_zero ((gammaFormExt_eq X (mixedPoint x.1 x.2) hx).symm.trans he)
  refine {
    A := D
    B := R
    N := fun _ t => {a | mixedPoint (a ∘ ρ.symm) (t ∘ Sum.inl) ∈ N}
    f := ff
    ω := fun _ t => E₁ A (t ∘ Sum.inl)
    σ := fun _ t => E₁ B (t ∘ Sum.inr)
    defA := hD'
    defB := hR'
    defN := (MixedPred.of_set hN).comap (Sum.inr ∘ ρ.symm) Sum.inl
    defF := ?_
    defω := hForm A Sum.inl hD' hDm
    defσ := hForm B Sum.inr hR' (fun _ _ _ ha => hRanB ha)
    constA := hconst A Sum.inl hDm
      (fun _ _ a ha _ hb => (isInvariant_const_iff hγ).mp (hfib _ _).1 (a ∘ ρ.symm) ha
        (fun i => hb (ρ.symm i))) hA
    constB := hconst B Sum.inr (Y := R) (fun _ _ _ ha => hRanB ha)
      (fun _ _ a ha _ hb => (isInvariant_const_iff hγ).mp (hfib _ _).2 (a ∘ ρ.symm) ha
        (fun i => hb (ρ.symm i))) hB
    nzA := fun z t a ha => hnz A (hDm z t a ha)
    nzB := fun _ _ _ ha => hnz B (hRanB ha)
    thin := ?_
    bij := ?_
    cont := ?_
    deriv := ?_ }
  · let W := (Empty ⊕ Fin (n + 1)) ⊕ Unit
    let ia : Fin (n + 1) → W := Sum.inl ∘ Sum.inr
    let ib : Fin (n + 1) → W := Function.update ia (Fin.last n) (Sum.inr ())
    refine (f.graph.comap (Sum.elim (ia ∘ ρ.symm) (ib ∘ ρ.symm)) id).congr fun v t => ?_
    let a := v ∘ ia
    let b := v (Sum.inr ())
    have hb : v ∘ ib = Function.update a (Fin.last n) b :=
      Function.comp_update v ia (Fin.last n) (Sum.inr ())
    change ((a ∘ ρ.symm, t ∘ Sum.inl) ∈ C ∧
      f.map (a ∘ ρ.symm, t ∘ Sum.inl) = ((v ∘ ib) ∘ ρ.symm, t ∘ Sum.inr)) ↔
        a ∈ D Empty.elim t ∧ b = ff Empty.elim t a
    constructor
    · rintro ⟨ha, he⟩
      refine ⟨⟨ha, congrArg Prod.snd he⟩, ?_⟩
      have he' := congrArg (fun p => p.1 (ρ (Fin.last n))) he
      change ff Empty.elim t a = (v ∘ ib) (ρ.symm (ρ (Fin.last n))) at he'
      rw [hb, ρ.symm_apply_apply, Function.update_self] at he'
      exact he'.symm
    · rintro ⟨ha, he⟩
      change a ∘ ρ.symm ∈ fiberDom C f.map (t ∘ Sum.inl) (t ∘ Sum.inr) at ha
      refine ⟨ha.1, Prod.ext ?_ ha.2⟩
      rw [hb, he]
      exact (hmove (z := Empty.elim) ha).symm
  · intro z t
    let e := (Homeomorph.piCongrLeft (Y := fun _ => K) ρ.symm).symm
    have h := IntegrationTCVF.Section4.interior_fiber_eq_empty_of_vfDimLT hNk (t ∘ Sum.inl)
    have he : {a | mixedPoint (a ∘ ρ.symm) (t ∘ Sum.inl) ∈ N} =
        e ⁻¹' sortedFiber (mixedTuple '' N) (t ∘ Sum.inl) := by
      ext a
      constructor
      · intro ha
        exact ⟨mixedPoint (a ∘ ρ.symm) (t ∘ Sum.inl), ha, rfl⟩
      · rintro ⟨b, hb, he⟩
        have he' : mixedPoint (a ∘ ρ.symm) (t ∘ Sum.inl) = b :=
          (congrArg (fun p => mixedPoint p.1 p.2) he.symm).trans (mixedPoint_eta b)
        change mixedPoint (a ∘ ρ.symm) (t ∘ Sum.inl) ∈ N
        rwa [he']
    rw [he, ← e.preimage_interior, h, preimage_empty]
  · intro z t
    refine ⟨?_, ?_, ?_⟩
    · intro a ha
      have ha' : a ∘ ρ.symm ∈ fiberDom C f.map (t ∘ Sum.inl) (t ∘ Sum.inr) := ha
      exact ⟨a ∘ ρ.symm, ha', (hmove (z := z) ha).symm⟩
    · intro a ha b hb e
      have ha' : a ∘ ρ.symm ∈ fiberDom C f.map (t ∘ Sum.inl) (t ∘ Sum.inr) := ha
      have hb' : b ∘ ρ.symm ∈ fiberDom C f.map (t ∘ Sum.inl) (t ∘ Sum.inr) := hb
      have hf := f.injOn ha'.1 hb'.1 (Prod.ext ((hmove (z := z) ha).symm.trans
        ((congrArg (· ∘ ρ.symm) e).trans (hmove (z := z) hb))) (ha'.2.trans hb'.2.symm))
      exact funext fun j => by simpa using congrFun (congrArg Prod.fst hf) (ρ j)
    · intro b hb
      obtain ⟨a, ha, he⟩ := show b ∘ ρ.symm ∈
        fiberRan C f.map (t ∘ Sum.inl) (t ∘ Sum.inr) from hb
      have h₀ : (a ∘ ρ) ∘ ρ.symm = a := funext fun j => congrArg a (ρ.apply_symm_apply j)
      have ha' : a ∘ ρ ∈ D z t := by
        change (a ∘ ρ) ∘ ρ.symm ∈ fiberDom C f.map (t ∘ Sum.inl) (t ∘ Sum.inr)
        rwa [h₀]
      refine ⟨a ∘ ρ, ha', funext fun j => ?_⟩
      have he' : (f.map (a, t ∘ Sum.inl)).1 = b ∘ ρ.symm := he
      have h := congrFun ((hmove (z := z) ha').trans ((congrArg
        (fun v => (f.map (v, t ∘ Sum.inl)).1) h₀).trans he')) (ρ j)
      simpa using h
  · intro z t
    have h : Continuous (fun a : Fin (n + 1) → K => a ∘ ρ.symm) :=
      continuous_pi fun _ => continuous_apply _
    exact (continuous_apply _).comp_continuousOn ((f.cont _ _).comp h.continuousOn
      (fun _ ha => ha))
  · intro z t a ha haN
    have ha' : a ∘ ρ.symm ∈ fiberDom C f.map (t ∘ Sum.inl) (t ∘ Sum.inr) := ha
    obtain ⟨d, hd, he⟩ := hg (mixedPoint (a ∘ ρ.symm) (t ∘ Sum.inl)) ha'.1 haN
    refine ⟨d, ?_, ?_⟩
    · change HasOrderDerivativeAt
        (fun r => (f.map (Function.update (a ∘ ρ.symm) (ρ (Fin.last n)) r,
          t ∘ Sum.inl)).1 (ρ (Fin.last n))) ((a ∘ ρ.symm) (ρ (Fin.last n))) d at hd
      change HasOrderDerivativeAt (fun r => (f.map ((Function.update a (Fin.last n) r) ∘ ρ.symm,
          t ∘ Sum.inl)).1 (ρ (Fin.last n))) (a (Fin.last n)) d
      simpa only [Function.update_comp_equiv, Equiv.symm_symm, Function.comp_apply,
        ρ.symm_apply_apply] using hd
    · have hf : f.map (a ∘ ρ.symm, t ∘ Sum.inl) =
          (updateLast (ff z t) a ∘ ρ.symm, t ∘ Sum.inr) :=
        Prod.ext (hmove (z := z) ha).symm ha'.2
      exact he.trans (congrArg (fun y => MuGammaVFObject.formExt B y *
        signedValuation O hO.out d) hf)

/-- A positive base point has a positive base point of strictly smaller valuation. -/
private theorem gammaDiamond_smaller_base_point {F : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀} (pts : BaseVFPoints S) {u : K} (hu : u ∈ S.carrier .vf)
    (hu0 : 0 < u) : ∃ e ∈ S.carrier .vf, 0 < e ∧ O.valuation e < O.valuation u := by
  have hF := I.section2.terms
  have hparams : ({u} : Set K) ⊆ S.carrier .vf := singleton_subset_iff.mpr hu
  have hval := mixedPredS_val_le hF hparams (Term.var (.inl ⟨u, rfl⟩))
    (Term.var (.inr 0)) (I := Fin 1) (R := Empty) id
  have h : MixedPred S (I := Fin 1) (R := Empty)
      (fun v _ => 0 < v 0 ∧ O.valuation (v 0) < O.valuation u) :=
    ((MixedPred.pos hF 0).and hval.not).congr fun _ _ => and_congr_right fun _ => not_le
  obtain ⟨c, hc0, hc⟩ := I.section2.nontrivial
  obtain ⟨x, hx, h⟩ := exists_base_point pts h
    ⟨fun _ => u * |c|, mul_pos hu0 (abs_pos.mpr hc0), by
      rw [map_mul, valuation_abs]
      exact mul_lt_of_lt_one_right (zero_lt_iff.mpr ((map_ne_zero O.valuation).mpr hu0.ne')) hc⟩
  exact ⟨x 0, hx 0, h⟩

/-- Assembling a repaired unary family on the original matched fibers gives a diamond lift. -/
private theorem gammaDiamond_lift_of_familyRepair {F : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀} {n : ℕ} (A : MuVFObject M₀ S (n + 1))
    (hA : MuVFObject.IsProperInvariantObject A)
    {B : MuGammaVFObject M₀ S (n + 1)} (hB : MuGammaVFObject.IsProperInvariantObject B)
    (f : GammaDiamondStep (MuVFObject.toGamma A) B) (ρ : Equiv.Perm (Fin (n + 1)))
    {γ : O.ValueGroup} (hγ : γ ≠ 0)
    (hfib : ∀ s t, IsInvariant O (fun _ => γ) (fiberDom (fromSorted A.carrier) f.map s t))
    (U : UnaryFamily (S := S) Empty (Fin A.rvArity ⊕ Fin B.rvArity) n γ)
    (hDom : ∀ t a, a ∈ U.A Empty.elim t ↔
      a ∘ ρ.symm ∈ fiberDom (fromSorted A.carrier) f.map (t ∘ Sum.inl) (t ∘ Sum.inr))
    (hRan : ∀ t b, b ∈ U.B Empty.elim t ↔
      b ∘ ρ.symm ∈ fiberRan (fromSorted A.carrier) f.map (t ∘ Sum.inl) (t ∘ Sum.inr))
    (hω : ∀ t a, U.ω Empty.elim t a =
      MuGammaVFObject.formExt (MuVFObject.toGamma A) (a ∘ ρ.symm, t ∘ Sum.inl))
    (hσ : ∀ t b, U.σ Empty.elim t b =
      MuGammaVFObject.formExt B (b ∘ ρ.symm, t ∘ Sum.inr))
    (G : UnaryFamilyRepair U) :
    ∃ B' : MuVFObject M₀ S (n + 1), MuVFObject.IsProperInvariantObject B' ∧
      MuVFObject.toGamma B' = B ∧ Nonempty (DiamondStep A B') := by
  classical
  let C := fromSorted A.carrier
  let i := ρ (Fin.last n)
  let V := Fin (n + 1) → K
  let T := Fin A.rvArity ⊕ Fin B.rvArity
  let tag (x : V × (Fin A.rvArity → RV0 O)) : T → RV0 O := Sum.elim x.2 (f.map x).2
  let g (x : V × (Fin A.rvArity → RV0 O)) : V × (Fin B.rvArity → RV0 O) :=
    (Function.update x.1 i (G.g Empty.elim (tag x) (x.1 ∘ ρ)), (f.map x).2)
  let d (x : V × (Fin A.rvArity → RV0 O)) : K := G.d Empty.elim (tag x) (x.1 ∘ ρ)
  have hleft (t : T → RV0 O) : Sum.elim (t ∘ Sum.inl) (t ∘ Sum.inr) = t :=
    funext fun j => by cases j <;> rfl
  have hρ (a : V) : (a ∘ ρ) ∘ ρ.symm = a :=
    funext fun j => congrArg a (ρ.apply_symm_apply j)
  have hρ' (a : V) : (a ∘ ρ.symm) ∘ ρ = a :=
    funext fun j => congrArg a (ρ.symm_apply_apply j)
  have hTag {s : Fin A.rvArity → RV0 O} {t : Fin B.rvArity → RV0 O} {a : V}
      (ha : a ∈ fiberDom C f.map s t) : tag (a, s) = Sum.elim s t :=
    congrArg (Sum.elim s) ha.2
  have hUD {s : Fin A.rvArity → RV0 O} {t : Fin B.rvArity → RV0 O} {a : V}
      (ha : a ∈ fiberDom C f.map s t) : a ∘ ρ ∈ U.A Empty.elim (Sum.elim s t) := by
    apply (hDom _ _).mpr
    change (a ∘ ρ) ∘ ρ.symm ∈ fiberDom C f.map s t
    rwa [hρ]
  have hUR {s : Fin A.rvArity → RV0 O} {t : Fin B.rvArity → RV0 O} {b : V}
      (hb : b ∈ fiberRan C f.map s t) : b ∘ ρ ∈ U.B Empty.elim (Sum.elim s t) := by
    apply (hRan _ _).mpr
    change (b ∘ ρ) ∘ ρ.symm ∈ fiberRan C f.map s t
    rwa [hρ]
  have hupdate (a : V) (r : K) :
      Function.update a i r ∘ ρ = Function.update (a ∘ ρ) (Fin.last n) r := by
    simpa only [Equiv.symm_symm, i, ρ.symm_apply_apply] using
      Function.update_comp_equiv a ρ i r
  have hG {s : Fin A.rvArity → RV0 O} {t : Fin B.rvArity → RV0 O} {a : V}
      (ha : a ∈ fiberDom C f.map s t) :
      (g (a, s)).1 ∘ ρ = updateLast (G.g Empty.elim (Sum.elim s t)) (a ∘ ρ) := by
    change Function.update a i (G.g Empty.elim (tag (a,s)) (a ∘ ρ)) ∘ ρ = _
    rw [hTag ha, hupdate]
    rfl
  have hDomG (s t) : fiberDom C g s t = fiberDom C f.map s t := rfl
  have hMaps (s t) : MapsTo (fiberMap g s) (fiberDom C f.map s t) (fiberRan C f.map s t) := by
    intro a ha
    have h := (hRan _ _).mp ((G.bij Empty.elim (Sum.elim s t)).mapsTo (hUD ha))
    have he := congrArg (· ∘ ρ.symm) (hG ha)
    rw [hρ] at he
    change (g (a,s)).1 ∈ fiberRan C f.map s t
    exact he.symm ▸ h
  have hSurj (s t) : SurjOn (fiberMap g s) (fiberDom C f.map s t) (fiberRan C f.map s t) := by
    intro b hb
    obtain ⟨a, ha, he⟩ := (G.bij Empty.elim (Sum.elim s t)).surjOn (hUR hb)
    have ha' : a ∘ ρ.symm ∈ fiberDom C f.map s t := (hDom _ _).mp ha
    refine ⟨a ∘ ρ.symm, ha', ?_⟩
    have he' := hG ha'
    rw [hρ', he] at he'
    change (g (a ∘ ρ.symm, s)).1 = b
    simpa only [hρ] using congrArg (· ∘ ρ.symm) he'
  have hRanG (s t) : fiberRan C g s t = fiberRan C f.map s t := by
    rw [fiberRan, hDomG]
    exact (hMaps s t).image_subset.antisymm (hSurj s t)
  have hInj : InjOn g C := by
    rintro ⟨a, s⟩ hx ⟨b, u⟩ hy he
    let t := (f.map (a, s)).2
    have ha : a ∈ fiberDom C f.map s t := ⟨hx, rfl⟩
    have hb : b ∈ fiberDom C f.map u t := ⟨hy, (congrArg Prod.snd he).symm⟩
    obtain ⟨x, hx, hxe⟩ := hMaps s t ha
    obtain ⟨y, hy, hye⟩ := hMaps u t hb
    have hs : s = u := congrArg Prod.snd (f.injOn hx.1 hy.1
      (Prod.ext (hxe.trans ((congrArg Prod.fst he).trans hye.symm)) (hx.2.trans hy.2.symm)))
    subst u
    have hep := (G.bij Empty.elim (Sum.elim s t)).injOn (hUD ha) (hUD hb)
      ((hG ha).symm.trans ((congrArg (fun y => y.1 ∘ ρ) he).trans (hG hb)))
    exact Prod.ext (by simpa only [hρ] using congrArg (· ∘ ρ.symm) hep) rfl
  have hImage : g '' C = fromSorted B.carrier := by
    ext y
    constructor
    · rintro ⟨⟨a, s⟩, ha, rfl⟩
      let t := (f.map (a, s)).2
      have ha' : a ∈ fiberDom C f.map s t := ⟨ha, rfl⟩
      obtain ⟨b, hb, he⟩ := hMaps s t ha'
      rw [← f.image]
      exact ⟨(b, s), hb.1, Prod.ext he hb.2⟩
    · intro hy
      obtain ⟨⟨a,s⟩, ha, he⟩ := f.image.symm ▸ hy
      have hy'' : y.1 ∈ fiberRan C f.map s y.2 :=
        ⟨a, ⟨ha, congrArg Prod.snd he⟩, congrArg Prod.fst he⟩
      obtain ⟨b, hb, h⟩ := hSurj s y.2 hy''
      exact ⟨(b,s), hb.1, Prod.ext h hb.2⟩
  have hGraph₀ {W : Type} (ix : Fin (n + 1) → W) (y : W)
      {q : FieldFamily (K := K) (O := O) Empty T n}
      (hq : mixedFamilyGraph (S := S) U.A q) :
      MixedPred S (I := W) (R := T)
        (fun v t => v ∘ ix ∘ ρ ∈ U.A Empty.elim t ∧ v y = q Empty.elim t (v ∘ ix ∘ ρ)) := by
    refine (MixedPred.comap hq (Sum.elim (Sum.elim Empty.elim (ix ∘ ρ)) (fun _ => y)) id).congr
      fun v t => ?_
    let z : Empty → K := v ∘ Sum.elim (Sum.elim Empty.elim (ix ∘ ρ)) (fun _ : Unit => y) ∘
      Sum.inl ∘ Sum.inl
    change (v ∘ ix ∘ ρ ∈ U.A z t ∧ v y = q z t (v ∘ ix ∘ ρ)) ↔ _
    rw [show z = Empty.elim from Subsingleton.elim _ _]
  have hGraph : MixedPred S (GraphOn C g) := by
    let W := (Fin (n + 1) ⊕ Fin (n + 1)) ⊕ Fin (n + 1)
    let ix : Fin (n + 1) → W := Sum.inl ∘ Sum.inl
    let iy : Fin (n + 1) → W := Sum.inl ∘ Sum.inr
    have hF := f.graph.comap (I' := W) (Sum.elim ix Sum.inr) id
    have hG' := hGraph₀ ix (iy i) G.defG
    have heq := MixedPred.iInter fun j : {j : Fin (n + 1) // j ≠ i} =>
      MixedPred.eq_vf (S := S) (I := W) (R := T) (ix j) (iy j)
    refine ((hF.and (hG'.and heq)).exists_vf).congr fun v t => ?_
    let a := v ∘ Sum.inl
    let b := v ∘ Sum.inr
    let s := t ∘ Sum.inl
    let u := t ∘ Sum.inr
    change (∃ w : V, ((a,s) ∈ C ∧ f.map (a,s) = (w,u)) ∧
      ((a ∘ ρ ∈ U.A Empty.elim t ∧ b i = G.g Empty.elim t (a ∘ ρ)) ∧
        ∀ j : {j : Fin (n + 1) // j ≠ i}, a j = b j)) ↔
      (a,s) ∈ C ∧ g (a,s) = (b,u)
    constructor
    · rintro ⟨w, ⟨ha, hf⟩, ⟨_, hb⟩, he⟩
      have htag : tag (a,s) = t :=
        (hTag (show a ∈ fiberDom C f.map s u from ⟨ha, congrArg Prod.snd hf⟩)).trans (hleft t)
      have ht : (g (a,s)).2 = u := congrArg Prod.snd hf
      refine ⟨ha, Prod.ext ?_ ht⟩
      exact Function.update_eq_iff.mpr ⟨by simpa only [htag] using hb.symm,
        fun j hj => he ⟨j, hj⟩⟩
    · rintro ⟨ha, hg⟩
      have ha' : a ∈ fiberDom C f.map s u := ⟨ha, congrArg Prod.snd hg⟩
      have htag : tag (a,s) = t := (hTag ha').trans (hleft t)
      obtain ⟨hi, hj⟩ := Function.update_eq_iff.mp (congrArg Prod.fst hg)
      exact ⟨(f.map (a,s)).1, ⟨ha, Prod.ext rfl ha'.2⟩,
        ⟨hleft t ▸ hUD ha', by simpa only [htag] using hi.symm⟩, fun j => hj j j.2⟩
  have hDerGraph : MixedPred S
      (I := Fin (n + 1) ⊕ Unit) (R := Fin A.rvArity)
      (fun v t => (v ∘ Sum.inl, t) ∈ C ∧ v (.inr ()) = d (v ∘ Sum.inl, t)) := by
    let W := (Fin (n + 1) ⊕ Unit) ⊕ Fin (n + 1)
    let ix : Fin (n + 1) → W := Sum.inl ∘ Sum.inl
    have hF := f.graph.comap (I' := W) (Sum.elim ix Sum.inr) id
    have hD := hGraph₀ ix (.inl (.inr ())) G.defD
    refine ((hF.and hD).exists_mixed).congr fun v s => ?_
    let a := v ∘ Sum.inl
    change (∃ (w : V) (u : Fin B.rvArity → RV0 O),
      ((a,s) ∈ C ∧ f.map (a,s) = (w,u)) ∧
      (a ∘ ρ ∈ U.A Empty.elim (Sum.elim s u) ∧
        v (.inr ()) = G.d Empty.elim (Sum.elim s u) (a ∘ ρ))) ↔
      (a,s) ∈ C ∧ v (.inr ()) = d (a,s)
    constructor
    · rintro ⟨w,u,⟨ha,hf⟩,_,he⟩
      have ht : tag (a,s) = Sum.elim s u :=
        hTag (show a ∈ fiberDom C f.map s u from ⟨ha, congrArg Prod.snd hf⟩)
      exact ⟨ha, he.trans (congrArg (fun t => G.d Empty.elim t (a ∘ ρ)) ht.symm)⟩
    · rintro ⟨ha,he⟩
      exact ⟨(f.map (a,s)).1, (f.map (a,s)).2, ⟨ha,rfl⟩, hUD ⟨ha,rfl⟩, he⟩
  have hDcont (s t) : ContinuousOn (fun a => G.d Empty.elim (Sum.elim s t) (a ∘ ρ))
      (fiberDom C f.map s t) :=
    (G.contD Empty.elim (Sum.elim s t)).comp
      (continuous_pi fun _ => continuous_apply _).continuousOn (fun a ha => hUD ha)
  have hGcont (s t) : ContinuousOn (fun a => G.g Empty.elim (Sum.elim s t) (a ∘ ρ))
      (fiberDom C f.map s t) :=
    (G.contG Empty.elim (Sum.elim s t)).comp
      (continuous_pi fun _ => continuous_apply _).continuousOn (fun a ha => hUD ha)
  refine gammaDiamond_lift_of_repair I A hA hB f i g d ?_ hInj hImage hGraph
    ?_ hDomG hRanG hDerGraph ?_ ?_ ?_
  · intro x hx j hj
    exact Function.update_of_ne hj _ _
  · intro s t
    rw [hDomG, continuousOn_pi]
    intro j
    by_cases h : j = i
    · subst j
      refine (hGcont s t).congr fun a ha => ?_
      change Function.update a i (G.g Empty.elim (tag (a,s)) (a ∘ ρ)) i = _
      rw [Function.update_self, hTag ha]
    · refine (continuous_apply j).continuousOn.congr fun a ha => ?_
      exact Function.update_of_ne h _ _
  · intro x hx
    rcases x with ⟨a,s⟩
    let t := (f.map (a,s)).2
    let d₁ := fiberDom C f.map s t
    have ha : a ∈ d₁ := ⟨hx, rfl⟩
    have hder : HasOrderDerivativeAt
        (fun r => Function.update (Function.update a i r) i
          (G.g Empty.elim (Sum.elim s t) (Function.update a i r ∘ ρ)) i)
        (a i) (G.d Empty.elim (Sum.elim s t) (a ∘ ρ)) := by
      simpa only [Function.update_self, hupdate, Function.comp_apply, i] using
        (G.deriv Empty.elim (Sum.elim s t) (a ∘ ρ) (hUD ha)).1
    obtain ⟨c,hc0,hc⟩ := I.section2.nontrivial
    have ho : IsOpen d₁ := (hfib s t).isOpen hO.out hc0 hc hγ
    have heq : EqOn (fun b => Function.update b i (G.g Empty.elim (Sum.elim s t) (b ∘ ρ)))
        (fun b => (g (b, s)).1) d₁ := by
      intro b hb
      change Function.update b i (G.g Empty.elim (Sum.elim s t) (b ∘ ρ)) =
        Function.update b i (G.g Empty.elim (tag (b, s)) (b ∘ ρ))
      rw [hTag hb]
    exact hasOrderDerivativeAt_partial_congr ho ha heq hder
  · intro s t
    rw [hDomG]
    refine (hDcont s t).congr fun a ha => ?_
    change G.d Empty.elim (tag (a,s)) (a ∘ ρ) = _
    rw [hTag ha]
  · intro x hx
    rcases x with ⟨a,s⟩
    let t := (f.map (a,s)).2
    have ha : a ∈ fiberDom C f.map s t := ⟨hx, rfl⟩
    have h := (G.deriv Empty.elim (Sum.elim s t) (a ∘ ρ) (hUD ha)).2
    rw [hω, hσ, hρ] at h
    have hG₀ : (g (a, s)).1 = updateLast (G.g Empty.elim (Sum.elim s t)) (a ∘ ρ) ∘ ρ.symm :=
      by simpa only [hρ] using congrArg (· ∘ ρ.symm) (hG ha)
    change _ = MuGammaVFObject.formExt B ((g (a,s)).1, t) *
      signedValuation O hO.out (d (a,s))
    rw [hG₀]
    exact h

/-- **Lemma 4.30.** -/
theorem lemma_4_30 {F : OrderedFieldTerms L} (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀}
    (Idim : MuVFInputs S) (pts : BaseVFPoints S) {k : ℕ} {𝒜 ℬ : MuGammaVFObject M₀ S k}
    (h𝒜 : MuGammaVFObject.IsProperInvariantObject 𝒜)
    (hℬ : MuGammaVFObject.IsProperInvariantObject ℬ) (f : GammaDiamondStep 𝒜 ℬ)
    (𝒜' : MuVFObject M₀ S k) (h𝒜' : MuVFObject.IsProperInvariantObject 𝒜')
    (hover : MuVFObject.toGamma 𝒜' = 𝒜) :
    ∃ ℬ' : MuVFObject M₀ S k, MuVFObject.IsProperInvariantObject ℬ' ∧
      MuVFObject.toGamma ℬ' = ℬ ∧ Nonempty (DiamondStep 𝒜' ℬ') := by
  rcases f.unary with ⟨i, hi⟩ | hfix
  · subst 𝒜
    cases k with
    | zero => exact Fin.elim0 i
    | succ n =>
      let ρ := Equiv.swap (Fin.last n) i
      have hρ : ρ (Fin.last n) = i := Equiv.swap_apply_left _ _
      obtain ⟨N, hN, hNk, hgeneric⟩ := gammaDiamond_relUnary_generic I Idim h𝒜 f i hi
      obtain ⟨u, hu, hu0, hfib, _, _, hAf, hBf⟩ := gammaDiamond_exists_base_radius I pts h𝒜 hℬ f
      obtain ⟨e, heS, he, heγ⟩ := gammaDiamond_smaller_base_point I pts hu hu0
      have hγ := (map_ne_zero O.valuation).mpr hu0.ne'
      let U := gammaDiamond_unaryFamily f ρ (hρ.symm ▸ hi) hN hNk
        (by simpa only [hρ] using hgeneric) hγ hfib hAf hBf
      obtain ⟨G⟩ := U.repair I hu heS he heγ
      exact gammaDiamond_lift_of_familyRepair I 𝒜' h𝒜' hℬ f ρ hγ
        (fun s t => (hfib s t).1) U (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
        (fun _ _ => rfl) (fun _ _ => rfl) G
  · exact gammaDiamond_fieldFixed I h𝒜 hℬ f hfix 𝒜' h𝒜' hover

end IntegrationTCVF.Section4
