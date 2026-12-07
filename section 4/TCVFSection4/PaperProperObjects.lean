module

public import TCVFSection4.PaperCovarianceUniform
public import TCVFSection4.GammaDiamond
import all TCVFSection4.GammaDiamond
import all TCVFSection4.FormGraph
import all Section2.SignedValue

/-!
# Proper invariant pairs over the base

Remark 4.17 applies Terminology 4.2 to a carrier and its volume form. For a signed form,
the graph uses all RV representatives of the signed value. The comparisons identify these
predicates with the object conditions in the two diamond categories.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section4

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section5
  IntegrationTCVF.Section2 IntegrationTCVF.Section3 FirstOrder FirstOrder.Language Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O} {F : OrderedFieldTerms L} {n m : ℕ}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Pts[" n ", " m "]" => (Fin n → K) × (Fin m → RV0 O)

attribute [local instance] Preorder.topology

/-- Remark 4.17. The carrier is proper invariant over the base and the form is proper
covariant over the base as a map with no field output coordinates. -/
@[expose]
def IsProperInvariantPairOver (S : SortedSubstructure M₀) (A : Set Pts[n, m])
    (ω : Pts[n, m] → RV0 O) : Prop :=
  IsProperInvariantOver S A ∧ IsProperCovariantOver S A (formValue ω)

/-- Remark 4.17. The graph of a form on the carrier, expressed as a mixed map with
zero field output arity. -/
theorem mixedPred_graph_formValue {S : SortedSubstructure M₀} {A : Set Pts[n, m]}
    {ω : Pts[n, m] → RV0 O}
    (hω : MixedPred (J := L) S (I := Fin n) (R := Fin m ⊕ Fin 1)
      (fun v t => (v, t ∘ Sum.inl) ∈ A ∧ t (Sum.inr 0) = ω (v, t ∘ Sum.inl))) :
    MixedPred (J := L) S (GraphOn A (formValue ω)) := by
  refine (hω.comap Sum.inl id).congr fun v t => ?_
  exact and_congr_right fun _ =>
    ⟨fun he => Prod.ext (Subsingleton.elim _ _) (funext fun j => by
      rw [Fin.fin_one_eq_zero j]
      exact he.symm), fun he => (congrFun (congrArg Prod.snd he) 0).symm⟩

/-- Remark 4.17. For a definable carrier and form, the pair condition of Terminology 4.2
is equivalent to scalar proper invariance of the pair. -/
theorem isProperInvariantPairOver_iff {S : SortedSubstructure M₀}
    (I : CovarianceInputs (L := L) O P F) (pts : BaseVFPoints S)
    {A : Set Pts[n, m]} {ω : Pts[n, m] → RV0 O}
    (hA : MixedPred (J := L) S (fun v t => (v, t) ∈ A))
    (hω : MixedPred (J := L) S (GraphOn A (formValue ω))) :
    IsProperInvariantPairOver S A ω ↔ IsProperInvariantPair (L := L) (P := P) A ω :=
  and_congr ((IntegrationTCVF.Section4.isProperInvariantOver_iff I pts).trans
      (and_iff_right hA))
    (IntegrationTCVF.Section4.isProperCovariantOver_iff_isProperCovariant I pts hω
      (fun _ _ => continuous_const.continuousOn))

/-- Remark 4.17. A measured RV-form object is proper invariant exactly when its carrier
and extended form are a proper invariant pair over the base. -/
theorem MuVFObject.isProperInvariantObject_iff_pairOver {S : SortedSubstructure M₀}
    (I : CovarianceInputs (L := L) O P F) (pts : BaseVFPoints S)
    {k : ℕ} (A : MuVFObject M₀ S k) :
    IntegrationTCVF.Section4.MuVFObject.IsProperInvariantObject A ↔
      IsProperInvariantPairOver S (fromSorted A.carrier)
        (IntegrationTCVF.Section4.MuVFObject.formExt A) :=
  (IntegrationTCVF.Section4.isProperInvariantPairOver_iff I pts
    (IntegrationTCVF.Section4.mixedPred_of_sorted
      IntegrationTCVF.Section4.mem_fromSorted_iff A.definable)
    (IntegrationTCVF.Section4.mixedPred_graph_formValue
      (IntegrationTCVF.Section4.MuVFObject.mixedPred_formExt A))).symm

/-- Remark 4.17 for signed forms. The carrier and the graph coded by RV representatives
of the signed form are proper invariant over the base. -/
@[expose]
def IsProperInvariantGammaPairOver (S : SortedSubstructure M₀) (A : Set Pts[n, m])
    (ω : Pts[n, m] → WithZero (SignedValueGroup O)) : Prop :=
  IsProperInvariantOver S A ∧
    IsProperInvariantOver S {x : Pts[n, m + 1] |
      (x.1, Fin.init x.2) ∈ A ∧
        signedValue O hO.out (x.2 (Fin.last m)) = ω (x.1, Fin.init x.2)}

/-- Remark 4.17 for signed forms. The carrier and the graph of the signed form are proper
invariant over the base precisely when the object is proper invariant. -/
theorem MuGammaVFObject.isProperInvariantObject_iff_pairOver {S : SortedSubstructure M₀}
    (I : CovarianceInputs (L := L) O P F) (pts : BaseVFPoints S)
    {k : ℕ} (A : MuGammaVFObject M₀ S k) :
    IntegrationTCVF.Section4.MuGammaVFObject.IsProperInvariantObject A ↔
      IsProperInvariantGammaPairOver S (fromSorted A.carrier)
        (IntegrationTCVF.Section4.MuGammaVFObject.formExt A) := by
  let C := fromSorted A.carrier
  let ω := IntegrationTCVF.Section4.MuGammaVFObject.formExt A
  let G : Set Pts[k, A.rvArity + 1] :=
    {x | (x.1, Fin.init x.2) ∈ C ∧
      signedValue O hO.out (x.2 (Fin.last A.rvArity)) = ω (x.1, Fin.init x.2)}
  have hC := IntegrationTCVF.Section4.mixedPred_of_sorted
    IntegrationTCVF.Section4.mem_fromSorted_iff A.definable
  have hG : MixedPred (J := L) S (fun v t => (v, t) ∈ G) :=
    (IntegrationTCVF.Section4.mixedPred_extendFormByZero
      (fun x => (A.form x : WithZero _)) (signedValue O hO.out) A.form_graph).comap id
        (Sum.elim Fin.castSucc (fun _ => Fin.last A.rvArity))
  have hval {x : Pts[k, A.rvArity]} (hx : x ∈ C) {s : RV0 O}
      (hs : signedValue O hO.out s = ω x) :
      unsignedValue O s = (A.form ⟨mixedPoint x.1 x.2, hx⟩).2 := by
    have hω : ω x = (A.form ⟨mixedPoint x.1 x.2, hx⟩ : WithZero (SignedValueGroup O)) :=
      IntegrationTCVF.Section4.gammaFormExt_eq A (mixedPoint x.1 x.2) hx
    rw [← signedToUnsigned_signedValue O hO.out, hs, hω]
    rfl
  have hsurj : Function.Surjective (signedValue O hO.out) :=
    WithZero.map'_surjective (signedValueUnit_surjective O hO.out)
  change _ ↔ IsProperInvariantOver S C ∧ IsProperInvariantOver S G
  rw [IntegrationTCVF.Section4.isProperInvariantOver_iff I pts,
    IntegrationTCVF.Section4.isProperInvariantOver_iff I pts, and_iff_right hC, and_iff_right hG]
  constructor
  · rintro ⟨hC, ⟨γ, hγ, hloc⟩, δ, hδ⟩
    obtain ⟨c, hc, hcr⟩ := hC.radius
    obtain ⟨d, hd, hdb⟩ := (isDoublyBoundedRV_iff _).mp hC.doublyBounded
    let e : O.ValueGroup := ↑((Additive.toMul δ)⁻¹ : O.ValueGroupˣ)
    have he : e ≠ 0 := Units.ne_zero _
    refine ⟨hC, ⟨?_, ?_, min c γ, (lt_min (zero_lt_iff.mpr hc) (zero_lt_iff.mpr hγ)).ne',
      fun t => ?_⟩⟩
    · obtain ⟨b, hb, hbound⟩ := (isBoundedVF_iff _).mp hC.bounded
      refine (isBoundedVF_iff _).mpr ⟨b, hb, ?_⟩
      rintro v ⟨⟨_, t⟩, ht, rfl⟩ i
      exact hbound _ ⟨(_, Fin.init t), ht.1, rfl⟩ i
    · refine (isDoublyBoundedRV_iff _).mpr
        ⟨min d e, (lt_min (zero_lt_iff.mpr hd) (zero_lt_iff.mpr he)).ne', ?_⟩
      rintro _ ⟨⟨a, t⟩, ht, rfl⟩ j
      have bounds : ∃ q : O.ValueGroup, min d e ≤ q ∧
          q ≤ unsignedValue O (t j) ∧ unsignedValue O (t j) ≤ q⁻¹ := by
        refine Fin.lastCases ?_ (fun i => ?_) j
        · have h := abs_le.mp (hδ ⟨mixedPoint a (Fin.init t), ht.1⟩)
          have hlo : (Additive.toMul δ)⁻¹ ≤ (A.form ⟨mixedPoint a (Fin.init t), ht.1⟩).2 := h.1
          have hup : (A.form ⟨mixedPoint a (Fin.init t), ht.1⟩).2 ≤ Additive.toMul δ := h.2
          rw [hval ht.1 ht.2]
          exact ⟨e, min_le_right _ _, Units.val_le_val.mpr hlo,
            by simpa only [e, inv_inv, Units.val_inv_eq_inv_val] using Units.val_le_val.mpr hup⟩
        · exact ⟨d, min_le_left _ _, by
            simpa only [Fin.init] using hdb _ ⟨(a, Fin.init t), ht.1, rfl⟩ i⟩
      obtain ⟨q, hle, hlo, hup⟩ := bounds
      exact ⟨hle.trans hlo, hup.trans (inv_anti₀
        (lt_min (zero_lt_iff.mpr hd) (zero_lt_iff.mpr he)) hle)⟩
    · have hmin : min c γ ≠ 0 := (lt_min (zero_lt_iff.mpr hc) (zero_lt_iff.mpr hγ)).ne'
      apply (IntegrationTCVF.Section4.isInvariant_const_iff hmin).mpr
      intro a ha b hb
      have hmono (r : O.ValueGroup) (hle : min c γ ≤ r) : b ∈ openPolydisc O a r :=
        fun i => (hb i).trans_le hle
      have hbC := (IntegrationTCVF.Section4.isInvariant_const_iff hc).mp
        (hcr (Fin.init t)) a ha.1 (hmono c (min_le_left _ _))
      exact ⟨hbC, ha.2.trans (hloc (a, Fin.init t) ha.1 b
        (hmono γ (min_le_right _ _)) hbC).symm⟩
  · rintro ⟨hC, hG⟩
    obtain ⟨γ, hγ, hloc⟩ := hG.radius
    obtain ⟨δ, hδ, hdb⟩ := (isDoublyBoundedRV_iff _).mp hG.doublyBounded
    refine ⟨hC, ⟨γ, hγ, ?_⟩, Additive.ofMul (Units.mk0 δ hδ)⁻¹, ?_⟩
    · intro x hx b hb _
      obtain ⟨s, hs⟩ := hsurj (ω x)
      let t := Fin.snoc (α := fun _ => RV0 O) x.2 s
      have hxt : x.1 ∈ vfFiber G t := by
        change (x.1, Fin.init t) ∈ C ∧
          signedValue O hO.out (t (Fin.last A.rvArity)) = ω (x.1, Fin.init t)
        rw [show Fin.init t = x.2 from Fin.init_snoc _ _,
          show t (Fin.last A.rvArity) = s from Fin.snoc_last _ _, Prod.mk.eta]
        exact ⟨hx, hs⟩
      have hbt := (IntegrationTCVF.Section4.isInvariant_const_iff hγ).mp (hloc t) x.1 hxt hb
      exact (by simpa [G, t] using (show (b, t) ∈ G from hbt) :
        (b, x.2) ∈ C ∧ signedValue O hO.out s = ω (b, x.2)).2.symm.trans hs
    · intro x
      let y := (x.val .vf, x.val .rv)
      have hy : y ∈ C := (IntegrationTCVF.Section4.mem_fromSorted_iff x.val).mp x.property
      obtain ⟨s, hs⟩ := hsurj (ω y)
      let t := Fin.snoc (α := fun _ => RV0 O) y.2 s
      have hyt : (y.1, t) ∈ G := by simpa [G, t] using And.intro hy hs
      have hb := hdb t ⟨_, hyt, rfl⟩ (Fin.last A.rvArity)
      let z : A.carrier := ⟨mixedPoint y.1 y.2, hy⟩
      have hz : z = x := Subtype.ext (mixedPoint_eta x.val)
      simp only [t, Fin.snoc_last, hval hy hs] at hb
      change δ ≤ (A.form z).2.val ∧ (A.form z).2.val ≤ δ⁻¹ at hb
      rw [hz] at hb
      apply abs_le.mpr
      change Units.mk0 δ hδ ≤ (A.form x).2 ∧ (A.form x).2 ≤ (Units.mk0 δ hδ)⁻¹
      exact ⟨Units.val_le_val.mp hb.1, by
        apply Units.val_le_val.mp
        simpa using hb.2⟩

end IntegrationTCVF.Section4
