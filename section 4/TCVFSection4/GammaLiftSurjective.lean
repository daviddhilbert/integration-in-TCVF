module

public import TCVFSection4.GammaLevels

/-!
# Lemma 4.18 for `Γ`-volume forms

* `MuGammaVFObject.exists_isomorphic_lift`: every object of `μΓVF[k]` is isomorphic to the lift
  `μΓL U` of an object `U` of `μΓRV[k]` (the `Γ`-version of
  `MuVFObject.exists_isomorphic_lift`).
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

/-- A definable signed value form constant on the `RV`-polydiscs of a pullback descends to an
object of `μΓRV`. -/
private def IsFormedPullback.gammaObject {S : SortedSubstructure M₀} {k r : ℕ}
    {B : Set ((Fin k → K) × (Fin r → RV0 O))}
    {ρ : (Fin k → K) × (Fin r → RV0 O) → RV0 O}
    (h : IsFormedPullback (L := L) (P := P) S B ρ)
    (σ : (Fin k → K) × (Fin r → RV0 O) → SignedValueGroup O)
    (hgraph : MixedPred (O := O) (J := L) (P := P) S (I := Fin k) (R := Fin r ⊕ Fin 1)
      (fun v t => (v, t ∘ Sum.inl) ∈ B ∧ signedValue O hO.out (t (Sum.inr 0)) =
        (σ (v, t ∘ Sum.inl) : WithZero (SignedValueGroup O))))
    (hconst : ∀ y ∈ B, ∀ z ∈ B, polydiscTuple z = polydiscTuple y → σ z = σ y) :
    MuGammaRVObject M₀ S k :=
  ⟨(Section4.IsFormedPullback.object h).toRVObject, fun x => σ (Classical.choose x.property),
    Section4.isRVSet_descendedForm (σ := fun y => (σ y : WithZero (SignedValueGroup O)))
      hgraph (fun y hy z hz he =>
        congrArg ((↑) : SignedValueGroup O → WithZero (SignedValueGroup O)) (hconst y hy z hz he))⟩

/-- The form on the lift of the descended object agrees with the form on the pullback. -/
private theorem IsFormedPullback.gammaLift_form {S : SortedSubstructure M₀} {k r : ℕ}
    {B : Set ((Fin k → K) × (Fin r → RV0 O))}
    {ρ : (Fin k → K) × (Fin r → RV0 O) → RV0 O}
    (h : IsFormedPullback (L := L) (P := P) S B ρ)
    {σ : (Fin k → K) × (Fin r → RV0 O) → SignedValueGroup O} {hgraph hconst}
    {y : (Fin k → K) × (Fin r → RV0 O)} (hy : y ∈ B)
    (hm : mixedPoint (regularize O y).1 (regularize O y).2 ∈
      (MuGammaRVObject.lift (IsFormedPullback.gammaObject h σ hgraph hconst)).carrier) :
    (MuGammaRVObject.lift (IsFormedPullback.gammaObject h σ hgraph hconst)).form ⟨_, hm⟩ = σ y :=
  Section4.descendedForm_eq hconst
    (ObjectLift.tag (Section4.IsFormedPullback.object h).toRVObject ⟨_, hm⟩)
    hy (ObjectLift.tag_val (Section4.IsFormedPullback.object h).toRVObject ⟨_, hm⟩).symm

/-- **Every object of `μΓVF[k]` is isomorphic to the lift of an object of `μΓRV[k]`**
(Lemma 4.18 for `Γ`-volume forms, with one piece). -/
theorem MuGammaVFObject.exists_isomorphic_lift {S : SortedSubstructure M₀}
    {F : OrderedFieldTerms L} (hF : InterpretsOrderedFieldTerms (A := K) F) (Idim : MuVFInputs S)
    (Pin : PreparationInputs (L := L) (P := P) S) {k : ℕ} (𝒜 : MuGammaVFObject M₀ S k) :
    ∃ U : MuGammaRVObject M₀ S k, 𝒜.Isomorphic (MuGammaRVObject.lift U) := by
  classical
  let ω : (Fin k → K) × (Fin 𝒜.rvArity → RV0 O) → SignedValueGroup O := fun p =>
    if h : mixedPoint p.1 p.2 ∈ 𝒜.carrier then 𝒜.form ⟨_, h⟩ else 1
  have hωv v t (h : mixedPoint v t ∈ 𝒜.carrier) : ω (v, t) = 𝒜.form ⟨_, h⟩ :=
    dite_eq_left h
  have hω (x) (hx : x ∈ 𝒜.carrier) : ω (x .vf, x .rv) = 𝒜.form ⟨x, hx⟩ := by
    have hx' : mixedPoint (x .vf) (x .rv) ∈ 𝒜.carrier := by rwa [mixedPoint_eta]
    exact (hωv _ _ hx').trans (congrArg 𝒜.form (Subtype.ext (mixedPoint_eta x)))
  let G : PointTests O k (Fin 𝒜.rvArity) (Fin 1) :=
    {q | mixedPoint q.1.1 q.1.2 ∈ 𝒜.carrier ∧
      signedValue O hO.out (q.2 0) = (ω q.1 : WithZero (SignedValueGroup O))}
  have hωp : MixedPred (O := O) (J := L) (P := P) S (I := Fin k) (R := Fin 𝒜.rvArity ⊕ Fin 1)
      (fun v t => ((v, t ∘ Sum.inl), t ∘ Sum.inr) ∈ G) :=
    (mixedPred_of_definableRelation_rv 𝒜.form_graph).congr fun v t => by
      constructor
      · rintro ⟨h, he⟩
        refine ⟨h, ?_⟩
        change signedValue O hO.out (t (Sum.inr 0)) = ↑(ω (v, t ∘ Sum.inl))
        rwa [hωv _ _ h]
      · rintro ⟨h, he⟩
        change signedValue O hO.out (t (Sum.inr 0)) = ↑(ω (v, t ∘ Sum.inl)) at he
        exact ⟨h, by rwa [hωv _ _ h] at he⟩
  have hG : PointTestsDefinable M₀ S G :=
    (definableRelation_rv_of_mixedPred (Q := fun v t s => ((v, t), s) ∈ G) hωp)
  obtain ⟨Q, -, huni, -⟩ := Pin.prepare Idim.toVFDimensionInputs Idim.reg G hG
  have key (p q) (hp : mixedPoint p.1 p.2 ∈ 𝒜.carrier)
      (hl : preparationLabel (Q.map q) = preparationLabel (Q.map p)) :
      mixedPoint q.1 q.2 ∈ 𝒜.carrier ∧ ω q = ω p := by
    obtain ⟨s, hs⟩ := exists_signedValue_eq (ω p)
    obtain ⟨hq, he⟩ := (Q.tests p q hl.symm fun _ => s).mp ⟨hp, hs⟩
    exact ⟨hq, WithZero.coe_injective (he.symm.trans hs)⟩
  have := Q.finiteTags
  let eT := Finite.equivFin Q.tags
  let T := Section4.finConj (Equiv.refl (Fin 𝒜.rvArity)) eT Q.map
  let D := {x ∈ 𝒜.carrier | ∀ j, (T (x .vf, x .rv)).1 j ≠ 0}
  have hfinite a : {t | (a, t) ∈ Section4.fromSorted 𝒜.carrier}.Finite :=
    (𝒜.finiteFibers a).subset fun _ h => ⟨_, h, rfl⟩
  obtain ⟨hD, hsmall, hB, hσp, hconst, hσ, hΨ⟩ :=
    Section4.PreparedMap.formedPullback hF Idim Q huni eT 𝒜.definable hfinite
      (signedValue O hO.out) (fun p => (ω p : WithZero (SignedValueGroup O))) hωp
      (fun p hp q hl => let h := key p q hp hl
        ⟨h.1, congrArg ((↑) : SignedValueGroup O → WithZero (SignedValueGroup O)) h.2⟩)
  let σ := ω ∘ Function.invFunOn T univ
  let U := IsFormedPullback.gammaObject hB σ hσp
    (fun y hy z hz he => WithZero.coe_injective (hconst y hy z hz he))
  have hDA : D ⊆ 𝒜.carrier := fun _ hx => hx.1
  let 𝒜' := Section4.MuGammaVFObject.restrict 𝒜 D hD hDA
  -- The regularized image is the lift, and its form agrees pointwise after transport.
  refine ⟨U, ⟨MuGammaVFObject.Hom.comp Idim
    (MuGammaVFObject.restrictHom Idim.reg 𝒜 D hD hDA hsmall)
    (IntegrationTCVF.Section4.IsUnimodularOn.toGammaHom (𝒜 := 𝒜') (ℬ := MuGammaRVObject.lift U) hΨ
      ((image_comp _ _ _).trans (IsFormedPullback.fromSorted_lift hB).symm)
      fun x hx y hy hxy => ?_)⟩⟩
  subst y
  have hx' := (mem_fromSorted_iff (D := D) x).mp hx
  have he := IsFormedPullback.gammaLift_form hB (σ := σ) (hgraph := hσp)
    (hconst := fun y hy z hz he => WithZero.coe_injective (hconst y hy z hz he))
    ⟨_, hx', rfl⟩ hy
  exact (hω x (hDA hx)).symm.trans ((WithZero.coe_injective (hσ _)).symm.trans he.symm)

end IntegrationTCVF.Section4
