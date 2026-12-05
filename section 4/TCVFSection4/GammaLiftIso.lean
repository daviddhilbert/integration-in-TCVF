module

public import TCVFSection4.GammaJacobian
public import TCVFSection4.BijectionLift
public import TCVFSection4.LabelReduction
public import TCVFSection4.GammaFormLifts
import TCVFSection4.IsoLift
import all TCVFSection4.LiftJacobian
import all TCVFSection4.NormalizedJacobianChain
import TCVFSection3.DegreeZeroCategories
import TCVFSection3.SetObjects

/-!
# Lifting isomorphisms of `μΓRV[k]`

* `MuGammaRVObject.lpcls_lift_eq_ofSet_of_rv`: isomorphic objects of `μΓRV[k]` with the identity
  labels have lifts with the same class in `K₊ μΓVF[k]`, given the same for `μRV[k]`. Outside a
  set `B` of `RV`-dimension less than `k`, a lift of the isomorphism is a morphism of `μΓVF[k]`
  (Lemma 4.20, read through `vrv`); over `B` the `Γ`-forms are the signed values of `RV`-forms
  (`exists_rvForm_of_gammaForm`), the isomorphism is one of `μRV[k]` there, and the forgetful map
  `F` carries the classes of its lifts to those of the `Γ`-lifts.
* `MuGammaRVObject.exists_isomorphic_toGamma_eq`: a pair of isomorphic objects admits a pair of
  isomorphic lifts to `μRV[k]`, using the normalized determinant to transport the forms.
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

/-- The restriction of a set object of `μΓRV[k]` to a definable subset is its set object. -/
theorem MuGammaRVObject.ofSet_restrict {S : SortedSubstructure M₀} {k : ℕ}
    {U : Set (Fin k → RV0 O)} (hU : isRVSet M₀ S U) (hUnz : ∀ x ∈ U, ∀ i, x i ≠ 0)
    {ω : (Fin k → RV0 O) → SignedValueGroup O}
    (hω : isRVSet M₀ S {w : Fin k ⊕ Fin 1 → RV0 O | w ∘ Sum.inl ∈ U ∧
      signedValue O hO.out (w (.inr 0)) = ω (w ∘ Sum.inl)})
    {A : Set (Fin k → RV0 O)} (hA : isRVSet M₀ S A) (hAU : A ⊆ U) :
    (MuGammaRVObject.ofSet U hU hUnz ω hω).restrict A hA hAU =
      MuGammaRVObject.ofSet A hA (fun x hx => hUnz x (hAU hx)) ω (by
        convert isRVSet_inter hω (isRVSet_precomp (M := M₀) (S := S) Sum.inl hA) using 1
        ext w
        exact ⟨fun ⟨h, he⟩ => ⟨⟨hAU h, he⟩, h⟩, fun ⟨⟨_, he⟩, h⟩ => ⟨h, he⟩⟩) :=
  rfl

/-- A form on a subset `D`, extended by `1`, with a definable graph. -/
theorem exists_extend_rvForm {S : SortedSubstructure M₀} {n : ℕ} {D : Set (Fin n → RV0 O)}
    (ω' : D → RV0 O) (hω' : ∀ x, ω' x ≠ 0)
    (hg : SortedDefinableOver M₀ S.carrier
      (rvGraph (fun x : D => fun _ : Fin 1 => (ω' x : CanonicalSort O .rv)))) :
    ∃ ω'' : (Fin n → RV0 O) → RV0 O, (∀ x : D, ω'' x.val = ω' x) ∧ (∀ x ∈ D, ω'' x ≠ 0) ∧
      isRVSet M₀ S {w : Fin n ⊕ Fin 1 → RV0 O | w ∘ Sum.inl ∈ D ∧
        w (.inr 0) = ω'' (w ∘ Sum.inl)} := by
  classical
  refine ⟨fun u => if h : u ∈ D then ω' ⟨u, h⟩ else 1, fun x => dite_eq_left x.2,
    fun x hx => by simp only [dite_eq_left hx]; exact hω' _, ?_⟩
  rw [IntegrationTCVF.Section3.DegreeZero.rvGraph_form_eq] at hg
  unfold isRVSet
  convert hg using 1
  ext w
  exact ⟨fun ⟨h, he⟩ => ⟨h, he.trans (dite_eq_left h)⟩,
    fun ⟨h, he⟩ => ⟨h, by simpa only [dite_eq_left h] using he⟩⟩

/-- The forgetful map on a set object of `μRV[k]` whose form has the given signed values. -/
theorem MuRVObject.toGamma_ofSet {S : SortedSubstructure M₀} {k : ℕ}
    {A : Set (Fin k → RV0 O)} (hA : isRVSet M₀ S A) (hAnz : ∀ x ∈ A, ∀ i, x i ≠ 0)
    {ω' : (Fin k → RV0 O) → RV0 O} (hω'nz : ∀ x ∈ A, ω' x ≠ 0)
    (hω' : isRVSet M₀ S
      {w : Fin k ⊕ Fin 1 → RV0 O | w ∘ Sum.inl ∈ A ∧ w (.inr 0) = ω' (w ∘ Sum.inl)})
    {ω : (Fin k → RV0 O) → SignedValueGroup O}
    (hω : isRVSet M₀ S {w : Fin k ⊕ Fin 1 → RV0 O | w ∘ Sum.inl ∈ A ∧
      signedValue O hO.out (w (.inr 0)) = ω (w ∘ Sum.inl)})
    (hlab : ∀ x ∈ A, signedLabel O hO.out (ω' x) = ω x) :
    MuRVObject.toGamma (MuRVObject.ofSet A hA hAnz ω' hω'nz hω') =
      MuGammaRVObject.ofSet A hA hAnz ω hω := by
  change MuGammaRVObject.mk (setRVObject A hA hAnz) (fun x => signedLabel O hO.out (ω' x.val)) _ =
    MuGammaRVObject.mk (setRVObject A hA hAnz) (fun x => ω x.val) _
  congr 1
  exact funext fun x => hlab x.val x.2


/-- The hypothesis that isomorphic objects of `μRV[k]` with the identity labels have lifts with the
same class (`MuRVObject.lpcls_lift_eq_ofSet`). -/
abbrev RVLiftInvariance (S : SortedSubstructure M₀) (k : ℕ) : Prop :=
  ∀ (U V : Set (Fin k → RV0 O)) (hU : isRVSet M₀ S U) (hV : isRVSet M₀ S V)
    (hUnz : ∀ x ∈ U, ∀ i, x i ≠ 0) (hVnz : ∀ x ∈ V, ∀ i, x i ≠ 0)
    (ω σ : (Fin k → RV0 O) → RV0 O) (hωnz : ∀ x ∈ U, ω x ≠ 0) (hσnz : ∀ x ∈ V, σ x ≠ 0)
    (hω : isRVSet M₀ S
      {w : Fin k ⊕ Fin 1 → RV0 O | w ∘ Sum.inl ∈ U ∧ w (.inr 0) = ω (w ∘ Sum.inl)})
    (hσ : isRVSet M₀ S
      {w : Fin k ⊕ Fin 1 → RV0 O | w ∘ Sum.inl ∈ V ∧ w (.inr 0) = σ (w ∘ Sum.inl)}),
    (MuRVObject.ofSet U hU hUnz ω hωnz hω).Isomorphic (MuRVObject.ofSet V hV hVnz σ hσnz hσ) →
    (muVFLevels O L P S).lpcls (MuRVObject.lift (MuRVObject.ofSet U hU hUnz ω hωnz hω)) =
      (muVFLevels O L P S).lpcls (MuRVObject.lift (MuRVObject.ofSet V hV hVnz σ hσnz hσ))

/-- **Lemma 4.24 for `Γ`-forms and the identity labels**, given it for `RV`-forms. -/
theorem MuGammaRVObject.lpcls_lift_eq_ofSet_of_rv {S : SortedSubstructure M₀}
    (Idim : MuVFInputs S) (Lin : LiftInputs S)
    (laws : OrdinaryRVProjectionLaws M₀) (tsmooth : TorsorGenericSmoothness O M₀)
    (T : RVValueSection O)
    (separate : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)), isRVSet M₀ S D →
      SeparatedSets (fun _ => True) (fun _ => True)
        {w : (I → O.ValueGroupˣ) × (I → Residue O) | (fun i => T.join (w.1 i) (w.2 i)) ∈ D})
    (rdi : ResidueDifferentialInputs (L := L) O P)
    {F : OrderedFieldTerms L} (hF : InterpretsOrderedFieldTerms (A := K) F)
    (Gin : GammaLiftInputs S) {k : ℕ} (hRV : RVLiftInvariance (L := L) (P := P) S k)
    (U V : Set (Fin k → RV0 O)) (hU : isRVSet M₀ S U) (hV : isRVSet M₀ S V)
    (hUnz : ∀ x ∈ U, ∀ i, x i ≠ 0) (hVnz : ∀ x ∈ V, ∀ i, x i ≠ 0)
    (ω σ : (Fin k → RV0 O) → SignedValueGroup O)
    (hω : isRVSet M₀ S {w : Fin k ⊕ Fin 1 → RV0 O | w ∘ Sum.inl ∈ U ∧
      signedValue O hO.out (w (.inr 0)) = ω (w ∘ Sum.inl)})
    (hσ : isRVSet M₀ S {w : Fin k ⊕ Fin 1 → RV0 O | w ∘ Sum.inl ∈ V ∧
      signedValue O hO.out (w (.inr 0)) = σ (w ∘ Sum.inl)})
    (h : (MuGammaRVObject.ofSet U hU hUnz ω hω).Isomorphic
      (MuGammaRVObject.ofSet V hV hVnz σ hσ)) :
    (muGammaVFLevels O L P S).lpcls (MuGammaRVObject.lift (MuGammaRVObject.ofSet U hU hUnz ω hω)) =
      (muGammaVFLevels O L P S).lpcls
        (MuGammaRVObject.lift (MuGammaRVObject.ofSet V hV hVnz σ hσ)) := by
  classical
  obtain ⟨G⟩ := h
  -- the map `Φ` of `RV^k` extending `G`
  set Φ : (Fin k → RV0 O) → Fin k → RV0 O := fun u =>
    if h : u ∈ U then (G.toEquiv ⟨u, h⟩).val else 1 with hΦdef
  have hΦU : ∀ (u : Fin k → RV0 O) (h : u ∈ U), Φ u = (G.toEquiv ⟨u, h⟩).val :=
    fun u h => dite_eq_left h
  have hΦV : ∀ u ∈ U, Φ u ∈ V := fun u h => by rw [hΦU u h]; exact (G.toEquiv ⟨u, h⟩).2
  have hΦb : BijOn Φ U V := by
    refine ⟨hΦV, fun u hu u' hu' he => ?_, fun v hv => ?_⟩
    · rw [hΦU u hu, hΦU u' hu'] at he
      exact congrArg Subtype.val (G.toEquiv.injective (Subtype.ext he))
    · obtain ⟨⟨u, hu⟩, he⟩ := G.toEquiv.surjective ⟨v, hv⟩
      exact ⟨u, hu, (hΦU u hu).trans (congrArg Subtype.val he)⟩
  have hΦnz : ∀ u ∈ U, ∀ i, Φ u i ≠ 0 := fun u hu => hVnz _ (hΦV u hu)
  have hΦ := (Section4.definable_totalized_rvGraph (fun x => (G.toEquiv x).val) Φ
    (fun x => hΦU x.val x.property)).mp G.definable
  -- a lift `F♯` of `G`
  obtain ⟨Fs, hFs, hlift₀, hbij⟩ := IntegrationTCVF.Section4.exists_definable_lift Lin
    ⟨F.minusOne, hF.realize_minusOne⟩ (by
      let := convexStructure O L
      exact ⟨F.valued.toFieldTerms, (hF.valued O).toInterpretsFieldTerms⟩)
    hU hV hUnz hVnz G.toEquiv G.definable
  have hlift : ∀ a : Fin k → K, rv O ∘ a ∈ U → rv O ∘ Fs a = Φ (rv O ∘ a) := fun a h =>
    (hlift₀ a h).trans (hΦU _ h).symm
  -- Lemma 4.20 for the relation `ω(u) = σ(Φ(u)) · vrv(r)`
  have hR := Section4.isRVSet_liftFormRelation (signedValue O hO.out).toMonoidHom
    (U := U) (V := V)
    (ω := fun u => (ω u : WithZero (SignedValueGroup O)))
    (σ := fun v => (σ v : WithZero (SignedValueGroup O)))
    (IntegrationTCVF.Section3.isRVSet_signedValue_eq (I := Fin 2) 0 1) hΦ hΦV hω hσ
    (fun u _ => IntegrationTCVF.Section3.exists_signedValue_eq (ω u))
    (fun v _ => IntegrationTCVF.Section3.exists_signedValue_eq (σ v))
  obtain ⟨B₀, hB₀, hB₀k, hgen⟩ := G.generic
  have hcorr : FormedSet.correspondence (MuGammaRVObject.ofSet U hU hUnz ω hω).data
      (MuGammaRVObject.ofSet V hV hVnz σ hσ).data G.toEquiv =
      range fun x : U => (x.val, Φ x.val) := by
    unfold FormedSet.correspondence
    congr 1
    funext x
    rw [hΦU x.val x.property]
    rfl
  obtain ⟨hBdef, hBk, hgood⟩ := lemma_4_20 laws tsmooth T separate rdi hF hU hUnz Φ hΦ hΦnz
    (fun u r => (ω u : WithZero (SignedValueGroup O)) = σ (Φ u) * signedValue O hO.out r) hR
    (fun u _ h0 => by
      rw [map_zero, mul_zero] at h0
      exact WithZero.coe_ne_zero h0)
    hB₀ hB₀k (fun u hu hB => by
      obtain ⟨J, hJ, hform⟩ := hgen ⟨u, hu⟩ hB
      rw [hcorr] at hJ
      have hΦu := hΦU u hu
      refine ⟨J, hΦu ▸ hJ, ?_⟩
      change (ω u : WithZero (SignedValueGroup O)) =
        σ (G.toEquiv ⟨u, hu⟩).val * signedValue O hO.out
          (rvJacobian O u (G.toEquiv ⟨u, hu⟩).val J) at hform
      rw [hΦu]
      exact hform) Fs hFs hlift
  set B := jacobianBadSet U (fun u r => (ω u : WithZero (SignedValueGroup O)) =
    σ (Φ u) * signedValue O hO.out r) Fs with hBdef'
  have hBU : B ⊆ U := fun u hu => (show u ∈ U ∧ _ from hu).1
  -- the pieces `A₁ = U ∖ B`, `B` and their images
  set Φi := rvInverse U V Φ with hΦidef
  have hΦi := isRVSet_graph_rvInverse hΦb hΦ
  have hA₁ : isRVSet M₀ S {u | u ∈ U ∧ u ∉ B} := isRVSet_inter hU (isRVSet_compl hBdef)
  have hV₁ := isRVSet_preimage_graph hΦi hA₁
  have hV₂ := isRVSet_preimage_graph hΦi hBdef
  have hA₁U : {u | u ∈ U ∧ u ∉ B} ⊆ U := fun u hu => hu.1
  have hV₁V : {v | v ∈ V ∧ Φi v ∈ {u | u ∈ U ∧ u ∉ B}} ⊆ V := fun v hv => hv.1
  have hV₂V : {v | v ∈ V ∧ Φi v ∈ B} ⊆ V := fun v hv => hv.1
  have hcutU := MuGammaRVObject.lpcls_lift_split Idim (MuGammaRVObject.ofSet U hU hUnz ω hω) hA₁
    hBdef hA₁U hBU (Set.disjoint_left.mpr fun u hu hu' => hu.2 hu')
    (Set.ext fun u => ⟨fun h => h.elim (fun h => h.1) (fun h => hBU h),
      fun h => (em (u ∈ B)).elim Or.inr fun h' => Or.inl ⟨h, h'⟩⟩)
  have hcutV := MuGammaRVObject.lpcls_lift_split Idim (MuGammaRVObject.ofSet V hV hVnz σ hσ) hV₁
    hV₂ hV₁V hV₂V (Set.disjoint_left.mpr fun v hv hv' => hv.2.2 hv'.2)
    (Set.ext fun v => ⟨fun h => h.elim (fun h => h.1) (fun h => h.1), fun h =>
      (em (Φi v ∈ B)).elim (fun h' => Or.inr ⟨h, h'⟩)
        fun h' => Or.inl ⟨h, (rvInverse_spec hΦb h).1, h'⟩⟩)
  rw [hcutU, hcutV, MuGammaRVObject.ofSet_restrict, MuGammaRVObject.ofSet_restrict,
    MuGammaRVObject.ofSet_restrict, MuGammaRVObject.ofSet_restrict]
  congr 1
  · -- the generic part: a lift is a morphism of `μΓVF[k]`
    set A₁ := {u | u ∈ U ∧ u ∉ B} with hA₁def
    set V₁ := {v | v ∈ V ∧ Φi v ∈ A₁} with hV₁def
    have hΦA := Section4.restrict_tuple_graph hΦ hA₁ hA₁U
    have hmem : ∀ a : Fin k → K, rv O ∘ a ∈ A₁ → rv O ∘ Fs a ∈ V₁ := fun a ha => by
      rw [hlift a ha.1]
      exact ⟨hΦV _ ha.1, by rw [hΦidef, rvInverse_apply hΦb ha.1]; exact ha⟩
    have hbij₁ : BijOn Fs {a | rv O ∘ a ∈ A₁} {b | rv O ∘ b ∈ V₁} := by
      refine ⟨fun a ha => hmem a ha, hbij.injOn.mono fun a ha => ha.1, fun b hb => ?_⟩
      obtain ⟨a, ha, rfl⟩ := hbij.surjOn hb.1
      refine ⟨a, ?_, rfl⟩
      have e : Φi (rv O ∘ Fs a) = rv O ∘ a := by
        rw [hlift a ha, hΦidef, rvInverse_apply hΦb ha]
      have h2 : Φi (rv O ∘ Fs a) ∈ A₁ := hb.2
      rw [e] at h2
      exact h2
    refine GradedScissors.lpcls_eq_of_iso ⟨liftGammaHom Idim hA₁ hV₁
      (fun x hx => hUnz x hx.1) (fun x hx => hVnz x hx.1) _ _ hFs hΦA hbij₁
      (fun a ha => hlift a ha.1) sortedDefinableOver_empty (vfDimLT_empty k)
      fun a ha _ J hJ => ?_⟩
    obtain ⟨J₀, hJ₀, hR₀⟩ := hgood a ha.1 ha.2
    rw [hasVFJacobianAt_unique hJ hJ₀, signedValuation_eq_signedValue_rv]
    exact hR₀
  · -- the part over `B`: `RV`-forms with these signed values
    set V₂ := {v | v ∈ V ∧ Φi v ∈ B} with hV₂def
    have hBnz : ∀ x ∈ B, ∀ i, x i ≠ 0 := fun x hx => hUnz x (hBU hx)
    have hV₂nz : ∀ x ∈ V₂, ∀ i, x i ≠ 0 := fun x hx => hVnz x hx.1
    -- `RV`-forms on `B` and on `V₂` with the signed values `ω`, `σ`
    have hgg : ∀ {D W : Set (Fin k → RV0 O)} (hDW : D ⊆ W) (hD : isRVSet M₀ S D)
        {τ : (Fin k → RV0 O) → SignedValueGroup O}
        (hτ : isRVSet M₀ S {w : Fin k ⊕ Fin 1 → RV0 O | w ∘ Sum.inl ∈ W ∧
          signedValue O hO.out (w (.inr 0)) = τ (w ∘ Sum.inl)}),
        SortedDefinableOver M₀ S.carrier (gammaGraph (D := D) fun x => τ x.val) := by
      intro D W hDW hD τ hτ
      exact IntegrationTCVF.Section3.gammaGraph_restrict hDW _
        (IntegrationTCVF.Section3.definable_setForm τ hτ) hD
    obtain ⟨ω', hω'nz, hω'lab, hω'g⟩ :=
      exists_rvForm_of_gammaForm Gin B (fun x => ω x.val) hBdef (hgg hBU hBdef hω)
    obtain ⟨ω'', hω''eq, hω''nz, hω''g⟩ := exists_extend_rvForm ω' hω'nz hω'g
    obtain ⟨σ', hσ'nz, hσ'lab, hσ'g⟩ :=
      exists_rvForm_of_gammaForm Gin V₂ (fun x => σ x.val) hV₂ (hgg hV₂V hV₂ hσ)
    obtain ⟨σ'', hσ''eq, hσ''nz, hσ''g⟩ := exists_extend_rvForm σ' hσ'nz hσ'g
    have hω''lab : ∀ x ∈ B, signedLabel O hO.out (ω'' x) = ω x := fun x hx => by
      rw [show ω'' x = ω' ⟨x, hx⟩ from hω''eq ⟨x, hx⟩]
      exact hω'lab ⟨x, hx⟩
    have hσ''lab : ∀ x ∈ V₂, signedLabel O hO.out (σ'' x) = σ x := fun x hx => by
      rw [show σ'' x = σ' ⟨x, hx⟩ from hσ''eq ⟨x, hx⟩]
      exact hσ'lab ⟨x, hx⟩
    -- `Φ` restricted to `B` is an isomorphism of `μRV[k]` between these objects
    have hmapB : ∀ u ∈ B, Φ u ∈ V₂ := fun u hu =>
      ⟨hΦV u (hBU hu), by rw [hΦidef, rvInverse_apply hΦb (hBU hu)]; exact hu⟩
    have hΦB : ∀ v ∈ V₂, Φi v ∈ B ∧ Φ (Φi v) = v := fun v hv =>
      ⟨hv.2, (rvInverse_spec hΦb hv.1).2⟩
    let e : B ≃ V₂ :=
      { toFun := fun x => ⟨Φ x.val, hmapB x.val x.2⟩
        invFun := fun y => ⟨Φi y.val, (hΦB y.val y.2).1⟩
        left_inv := fun x => Subtype.ext (rvInverse_apply hΦb (hBU x.2))
        right_inv := fun y => Subtype.ext (hΦB y.val y.2).2 }
    have hedef := (Section4.definable_totalized_rvGraph (fun x : B => (e x).val) Φ
      (fun _ => rfl)).mpr (Section4.restrict_tuple_graph hΦ hBdef hBU)
    have hiso : (MuRVObject.ofSet B hBdef hBnz ω'' hω''nz hω''g).Isomorphic
        (MuRVObject.ofSet V₂ hV₂ hV₂nz σ'' hσ''nz hσ''g) :=
      ⟨{ toEquiv := e
         definable := hedef
         generic := ⟨B, hBdef, hBk, fun x hx => absurd x.2 hx⟩
         everywhere := fun x => by
           change unsignedValue O (ω'' x.val) =
             unsignedValue O (σ'' (Φ x.val)) * absGammaJacobian O x.val (Φ x.val)
           rw [← signedLabel_snd (hω''nz _ x.2),
             ← signedLabel_snd (hσ''nz _ (hmapB _ x.2)), hω''lab _ x.2,
             hσ''lab _ (hmapB _ x.2)]
           have h := G.everywhere ⟨x.val, hBU x.2⟩
           change (((ω x.val).2 : O.ValueGroupˣ) : O.ValueGroup) =
             ((σ (G.toEquiv ⟨x.val, hBU x.2⟩).val).2 : O.ValueGroupˣ) *
               absGammaJacobian O x.val (G.toEquiv ⟨x.val, hBU x.2⟩).val at h
           rw [hΦU _ (hBU x.2)]
           exact h }⟩
    have h := congrArg (muVFToGammaLevel O L P S k) (hRV B V₂ hBdef hV₂ hBnz hV₂nz ω'' σ''
      hω''nz hσ''nz hω''g hσ''g hiso)
    have hrestr : ∀ {D W : Set (Fin k → RV0 O)} (hDW : D ⊆ W) (hD : isRVSet M₀ S D)
        {τ : (Fin k → RV0 O) → SignedValueGroup O}
        (hτ : isRVSet M₀ S {w : Fin k ⊕ Fin 1 → RV0 O | w ∘ Sum.inl ∈ W ∧
          signedValue O hO.out (w (.inr 0)) = τ (w ∘ Sum.inl)}),
        isRVSet M₀ S {w : Fin k ⊕ Fin 1 → RV0 O | w ∘ Sum.inl ∈ D ∧
          signedValue O hO.out (w (.inr 0)) = τ (w ∘ Sum.inl)} := by
      intro D W hDW hD τ hτ
      convert isRVSet_inter hτ (isRVSet_precomp (M := M₀) (S := S) Sum.inl hD) using 1
      ext w
      exact ⟨fun ⟨h, he⟩ => ⟨⟨hDW h, he⟩, h⟩, fun ⟨⟨_, he⟩, h⟩ => ⟨h, he⟩⟩
    rw [muVFToGammaLevel_lpcls, muVFToGammaLevel_lpcls, MuRVObject.lift_toGamma,
      MuRVObject.lift_toGamma, MuRVObject.toGamma_ofSet hBdef hBnz hω''nz hω''g
        (hrestr hBU hBdef hω) hω''lab, MuRVObject.toGamma_ofSet hV₂ hV₂nz hσ''nz hσ''g
        (hrestr hV₂V hV₂ hσ) hσ''lab] at h
    exact h


/-- Piecewise selection between definable RV forms over a definable subset. -/
private theorem definable_piecewise_rvForm {S : SortedSubstructure M₀} {n : ℕ}
    {U D : Set (Fin n → RV0 O)} (hD : isRVSet M₀ S D) [DecidablePred (· ∈ D)]
    (ω σ : U → RV0 O)
    (hω : SortedDefinableOver M₀ S.carrier
      (rvGraph (X := CanonicalSort O) fun x (_ : Fin 1) => ω x))
    (hσ : SortedDefinableOver M₀ S.carrier
      (rvGraph (X := CanonicalSort O) fun x (_ : Fin 1) => σ x)) :
    SortedDefinableOver M₀ S.carrier
      (rvGraph (X := CanonicalSort O) fun x (_ : Fin 1) => if x.val ∈ D then ω x else σ x) := by
  rw [IntegrationTCVF.Section3.DegreeZero.rvGraph_form_eq] at hω hσ ⊢
  have hd := isRVSet_precomp (M := M₀) (S := S) (Sum.inl : Fin n → Fin n ⊕ Fin 1) hD
  have hh : isRVSet M₀ S
      ({w : Fin n ⊕ Fin 1 → RV0 O |
        w ∘ Sum.inl ∈ D ∧ ∃ hu : w ∘ Sum.inl ∈ U, w (.inr 0) = ω ⟨_, hu⟩} ∪
       {w | w ∘ Sum.inl ∉ D ∧ ∃ hu : w ∘ Sum.inl ∈ U, w (.inr 0) = σ ⟨_, hu⟩}) :=
    (isRVSet_inter hd hω).union (isRVSet_inter (isRVSet_compl hd) hσ)
  change isRVSet M₀ S {w : Fin n ⊕ Fin 1 → RV0 O |
    ∃ hu : w ∘ Sum.inl ∈ U,
      w (.inr 0) = if w ∘ Sum.inl ∈ D then ω ⟨_, hu⟩ else σ ⟨_, hu⟩}
  convert hh using 1
  ext w
  by_cases h : w ∘ Sum.inl ∈ D <;> simp [h]

/-- Isomorphic signed value-group RV objects admit isomorphic representatives with RV forms.
The source form is lifted first. Off the two exceptional sets the Jacobian determines the target
form, and on their union any lift of the target form satisfies the unsigned identity. -/
theorem MuGammaRVObject.exists_isomorphic_toGamma_eq {S : SortedSubstructure M₀}
    (laws : OrdinaryRVProjectionLaws M₀) (sat : RVCountableSaturation S)
    (tsmooth : TorsorGenericSmoothness O M₀) (T : RVValueSection O)
    (separate : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)), isRVSet M₀ S D →
      SeparatedSets (fun _ => True) (fun _ => True)
        {w : (I → O.ValueGroupˣ) × (I → Residue O) |
          (fun i => T.join (w.1 i) (w.2 i)) ∈ D})
    {F : OrderedFieldTerms L} (hF : InterpretsOrderedFieldTerms (A := K) F)
    (Gin : IntegrationTCVF.Section4.GammaLiftInputs S)
    {k : ℕ} (U V : MuGammaRVObject M₀ S k) (h : U.Isomorphic V) :
    ∃ U' V' : MuRVObject M₀ S k,
      MuRVObject.toGamma U' = U ∧ MuRVObject.toGamma V' = V ∧ U'.Isomorphic V' := by
  classical
  obtain ⟨U₀, rfl⟩ := IntegrationTCVF.Section4.MuGammaRVObject.exists_toGamma_eq Gin U
  obtain ⟨V₀, rfl⟩ := IntegrationTCVF.Section4.MuGammaRVObject.exists_toGamma_eq Gin V
  obtain ⟨f⟩ := h
  let e : U₀.carrier ≃ V₀.carrier := f.toEquiv
  let C := rvCorrespondence U₀.toRVObject V₀.toRVObject e
  have detUnique (x : U₀.carrier)
      (h : IsLocalBijectionAt C (U₀.label x) (V₀.label (e x))) {p q : RV0 O}
      (hp : IntegrationTCVF.Section4.NormalizedRVDet C (U₀.label x) (V₀.label (e x)) p)
      (hq : IntegrationTCVF.Section4.NormalizedRVDet C (U₀.label x) (V₀.label (e x)) q) :
      p = q := by
    obtain ⟨A, B, f, -, oA, oB, huA, hvB, hf, -, -, hfc, -, hg⟩ := h
    obtain ⟨D, hD, rfl⟩ := hp
    obtain ⟨D', hD', rfl⟩ := hq
    have hc : (U₀.label x, V₀.label (e x)) ∈ C := ⟨x, rfl⟩
    have hs (i j : Fin k) (d : Residue O) :=
      IntegrationTCVF.Section4.normalizedRVSlope_iff_of_local (U₀.nonzero x) (V₀.nonzero (e x))
        hc ⟨A, B, oA, oB, huA, hvB, hf, hg⟩ (hfc.continuousAt (oA.mem_nhds huA)) i j d
    have hEq : D = D' :=
      Matrix.ext fun i j => ((hs i j _).mp (hD i j)).unique ((hs i j _).mp (hD' i j))
    rw [hEq]
  obtain ⟨B, hB, hBk, hgen⟩ := f.generic
  obtain ⟨N, hN, hNk, hloc⟩ :=
    rvCorrespondence_isLocalBijectionAt laws sat tsmooth T separate U₀.toRVObject V₀.toRVObject
      e f.definable
  let G : Set (Fin U₀.arity → RV0 O) := (B ∪ N)ᶜ
  have hG : isRVSet M₀ S G := isRVSet_compl (hB.union hN)
  let A (t : Fin U₀.arity → RV0 O) (p : RV0 O) :=
    ∃ x : U₀.carrier, x.val = t ∧
      IntegrationTCVF.Section4.NormalizedRVDet C (U₀.label x) (V₀.label (e x)) p
  have hA : isRVSet M₀ S
      {w : Fin U₀.arity ⊕ Unit → RV0 O | A (w ∘ Sum.inl) (w (.inr ()))} :=
    IntegrationTCVF.Section4.isRVSet_on_equiv_label_comp U₀.toRVObject V₀.toRVObject
      e f.definable
      (IntegrationTCVF.Section4.isRVSet_normalizedRVDet
        (isRVSet_rvCorrespondence U₀.toRVObject V₀.toRVObject e f.definable) hF)
  have hAt (x : U₀.carrier) (p : RV0 O) :
      A x.val p ↔
        IntegrationTCVF.Section4.NormalizedRVDet C (U₀.label x) (V₀.label (e x)) p :=
    ⟨fun ⟨y, hy, hp⟩ => (Subtype.ext hy : y = x) ▸ hp, fun hp => ⟨x, rfl, hp⟩⟩
  have hJac (x : U₀.carrier) (hx : x.val ∈ G) :
      ∃ J : Residue O, HasNormalizedJacobian O C (U₀.label x) (V₀.label (e x)) J ∧
        (signedLabel O hO.out (U₀.form x) : WithZero (SignedValueGroup O)) =
          signedLabel O hO.out (V₀.form (e x)) *
            signedValue O hO.out (rvJacobian O (U₀.label x) (V₀.label (e x)) J) ∧
        J ≠ 0 ∧ ∀ p, A x.val p ↔ p = residueRV O J := by
    obtain ⟨J, hJ, hσ⟩ := hgen x fun h => hx (Or.inl h)
    change HasNormalizedJacobian O C (U₀.label x) (V₀.label (e x)) J at hJ
    have hJnz : J ≠ 0 := by
      intro he
      have h := hσ
      change (signedLabel O hO.out (U₀.form x) : WithZero (SignedValueGroup O)) =
        signedLabel O hO.out (V₀.form (e x)) *
          signedValue O hO.out (rvJacobian O (U₀.label x) (V₀.label (e x)) J) at h
      have hzero : rvJacobian O (U₀.label x) (V₀.label (e x)) J = 0 := by
        rw [he, rvJacobian, residueRV_zero]
        exact mul_zero ((∏ i, U₀.label x i)⁻¹ * (∏ i, V₀.label (e x) i) : RV0 O)
      rw [hzero, map_zero, mul_zero] at h
      exact WithZero.coe_ne_zero h
    have hxloc := hloc x fun h => hx (Or.inr h)
    have hxc : (U₀.label x, V₀.label (e x)) ∈ C := ⟨x, rfl⟩
    have hp :=
      (IntegrationTCVF.Section4.normalizedRVDet_iff_of_localBijection
        (U₀.nonzero x) (V₀.nonzero (e x)) hxc hxloc J).mpr hJ
    refine ⟨J, hJ, hσ, hJnz, fun p => ⟨fun h => ?_, fun h => ?_⟩⟩
    · exact detUnique x hxloc ((hAt x p).mp h) hp
    · exact (hAt x p).mpr (h.symm ▸ hp)
  obtain ⟨θ, hθ, hθd, hθp⟩ := IntegrationTCVF.Section4.exists_normalizedScale
    U₀.definable hG hA (fun t ht => by
      obtain ⟨J, _, _, _, hJ⟩ := hJac ⟨t, ht.1⟩ ht.2
      exact ⟨residueRV O J, (hJ _).mpr rfl, fun p => (hJ p).mp⟩)
    (fun t ht p hp => by
      obtain ⟨J, _, _, hJnz, hJ⟩ := hJac ⟨t, ht.1⟩ ht.2
      rw [(hJ p).mp hp]
      exact unsignedValue_residueRV_of_ne_zero O hJnz)
  let α (x : U₀.carrier) := ∏ i, U₀.label x i
  let β (x : U₀.carrier) := ∏ i, V₀.label (e x) i
  have ha (x) : α x ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => U₀.nonzero x i
  have hb (x) : β x ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => V₀.nonzero (e x) i
  have ht (x) : θ x ≠ 0 := fun he => by
    have h := hθ x
    rw [he, map_zero] at h
    exact zero_ne_one h
  let σ (x : U₀.carrier) := ((U₀.form x * α x) / β x) / θ x
  let τ (x : U₀.carrier) := V₀.form (e x)
  let ω (x : U₀.carrier) := if x.val ∈ G then σ x else τ x
  let φ (y : V₀.carrier) := ω (e.symm y)
  have hσ : SortedDefinableOver M₀ S.carrier
      (rvGraph (X := CanonicalSort O) fun x (_ : Fin 1) => σ x) := by
    let z (y : V₀.carrier) : (univ : Set (Fin k → RV0 O)) := ⟨V₀.label y, mem_univ _⟩
    exact IntegrationTCVF.Section4.isRVGraph_rescale U₀.label (fun x => V₀.label (e x))
      U₀.form θ U₀.graph (definable_rvGraph_comp e z f.definable V₀.graph) U₀.form_graph hθd
  have hτ : SortedDefinableOver M₀ S.carrier
      (rvGraph (X := CanonicalSort O) fun x (_ : Fin 1) => τ x) := by
    let z (y : V₀.carrier) : (univ : Set (Fin 1 → RV0 O)) :=
      ⟨fun _ => V₀.form y, mem_univ _⟩
    exact definable_rvGraph_comp e z f.definable V₀.form_graph
  have hφ : SortedDefinableOver M₀ S.carrier
      (rvGraph (X := CanonicalSort O) fun y (_ : Fin 1) => φ y) := by
    let z (x : U₀.carrier) : (univ : Set (Fin 1 → RV0 O)) := ⟨fun _ => ω x, mem_univ _⟩
    exact definable_rvGraph_comp e.symm z (definable_rvGraph_inverse e f.definable)
      (IntegrationTCVF.Section4.definable_piecewise_rvForm hG σ τ hσ hτ)
  have hφe (x) : φ (e x) = ω x := by
    change ω (e.symm (e x)) = _
    rw [e.symm_apply_apply]
  have hωnz (x) : ω x ≠ 0 := by
    by_cases hx : x.val ∈ G
    · rw [show ω x = σ x from ite_eq_left hx]
      exact rv_div_ne_zero (rv_div_ne_zero (mul_ne_zero (U₀.form_ne_zero x) (ha x)) (hb x))
        (ht x)
    · rw [show ω x = τ x from ite_eq_right hx]
      exact V₀.form_ne_zero _
  have hφnz (y) : φ y ≠ 0 := hωnz (e.symm y)
  have hform (x : U₀.carrier) (hx : x.val ∈ G) :
      ∃ J : Residue O, HasNormalizedJacobian O C (U₀.label x) (V₀.label (e x)) J ∧
        U₀.form x = φ (e x) * rvJacobian O (U₀.label x) (V₀.label (e x)) J ∧
        signedValue O hO.out (rvJacobian O (U₀.label x) (V₀.label (e x)) J) ≠ 0 ∧
        (signedLabel O hO.out (U₀.form x) : WithZero (SignedValueGroup O)) =
          signedLabel O hO.out (V₀.form (e x)) *
            signedValue O hO.out (rvJacobian O (U₀.label x) (V₀.label (e x)) J) := by
    obtain ⟨J, hJ, hσ, hJnz, hJθ⟩ := hJac x hx
    refine ⟨J, hJ, ?_, ?_, hσ⟩
    · rw [hφe, show ω x = σ x from ite_eq_left hx]
      have hθeq := (hJθ _).mp (hθp x hx)
      rw [rvJacobian, ← hθeq]
      exact (IntegrationTCVF.Section4.rvRescale_cancel (U₀.form x) _ _
        (θ x) (ha x) (hb x) (ht x)).symm
    · intro hz
      exact WithZero.coe_ne_zero (by simpa only [hz, mul_zero] using hσ)
  have hlabel (y) : signedLabel O hO.out (φ y) = signedLabel O hO.out (V₀.form y) := by
    obtain ⟨x, rfl⟩ := e.surjective y
    by_cases hx : x.val ∈ G
    · obtain ⟨J, _, hEq, hJnz, hσ⟩ := hform x hx
      apply WithZero.coe_inj.mp
      apply mul_right_cancel₀ hJnz
      rw [signedLabel_coe O hO.out (hφnz (e x)), ← map_mul, ← hEq,
        ← signedLabel_coe O hO.out (U₀.form_ne_zero x), hσ]
    · rw [hφe, show ω x = τ x from ite_eq_right hx]
  let V' : MuRVObject M₀ S k := ⟨V₀.toRVObject, φ, hφnz, hφ⟩
  refine ⟨U₀, V', rfl, ?_, ⟨⟨e, f.definable, ?_, ?_⟩⟩⟩
  · change MuGammaRVObject.mk V₀.toRVObject (fun y => signedLabel O hO.out (φ y)) _ =
      MuGammaRVObject.mk V₀.toRVObject (fun y => signedLabel O hO.out (V₀.form y)) _
    congr 1
    exact funext hlabel
  · refine ⟨B ∪ N, hB.union hN, rvDimLT_union laws hB hN hBk hNk, fun x hx => ?_⟩
    obtain ⟨J, hJ, hω, _, _⟩ := hform x hx
    exact ⟨J, hJ, hω⟩
  · intro x
    change unsignedValue O (U₀.form x) = unsignedValue O (φ (e x)) *
      absGammaJacobian O (U₀.label x) (V₀.label (e x))
    rw [← signedLabel_snd (U₀.form_ne_zero x), ← signedLabel_snd (hφnz _), hlabel]
    exact f.everywhere x

end IntegrationTCVF.Section4
