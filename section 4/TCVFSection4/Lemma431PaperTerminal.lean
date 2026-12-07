module

public import TCVFSection4.Lemma431PaperMatched

import all TCVFSection4.SimultaneousSpecial

/-!
# Terminal labels of the matched discs in Lemma 4.31

A sufficiently small disc about a terminal zero seed is a union of fibres of
the terminal pseudo label map. Its complement retains whole terminal RV-polydiscs.
-/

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
local notation:max "Pt" r:arg => (Fin 1 → K) × (Fin r → RV0 O)

/-- Lemma 4.31. Each terminal pseudo label determines its initial polydisc label. -/
private theorem UnaryPseudoSequence.refinesLabel {S : SortedSubstructure M₀}
    {r q : ℕ} {A : Set (Pt r)} {f : Pt r → Pt q} (s : UnaryPseudoSequence S A f)
    {x y : Pt r} (hx : x ∈ A) (hy : y ∈ A)
    (he : polydiscRVMap O (f x) = polydiscRVMap O (f y)) :
    polydiscRVMap O x = polydiscRVMap O y := by
  induction s with
  | nil => exact he
  | reg _ ih =>
    exact Section4.unaryRegularize_label_iff.mp
      (ih (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) he)
  | step T hT _ _ ih =>
    exact Section4.unaryPseudoLift_rv_refines hT hx hy
      (ih (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) he)

/-- Lemma 4.31. A disc centred at zero is determined by its tag and a value bound. -/
private theorem unaryDisc_zero_label {_S : SortedSubstructure M₀}
    {r : ℕ} {p x y : Pt r} (hp : p.1 0 = 0) {ρ : O.ValueGroup}
    (he : polydiscRVMap O x = polydiscRVMap O y) (hx : x ∈ unaryDiscAt p ρ) :
    y ∈ unaryDiscAt p ρ := by
  obtain ⟨ht, hρ⟩ := Section4.unaryDiscAt_mem.mp hx
  have hv := congrArg (unsignedValue O) (Section4.unary_label_vf he)
  rw [unsignedValue_rv, unsignedValue_rv] at hv
  refine Section4.unaryDiscAt_mem.mpr ⟨(Section4.unary_label_tags he).symm.trans ht, ?_⟩
  simpa only [hp, sub_zero, ← hv] using hρ

open Classical in
/-- Lemma 4.31. A matched disc stays saturated for the terminal pseudo labels if its radius
is bounded by the nonzero leading values along the centre's successive images. -/
private theorem UnaryPseudoSequence.saturatesSeedDisc {S : SortedSubstructure M₀}
    {r q : ℕ} {A : Set (Pt r)} {f : Pt r → Pt q} (s : UnaryPseudoSequence S A f)
    {ρ : O.ValueGroup} (hρ : ρ ≠ 0) {p x y : Pt r} (hp : p ∈ A)
    (hx : x ∈ A) (hy : y ∈ A) (hsub : unaryDiscAt p ρ ⊆ A)
    (hz : (f p).1 0 = 0)
    (hguard : ∀ a ∈ s.prefixFields p, a ≠ 0 → ρ ≤ O.valuation a)
    (he : polydiscRVMap O (f x) = polydiscRVMap O (f y)) (hcap : x ∈ unaryDiscAt p ρ) :
    y ∈ unaryDiscAt p ρ := by
  induction s with
  | nil => exact Section4.unaryDisc_zero_label (_S := S) hz he hcap
  | reg tail ih =>
    by_cases h0 : p.1 0 = 0
    · exact Section4.unaryDisc_zero_label (_S := S) h0
        (Section4.UnaryPseudoSequence.refinesLabel (.reg tail) hx hy he) hcap
    have hb := hguard _ (Section4.UnaryPseudoSequence.mem_prefixFields (.reg tail) p) h0
    have hg a (ha : a ∈ tail.prefixFields (Section4.regularize O p)) :=
      hguard a (by simpa only [UnaryPseudoSequence.prefixFields, Finset.mem_insert]
        using Or.inr ha)
    have hi := Section4.unaryRegularize_disc (p := p) hρ hb
    obtain ⟨z, hzc, hzy⟩ := hi.symm ▸ ih (mem_image_of_mem _ hp) (mem_image_of_mem _ hx)
      (mem_image_of_mem _ hy) (hi ▸ image_mono hsub) hz hg he
      (hi ▸ mem_image_of_mem _ hcap)
    exact Section4.regularize_injective hzy ▸ hzc
  | step T hT hdef tail ih =>
    by_cases h0 : p.1 0 = 0
    · exact Section4.unaryDisc_zero_label (_S := S) h0
        (Section4.UnaryPseudoSequence.refinesLabel (.step T hT hdef tail) hx hy he) hcap
    have hb := hguard _ (Section4.UnaryPseudoSequence.mem_prefixFields (.step T hT hdef tail) p) h0
    have hg a (ha : a ∈ tail.prefixFields (T.lift p)) :=
      hguard a (by simpa only [UnaryPseudoSequence.prefixFields, Finset.mem_insert]
        using Or.inr ha)
    by_cases h1 : (T.lift p).1 0 = 0
    · have hnext := Section4.UnaryPseudoSequence.refinesLabel tail
        (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) he
      have hold := Section4.unaryPseudoLift_rv_refines hT hx hy hnext
      have hxp := (Section4.unaryDiscAt_label h0 hb).mp hcap
      have hyp := hold.symm.trans hxp.1
      have hrad : O.valuation (p.1 0) ≠ 0 := (map_ne_zero _).mpr h0
      have translate (w : Pt _) (hw : polydiscRVMap O w = polydiscRVMap O p) :
          (T.lift w).1 0 = w.1 0 - p.1 0 := by
        have hmem := (Section4.unaryDiscAt_label h0 (le_refl _)).mpr
          ⟨hw, (rv_eq_rv_iff_valuation O h0).mp (Section4.unary_label_vf hw)⟩
        simpa only [h1, zero_add] using
          (Section4.unaryPseudoLift_guard hT hrad (le_refl _) w hmem).2
      have hv := congrArg (unsignedValue O) (Section4.unary_label_vf hnext)
      rw [unsignedValue_rv, unsignedValue_rv, translate _ hxp.1, translate _ hyp] at hv
      exact (Section4.unaryDiscAt_label h0 hb).mpr ⟨hyp, hv ▸ hxp.2⟩
    · have hi := Section4.unaryPseudoLift_disc hT hρ hb
        (hg _ (Section4.UnaryPseudoSequence.mem_prefixFields tail _) h1)
      obtain ⟨z, hzc, hzy⟩ := hi.symm ▸ ih (mem_image_of_mem _ hp) (mem_image_of_mem _ hx)
        (mem_image_of_mem _ hy) (hi ▸ image_mono hsub) hz hg he
        (hi ▸ mem_image_of_mem _ hcap)
      exact Section4.Centripetal.lift_injOn T hT (hsub hzc) hy hzy ▸ hzc

/-- Lemma 4.31. Deleting the guarded matched discs from the domain leaves a union of
whole RV-polydiscs in the terminal pseudo image. -/
private theorem UnaryPseudoSequence.complement_pullback {S : SortedSubstructure M₀}
    {r q : ℕ} {A : Set (Pt r)} {f : Pt r → Pt q} (s : UnaryPseudoSequence S A f)
    {ι : Type u} (C : UnaryCapFamily (S := S) A ι)
    (hfull : rvHull O (f '' A) = f '' A)
    (hCaps : ∀ i, Subtype.val '' {x : A | C.key x = some i} =
      unaryDiscAt (C.seed i).val (O.valuation (C.radiusPoint i)))
    (hz : ∀ i, (f (C.seed i).val).1 0 = 0)
    (hguard : ∀ i a, a ∈ s.prefixFields (C.seed i).val → a ≠ 0 →
      O.valuation (C.radiusPoint i) ≤ O.valuation a) :
    let D := Subtype.val '' {x : A | C.key x = none}
    rvHull O (f '' D) = f '' D := by
  dsimp only
  refine subset_antisymm ?_ (subset_rvHull _ _)
  rintro w ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, he⟩
  obtain ⟨y, hy, rfl⟩ : w ∈ f '' A :=
    hfull ▸ ⟨f x.val, mem_image_of_mem f x.property, he⟩
  have hk : C.key ⟨y, hy⟩ = none := by
    cases h : C.key ⟨y, hy⟩ with
    | none => rfl
    | some i =>
      have hsub : unaryDiscAt (C.seed i).val (O.valuation (C.radiusPoint i)) ⊆ A := by
        rw [← hCaps i]
        rintro _ ⟨z, _, rfl⟩
        exact z.property
      have hyc := hCaps i ▸ mem_image_of_mem (fun z : A => z.val) h
      have hxc := Section4.UnaryPseudoSequence.saturatesSeedDisc s
        ((map_ne_zero _).mpr (C.radius_ne i)) (C.seed i).property hy x.property hsub
        (hz i) (hguard i) he.symm hyc
      obtain ⟨z, hzc, hez⟩ := (hCaps i).symm ▸ hxc
      have hzx : z = x := Subtype.ext hez
      change C.key x = none at hx
      have hkx : C.key x = some i := hzx ▸ hzc
      exact (Option.some_ne_none i (hkx.symm.trans hx)).elim
  exact ⟨y, ⟨⟨y, hy⟩, hk, rfl⟩, rfl⟩

end IntegrationTCVF.Section4
