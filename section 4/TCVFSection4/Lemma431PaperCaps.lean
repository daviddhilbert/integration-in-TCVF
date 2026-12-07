module

public import TCVFSection4.PaperSpecialPrepared
import all TCVFSection4.SimultaneousSpecial

/-!
# Lemma 4.31 · Descending unary cap chains

A proper unary chain follows the labels of a pseudo chain on the live discs and keeps
each collapsed disc in a separate label. Its mask records which discs have collapsed.
-/

noncomputable section

namespace IntegrationTCVF.Section4

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3 FirstOrder
  FirstOrder.Language Set Filter Topology

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O} {r q : ℕ}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation:max "Pair₁" r:arg => (Fin 1 → K) × (Fin r → RV0 O)
local notation:max "Mask₁" r:arg => Pair₁ r → Finset (Fin 1)

attribute [local instance] Preorder.topology

open Classical in
/-- The proper unary step descends if its locus consists of live points. -/
private theorem unaryProperLift_descends {S : SortedSubstructure M₀}
    {p : Pair₁ r} {e : K} {A : Set (Pair₁ r)} (hp : p ∈ A)
    (hpS : p.1 0 ∈ S.carrier .vf) (htS : ∀ i, p.2 i ∈ S.carrier .rv)
    (heS : e ∈ S.carrier .vf) (he0 : e ≠ 0) (he : O.valuation e ≤ 1)
    (hA : IsProperInvariant O A) (hdb : IsDoublyBoundedVF O (Prod.fst '' A))
    (hpb : rvHull O A = A) {J : Mask₁ r} {J' : Mask₁ ((1 + r) + 1)}
    (hlive : ∀ x ∈ A, polydiscRVMap O x = polydiscRVMap O p → 0 ∈ J x)
    (hmask : ∀ x ∈ A, J' (unaryProperLift p e x) =
      if unaryCap p e x then (J x).erase 0 else J x) :
    IsDescendingSpecialOfLength S .proper
      (fun {_} T B => Section4.Centripetal.FocusContinuousOn T B)
      1 A J (unaryProperLift p e) J' := by
  classical
  let J₀ (x : Pair₁ (1 + r)) := J (x.1, fun i => x.2 (Fin.natAdd 1 i))
  have hJ₀ (x : Pair₁ r) : J₀ (Section4.regularize O x) = J x :=
    congrArg J (Prod.ext rfl (funext fun i => Fin.append_right _ _ i))
  have hreg : ∀ x ∈ Section4.regularize O '' A,
      x.2 (Fin.castAdd r 0) = rv O (x.1 0) := by
    rintro _ ⟨x, _, rfl⟩
    exact Fin.append_left (rv O ∘ x.1) x.2 0
  have hnz := unary_nonzero_of_doublyBounded hdb hp
  have hT := unaryProperStep_valid (mem_image_of_mem _ hp) hnz he0 he
    (Section4.IsProperInvariant.regularize hA hdb)
    (show IsDoublyBoundedVF O (Prod.fst '' (Section4.regularize O '' A)) by rwa [image_image])
    (Section4.rvHull_regularize hpb) hreg
  have hdef := unaryProperStep_definable (lead := Fin.castAdd r 0)
    (p := Section4.regularize O p) hpS (unary_regularize_base hpS htS) heS
  have hfirst : IsDescendingSpecialOfLength S .proper
      (fun {_} T B => Section4.Centripetal.FocusContinuousOn T B)
      0 A J (Section4.regularize O) J₀ :=
    .regularize A ⟨hA, hdb, hA.doublyBounded⟩ (fun x _ => hJ₀ x)
  refine .comp hfirst (.centripetal _ _ hT hdef (Section4.Centripetal.Valid.domain _ hT)
      (fun _ => continuousOn_const) ⟨?_, fun _ _ _ _ _ _ _ => rfl⟩ ?_)
  · rintro _ ⟨x, hx, rfl⟩ h
    rw [hJ₀]
    exact hlive x hx (unaryRegularize_label_iff.mp h)
  · rintro _ ⟨x, hx, rfl⟩
    rw [hJ₀, unaryProperLift_collapsed_iff hnz he0 he]
    exact hmask x hx

open Classical in
/-- A finite family of active polydiscs can be processed with a separate aperture at each one. -/
private theorem paperFreezesCaps_run {F : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀} {A : Set (Pair₁ r)} {g₀ : Pair₁ r → Pair₁ q}
    {ℓ : ℕ} {startMask : Mask₁ r} {J : Mask₁ q}
    (hg₀ : IsDescendingSpecialOfLength S .proper
      (fun {_} T B => Section4.Centripetal.FocusContinuousOn T B) ℓ A startMask g₀ J)
    (hAi : IsProperInvariant O (g₀ '' A))
    (hAdb : IsDoublyBoundedVF O (Prod.fst '' (g₀ '' A))) (hApb : rvHull O (g₀ '' A) = g₀ '' A)
    {D C : Type*} (p : A → D) (v : A → K) (key : A → C) (frozen : Set C)
    (h : FreezesCaps p (fun x : A => polydiscRVMap O (g₀ x.val)) key frozen)
    (hv : ∀ x : A, key x ∉ frozen → (g₀ x.val).1 0 = v x)
    (hJ : ∀ x : A, 0 ∈ J (g₀ x.val) ↔ key x ∉ frozen)
    (U : Finset D) (seed : D → A) (aperture : D → K) (focus : D → K)
    (hseed : ∀ a ∈ U, p (seed a) = a ∧ v (seed a) = focus a ∧
      key (seed a) ∉ frozen ∧ focus a ≠ 0)
    (hinj : Set.InjOn (key ∘ seed) (↑U : Set D))
    (ha : ∀ a ∈ U, aperture a ∈ S.carrier .vf ∧ aperture a ≠ 0 ∧ O.valuation (aperture a) ≤ 1)
    (hcap : ∀ a ∈ U, ∀ x : A, key x ∉ frozen →
      (key x = key (seed a) ↔ p x = a ∧
        O.valuation (v x - focus a) < O.valuation (focus a * aperture a)))
    (Base : Set A) (hBase : ∀ a ∈ U, seed a ∈ Base)
    (hb : ∀ x ∈ Base, (g₀ x.val).1 0 ∈ S.carrier .vf ∧
      ∀ i, (g₀ x.val).2 i ∈ S.carrier .rv) :
    ∃ (t m : ℕ) (g : Pair₁ r → Pair₁ t) (J' : Mask₁ t),
      IsDescendingSpecialOfLength S .proper
        (fun {_} T B => Section4.Centripetal.FocusContinuousOn T B) m A startMask g J' ∧
      IsProperInvariant O (g '' A) ∧
      IsDoublyBoundedVF O (Prod.fst '' (g '' A)) ∧ rvHull O (g '' A) = g '' A ∧
      FreezesCaps (fun x => (p x, if p x ∈ U then rv O (v x - focus (p x)) else 0))
        (fun x : A => polydiscRVMap O (g x.val)) key (frozen ∪ (key ∘ seed) '' (↑U : Set D)) ∧
      (∀ x : A, key x ∉ frozen ∪ (key ∘ seed) '' (↑U : Set D) →
        (g x.val).1 0 = v x - (if p x ∈ U then focus (p x) else 0)) ∧
      (∀ x : A, 0 ∈ J' (g x.val) ↔ key x ∉ frozen ∪ (key ∘ seed) '' (↑U : Set D)) ∧
      ∀ x ∈ Base, (g x.val).1 0 ∈ S.carrier .vf ∧ ∀ i, (g x.val).2 i ∈ S.carrier .rv := by
  have hF := I.section2.terms
  let fz (L : Finset D) : Set C := frozen ∪ (key ∘ seed) '' (↑L : Set D)
  let tag (L : Finset D) (x : A) : D × RV0 O :=
    (p x, if p x ∈ L then rv O (v x - focus (p x)) else 0)
  induction U using Finset.induction_on with
  | empty =>
    refine ⟨q, ℓ, g₀, J, hg₀, hAi, hAdb, hApb, ?_, ?_, ?_, hb⟩
    · intro x y
      simpa using h x y
    · intro x hx
      simpa using hv x (fun h => hx (Or.inl h))
    · simpa using hJ
  | @insert a L haL ih =>
    have haU := Finset.mem_insert_self a L
    have hLU : L ⊆ insert a L := Finset.subset_insert _ _
    obtain ⟨t, m, g, Jg, hg, hgi, hgd, hgp, hfreeze, hfield, hmg, hgbase⟩ := ih
      (fun b hb => hseed b (hLU hb)) (hinj.mono (Finset.coe_subset.mpr hLU))
      (fun b hb => ha b (hLU hb)) (fun b hb => hcap b (hLU hb)) (fun b hb => hBase b (hLU hb))
    change FreezesCaps (tag L) _ key (fz L) at hfreeze
    change ∀ x, key x ∉ fz L → (g x.val).1 0 = _ at hfield
    obtain ⟨hseedp, hseedv, hseedf, hfocus⟩ := hseed a haU
    let c := key (seed a)
    have hc : c ∉ fz L := by
      rintro (h | ⟨b, hbL, hb⟩)
      · exact hseedf h
      · have hba := hinj (hLU hbL) haU hb
        exact haL (hba ▸ hbL)
    let z := g (seed a).val
    have hz : z.1 0 = focus a := by
      simp only [z, hfield (seed a) hc, hseedp, hseedv, ite_eq_right haL, sub_zero]
    have hz0 : z.1 0 ≠ 0 := hz.symm ▸ hfocus
    have hzf : fz (insert a L) = insert c (fz L) := by
      simp [fz, c, union_insert]
    obtain ⟨heS, he0, he⟩ := ha a haU
    obtain ⟨hzS, hzt⟩ := hgbase (seed a) (hBase a haU)
    let T := unaryProperLift z (aperture a)
    have hactive (x : A) : polydiscRVMap O (g x.val) = polydiscRVMap O z ↔
        key x ∉ fz L ∧ tag L x = tag L (seed a) := by
      change polydiscRVMap O (g x.val) = polydiscRVMap O (g (seed a).val) ↔ _
      rw [hfreeze]
      grind only
    have htag (x : A) : tag L x = tag L (seed a) ↔ p x = a := by
      rw [Prod.ext_iff]
      change (p x = p (seed a) ∧ _) ↔ _
      rw [hseedp]
      exact ⟨And.left, fun hp => ⟨hp, by simp [tag, hp, hseedp, haL]⟩⟩
    have same (x : A) (hx : key x ∉ fz L) (hp : p x = a) :
        (g x.val).1 0 = v x := by rw [hfield x hx, hp, ite_eq_right haL, sub_zero]
    have hcapa (x : A) : key x = c ↔ unaryCap z (aperture a) (g x.val) := by
      constructor
      · intro hkc
        have hx : key x ∉ fz L := fun hf => hc (hkc ▸ hf)
        obtain ⟨hp, hv⟩ := (hcap a haU x (fun hf => hx (Or.inl hf))).1 hkc
        exact ⟨unary_label_tags ((hactive x).2 ⟨hx, (htag x).2 hp⟩),
          by rwa [same x hx hp, hz]⟩
      · intro hmem
        obtain ⟨hx, htagx⟩ := (hactive x).1 (unaryCap_label hz0 he hmem)
        have hp := (htag x).1 htagx
        exact (hcap a haU x (fun hf => hx (Or.inl hf))).2
          ⟨hp, by simpa only [same x hx hp, hz] using hmem.2⟩
    have hnew := freezesCaps_properLift (w := fun x : A => g x.val)
      (p' := tag (insert a L)) hz0 he0 he hc hfreeze hcapa hactive (fun x y hx hy => by
        rw [Prod.ext_iff, Prod.ext_iff, htag x]
        change (p x = p y ∧ _) ↔ (p x = p y ∧ _) ∧ _
        constructor
        · rintro ⟨hp, hrv⟩
          by_cases hpx : p x = a
          · have hpy := hp.symm.trans hpx
            refine ⟨⟨hp, by simp [tag, hpx, hpy, haL]⟩, fun _ => ?_⟩
            rw [same x hx hpx, same y hy hpy, hz]
            simpa [tag, hpx, hpy] using hrv
          · have hpy : p y ≠ a := fun h => hpx (hp.trans h)
            exact ⟨⟨hp, by simpa [tag, hpx, hpy] using hrv⟩, fun h => (hpx h).elim⟩
        · rintro ⟨⟨hp, ht⟩, hrv⟩
          refine ⟨hp, ?_⟩
          by_cases hpx : p x = a
          · have hpy := hp.symm.trans hpx
            simpa [tag, hpx, hpy, same x hx hpx, same y hy hpy, hz] using hrv hpx
          · have hpy : p y ≠ a := fun h => hpx (hp.trans h)
            simpa [tag, hpx, hpy] using ht)
    obtain ⟨hT, hTpb, hTi, hTdb⟩ := unaryProperLift_properties I
      (mem_image_of_mem g (seed a).property) hzS hzt heS he0 he hgi hgd hgp
    have hTimg : (T ∘ g) '' A = T '' (g '' A) := image_comp _ _ _
    have hinjg := Section4.IsSpecialCovariantOfLength.injOn
      (Section4.IsDescendingSpecialOfLength.toOfLength hg)
    have hinjT := Section4.IsSpecialCovariant.injOn
      (Section4.IsContSpecialCovariant.toSpecial hT)
    have hinjTg : InjOn (T ∘ g) A := hinjT.comp hinjg (fun _ => mem_image_of_mem _)
    let J' (y : Pair₁ ((1 + t) + 1)) : Finset (Fin 1) :=
      if ∃ x : A, T (g x.val) = y ∧ key x ∉ fz (insert a L) then Finset.univ else ∅
    have hJ' (x : A) : 0 ∈ J' (T (g x.val)) ↔ key x ∉ fz (insert a L) := by
      have hex : (∃ y : A, T (g y.val) = T (g x.val) ∧ key y ∉ fz (insert a L)) ↔
          key x ∉ fz (insert a L) :=
        ⟨fun ⟨y, hy, hf⟩ => Subtype.ext (hinjTg y.property x.property hy) ▸ hf,
          fun hx => ⟨x, rfl, hx⟩⟩
      change (0 ∈ if ∃ y : A, T (g y.val) = T (g x.val) ∧ key y ∉ fz (insert a L)
        then Finset.univ else ∅) ↔ _
      rw [propext hex]
      by_cases h : key x ∉ fz (insert a L) <;> simp [h]
    have hd := unaryProperLift_descends (mem_image_of_mem g (seed a).property)
      hzS hzt heS he0 he hgi hgd hgp (J := Jg) (J' := J')
      (by rintro _ ⟨x, hx, rfl⟩ h
          exact (hmg ⟨x, hx⟩).2 ((hactive ⟨x, hx⟩).1 h).1)
      (by rintro _ ⟨x, hx, rfl⟩
          let x' : A := ⟨x, hx⟩
          ext i
          rw [Fin.eq_zero i, hJ' x', ← hcapa x', hzf]
          by_cases hk : key x' = c
          · simp [hk]
          · rw [ite_eq_right hk, Set.mem_insert_iff, not_or]
            exact (and_iff_right hk).trans (hmg x').symm)
    refine ⟨_, m + 1, T ∘ g, J', .comp hg hd, hTimg ▸ hTi, hTimg ▸ hTdb, hTimg ▸ hTpb,
      (show FreezesCaps (tag (insert a L)) _ key (fz (insert a L)) from hzf ▸ hnew),
      ?_, hJ', ?_⟩
    · intro x hx
      change key x ∉ fz (insert a L) at hx
      have hx' : key x ∉ fz L := fun h => hx (hzf.symm ▸ Or.inr h)
      have hxc : key x ≠ c := fun h => hx (hzf.symm ▸ Or.inl h)
      have hnc := fun h => hxc ((hcapa x).2 h)
      have houtside := unaryProperLift_outside hz0 he0 he hnc
      change (T (g x.val)).1 0 = _
      rw [houtside, hfield x hx', hz]
      have hs : polydiscRVMap O (g x.val) = polydiscRVMap O z ↔ p x = a :=
        (hactive x).trans (and_iff_right hx' |>.trans (htag x))
      by_cases hp : p x = a
      · simp [hp, haL, hs.2 hp]
      · have hn : polydiscRVMap O (g x.val) ≠ polydiscRVMap O z := fun h => hp (hs.1 h)
        simp [hp, hn]
    · exact fun x hx => unaryProperLift_base_mem hF hzS heS (hgbase x hx).1 (hgbase x hx).2

/-- The proper image simulates the live part of the pseudo image and records frozen caps. -/
private structure PaperUnaryCapStage {S : SortedSubstructure M₀} {r q p : ℕ}
    {A : Set (Pair₁ r)} {ι : Type u} (C : UnaryCapFamily (S := S) A ι)
    (startMask : Mask₁ r) (D : Set (Pair₁ q)) (v : A → Pair₁ q) (w : Pair₁ r → Pair₁ p)
    (length : ℕ) (mask : Mask₁ p) : Prop where
  pseudo_inj : Function.Injective v
  pseudo_range : range v = D
  descends : IsDescendingSpecialOfLength S .proper
    (fun {_} T B => Section4.Centripetal.FocusContinuousOn T B) length A startMask w mask
  live_mask : ∀ x, 0 ∈ mask (w x.val) ↔
    C.key x ∉ {k | ∃ i, k = some i ∧ (v (C.seed i)).1 0 = 0}
  proper_inv : IsProperInvariant O (w '' A)
  proper_bound : IsDoublyBoundedVF O (Prod.fst '' (w '' A))
  proper_pullback : rvHull O (w '' A) = w '' A
  base_seed : ∀ i, (w (C.seed i).val).1 0 ∈ S.carrier .vf ∧
    ∀ j, (w (C.seed i).val).2 j ∈ S.carrier .rv
  live_caps : ∀ i, (v (C.seed i)).1 0 ≠ 0 →
    v '' {x | C.key x = some i} = unaryDiscAt (v (C.seed i)) (O.valuation (C.radiusPoint i))
  frozen_caps : ∀ i, (v (C.seed i)).1 0 = 0 → ∀ x y,
    C.key x = some i → polydiscRVMap O (v x) = polydiscRVMap O (v y) → C.key y = some i
  labels : FreezesCaps (polydiscRVMap O ∘ v) (fun x => polydiscRVMap O (w x.val)) C.key
    {k | ∃ i, k = some i ∧ (v (C.seed i)).1 0 = 0}
  field : ∀ x, C.key x ∉ {k | ∃ i, k = some i ∧ (v (C.seed i)).1 0 = 0} →
    (w x.val).1 0 = (v x).1 0

/-- The initial proper pullback simulates the identity pseudo chain. -/
private theorem PaperUnaryCapStage.initial {S : SortedSubstructure M₀} {r : ℕ}
    {A : Set (Pair₁ r)} {ι : Type u} (C : UnaryCapFamily (S := S) A ι)
    (hA : IsProperInvariant O A) (hd : IsDoublyBoundedVF O (Prod.fst '' A))
    (hfull : rvHull O A = A)
    (hbase : ∀ i, (C.seed i).val.1 0 ∈ S.carrier .vf ∧
      ∀ j, (C.seed i).val.2 j ∈ S.carrier .rv)
    (hcaps : ∀ i, Subtype.val '' {x | C.key x = some i} =
      unaryDiscAt (C.seed i).val (O.valuation (C.radiusPoint i))) :
    PaperUnaryCapStage C (fun _ => Finset.univ) A Subtype.val id 0 (fun _ => Finset.univ) := by
  have hn (i : ι) := unary_nonzero_of_doublyBounded hd (C.seed i).property
  refine ⟨Subtype.val_injective, Subtype.range_val,
    .id A ⟨hA, hd, hA.doublyBounded⟩ (fun _ _ => rfl), by simp [hn],
    (image_id (s := A)).symm ▸ hA,
    (image_id (s := A)).symm ▸ hd, (image_id (s := A)).symm ▸ hfull, hbase, fun i _ => hcaps i,
    fun i hz => (hn i hz).elim, ?_, fun _ _ => rfl⟩
  simp [FreezesCaps, hn]

/-- Matched caps and terminal pseudo labels give matched proper labels. -/
private theorem PaperUnaryCapStage.match_terminal {S : SortedSubstructure M₀} {r s q q' p p' : ℕ}
    {A : Set (Pair₁ r)} {B : Set (Pair₁ s)} {ι : Type u}
    {C : UnaryCapFamily (S := S) A ι} {C' : UnaryCapFamily (S := S) B ι}
    {D : Set (Pair₁ q)} {D' : Set (Pair₁ q')} {v : A → Pair₁ q} {v' : B → Pair₁ q'}
    {w : Pair₁ r → Pair₁ p} {w' : Pair₁ s → Pair₁ p'}
    {JA : Mask₁ r} {JB : Mask₁ s} {m m' : ℕ} {Jw : Mask₁ p} {Jw' : Mask₁ p'}
    (H : PaperUnaryCapStage C JA D v w m Jw)
    (H' : PaperUnaryCapStage C' JB D' v' w' m' Jw') {f : A → B}
    (hz : ∀ i, (v (C.seed i)).1 0 = 0 ↔ (v' (C'.seed i)).1 0 = 0)
    (hk : ∀ x, C'.key (f x) = C.key x)
    (hp : ∀ x y, polydiscRVMap O (v x) = polydiscRVMap O (v y) ↔
      polydiscRVMap O (v' (f x)) = polydiscRVMap O (v' (f y))) :
    ∀ x y : A, polydiscRVMap O (w x.val) = polydiscRVMap O (w y.val) ↔
      polydiscRVMap O (w' (f x).val) = polydiscRVMap O (w' (f y).val) := by
  have he : {k | ∃ i, k = some i ∧ (v (C.seed i)).1 0 = 0} =
      {k | ∃ i, k = some i ∧ (v' (C'.seed i)).1 0 = 0} :=
    Set.ext fun _ => by simp only [Set.mem_ofPred_eq, hz]
  exact freezesCaps_pair (q' := fun y : B => polydiscRVMap O (w' y.val))
    (p' := polydiscRVMap O ∘ v') (f := f) H.labels (he.symm ▸ H'.labels) hk hp

/-- A live cap consists exactly of the points in its current tagged disc. -/
private theorem stageLiveIff {S : SortedSubstructure M₀} {r q p : ℕ}
    {A : Set (Pair₁ r)} {ι : Type u} {C : UnaryCapFamily (S := S) A ι}
    {J : Mask₁ r} {D : Set (Pair₁ q)} {v : A → Pair₁ q} {w : Pair₁ r → Pair₁ p}
    {m : ℕ} {Jw : Mask₁ p} (H : PaperUnaryCapStage C J D v w m Jw)
    {i : ι} (hi : (v (C.seed i)).1 0 ≠ 0)
    (hb : O.valuation (C.radiusPoint i) ≤ O.valuation ((v (C.seed i)).1 0)) (x : A) :
    C.key x = some i ↔ polydiscRVMap O (v x) = polydiscRVMap O (v (C.seed i)) ∧
      O.valuation ((v x).1 0 - (v (C.seed i)).1 0) < O.valuation (C.radiusPoint i) := by
  let y := v (C.seed i)
  let ρ := O.valuation (C.radiusPoint i)
  have he : C.key x = some i ↔ v x ∈ unaryDiscAt y ρ := by
    rw [← H.live_caps i hi]
    exact ⟨fun h => ⟨x, h, rfl⟩, fun ⟨z, hz, he⟩ => H.pseudo_inj he ▸ hz⟩
  exact he.trans (unaryDiscAt_label hi hb)

/-- Regularization of the pseudo image preserves the cap simulation. -/
private theorem PaperUnaryCapStage.regularize {S : SortedSubstructure M₀} {r q p : ℕ}
    {A : Set (Pair₁ r)} {ι : Type u} {C : UnaryCapFamily (S := S) A ι}
    {J : Mask₁ r} {D : Set (Pair₁ q)} {v : A → Pair₁ q} {w : Pair₁ r → Pair₁ p}
    {m : ℕ} {Jw : Mask₁ p} (H : PaperUnaryCapStage C J D v w m Jw)
    (hguard : ∀ i, (v (C.seed i)).1 0 ≠ 0 →
      O.valuation (C.radiusPoint i) ≤ O.valuation ((v (C.seed i)).1 0)) :
    PaperUnaryCapStage C J (regularize O '' D) (regularize O ∘ v) w m Jw := by
  refine ⟨regularize_injective.comp H.pseudo_inj, ?_, H.descends, H.live_mask,
    H.proper_inv, H.proper_bound, H.proper_pullback, H.base_seed, ?_, ?_, ?_, H.field⟩
  · rw [range_comp, H.pseudo_range]
  · intro i hi
    rw [image_comp, H.live_caps i hi]
    exact unaryRegularize_disc ((Valuation.ne_zero_iff _).2 (C.radius_ne i)) (hguard i hi)
  · intro i hi x y hx he
    exact H.frozen_caps i hi x y hx (unaryRegularize_label_iff.mp he)
  · intro x y
    have hr (z : Pair₁ q) : (IntegrationTCVF.Section4.regularize O z).1 0 = z.1 0 := rfl
    simpa only [Function.comp_apply, unaryRegularize_label_iff, hr] using H.labels x y

/-- A pseudo centripetal stage is simulated by proper lifts at its live polydiscs. -/
private theorem PaperUnaryCapStage.step {F : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀} {r q p : ℕ} {A : Set (Pair₁ r)} [Nonempty A]
    {ι : Type u} {C : UnaryCapFamily (S := S) A ι} {J : Mask₁ r} {D : Set (Pair₁ q)}
    {v : A → Pair₁ q} {w : Pair₁ r → Pair₁ p}
    {m : ℕ} {Jw : Mask₁ p} (H : PaperUnaryCapStage C J D v w m Jw)
    (hD : rvHull O D = D) {T : Centripetal O 0 q}
    (hT : T.Valid .pseudo D) (hfinite : T.locus.Finite)
    (hseed : ∀ x, (T.lift (v x)).1 0 = 0 → ∃ i, C.seed i = x)
    (hb : ∀ i, (v (C.seed i)).1 0 ≠ 0 →
      O.valuation (C.radiusPoint i) ≤ O.valuation ((v (C.seed i)).1 0))
    (hb' : ∀ i, (T.lift (v (C.seed i))).1 0 ≠ 0 →
      O.valuation (C.radiusPoint i) ≤ O.valuation ((T.lift (v (C.seed i))).1 0)) :
    ∃ (p' m' : ℕ) (w' : Pair₁ r → Pair₁ p') (J' : Mask₁ p'),
      PaperUnaryCapStage C J (T.lift '' D) (T.lift ∘ v) w' m' J' := by
  have hF := I.section2.terms
  classical
  let pol := polydiscRVMap O ∘ v
  let frozen := {k | ∃ i, k = some i ∧ (v (C.seed i)).1 0 = 0}
  let frozen' := {k | ∃ i, k = some i ∧ (T.lift (v (C.seed i))).1 0 = 0}
  let focus (a : (Fin 1 → RV0 O) × (Fin q → RV0 O)) := T.focus ((fun _ => 0), a.2)
  let U := hfinite.toFinset.filter (fun a => ∃ x, C.key x ∉ frozen ∧ pol x = a)
  have hDmem (x : A) : v x ∈ D := H.pseudo_range ▸ mem_range_self x
  have hfoc (z : Pair₁ q) : T.focus z = focus (polydiscRVMap O z) := by
    rw [← hT.focus_update z 0, unaryUpdate]
    rfl
  have coords (x : A) : (T.lift (v x)).1 0 =
      (v x).1 0 - (if T.InLocus (v x) then focus (pol x) else 0) := by
    simpa only [Fin.eq_zero T.coord, hfoc, pol, Function.comp_apply] using
      congrFun (congrArg Prod.fst (unaryPseudoLift_coordinates hT (v x))) 0
  have loc (x : A) : T.InLocus (v x) ↔ pol x ∈ T.locus := Iff.rfl
  have huz (a) : a ∈ U ↔ a ∈ T.locus ∧ ∃ x, C.key x ∉ frozen ∧ pol x = a := by
    simp only [U, Finset.mem_filter, Set.Finite.mem_toFinset]
  have hlive (x : A) (hx : C.key x ∉ frozen) : (v x).1 0 ≠ 0 := by
    intro hz
    obtain ⟨i, rfl⟩ := hseed x (unaryPseudoLift_zero hT (hDmem x) hz)
    exact hx ⟨i, C.seed_key i, hz⟩
  have hU (x : A) (hx : C.key x ∉ frozen) : pol x ∈ U ↔ T.InLocus (v x) :=
    (huz _).trans (and_iff_left ⟨x, hx, rfl⟩)
  have centered (z : Pair₁ q) (hl : T.InLocus z) (he : z.1 0 = T.focus z) :
      (T.lift z).1 0 = 0 :=
    (unaryPseudoLift_center_iff hT hl).2 (Fin.eq_zero T.coord ▸ he)
  have hex (a) (ha : a ∈ U) : ∃ i, pol (C.seed i) = a ∧
      (v (C.seed i)).1 0 = focus a ∧ C.key (C.seed i) ∉ frozen := by
    obtain ⟨haT, x, hx, hxa⟩ := (huz a).mp ha
    let z : Pair₁ q := ((fun _ => focus a), a.2)
    have hzx : polydiscRVMap O z = pol x := by
      have hl : T.InLocus (v x) := (loc x).2 (hxa.symm ▸ haT)
      have hrv := hT.focus_rv _ (hDmem x) hl
      rw [hfoc, show polydiscRVMap O (v x) = a from hxa, Fin.eq_zero T.coord] at hrv
      exact Prod.ext (unaryExt hrv) (congrArg Prod.snd hxa).symm
    have hz : z ∈ D := hD ▸ ⟨v x, hDmem x, hzx.symm⟩
    obtain ⟨y, hy⟩ : z ∈ range v := H.pseudo_range.symm ▸ hz
    have hya : pol y = a := (congrArg (polydiscRVMap O) hy).trans (hzx.trans hxa)
    have hyf : C.key y ∉ frozen := by
      rintro ⟨i, hi, hzi⟩
      exact hx ⟨i, H.frozen_caps i hzi y x hi (hya.trans hxa.symm), hzi⟩
    have hy0 := centered (v y) ((loc y).2 (hya.symm ▸ haT)) (by
      rw [hfoc, show polydiscRVMap O (v y) = a from hya, hy])
    obtain ⟨i, rfl⟩ := hseed y hy0
    exact ⟨i, hya, congrFun (congrArg Prod.fst hy) 0, hyf⟩
  let k (a : (Fin 1 → RV0 O) × (Fin q → RV0 O)) : A :=
    if h : a ∈ U then C.seed ((hex a h).choose) else Classical.choice inferInstance
  let rad (a) := if ha : a ∈ U then C.radiusPoint ((hex a ha).choose) else 0
  let ap (a) := rad a / focus a
  have hk (a) (ha : a ∈ U) : ∃ i, k a = C.seed i ∧ rad a = C.radiusPoint i ∧
      pol (k a) = a ∧ (v (k a)).1 0 = focus a ∧ C.key (k a) ∉ frozen := by
    rw [show k a = C.seed ((hex a ha).choose) by simp [k, ha] ]
    exact ⟨_, rfl, by simp [rad, ha], (hex a ha).choose_spec⟩
  have hap (a) (ha : a ∈ U) : focus a ≠ 0 ∧ focus a * ap a = rad a := by
    obtain ⟨_, _, _, _, he, hf⟩ := hk a ha
    have hne := he ▸ hlive (k a) hf
    exact ⟨hne, mul_div_cancel₀ _ hne⟩
  have hk0 (a) (ha : a ∈ U) : (T.lift (v (k a))).1 0 = 0 := by
    obtain ⟨_, _, _, hl, he, _⟩ := hk a ha
    exact centered _ ((loc _).2 (hl.symm ▸ ((huz a).mp ha).1)) (by
      rw [hfoc, show polydiscRVMap O (v (k a)) = a from hl]
      exact he)
  have hseedKey : InjOn (C.key ∘ k) (↑U : Set _) := by
    intro a ha b hb eq
    obtain ⟨i, hi, _, hia, _, _⟩ := hk a ha
    obtain ⟨j, hj, _, hjb, _, _⟩ := hk b hb
    have hij : i = j := Option.some.inj (by simpa only [Function.comp_apply, hi, hj, C.seed_key]
      using eq)
    rw [← hia, ← hjb, hi, hj, hij]
  have frozen_mono : frozen ⊆ frozen' := fun _ ⟨i, hi, h0⟩ =>
    ⟨i, hi, unaryPseudoLift_zero hT (hDmem (C.seed i)) h0⟩
  have hfrozen : frozen ∪ (C.key ∘ k) '' (↑U : Set _) = frozen' := by
    refine subset_antisymm (union_subset frozen_mono ?_) ?_
    · rintro _ ⟨a, ha, rfl⟩
      obtain ⟨i, hi, _, _, _, _⟩ := hk a ha
      exact ⟨i, by rw [Function.comp_apply, hi, C.seed_key], hi ▸ hk0 a ha⟩
    · rintro _ ⟨i, rfl, hi⟩
      by_cases hz : (v (C.seed i)).1 0 = 0
      · exact Or.inl ⟨i, rfl, hz⟩
      · have hkey : C.key (C.seed i) ∉ frozen := by
          rintro ⟨j, hj, hj0⟩
          exact hz (Option.some.inj ((C.seed_key i).symm.trans hj) ▸ hj0)
        have hloc : T.InLocus (v (C.seed i)) := by
          by_contra hn
          exact hz (by simpa only [ite_eq_right hn, sub_zero, hi] using (coords (C.seed i)).symm)
        have hu := (hU (C.seed i) hkey).2 hloc
        obtain ⟨_, _, _, hpol, hf, _⟩ := hk _ hu
        have he : k (pol (C.seed i)) = C.seed i := H.pseudo_inj
          (unaryProd_ext (hf.trans (sub_eq_zero.mp (by
            simpa only [ite_eq_left hloc, hi] using (coords (C.seed i)).symm)).symm)
            (unary_label_tags hpol))
        exact Or.inr ⟨_, hu, by rw [Function.comp_apply, he, C.seed_key]⟩
  have hAp (a) (ha : a ∈ U) : ap a ∈ S.carrier .vf ∧ ap a ≠ 0 ∧ O.valuation (ap a) ≤ 1 := by
    obtain ⟨i, hi, hr, _, hv, hl⟩ := hk a ha
    have hne := (hap a ha).1
    have hle := hb i (hi ▸ hlive _ hl)
    rw [← hr, ← hi, hv] at hle
    have hmem : focus a ∈ S.carrier .vf := by
      rw [← hv, ← H.field (k a) hl, hi]
      exact (H.base_seed i).1
    refine ⟨unaryBase_div_mem hF (hr.symm ▸ C.radius_mem i) hmem,
      div_ne_zero (hr.symm ▸ C.radius_ne i) hne, ?_⟩
    change O.valuation (rad a / focus a) ≤ 1
    rw [map_div₀]
    exact (div_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).2 hne))).2 hle
  have hCap (a) (ha : a ∈ U) (x : A) (_ : C.key x ∉ frozen) :
      C.key x = C.key (k a) ↔ pol x = a ∧ O.valuation ((v x).1 0 - focus a) <
        O.valuation (focus a * ap a) := by
    obtain ⟨i, hi, hr, hp, hv, hf⟩ := hk a ha
    have h0 := hi ▸ hlive _ hf
    have hpi : pol (C.seed i) = a := hi ▸ hp
    rw [(hap a ha).2, hr, ← hv, hi, C.seed_key, ← hpi]
    exact stageLiveIff H h0 (hb i h0) x
  obtain ⟨p', m', w', J', hw', hInv, hBound, hPull, hFreeze, hVF, hJ, hBase⟩ :=
    paperFreezesCaps_run I H.descends H.proper_inv H.proper_bound H.proper_pullback
      pol (fun x => (v x).1 0) C.key frozen H.labels H.field H.live_mask U k ap focus
      (fun a ha => by obtain ⟨_, _, _, hx, hy, hz⟩ := hk a ha; exact ⟨hx, hy, hz, (hap a ha).1⟩)
      hseedKey hAp hCap
      (range C.seed) (fun a ha => by obtain ⟨i, hi, _, _, _, _⟩ := hk a ha; exact ⟨i, hi.symm⟩)
      (fun x ⟨i, hi⟩ => hi ▸ H.base_seed i)
  rw [hfrozen] at hFreeze hVF hJ
  refine ⟨p', m', w', J', (fun x y h => H.pseudo_inj (T.lift_injOn hT (hDmem x) (hDmem y) h)), ?_,
    hw', hJ, hInv, hBound, hPull, fun i => hBase _ ⟨i, rfl⟩, ?_, ?_, ?_, ?_⟩
  · rw [range_comp, H.pseudo_range]
  · intro i hi
    have hp0 : (v (C.seed i)).1 0 ≠ 0 := fun h => hi (unaryPseudoLift_zero hT (hDmem _) h)
    rw [image_comp, H.live_caps i hp0]
    exact unaryPseudoLift_disc hT ((Valuation.ne_zero_iff _).2 (C.radius_ne i))
      (hb i hp0) (hb' i hi)
  · intro i hi x y hx hxy
    have hxy' := unaryPseudoLift_rv_refines hT (hDmem x) (hDmem y) hxy
    by_cases h0 : (v (C.seed i)).1 0 = 0
    · exact H.frozen_caps i h0 x y hx hxy'
    · have hc := stageLiveIff H h0 (hb i h0)
      obtain ⟨hxs, hxd⟩ := (hc x).1 hx
      have hys := hxy'.symm.trans hxs
      have he (z : A) (hz : pol z = pol (C.seed i)) :
          (T.lift (v z)).1 0 = (v z).1 0 - (v (C.seed i)).1 0 := by
        have hcv := (coords (C.seed i)).symm.trans hi
        rw [coords z, loc, hz, ← loc, ← sub_eq_zero.mp hcv]
      have hr := congrArg (unsignedValue O) (unary_label_vf hxy)
      simp only [Function.comp_apply, he x hxs, he y hys, unsignedValue_rv] at hr
      exact (hc y).2 ⟨hys, hr ▸ hxd⟩
  · intro x y
    refine (hFreeze x y).trans (or_congr Iff.rfl (and_congr_right fun hx => ?_))
    refine and_congr_right fun hy => ?_
    have hx0 := mt (frozen_mono (a := C.key x)) hx
    have hy0 := mt (frozen_mono (a := C.key y)) hy
    change _ ↔ polydiscRVMap O (T.lift (v x)) = polydiscRVMap O (T.lift (v y))
    rw [unaryPseudoLift_label_iff hT (hDmem x) (hDmem y), coords x, coords y,
      ← hU x hx0, ← hU y hy0]
    rw [Prod.ext_iff]
    refine and_congr_right fun he => ?_
    change pol x = pol y at he
    have ho : rv O ((v x).1 0) = rv O ((v y).1 0) := congrFun (congrArg Prod.fst he) 0
    by_cases hu : pol x ∈ U
    · simp only [ite_eq_left hu, ite_eq_left (he ▸ hu)]
    · simp only [ite_eq_right hu, ite_eq_right (he ▸ hu), sub_zero, ho]
  · intro x hx
    rw [hVF x hx]
    change _ = (T.lift (v x)).1 0
    simp only [coords x, hU x (mt (frozen_mono (a := C.key x)) hx)]

/-- A proper chain simulates the pseudo chain after capping its terminal zero points. -/
private theorem PaperUnaryCapStage.run {F : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀} (Pin : PreparationInputs (L := L) (P := P) S)
    {r q s : ℕ} {A : Set (Pair₁ r)} [Nonempty A]
    {ι : Type u} {C : UnaryCapFamily (S := S) A ι} {J : Mask₁ r} {D : Set (Pair₁ q)}
    {f : Pair₁ q → Pair₁ s} (seq : UnaryPseudoSequence S D f) :
    ∀ {p m : ℕ} {v : A → Pair₁ q} {w : Pair₁ r → Pair₁ p} {Jw : Mask₁ p},
      PaperUnaryCapStage C J D v w m Jw →
      MixedPred (O := O) (J := L) (P := P) S (fun a t => (a, t) ∈ D) → rvHull O D = D →
      (∀ a, {t | (a, t) ∈ D}.Finite) →
      (∀ x, (f (v x)).1 0 = 0 → ∃ i, C.seed i = x) →
      (∀ i, ∀ a ∈ seq.prefixFields (v (C.seed i)), a ≠ 0 →
        O.valuation (C.radiusPoint i) ≤ O.valuation a) →
      ∃ (p' m' : ℕ) (w' : Pair₁ r → Pair₁ p') (J' : Mask₁ p'),
        PaperUnaryCapStage C J (f '' D) (f ∘ v) w' m' J' := by
  classical
  have hF := I.section2.terms
  obtain ⟨e, he, hs⟩ := I.section2.nontrivial
  induction seq with
  | nil D =>
    intro p m v w Jw H _ _ _ _ _
    exact ⟨p, m, w, Jw, by simpa only [image_id, Function.id_comp] using H⟩
  | reg tail ih =>
    intro p m v w Jw H hD hfull hfin hseed hb
    have bound i := hb i _ (UnaryPseudoSequence.mem_prefixFields (.reg tail) _)
    have H' := H.regularize bound
    have hdef := mixedPred_image ((hD.comap Sum.inl Sum.inl).and mixedPred_regularize_graph)
    have hfin' := unarySpecial_finiteTags hF Pin he hs (kind := .pseudo)
      (.regularize _ trivial) hD hfin
    simpa only [Function.comp_assoc, image_comp] using
      ih H' hdef (rvHull_regularize hfull) hfin' hseed (fun i a ha => hb i a (by
        simpa only [UnaryPseudoSequence.prefixFields, Finset.mem_insert, Function.comp_apply]
          using Or.inr ha))
  | step T hT hdef tail ih =>
    intro p m v w Jw H hD hfull hfin hseed hb
    have bound i := hb i _ (UnaryPseudoSequence.mem_prefixFields (.step T hT hdef tail) _)
    have guard i a (ha : a ∈ tail.prefixFields (T.lift (v (C.seed i)))) :
        a ∈ (UnaryPseudoSequence.step T hT hdef tail).prefixFields (v (C.seed i)) := by
      simpa only [UnaryPseudoSequence.prefixFields, Finset.mem_insert] using Or.inr ha
    have hx (x : A) : T.lift (v x) ∈ T.lift '' _ :=
      mem_image_of_mem _ (H.pseudo_range ▸ mem_range_self x)
    have hseed' x (hx0 : (T.lift (v x)).1 0 = 0) := hseed x (tail.preservesZero (hx x) hx0)
    have hfinT := unaryPseudo_active_keys Pin he hs hfull hfin hT hdef
    have bound' i := hb i _ (guard i _ (tail.mem_prefixFields _))
    obtain ⟨p', m', w', J', H'⟩ := H.step I hfull hT hfinT hseed' bound bound'
    have hdef' := mixedPred_image (IsSpecialCovariant.mixedPred_graph hF
      (.centripetal _ T hT hdef trivial) hD)
    have hfin' := unarySpecial_finiteTags hF Pin he hs (.centripetal _ _ hT hdef trivial) hD hfin
    simpa only [Function.comp_assoc, image_comp] using
      ih H' hdef' (unaryPseudoLift_preserves hfull hT) hfin' hseed
        (fun i a ha => hb i a (guard i a ha))

end IntegrationTCVF.Section4
