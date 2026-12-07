module

public import TCVFSection4.PaperSpecialPrepared
public import TCVFSection4.UnmeasuredFactorization
import all TCVFSection4.Remark412Paper
import all TCVFSection4.SimultaneousSpecial
import all TCVFSection4.UnmeasuredFactorization

/-! # Lemma 4.31 for unmeasured bijections -/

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
local notation "Pt[" r "]" => (Fin 1 → K) × (Fin r → RV0 O)
local notation "Mask[" r "]" => Pt[r] → Finset (Fin 1)

-- Removing the zero polydisc can change a clause tag. Both clause tags are nonzero,
-- so an old coordinate recording field zero can still be used as the leading coordinate.
private structure UnaryPseudoAgreement {_S : SortedSubstructure M₀}
    {r : ℕ} (x y : Pt[r]) : Prop where
  field_eq : x.1 = y.1
  eq_of_ne_zero : x.1 0 ≠ 0 → x = y
  tag_zero (j : Fin r) : x.2 j = 0 ↔ y.2 j = 0

private theorem unaryPseudoAgreement_refl {S : SortedSubstructure M₀}
    {r : ℕ} (x : Pt[r]) : UnaryPseudoAgreement (O := O) (_S := S) x x :=
  ⟨rfl, fun _ => rfl, fun _ => Iff.rfl⟩

private theorem unaryRegularize_labels {_S : SortedSubstructure M₀}
    {r : ℕ} {x y : Pt[r]} :
    polydiscRVMap O (Section4.regularize O x) = polydiscRVMap O (Section4.regularize O y) ↔
      polydiscRVMap O x = polydiscRVMap O y := by
  constructor
  · intro h
    have hfield := congrArg Prod.fst h
    exact Prod.ext (by exact hfield)
      (funext fun j => by
        simpa only [polydiscRVMap, Section4.regularize, Fin.append_right] using
          congrFun (congrArg Prod.snd h) (Fin.natAdd 1 j))
  · intro h
    have hfield := congrArg Prod.fst h
    have htags := congrArg Prod.snd h
    exact Prod.ext hfield (congrArg₂ Fin.append hfield htags)

private theorem unaryPseudoStep_descending {S : SortedSubstructure M₀}
    {r : ℕ} {A B : Set Pt[r]} {b : Pt[r] → Pt[r]} (hb : b '' A = B)
    (he : ∀ x ∈ A, UnaryPseudoAgreement (_S := S) x (b x))
    {T : Centripetal O 0 r} (hT : T.Valid .pseudo A) (hdef : CentripetalDefinable S T)
    {J : Mask[r]} (hzero : ∀ y ∈ B, ∀ i ∉ J y, y.1 i = 0) :
    ∃ (U : Centripetal O 0 r) (J' : Mask[r + 1]),
      IsDescendingSpecialOfLength S .pseudo (fun {_} _ _ => True) 1 B J U.lift J' ∧
      (∀ y ∈ U.lift '' B, ∀ i ∉ J' y, y.1 i = 0) ∧
      (∀ x ∈ A, UnaryPseudoAgreement (_S := S) (T.lift x) (U.lift (b x))) ∧
      ∀ x ∈ A, ∀ y ∈ A,
        (polydiscRVMap O (b x) = polydiscRVMap O (b y) ↔
          polydiscRVMap O x = polydiscRVMap O y) →
        (polydiscRVMap O (U.lift (b x)) = polydiscRVMap O (U.lift (b y)) ↔
          polydiscRVMap O (T.lift x) = polydiscRVMap O (T.lift y)) := by
  classical
  let U : Centripetal O 0 r := {T with locus := {u ∈ T.locus | u.1 T.coord ≠ 0}}
  have hloc (y : Pt[r]) : U.InLocus y ↔ T.InLocus y ∧ y.1 T.coord ≠ 0 :=
    and_congr_right fun _ => not_congr (rv_eq_zero_iff O)
  have hsame {x : Pt[r]} (hn : x.1 T.coord ≠ 0) : U.lift x = T.lift x := by
    have h := (hloc x).trans (and_iff_left hn)
    have hc : U.Collapsed x ↔ T.Collapsed x := by
      change (U.InLocus x ∧ _) ↔ _
      exact and_congr_left' h
    simp only [Centripetal.lift, hc, h, U]
  have hU : U.Valid .pseudo B := {
    regular := by
      rintro y hy
      obtain ⟨x, hx, rfl⟩ := hb.symm ▸ hy
      by_cases hn : x.1 0 = 0
      · have h := hT.regular x hx
        rw [Fin.eq_zero T.coord, hn, map_zero] at h
        rw [show (b x).1 = x.1 from (he x hx).field_eq.symm]
        rw [show U.coord = 0 from Fin.eq_zero T.coord, hn, map_zero]
        exact ((he x hx).tag_zero T.lead).mp h
      · rw [← (he x hx).eq_of_ne_zero hn]
        exact hT.regular x hx
    locus_subset := by
      rintro u ⟨hu, hn⟩
      obtain ⟨x, hx, rfl⟩ := hT.locus_subset hu
      have hnx : x.1 0 ≠ 0 := by
        intro hx0
        exact hn (by simp [polydiscRVMap, Fin.eq_zero T.coord, hx0])
      exact ⟨b x, hb ▸ mem_image_of_mem b hx, congrArg _ ((he x hx).eq_of_ne_zero hnx).symm⟩
    focus_update := hT.focus_update
    focus_rv := by
      intro y hy hl
      obtain ⟨x, hx, rfl⟩ := hb.symm ▸ hy
      have hn := (hloc (b x)).mp hl |>.2
      rw [← (he x hx).field_eq, Fin.eq_zero T.coord] at hn
      rw [← (he x hx).eq_of_ne_zero hn] at hl ⊢
      exact hT.focus_rv x hx ((hloc x).mp hl).1
    invariant u hu := by
      obtain ⟨ho, hf⟩ := hT.kind_spec.2 u hu.1
      simpa only [U, ho, hf, ite_self] using
        IntegrationTCVF.Section4.isInvariant_infty (O := O)
          {a : Fin 1 → K | (a, u.2) ∈ B ∧ rv O ∘ a = u.1}
    covariant u hu := by
      obtain ⟨ho, hf⟩ := hT.kind_spec.2 u hu.1
      simpa only [U, ho, hf, ite_self] using
        IntegrationTCVF.Section4.isCovariant_infty (O := O) (fun _ : Unit => 0)
          {a : Fin 1 → K | (a, u.2) ∈ B ∧ rv O ∘ a = u.1} (fun a _ => U.focus (a, u.2))
    aperture_le := hT.aperture_le
    aperture_radius u hu := hT.aperture_radius u hu.1
    center_value := hT.center_value
    liftPoint_rv := hT.liftPoint_rv
    kind_spec := ⟨hT.kind_spec.1, fun u hu => hT.kind_spec.2 u hu.1⟩ }
  have hrv0 : (0 : RV0 O) ∈ S.carrier .rv :=
    S.closed .rvZero (fun i => i.elim0) (fun i => i.elim0)
  have hguard := (IntegrationTCVF.Section4.mixedPred_rv_eq_param (S := S) (I := Empty)
    (Sum.inl T.coord : Fin 1 ⊕ Fin r) 0 hrv0).not
  have hdefU : CentripetalDefinable S U := {
    locus := hdef.locus.and hguard
    focus := hdef.focus
    radiusOther := (hdef.radiusOther.and (hguard.comap id Sum.inl)).congr
      fun _ _ => ⟨fun ⟨⟨hl, hv⟩, hn⟩ => ⟨⟨hl, hn⟩, hv⟩,
        fun ⟨⟨hl, hn⟩, hv⟩ => ⟨⟨hl, hv⟩, hn⟩⟩
    radiusFocus := (hdef.radiusFocus.and (hguard.comap id Sum.inl)).congr
      fun _ _ => ⟨fun ⟨⟨hl, hv⟩, hn⟩ => ⟨⟨hl, hn⟩, hv⟩,
        fun ⟨⟨hl, hn⟩, hv⟩ => ⟨⟨hl, hv⟩, hn⟩⟩
    center := hdef.center
    liftPoint := hdef.liftPoint }
  obtain ⟨J', hstep, hzero'⟩ := IntegrationTCVF.Section4.pseudoDescendingStep hU hdefU
    hzero (fun y _ hy => ((hloc y).mp hy).2)
  -- A zero input stays zero on either branch. A nonzero input sees the original step.
  have hout x (hx : x ∈ A) : UnaryPseudoAgreement (_S := S) (T.lift x) (U.lift (b x)) := by
    by_cases h : x.1 0 = 0
    · have h' : (b x).1 0 = 0 := (he x hx).field_eq ▸ h
      have hT0 := IntegrationTCVF.Section4.unaryPseudoLift_zero hT hx h
      have hU0 := IntegrationTCVF.Section4.unaryPseudoLift_zero hU
        (hb ▸ mem_image_of_mem b hx) h'
      refine ⟨funext fun j => by simpa only [Fin.eq_zero j] using hT0.trans hU0.symm,
        fun hn => (hn hT0).elim, Fin.lastCases ?_ fun j => ?_⟩
      · simp only [Centripetal.lift, Fin.snoc_last]
        have h1 : rv O (1 : K) ≠ 0 := fun h => one_ne_zero ((rv_eq_zero_iff O).mp h)
        have h2 : rv O (2 : K) ≠ 0 := fun h => two_ne_zero ((rv_eq_zero_iff O).mp h)
        split_ifs <;> simp only [h1, h2, iff_self]
      · simpa only [Centripetal.lift, Fin.snoc_castSucc] using (he x hx).tag_zero j
    · rw [← (he x hx).eq_of_ne_zero h, hsame (Fin.eq_zero T.coord ▸ h)]
      exact unaryPseudoAgreement_refl _
  -- The old input label and the translated leading term determine the lifted label.
  refine ⟨U, J', hstep, hzero', hout, fun x hx y hy hl => ?_⟩
  rw [IntegrationTCVF.Section4.unaryPseudoLift_label_iff hU
    (hb ▸ mem_image_of_mem b hx) (hb ▸ mem_image_of_mem b hy),
    IntegrationTCVF.Section4.unaryPseudoLift_label_iff hT hx hy,
    hl, ← (hout x hx).field_eq, ← (hout y hy).field_eq]

private theorem unaryPseudo_descending {S : SortedSubstructure M₀}
    {r s len : ℕ} {A : Set Pt[r]} {f : Pt[r] → Pt[s]}
    (hf : IsSpecialCovariantOfLength S .pseudo len A f) :
    ∀ {B : Set Pt[r]} {b : Pt[r] → Pt[r]} {J : Mask[r]},
      b '' A = B →
      (∀ x ∈ A, UnaryPseudoAgreement (_S := S) x (b x)) →
      (∀ y ∈ B, ∀ i ∉ J y, y.1 i = 0) →
      (∀ x ∈ A, ∀ y ∈ A, polydiscRVMap O (b x) = polydiscRVMap O (b y) ↔
        polydiscRVMap O x = polydiscRVMap O y) →
      ∃ (g : Pt[r] → Pt[s]) (J' : Mask[s]),
        IsDescendingSpecialOfLength S .pseudo (fun {_} _ _ => True) len B J g J' ∧
        (∀ y ∈ g '' B, ∀ i ∉ J' y, y.1 i = 0) ∧
        (∀ x ∈ A, UnaryPseudoAgreement (_S := S) (f x) (g (b x))) ∧
        ∀ x ∈ A, ∀ y ∈ A, polydiscRVMap O (g (b x)) = polydiscRVMap O (g (b y)) ↔
          polydiscRVMap O (f x) = polydiscRVMap O (f y) := by
  induction hf with
  | id A hA =>
    intro B b J hb hJ hz ht
    exact ⟨id, J, .id B hA (fun _ _ => rfl), by simpa only [image_id] using hz, hJ, ht⟩
  | regularize A hA =>
    intro B b J hb he hz ht
    let J' (y : Pt[1 + _]) := J (y.1, y.2 ∘ Fin.natAdd 1)
    have hJ x : J' (Section4.regularize O x) = J x := by
      simp [J', Section4.regularize, Function.comp_def]
    refine ⟨Section4.regularize O, J', .regularize B hA (fun x _ => hJ x), ?_, ?_, ?_⟩
    · rintro _ ⟨y, hy, rfl⟩ i hi
      exact hz y hy i (hJ y ▸ hi)
    · intro x hx
      refine ⟨(he x hx).field_eq, fun h => congrArg _ ((he x hx).eq_of_ne_zero h), ?_⟩
      intro j
      induction j using Fin.addCases with
      | left j => simp only [Section4.regularize, Fin.append_left, Function.comp_apply,
          (he x hx).field_eq]
      | right j => simpa only [Section4.regularize, Fin.append_right] using (he x hx).tag_zero j
    · intro x hx y hy
      rw [unaryRegularize_labels (_S := S), unaryRegularize_labels (_S := S), ht x hx y hy]
  | centripetal A T hT hdef hA =>
    intro B b J hb he hz ht
    obtain ⟨U, J', hU, hzero, hsame, hlabel⟩ := unaryPseudoStep_descending hb he hT hdef hz
    exact ⟨U.lift, J', hU, hzero, hsame, fun x hx y hy => hlabel x hx y hy (ht x hx y hy)⟩
  | @comp len m r p s A f k hf hk ihf ihk =>
    intro B b J hb he hz ht
    obtain ⟨g, J', hg, hz', he', ht'⟩ := ihf hb he hz ht
    let b' := (g ∘ b) ∘ Function.invFunOn f A
    have hbx x (hx : x ∈ A) : b' (f x) = g (b x) := by
      simp only [b', Function.comp_apply,
        (IntegrationTCVF.Section4.IsSpecialCovariantOfLength.injOn hf).leftInvOn_invFunOn hx]
    have hb' : b' '' (f '' A) = g '' B := by
      rw [image_image, ← hb, image_image]
      exact EqOn.image_eq hbx
    obtain ⟨k', J'', hk', hz'', he'', ht''⟩ := ihk hb'
      (by rintro _ ⟨x, hx, rfl⟩; rw [hbx x hx]; exact he' x hx) hz'
      (by
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
        rw [hbx x hx, hbx y hy]
        exact ht' x hx y hy)
    refine ⟨k' ∘ g, J'', .comp hg hk', by simpa only [image_comp] using hz'', ?_, ?_⟩
    · intro x hx
      simpa only [Function.comp_apply, hbx x hx] using he'' (f x) (mem_image_of_mem f hx)
    · intro x hx y hy
      simpa only [Function.comp_apply, hbx x hx, hbx y hy] using
        ht'' (f x) (mem_image_of_mem f hx) (f y) (mem_image_of_mem f hy)
  | congr hf he ih =>
    intro B b J hb hJ hz ht
    obtain ⟨g, J', hg, hz', he', ht'⟩ := ih hb hJ hz ht
    exact ⟨g, J', hg, hz', fun x hx => he hx ▸ he' x hx,
      fun x hx y hy => by rw [← he hx, ← he hy]; exact ht' x hx y hy⟩

private theorem prepareDescendingUnaryLabels {S : SortedSubstructure M₀}
    {r s : ℕ} {A : Set Pt[r]} {f : Pt[r] → Pt[s]}
    (hf : IsSpecialCovariant S .pseudo A f) (hpb : rvHull O (f '' A) = f '' A)
    (hfin : ∀ t : Fin 1 → RV0 O,
      {z ∈ polydiscTuple '' (f '' A) | z ∘ Fin.castAdd s = t}.Finite) :
    ∃ (g : Pt[r] → Pt[s]) (len : ℕ) (J : Mask[s]),
      IsDescendingSpecialOfLength S .pseudo (fun {_} _ _ => True)
        len A (fun _ => Finset.univ) g J ∧
      rvHull O (g '' A) = g '' A ∧
      (∀ t : Fin 1 → RV0 O,
        {z ∈ polydiscTuple '' (g '' A) | z ∘ Fin.castAdd s = t}.Finite) ∧
      ∃ e : polydiscTuple '' (f '' A) ≃ polydiscTuple '' (g '' A),
        (∀ x, (e x).val ∘ Fin.castAdd s = x.val ∘ Fin.castAdd s) ∧
        ∀ x (hx : x ∈ A),
          (e ⟨polydiscTuple (f x), f x, mem_image_of_mem f hx, rfl⟩).val =
            polydiscTuple (g x) := by
  classical
  obtain ⟨len, hf⟩ := hf
  obtain ⟨g, J, hg, _, he, hl⟩ := unaryPseudo_descending hf
    (b := id) (J := fun _ => Finset.univ) (image_id' A)
    (fun x _ => unaryPseudoAgreement_refl (S := S) x)
    (fun _ _ i hi => (hi (Finset.mem_univ i)).elim) (fun _ _ _ _ => Iff.rfl)
  have hP : rvHull O (g '' A) = g '' A := by
    refine Subset.antisymm ?_ (subset_rvHull O _)
    rintro y ⟨_, ⟨x, hx, rfl⟩, hy⟩
    by_cases h : (f x).1 0 = 0
    · have hg₀ : (g x).1 0 = 0 := (he x hx).field_eq ▸ h
      have hlead : rv O ((g x).1 0) = rv O (y.1 0) := congrFun (congrArg Prod.fst hy) 0
      have hy₀ : y.1 0 = 0 := (rv_eq_zero_iff O).mp (hlead.symm.trans (by simp [hg₀]))
      have htag := congrArg Prod.snd hy
      have eh : g x = y := Prod.ext (funext fun j => by rw [Fin.eq_zero j, hg₀, hy₀]) htag
      exact ⟨x, hx, eh⟩
    · have hfx := (he x hx).eq_of_ne_zero h
      have hy' : polydiscRVMap O (f x) = polydiscRVMap O y := hfx.symm ▸ hy
      obtain ⟨z, hz, hez⟩ : y ∈ f '' A := hpb ▸ ⟨f x, mem_image_of_mem f hx, hy'⟩
      have hz₀ : (f z).1 0 ≠ 0 := by
        have hv := congrFun (congrArg Prod.fst hy') 0
        rw [← hez] at hv
        exact fun h0 => h ((rv_eq_zero_iff O).mp (hv.trans (by simp [polydiscRVMap, h0])))
      exact ⟨z, hz, ((he z hz).eq_of_ne_zero hz₀).symm.trans hez⟩
  let a (x : A) : polydiscTuple '' (f '' A) :=
    ⟨polydiscTuple (f x), f x, mem_image_of_mem f x.property, rfl⟩
  let b (x : A) : polydiscTuple '' (g '' A) :=
    ⟨polydiscTuple (g x), g x, mem_image_of_mem g x.property, rfl⟩
  have ha : Function.Surjective a := by
    rintro ⟨_, _, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  have hb : Function.Surjective b := by
    rintro ⟨_, _, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  have hSame (x y : A) : a x = a y ↔ b x = b y := by
    rw [Subtype.ext_iff, Subtype.ext_iff]
    change polydiscTuple (f x) = polydiscTuple (f y) ↔ polydiscTuple (g x) = polydiscTuple (g y)
    have hlabel {p q : Pt[s]} : polydiscTuple p = polydiscTuple q ↔
        polydiscRVMap O p = polydiscRVMap O q := by
      rw [IntegrationTCVF.Section4.polydiscTuple_eq_iff q p]
      change _ ↔ (rv O ∘ p.1, p.2) = (rv O ∘ q.1, q.2)
      refine ⟨fun h => Prod.ext h.1 h.2, fun h => ?_⟩
      have hv := congrArg Prod.fst h
      have ht := congrArg Prod.snd h
      exact ⟨hv, ht⟩
    rw [hlabel, hlabel]
    exact (hl x x.property y y.property).symm
  let j p := b (Classical.choose (ha p))
  have hj x : j (a x) = b x := (hSame _ _).mp (Classical.choose_spec (ha (a x)))
  let e : polydiscTuple '' (f '' A) ≃ polydiscTuple '' (g '' A) :=
    Equiv.ofBijective j ⟨by
      intro p q h
      obtain ⟨x, rfl⟩ := ha p
      obtain ⟨y, rfl⟩ := ha q
      rw [hj, hj] at h
      exact (hSame x y).mpr h, fun q => by
        obtain ⟨x, rfl⟩ := hb q
        exact ⟨a x, hj x⟩⟩
  have hlead x : (e x).val ∘ Fin.castAdd s = x.val ∘ Fin.castAdd s := by
    obtain ⟨y, rfl⟩ := ha x
    change (j (a y)).val ∘ Fin.castAdd s = (a y).val ∘ Fin.castAdd s
    rw [hj]
    exact funext fun i => by
      change polydiscTuple (g y) (Fin.castAdd s i) = polydiscTuple (f y) (Fin.castAdd s i)
      rw [IntegrationTCVF.Section4.polydiscTuple_castAdd,
        IntegrationTCVF.Section4.polydiscTuple_castAdd]
      exact congrArg (fun v => rv O (v i)) (he y y.property).field_eq.symm
  refine ⟨g, len, J, hg, hP, ?_, e, hlead, fun x hx => congrArg Subtype.val (hj ⟨x, hx⟩)⟩
  intro t
  let h (w : {z ∈ polydiscTuple '' (f '' A) | z ∘ Fin.castAdd s = t}) :=
    (e ⟨w.val, w.property.1⟩).val
  have : Finite {z ∈ polydiscTuple '' (f '' A) | z ∘ Fin.castAdd s = t} := (hfin t).to_subtype
  refine (Set.finite_range h).subset ?_
  intro z hz
  let w := e.symm ⟨z, hz.1⟩
  have hw : w.val ∘ Fin.castAdd s = t :=
    (hlead w).symm.trans (by simpa [w] using hz.2)
  exact ⟨⟨w.val, w.property, hw⟩, congrArg Subtype.val (e.apply_symm_apply ⟨z, hz.1⟩)⟩

/-- **Lemma 4.31, unmeasured clause.** Descending pseudo special covariant bijections prepare
the two unary carriers as RV-pullbacks. The induced bijection of their polydisc labels is
definable, commutes with the original bijection, and induces a degree-preserving isomorphism
of the tagged objects of RV[≤1], with finite label correspondences in both directions. -/
theorem lemma_4_31_paper_rvLabels {S : SortedSubstructure M₀} {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := K) F)
    (Pin : PreparationInputs (L := L) (P := P) S) (charts : PositioningChartHypotheses S)
    {r q : ℕ} {A : Set Pt[r]} {B : Set Pt[q]}
    (hAfin : ∀ a : Fin 1 → K, {t | (a, t) ∈ A}.Finite)
    (hBfin : ∀ b : Fin 1 → K, {t | (b, t) ∈ B}.Finite)
    {f : Pt[r] → Pt[q]} (hinj : InjOn f A) (himg : f '' A = B)
    (hf : MixedPred (O := O) (J := L) (P := P) S (GraphOn A f)) :
    ∃ (ra rb : ℕ) (TA : Pt[r] → Pt[ra]) (TB : Pt[q] → Pt[rb]),
      (∃ len J, IsDescendingSpecialOfLength S .pseudo (fun {_} _ _ => True)
        len A (fun _ => Finset.univ) TA J) ∧
      (∃ len J, IsDescendingSpecialOfLength S .pseudo (fun {_} _ _ => True)
        len B (fun _ => Finset.univ) TB J) ∧
      rvHull O (TA '' A) = TA '' A ∧ rvHull O (TB '' B) = TB '' B ∧
      ∃ (hU : isRVSet M₀ S (polydiscTuple '' (TA '' A)))
        (hV : isRVSet M₀ S (polydiscTuple '' (TB '' B)))
        (hUfin : ∀ s : Fin 1 → RV0 O,
          {z ∈ polydiscTuple '' (TA '' A) | z ∘ Fin.castAdd ra = s}.Finite)
        (hVfin : ∀ s : Fin 1 → RV0 O,
          {z ∈ polydiscTuple '' (TB '' B) | z ∘ Fin.castAdd rb = s}.Finite),
        let U := RVLeObject.ofProj (Nat.le_add_right 1 ra) _ hU hUfin
        let V := RVLeObject.ofProj (Nat.le_add_right 1 rb) _ hV hVfin
        ∃ φ : U.carrier ≃ V.carrier,
          SortedDefinableOver M₀ S.carrier (rvGraph (fun x => (φ x).val)) ∧
          (∀ u, {v | ∃ x : U.carrier, U.label x = u ∧ V.label (φ x) = v}.Finite) ∧
          (∀ v, {u | ∃ x : U.carrier, U.label x = u ∧ V.label (φ x) = v}.Finite) ∧
          (∀ x, U.label x 0 = 0 ↔ V.label (φ x) 0 = 0) ∧
          RVTaggedObject.Iso U.toTagged V.toTagged ∧
          ∀ x (hx : x ∈ A),
            (φ ⟨polydiscTuple (TA x), TA x, mem_image_of_mem TA hx, rfl⟩).val =
              polydiscTuple (TB (f x)) := by
  obtain ⟨ra, rb, TA₀, TB₀, hTA₀, hTB₀, hApb₀, hBpb₀, _, _, hUfin₀, hVfin₀,
    φ₀, _, _, _, hz₀, _, hcomm⟩ :=
    IntegrationTCVF.Section4.lemma_4_31_rvLabels hF Pin charts hAfin hBfin hinj himg hf
  obtain ⟨TA, la, JA, hTA, hApb, hUfin, ea, hva, hea⟩ :=
    prepareDescendingUnaryLabels hTA₀ hApb₀ hUfin₀
  obtain ⟨TB, lb, JB, hTB, hBpb, hVfin, eb, hvb, heb⟩ :=
    prepareDescendingUnaryLabels hTB₀ hBpb₀ hVfin₀
  have gA := IntegrationTCVF.Section4.IsSpecialCovariant.mixedPred_graph hF
    ⟨la, IntegrationTCVF.Section4.IsDescendingSpecialOfLength.toOfLength hTA⟩
    (IntegrationTCVF.Section4.mixedPred_graph_domain hf)
  have gB := IntegrationTCVF.Section4.IsSpecialCovariant.mixedPred_graph hF
    ⟨lb, IntegrationTCVF.Section4.IsDescendingSpecialOfLength.toOfLength hTB⟩
    (himg ▸ IntegrationTCVF.Section4.mixedPred_image hf)
  have iA := IntegrationTCVF.Section4.IsSpecialCovariantOfLength.injOn
    (IntegrationTCVF.Section4.IsDescendingSpecialOfLength.toOfLength hTA)
  let inv := Function.invFunOn TA A
  have invImage : inv '' (TA '' A) = A := iA.invFunOn_image subset_rfl
  have fImage : (f ∘ inv) '' (TA '' A) = B := by rw [image_comp, invImage, himg]
  have gInv := IntegrationTCVF.Section4.mixedPredInverseGraph gA iA
  have gComp := IntegrationTCVF.Section4.mixedPred_graph_comp
    (IntegrationTCVF.Section4.mixedPred_graph_comp gInv (invImage.symm ▸ hf)) (fImage.symm ▸ gB)
  have hU := IntegrationTCVF.Section4.isRVSet_polydiscTuple_image
    (IntegrationTCVF.Section4.mixedPred_image gA)
  have hV := IntegrationTCVF.Section4.isRVSet_polydiscTuple_image
    (IntegrationTCVF.Section4.mixedPred_image gB)
  let U := RVLeObject.ofProj (Nat.le_add_right 1 ra) _ hU hUfin
  let V := RVLeObject.ofProj (Nat.le_add_right 1 rb) _ hV hVfin
  let φ : U.carrier ≃ V.carrier := ea.symm.trans (φ₀.trans eb)
  have commutes x (hx : x ∈ A) :
      (φ ⟨polydiscTuple (TA x), TA x, mem_image_of_mem TA hx, rfl⟩).val =
        polydiscTuple (TB (f x)) := by
    have hfx : f x ∈ B := himg ▸ mem_image_of_mem f hx
    let a : polydiscTuple '' (TA₀ '' A) :=
      ⟨polydiscTuple (TA₀ x), TA₀ x, mem_image_of_mem TA₀ hx, rfl⟩
    let b : polydiscTuple '' (TB₀ '' B) :=
      ⟨polydiscTuple (TB₀ (f x)), TB₀ (f x), mem_image_of_mem TB₀ hfx, rfl⟩
    let a' : polydiscTuple '' (TA '' A) :=
      ⟨polydiscTuple (TA x), TA x, mem_image_of_mem TA hx, rfl⟩
    change (eb (φ₀ (ea.symm a'))).val = _
    rw [← (show ea a = a' from Subtype.ext (hea x hx)), Equiv.symm_apply_apply,
      show φ₀ a = b from Subtype.ext (hcomm x hx)]
    exact heb (f x) hfx
  have hgraph : SortedDefinableOver M₀ S.carrier (rvGraph (fun x => (φ x).val)) := by
    refine IntegrationTCVF.Section4.definable_polydiscTuple_graph gComp φ ?_
    rintro _ ⟨x, hx, rfl⟩
    change (φ ⟨polydiscTuple (TA x), TA x, mem_image_of_mem TA hx, rfl⟩).val =
      polydiscTuple (TB (f (inv (TA x))))
    rw [show inv (TA x) = x from iA.leftInvOn_invFunOn hx]
    exact commutes x hx
  have hz (x : U.carrier) : U.label x 0 = 0 ↔ V.label (φ x) 0 = 0 := by
    let x' : polydiscTuple '' (TA '' A) := x
    change x'.val (Fin.castAdd ra 0) = 0 ↔ (eb (φ₀ (ea.symm x'))).val (Fin.castAdd rb 0) = 0
    have ha := congrFun (hva (ea.symm x')) 0
    have hb := congrFun (hvb (φ₀ (ea.symm x'))) 0
    rw [ea.apply_symm_apply] at ha
    simp only [Function.comp_apply] at ha hb
    rw [ha, hb]
    exact hz₀ (ea.symm x')
  refine ⟨ra, rb, TA, TB, ⟨la, JA, hTA⟩, ⟨lb, JB, hTB⟩, hApb, hBpb, hU, hV,
    hUfin, hVfin, φ, hgraph, ?_, ?_, hz,
    IntegrationTCVF.Section4.taggedIsoOfZeroPreserving φ hgraph hz, commutes⟩
  · intro u
    refine ((U.finiteFibers u).image (fun x => V.label (φ x))).subset ?_
    rintro v ⟨x, hx, hv⟩
    exact ⟨x, hx, hv⟩
  · intro v
    refine ((V.finiteFibers v).image (fun y => U.label (φ.symm y))).subset ?_
    rintro u ⟨x, hu, hx⟩
    exact ⟨φ x, hx, (congrArg U.label (φ.symm_apply_apply x)).trans hu⟩

end IntegrationTCVF.Section4
