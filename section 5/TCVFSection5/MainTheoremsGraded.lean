module

public import TCVFSection5.MainTheoremsLifts
import all TCVFSection5.MainTheoremsLifts

/-!
# Graded motivic integration

The elementary generators in Remark 5.27 present the lifting congruences.
Theorem 5.28 identifies their graded quotients with the VF semirings.
-/

public section
noncomputable section

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder Set

universe u

section Lifting

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

attribute [local instance] Preorder.topology

local notation "V◇" => muVFDiamondLevels O L P S
local notation "ΓV◇" => muGammaVFDiamondLevels O L P S
local notation "μRV" => muRV M₀ S
local notation "μΓRV" => muGammaRV M₀ S
local notation "μRVdb" => muRVdb M₀ S
local notation "μΓRVdb" => muGammaRVdb M₀ S

variable (H : IntegrationBaseInputs S)
  (fibers : ∀ {n : ℕ} (a : Fin n → K), IntegrationBaseInputs (baseAt S a))
  (cov : CovarianceInputs (L := L) O P H.rv.terms) (Γ : GammaLiftInputs S)

include H in
private theorem dbStep_le_elementary {d : ℕ} {U V : (μRVdb).Obj (d + 1)}
    (h : DbBlowupStep U V) :
    elementaryDbAddCon S (d + 1) ((μRVdb).lpcls U) ((μRVdb).lpcls V) := by
  classical
  obtain ⟨D, hD, hV⟩ := h
  let c := elementaryDbAddCon S (d + 1)
  let A : Fin (D.n + 1) → Set (Fin U.1.arity → RV0 O) :=
    Fin.cons (U.1.carrier \ D.locusUnion) D.locus
  have hdef : ∀ i, isRVSet M₀ S (A i) := Fin.cases D.isRVSet_compl D.definable
  have hdisj : Pairwise fun i j => Disjoint (A i) (A j) := by
    have hsep (i : Fin D.n) : Disjoint (A 0) (A i.succ) :=
      Set.disjoint_left.mpr fun _ hx hy => hx.2 (mem_iUnion.mpr ⟨i, hy⟩)
    intro i
    refine Fin.cases (Fin.cases (fun h => (h rfl).elim) (fun j _ => hsep j))
      (fun i => Fin.cases (fun _ => (hsep i).symm)
        (fun j h => D.disjoint (fun e => h (congrArg Fin.succ e)))) i
  have hcov : (⋃ i, A i) = U.1.carrier := by
    ext x
    simp only [mem_iUnion, Fin.exists_fin_succ, A, Fin.cons_zero, Fin.cons_succ]
    exact ⟨fun h => h.elim And.left (fun ⟨i, hi⟩ => D.subset i hi), fun hx =>
      if hm : x ∈ D.locusUnion then Or.inr (mem_iUnion.mp hm) else Or.inl ⟨hx, hm⟩⟩
  let W : Fin (D.n + 1) → MuRVObject M₀ S (d + 1) :=
    Fin.cons (U.1.restrict _ D.isRVSet_compl sdiff_subset)
    (fun i => elementaryBlowup (D.source i) (D.coord i) (D.finiteDelete i) (D.aperture i))
  have hb (i : Fin (D.n + 1)) : (W i).IsDoublyBounded := by
    have hbound : D.result.IsDoublyBounded := hV ▸ V.2
    obtain ⟨γ, hγ⟩ := (show (tagSum W).IsDoublyBounded from hbound)
    refine ⟨γ, fun x j => ?_⟩
    let y : (tagSum W).carrier :=
      ⟨(tagSum.pad W i x).val, tagSum.piece_subset W i (tagSum.pad W i x).property⟩
    have hy := hγ y j
    change |Additive.ofMul (signedLabel O hO.out ((tagSum W).label y j)).2| ≤ γ at hy
    rw [tagSum.label_of_mem W i y (tagSum.pad W i x).property, tagSum.base_pad] at hy
    exact hy
  let F (i : Fin (D.n + 1)) : (μRVdb).Obj (d + 1) := ⟨W i, hb i⟩
  have he : V = ⟨tagSum (fun i => (F i).1), tagSum_isDoublyBounded (fun i => (F i).2)⟩ :=
    Subtype.ext hV
  change c _ _
  apply Quotient.exact
  change c.mk' ((μRVdb).lpcls U) = c.mk' ((μRVdb).lpcls V)
  rw [he, lpcls_tagSum_db H.rv F, lpcls_rvdb_partition H.rv U A hdef hdisj hcov,
    map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  refine Fin.cases rfl (fun j => ?_) i
  let T : (μRVdb).Obj (d + 1) := ⟨D.source j, (hD j).2⟩
  refine (congrArg c.mk' (GradedScissors.lpcls_eq_of_iso (C := μRVdb) (U := T)
    ⟨D.hom j⟩).symm).trans (Quotient.sound ?_)
  exact AddCon.le_addConGen _ _ ⟨T, F j.succ, D.coord j, D.finiteDelete j, D.aperture j,
    (hD j).1, rfl, rfl, rfl⟩

include H in
private theorem elementary_ispDb {d : ℕ} {U V : (μRVdb).Obj (d + 1)}
    (j : Fin (d + 1)) (hj : FiniteDelete U.1 j) (t : Aperture U.1) (ht : t.IsAnnular)
    (hV : V.1 = elementaryBlowup U.1 j hj t) : IspDb U V := by
  let D : BlowupData U.1 :=
    { n := 1
      locus := fun _ => U.1.carrier
      definable := fun _ => U.1.definable
      subset := fun _ => Subset.refl _
      disjoint := fun _ _ h => (h (Subsingleton.elim _ _)).elim
      source := fun _ => U.1
      hom := fun _ => Classical.choice (MuRVObject.isomorphic_refl H.rv.laws H.rv.sat U.1)
      coord := fun _ => j
      finiteDelete := fun _ => hj
      aperture := fun _ => t }
  let R : (μRVdb).Obj (d + 1) :=
    ⟨U.1.restrict _ D.isRVSet_compl sdiff_subset, MuRVObject.restrict_isDoublyBounded U.2 _ _ _⟩
  let F : Fin 2 → (μRVdb).Obj (d + 1) := Fin.cons R fun _ => V
  let V' : (μRVdb).Obj (d + 1) :=
    ⟨tagSum (fun i => (F i).1), tagSum_isDoublyBounded (fun i => (F i).2)⟩
  have hc : V'.1 = D.result := by
    apply congrArg tagSum
    funext i
    exact Fin.cases rfl (fun _ => hV) i
  have hR : R.1.carrier = ∅ := by
    change U.1.carrier \ (⋃ _ : Fin 1, U.1.carrier) = ∅
    rw [iUnion_const, Set.sdiff_self]
  have hclass : (μRVdb).lpcls V' = (μRVdb).lpcls V := by
    rw [lpcls_tagSum_db H.rv F, Fin.sum_univ_succ]
    change (μRVdb).lpcls R + (∑ _ : Fin 1, (μRVdb).lpcls V) = _
    rw [GradedScissors.lpcls_eq_zero (C := μRVdb) hR, zero_add, Fin.sum_univ_one]
  exact corollary_5_7_db H.rv rfl hclass
    ⟨V', V', 1, 0, ⟨V', ⟨D, fun _ => ⟨ht, U.2⟩, hc⟩, rfl⟩, rfl,
      MuRVObject.isomorphic_refl H.rv.laws H.rv.sat _⟩

include H in
private theorem ispDb_iff_elementary {k : ℕ} (U V : (μRVdb).Obj k) :
    IspDb U V ↔ elementaryDbAddCon S k ((μRVdb).lpcls U) ((μRVdb).lpcls V) := by
  let c := elementaryDbAddCon S k
  have hchain {n : ℕ} {X Y : (μRVdb).Obj k} (h : IsDbBlowupOfLength n X Y) :
      c ((μRVdb).lpcls X) ((μRVdb).lpcls Y) := by
    induction n generalizing X with
    | zero =>
      have he : X = Y := h
      rw [he]
      exact c.refl _
    | succ n ih =>
      obtain ⟨W, hX, hW⟩ := h
      refine c.trans ?_ (ih hW)
      cases k with
      | zero => exact False.elim hX
      | succ d => exact dbStep_le_elementary H hX
  constructor
  · rintro ⟨X, Y, m, n, hm, hn, hXY⟩
    have he := GradedScissors.lpcls_eq_of_iso (C := μRVdb) hXY
    exact c.trans (he ▸ hchain hm) (c.symm (hchain hn))
  · intro h
    let a := lemma_5_9_db H.rv k
    have hc : c ≤ a.choose := by
      cases k with
      | zero => exact bot_le
      | succ d =>
        apply AddCon.addConGen_le.mpr
        rintro _ _ ⟨X, Y, j, hj, t, ht, he, rfl, rfl⟩
        exact (a.choose_spec _ _).mpr ⟨X, Y, rfl, rfl, elementary_ispDb H j hj t ht he⟩
    obtain ⟨X, Y, hX, hY, hXY⟩ := (a.choose_spec _ _).mp (hc h)
    exact corollary_5_7_db H.rv hX hY hXY

include H in
private theorem ispDbLevel_iff_elementary (k : ℕ) (a b : (μRVdb).LevelPlus k) :
    IspDbLevel k a b ↔ elementaryDbAddCon S k a b := by
  obtain ⟨U, rfl⟩ := dbLpcls_surjective H k a
  obtain ⟨V, rfl⟩ := dbLpcls_surjective H k b
  rw [← ispDb_iff_elementary H U V]
  exact ⟨fun ⟨_, _, hU, hV, hUV⟩ => corollary_5_7_db H.rv hU hV hUV,
    fun hUV => ⟨U, V, rfl, rfl, hUV⟩⟩

include H fibers cov in
/-- **Remark 5.27**. The elementary pairs generate the kernel on each bounded level. -/
theorem remark_5_27_db {k : ℕ} (U V : (μRVdb).Obj k) :
    diamondLiftClass H.rv cov U = diamondLiftClass H.rv cov V ↔
      elementaryDbAddCon S k ((μRVdb).lpcls U) ((μRVdb).lpcls V) :=
  (prop_5_25_db H fibers cov U V).trans (ispDb_iff_elementary H U V)


private theorem gradedImageCongruence {A B : Type*} [Semiring A] [Semiring B]
    (f : A →+* B) (r : A → A → Prop) :
    ringConGen (fun x y => ∃ a b, ringConGen r a b ∧ x = f a ∧ y = f b) =
      ringConGen (fun x y => ∃ a b, r a b ∧ x = f a ∧ y = f b) := by
  let c := ringConGen (fun x y => ∃ a b, r a b ∧ x = f a ∧ y = f b)
  have hc : ringConGen r ≤ c.comap f :=
    RingCon.ringConGen_le.mpr fun a b h => RingCon.le_ringConGen _ _ ⟨a, b, h, rfl, rfl⟩
  apply le_antisymm
  · apply RingCon.ringConGen_le.mpr
    rintro _ _ ⟨a, b, h, rfl, rfl⟩
    exact hc h
  · apply RingCon.ringConGen_le.mpr
    rintro _ _ ⟨a, b, h, rfl, rfl⟩
    exact RingCon.le_ringConGen _ _ ⟨a, b, RingCon.le_ringConGen _ _ h, rfl, rfl⟩


include H in
theorem ispDbRingCon_eq_generated :
    ispDbRingCon S = ringConGen (elementaryDbPair (S := S) id) := by
  let c := ringConGen (elementaryDbPair (S := S) id)
  apply le_antisymm
  · intro x y hxy
    apply gradedAddCon_of_level (muRVdbPlusProducts H.rv.laws H.rv.sat) c.toAddCon
      (rel := fun k => IspDbLevel k)
    · intro k a b hab
      let f := c.mk'.toAddMonoidHom.comp ((μRVdb).levelPlusToSemiring k)
      have hle : elementaryDbAddCon S k ≤ AddCon.ker f := by
        cases k with
        | zero => exact bot_le
        | succ d =>
          apply AddCon.addConGen_le.mpr
          rintro _ _ ⟨U, V, j, hj, t, ht, hV, rfl, rfl⟩
          change c.mk' ((μRVdb).levelPlusToSemiring _ ((μRVdb).lpcls U)) =
            c.mk' ((μRVdb).levelPlusToSemiring _ ((μRVdb).lpcls V))
          rw [(μRVdb).levelPlusToSemiring_lpcls U, (μRVdb).levelPlusToSemiring_lpcls V]
          exact c.eq.mpr (RingCon.le_ringConGen _ _ ⟨d, U, V, j, hj, t, ht, hV, rfl, rfl⟩)
      exact c.eq.mp (hle ((ispDbLevel_iff_elementary H k a b).mp hab))
    · exact (ispDbRingCon_eq_IspLevels H x y).mp hxy
  · apply RingCon.ringConGen_le.mpr
    rintro _ _ ⟨d, U, V, j, hj, t, ht, hV, rfl, rfl⟩
    exact RingCon.le_ringConGen _ _ ⟨d + 1, U, V, elementary_ispDb H j hj t ht hV, rfl, rfl⟩

include H fibers cov in
/-- **Remark 5.27**. The kernel of the ordinary RV-form lift on the whole semiring. -/
theorem remark_5_27_graded :
    RingCon.ker (muGradedLift H) = ringConGen (fun x y =>
      x = (μRV).cls (oneObjRV (S := S)) ∧ y = (μRV).cls (rvooObjRV (S := S))) := by
  rw [muGradedLift_ker H fibers cov, ispRingCon_eq_generated H.rv]

include H fibers cov in
/-- **Remark 5.27**. The kernel of the proper RV-form lift on the whole semiring. -/
theorem remark_5_27_db_graded :
    RingCon.ker (muDbGradedLift H cov) = ringConGen (elementaryDbPair (S := S) id) := by
  rw [muDbGradedLift_ker H fibers cov, ispDbRingCon_eq_generated H]

include H fibers cov Γ in
/-- **Remark 5.27**. The kernel of the ordinary Γ-form lift on the whole semiring. -/
theorem remark_5_27_gamma_graded :
    RingCon.ker (gammaGradedLift H Γ) = ringConGen (fun x y =>
      x = (μΓRV).cls (oneObjRV (S := S)).toGamma ∧ y = (μΓRV).cls (rvooObjRV (S := S)).toGamma) := by
  rw [gammaGradedLift_ker H fibers cov Γ]
  unfold gammaIspRingCon
  rw [ispRingCon_eq_generated H.rv, gradedImageCongruence]
  congr 1
  funext x y
  apply propext
  constructor
  · rintro ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl⟩
    exact ⟨muRVToGammaSemiring_cls _, muRVToGammaSemiring_cls _⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨_, _, ⟨rfl, rfl⟩, (muRVToGammaSemiring_cls _).symm, (muRVToGammaSemiring_cls _).symm⟩

include H fibers cov Γ in
/-- **Remark 5.27**. The kernel of the proper Γ-form lift on the whole semiring. -/
theorem remark_5_27_gamma_db_graded :
    RingCon.ker (gammaDiamondGradedLift H cov Γ) =
      ringConGen (elementaryDbPair (S := S) (muRVdbToGammaSemiring S)) := by
  rw [gammaDiamondGradedLift_ker H fibers cov Γ]
  unfold gammaIspDbRingCon
  rw [ispDbRingCon_eq_generated H, gradedImageCongruence]
  congr 1
  funext x y
  apply propext
  constructor
  · rintro ⟨a, b, ⟨d, U, V, j, hj, t, ht, hV, rfl, rfl⟩, rfl, rfl⟩
    exact ⟨d, U, V, j, hj, t, ht, hV, rfl, rfl⟩
  · rintro ⟨d, U, V, j, hj, t, ht, hV, rfl, rfl⟩
    exact ⟨_, _, ⟨d, U, V, j, hj, t, ht, hV, rfl, rfl⟩, rfl, rfl⟩

include H in
/-- **Remark 5.27**. Groupification takes the bounded blowup congruence to `J_var`. -/
theorem remark_5_27_db_ideal :
    Ideal.span {z | ∃ a b, ispDbRingCon S a b ∧ z = (μRVdb).toRing a - (μRVdb).toRing b} = Jvar S := by
  classical
  let C := μRVdb
  let J := Jvar S
  let q := QuotientAddGroup.mk' J.toAddSubgroup
  let f : C.Semiring →+ _ := q.comp C.toRing.toAddMonoidHom
  have hf (x y : C.Semiring) : f x = f y ↔ C.toRing x - C.toRing y ∈ J := by
    change q (C.toRing x) = q (C.toRing y) ↔ _
    rw [← sub_eq_zero, ← map_sub]
    exact QuotientAddGroup.eq_zero_iff _
  have hgen {d : ℕ} {U V : C.Obj (d + 1)} {j : Fin (d + 1)} {hj : FiniteDelete U.1 j}
      {t : Aperture U.1} (ht : t.IsAnnular) (he : V.1 = elementaryBlowup U.1 j hj t) :
      C.rcls V - C.rcls U ∈ J :=
    Ideal.subset_span ⟨d, U, V, j, hj, t, ht, he, rfl⟩
  let fₖ (k : ℕ) := f.comp (C.levelPlusToSemiring k)
  have hk (k : ℕ) : elementaryDbAddCon S k ≤ AddCon.ker (fₖ k) := by
    cases k with
    | zero => exact bot_le
    | succ d =>
      apply AddCon.addConGen_le.mpr
      rintro _ _ ⟨U, V, j, hj, t, ht, he, rfl, rfl⟩
      change f (C.levelPlusToSemiring _ (C.lpcls U)) =
        f (C.levelPlusToSemiring _ (C.lpcls V))
      rw [C.levelPlusToSemiring_lpcls, C.levelPlusToSemiring_lpcls, hf, C.toRing_cls, C.toRing_cls,
        ← neg_sub]
      exact J.neg_mem (hgen ht he)
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨x, y, h, rfl⟩
    apply (hf x y).mp
    let P := muRVdbPlusProducts H.rv.laws H.rv.sat
    apply gradedAddCon_of_level P (AddCon.ker f) (rel := fun k => IspDbLevel k)
    · intro k a b hab
      exact hk k ((ispDbLevel_iff_elementary H k a b).mp hab)
    · exact (ispDbRingCon_eq_IspLevels H x y).mp h
  · apply Ideal.span_le.mpr
    rintro _ ⟨d, U, V, j, hj, t, ht, he, rfl⟩
    apply Ideal.subset_span
    refine ⟨C.cls V, C.cls U, RingCon.le_ringConGen _ _ ⟨d + 1, V, U, ?_, rfl, rfl⟩, ?_⟩
    · obtain ⟨U', V', m, n, hU', hV', hUV⟩ := elementary_ispDb H j hj t ht he
      exact ⟨V', U', n, m, hV', hU', MuRVObject.isomorphic_symm' H.rv hUV⟩
    · rw [C.toRing_cls, C.toRing_cls]

include H fibers cov in
/-- **Remark 5.27**. The ordinary kernel is generated by the degree-one pair
`([1], [RV°°])`. Its groupified ideal is generated by their difference. -/
theorem remark_5_27 {k : ℕ} (U V : (μRV).Obj k) :
    ((muVFLevels O L P S).lpcls (MuRVObject.lift U) =
      (muVFLevels O L P S).lpcls (MuRVObject.lift V) ↔
      ringConGen (fun x y => x = (μRV).cls (oneObjRV (S := S)) ∧
        y = (μRV).cls (rvooObjRV (S := S)))
        ((μRV).cls U) ((μRV).cls V)) ∧
    Ideal.span {z | ∃ a b, ispRingCon S a b ∧ z = (μRV).toRing a - (μRV).toRing b} =
      Ideal.span {(μRV).rcls (oneObjRV (S := S)) - (μRV).rcls (rvooObjRV (S := S))} := by
  refine ⟨?_, ispIdeal_eq_span H.rv⟩
  rw [← ispRingCon_eq_generated H.rv, ← muGradedLift_ker H fibers cov]
  change _ ↔ muGradedLift H ((μRV).cls U) = muGradedLift H ((μRV).cls V)
  rw [muGradedLift_cls, muGradedLift_cls, ← (muVF S).levelPlusToSemiring_lpcls (MuRVObject.lift U),
    ← (muVF S).levelPlusToSemiring_lpcls (MuRVObject.lift V)]
  exact ((muVFPlusProducts H.dim).levelPlusToSemiring_injective k).eq_iff.symm

private theorem levelIntegration {A B : Type u} [AddCommMonoid A] [AddCommMonoid B]
    (c : AddCon A) (f : A →+ B) (hs : Function.Surjective f)
    (hc : ∀ x y, c x y ↔ f x = f y) :
    ∃ e : B ≃+ c.Quotient, ∀ a x, e a = c.mk' x ↔ a = f x := by
  have heq : c = AddCon.ker f := AddCon.ext hc
  let e := (AddCon.congr (.refl A) (heq.trans (AddCon.comap_id _).symm)).trans
    (AddCon.quotientKerEquivOfSurjective f hs)
  exact ⟨e.symm, fun a x => e.symm_apply_eq⟩

private theorem muLiftLevel_surjective (k : ℕ) : Function.Surjective (muLiftLevel H k) :=
  (corollary_4_28 H.dim H.prep H.lift H.rv.laws H.rv.tsmooth
    H.rv.section_ H.rv.separate H.rv.rdi H.rv.interpret k).choose_spec.2

private theorem muDbLiftLevel_surjective (k : ℕ) : Function.Surjective (muDbLiftLevel H cov k) :=
  (corollary_4_28_diamond cov H.dim H.prep H.lift H.rv.laws H.rv.tsmooth
    H.rv.section_ H.rv.separate H.rv.rdi k).choose_spec.2

private theorem gammaLiftLevel_surjective (k : ℕ) : Function.Surjective (gammaLiftLevel H Γ k) :=
  (remark_4_29 H.dim H.prep H.lift H.rv.laws H.rv.tsmooth H.rv.section_
    H.rv.separate H.rv.rdi H.rv.interpret Γ k).choose_spec.choose_spec.2.2.2.1

private theorem gammaDiamondLiftLevel_surjective (k : ℕ) :
    Function.Surjective (gammaDiamondLiftLevel H cov Γ k) :=
  (remark_4_29_diamond cov H.dim H.prep H.lift H.rv.laws H.rv.tsmooth H.rv.section_
    H.rv.separate H.rv.rdi Γ k).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.1

include H fibers cov in
/-- **Theorem 5.28**. The integral on degree `k`, characterized on every lift. -/
theorem theorem_5_28 (k : ℕ) :
    let c := (lemma_5_9 H.rv k).choose
    ∃ e : (muVFLevels O L P S).LevelPlus k ≃+ c.Quotient,
      ∀ (a : (muVFLevels O L P S).LevelPlus k) (U : (μRV).Obj k),
        e a = c.mk' ((μRV).lpcls U) ↔ a = (muVFLevels O L P S).lpcls (MuRVObject.lift U) := by
  dsimp only
  let h := lemma_5_9 H.rv k
  have hc (x y) : h.choose x y ↔ muLiftLevel H k x = muLiftLevel H k y := by
    obtain ⟨U, rfl⟩ := rvLpcls_surjective H k x
    obtain ⟨V, rfl⟩ := rvLpcls_surjective H k y
    rw [h.choose_spec, muLiftLevel_lpcls, muLiftLevel_lpcls]
    exact Iff.trans
      ⟨fun ⟨_, _, hU, hV, hUV⟩ => corollary_5_7 H.rv hU hV hUV,
        fun hUV => ⟨U, V, rfl, rfl, hUV⟩⟩
      (prop_5_25 H fibers cov U V).symm
  obtain ⟨e, he⟩ := levelIntegration h.choose (muLiftLevel H k) (muLiftLevel_surjective H k) hc
  refine ⟨e, fun a U => (he a ((μRV).lpcls U)).trans ?_⟩
  exact Iff.of_eq (congrArg (fun x => a = x) (muLiftLevel_lpcls H U))

include H fibers cov in
/-- **Theorem 5.28**, proper version in degree `k`. -/
theorem theorem_5_28_db (k : ℕ) :
    let c := (lemma_5_9_db H.rv k).choose
    ∃ e : V◇.LevelPlus k ≃+ c.Quotient,
      ∀ (a : V◇.LevelPlus k) (U : (μRVdb).Obj k),
        e a = c.mk' ((μRVdb).lpcls U) ↔ a = diamondLiftClass H.rv cov U := by
  dsimp only
  let h := lemma_5_9_db H.rv k
  have hc (x y) : h.choose x y ↔ muDbLiftLevel H cov k x = muDbLiftLevel H cov k y := by
    obtain ⟨U, rfl⟩ := dbLpcls_surjective H k x
    obtain ⟨V, rfl⟩ := dbLpcls_surjective H k y
    rw [h.choose_spec, muDbLiftLevel_lpcls, muDbLiftLevel_lpcls]
    exact Iff.trans
      ⟨fun ⟨_, _, hU, hV, hUV⟩ => corollary_5_7_db H.rv hU hV hUV,
        fun hUV => ⟨U, V, rfl, rfl, hUV⟩⟩
      (prop_5_25_db H fibers cov U V).symm
  obtain ⟨e, he⟩ := levelIntegration h.choose (muDbLiftLevel H cov k)
    (muDbLiftLevel_surjective H cov k) hc
  refine ⟨e, fun a U => (he a ((μRVdb).lpcls U)).trans ?_⟩
  exact Iff.of_eq (congrArg (fun x => a = x) (muDbLiftLevel_lpcls H cov U))

/-- Restrict a graded blowup congruence to its degree-`k` additive monoid. -/
@[expose] def levelOfRingCon (C : GradedScissors) (c : RingCon C.Semiring) (k : ℕ) :
    AddCon (C.LevelPlus k) :=
  AddCon.ker (c.mk'.toAddMonoidHom.comp (C.levelPlusToSemiring k))

private theorem levelOfRingCon_iff {C : GradedScissors.{u}} (c : RingCon C.Semiring)
    (k : ℕ) (x y : C.LevelPlus k) :
    levelOfRingCon C c k x y ↔ c (C.levelPlusToSemiring k x) (C.levelPlusToSemiring k y) :=
  Quotient.eq''

include H fibers cov Γ in
/-- **Theorem 5.28** for Γ-valued forms in degree `k`. -/
theorem theorem_5_28_gamma_level (k : ℕ) :
    let c := levelOfRingCon μΓRV (gammaIspRingCon S) k
    ∃ e : (muGammaVFLevels O L P S).LevelPlus k ≃+ c.Quotient,
      ∀ (a : (muGammaVFLevels O L P S).LevelPlus k) (U : (μΓRV).Obj k),
        e a = c.mk' ((μΓRV).lpcls U) ↔
          a = (muGammaVFLevels O L P S).lpcls (MuGammaRVObject.lift U) := by
  dsimp only
  let f := gammaLiftLevel H Γ k
  have hc (x y) : levelOfRingCon μΓRV (gammaIspRingCon S) k x y ↔ f x = f y := by
    rw [levelOfRingCon_iff, ← gammaGradedLift_ker H fibers cov Γ, RingCon.ker_apply]
    change directSumLift (V := muGammaVF S) (muGammaRVPlusProducts H.rv.laws H.rv.sat) (gammaLiftLevel H Γ)
        ((μΓRV).levelPlusToSemiring k x) =
      directSumLift (V := muGammaVF S) (muGammaRVPlusProducts H.rv.laws H.rv.sat) (gammaLiftLevel H Γ)
        ((μΓRV).levelPlusToSemiring k y) ↔ _
    rw [directSumLift_level, directSumLift_level]
    exact ((muGammaVFPlusProducts H.dim).levelPlusToSemiring_injective k).eq_iff
  obtain ⟨e, he⟩ := levelIntegration _ f (gammaLiftLevel_surjective H Γ k) hc
  refine ⟨e, fun a U => (he a ((μΓRV).lpcls U)).trans ?_⟩
  exact Iff.of_eq (congrArg (fun x => a = x) (gammaLiftLevel_lpcls H Γ U))

include H fibers cov Γ in
/-- **Theorem 5.28** for proper Γ-valued forms in degree `k`. -/
theorem theorem_5_28_gamma_db_level (k : ℕ) :
    let c := levelOfRingCon μΓRVdb (gammaIspDbRingCon S) k
    ∃ e : ΓV◇.LevelPlus k ≃+ c.Quotient, ∀ (a : ΓV◇.LevelPlus k) (U : (μΓRVdb).Obj k),
      e a = c.mk' ((μΓRVdb).lpcls U) ↔ a = gammaDiamondLiftLevel H cov Γ k ((μΓRVdb).lpcls U) := by
  dsimp only
  let f (j : ℕ) : (μΓRVdb).LevelPlus j →+ (muGammaVFDiamond S).LevelPlus j :=
    gammaDiamondLiftLevel H cov Γ j
  have hc (x y) : levelOfRingCon μΓRVdb (gammaIspDbRingCon S) k x y ↔ f k x = f k y := by
    rw [levelOfRingCon_iff, ← gammaDiamondGradedLift_ker H fibers cov Γ, RingCon.ker_apply]
    change directSumLift (muGammaRVdbPlusProducts H.rv.laws H.rv.sat) f
        ((μΓRVdb).levelPlusToSemiring k x) =
      directSumLift (muGammaRVdbPlusProducts H.rv.laws H.rv.sat) f
        ((μΓRVdb).levelPlusToSemiring k y) ↔ _
    rw [directSumLift_level, directSumLift_level]
    exact ((muGammaVFDiamondPlusProducts cov H.dim).levelPlusToSemiring_injective k).eq_iff
  obtain ⟨e, he⟩ := levelIntegration _ (f k) (gammaDiamondLiftLevel_surjective H cov Γ k) hc
  exact ⟨e, fun a U => he a ((μΓRVdb).lpcls U)⟩

private theorem directSumLift_surjective {R V : GradedScissors.{u}}
    (r : R.PlusProducts) (v : V.PlusProducts) (level : ∀ k, R.LevelPlus k →+ V.LevelPlus k)
    (hs : ∀ k, Function.Surjective (level k)) : Function.Surjective (directSumLift r level) :=
  v.semiringEquiv.symm.surjective.comp
    (((DirectSum.map_surjective level).2 hs).comp r.semiringEquiv.surjective)

private theorem gradedIntegration {A B : Type u} [Semiring A] [Semiring B]
    (c : RingCon A) (f : A →+* B) (hs : Function.Surjective f) (hc : RingCon.ker f = c) :
    ∃ e : B ≃+* c.Quotient, ∀ x, e (f x) = c.mk' x := by
  subst c
  let e := RingCon.quotientKerEquivOfSurjective f hs
  exact ⟨e.symm, fun x => e.symm_apply_apply ((RingCon.ker f).mk' x)⟩

include H fibers cov in
/-- **Theorem 5.28** on the graded semirings with RV-valued forms. -/
theorem theorem_5_28_graded :
    ∃ e : (muVF S).Semiring ≃+* (ispRingCon S).Quotient, ∀ {k} (U : (μRV).Obj k),
      e ((muVF S).cls (MuRVObject.lift U)) = (ispRingCon S).mk' ((μRV).cls U) := by
  obtain ⟨e, he⟩ := gradedIntegration _ (muGradedLift H)
    (directSumLift_surjective _ (muVFPlusProducts H.dim) _ (muLiftLevel_surjective H))
    (muGradedLift_ker H fibers cov)
  exact ⟨e, fun U => by rw [← muGradedLift_cls H U, he]⟩

include H fibers cov Γ in
/-- **Theorem 5.28** on the graded semirings with Γ-valued forms. -/
theorem theorem_5_28_gamma :
    ∃ e : (muGammaVF S).Semiring ≃+* (gammaIspRingCon S).Quotient, ∀ {k} (U : (μΓRV).Obj k),
      e ((muGammaVF S).cls (MuGammaRVObject.lift U)) = (gammaIspRingCon S).mk' ((μΓRV).cls U) := by
  obtain ⟨e, he⟩ := gradedIntegration _ (gammaGradedLift H Γ)
    (directSumLift_surjective _ (muGammaVFPlusProducts H.dim) _ (gammaLiftLevel_surjective H Γ))
    (gammaGradedLift_ker H fibers cov Γ)
  exact ⟨e, fun U => by rw [← gammaGradedLift_cls H Γ U, he]⟩

include H fibers cov in
/-- **Theorem 5.28** on the graded proper RV-form semirings. -/
theorem theorem_5_28_db_graded :
    ∃ e : (muVFDiamond S).Semiring ≃+* (ispDbRingCon S).Quotient, ∀ {k} (U : (μRVdb).Obj k),
      e ((muVFDiamond S).levelPlusToSemiring k (diamondLiftClass H.rv cov U)) =
        (ispDbRingCon S).mk' ((μRVdb).cls U) := by
  obtain ⟨e, he⟩ := gradedIntegration _ (muDbGradedLift H cov)
    (directSumLift_surjective _ (muVFDiamondPlusProducts cov H.dim) _ (muDbLiftLevel_surjective H cov))
    (muDbGradedLift_ker H fibers cov)
  exact ⟨e, fun U => by rw [← muDbGradedLift_cls H cov U, he]⟩

include H fibers cov Γ in
/-- **Theorem 5.28** on the graded proper Γ-form semirings. -/
theorem theorem_5_28_gamma_db :
    ∃ e : (muGammaVFDiamond S).Semiring ≃+* (gammaIspDbRingCon S).Quotient,
      ∀ {k} (U : (μΓRVdb).Obj k), e ((muGammaVFDiamond S).levelPlusToSemiring k
        (gammaDiamondLiftLevel H cov Γ k ((μΓRVdb).lpcls U))) =
          (gammaIspDbRingCon S).mk' ((μΓRVdb).cls U) := by
  obtain ⟨e, he⟩ := gradedIntegration _ (gammaDiamondGradedLift H cov Γ)
    (directSumLift_surjective _ (muGammaVFDiamondPlusProducts cov H.dim) _ (gammaDiamondLiftLevel_surjective H cov Γ))
    (gammaDiamondGradedLift_ker H fibers cov Γ)
  exact ⟨e, fun U => by rw [← gammaDiamondGradedLift_cls H cov Γ U, he]⟩

private theorem image_homogeneous {R V : GradedScissors.{u}} (c : RingCon R.Semiring)
    (e : V.Semiring ≃+* c.Quotient) (k : ℕ) (f : R.LevelPlus k →+ V.LevelPlus k)
    (hs : Function.Surjective f)
    (he : ∀ U : R.Obj k, e (V.levelPlusToSemiring k (f (R.lpcls U))) = c.mk' (R.cls U)) :
    e '' (V.homogeneous k : Set _) = c.mk' '' (R.homogeneous k : Set _) := by
  have h : (e.toRingHom.toAddMonoidHom.comp (V.levelPlusToSemiring k)).comp f =
      c.mk'.toAddMonoidHom.comp (R.levelPlusToSemiring k) :=
    GradedScissors.LevelPlus.addHom_ext fun U => by
      change e (V.levelPlusToSemiring k (f (R.lpcls U))) = c.mk' (R.levelPlusToSemiring k (R.lpcls U))
      rw [GradedScissors.levelPlusToSemiring_lpcls]
      exact he U
  rw [← V.levelPlusToSemiring_mrange k, ← R.levelPlusToSemiring_mrange k]
  ext y
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    obtain ⟨z, rfl⟩ := hs x
    exact ⟨_, ⟨z, rfl⟩, (DFunLike.congr_fun h z).symm⟩
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    exact ⟨_, ⟨f z, rfl⟩, DFunLike.congr_fun h z⟩

/-- The isomorphism for the ordinary RV-form lift identifies the two degree-`k` components. -/
theorem theorem_5_28_graded_homogeneous (k : ℕ) :
    let e := (theorem_5_28_graded H fibers cov).choose
    e '' ((muVF S).homogeneous k : Set _) =
      (ispRingCon S).mk' '' ((μRV).homogeneous k : Set _) := by
  dsimp only
  apply image_homogeneous _ _ k (muLiftLevel H k) (muLiftLevel_surjective H k)
  intro U
  exact (congrArg ((theorem_5_28_graded H fibers cov).choose ∘ (muVF S).levelPlusToSemiring k)
    (muLiftLevel_lpcls H U)).trans ((congrArg (theorem_5_28_graded H fibers cov).choose
      ((muVF S).levelPlusToSemiring_lpcls (MuRVObject.lift U))).trans
      ((theorem_5_28_graded H fibers cov).choose_spec U))

/-- The isomorphism for the proper RV-form lift identifies the two degree-`k` components. -/
theorem theorem_5_28_db_graded_homogeneous (k : ℕ) :
    let e := (theorem_5_28_db_graded H fibers cov).choose
    e '' ((muVFDiamond S).homogeneous k : Set _) =
      (ispDbRingCon S).mk' '' ((μRVdb).homogeneous k : Set _) := by
  dsimp only
  apply image_homogeneous _ _ k (muDbLiftLevel H cov k) (muDbLiftLevel_surjective H cov k)
  intro U
  rw [muDbLiftLevel_lpcls]
  exact (theorem_5_28_db_graded H fibers cov).choose_spec U

/-- The isomorphism for the ordinary Γ-form lift identifies the two degree-`k` components. -/
theorem theorem_5_28_gamma_homogeneous (k : ℕ) :
    let e := (theorem_5_28_gamma H fibers cov Γ).choose
    e '' ((muGammaVF S).homogeneous k : Set _) =
      (gammaIspRingCon S).mk' '' ((μΓRV).homogeneous k : Set _) := by
  dsimp only
  apply image_homogeneous _ _ k (gammaLiftLevel H Γ k) (gammaLiftLevel_surjective H Γ k)
  intro U
  exact (congrArg ((theorem_5_28_gamma H fibers cov Γ).choose ∘ (muGammaVF S).levelPlusToSemiring k)
    (gammaLiftLevel_lpcls H Γ U)).trans ((congrArg (theorem_5_28_gamma H fibers cov Γ).choose
      ((muGammaVF S).levelPlusToSemiring_lpcls (MuGammaRVObject.lift U))).trans
      ((theorem_5_28_gamma H fibers cov Γ).choose_spec U))

/-- The isomorphism for the proper Γ-form lift identifies the two degree-`k` components. -/
theorem theorem_5_28_gamma_db_homogeneous (k : ℕ) :
    let e := (theorem_5_28_gamma_db H fibers cov Γ).choose
    e '' ((muGammaVFDiamond S).homogeneous k : Set _) =
      (gammaIspDbRingCon S).mk' '' ((μΓRVdb).homogeneous k : Set _) := by
  dsimp only
  exact image_homogeneous _ _ k (gammaDiamondLiftLevel H cov Γ k)
    (gammaDiamondLiftLevel_surjective H cov Γ k) (theorem_5_28_gamma_db H fibers cov Γ).choose_spec

end Lifting

end IntegrationTCVF.Section5
