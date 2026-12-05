module

public import TCVFSection5.IntegralsRepresentatives
public import TCVFSection5.IntegralsChangeVariables
public import TCVFSection5.MainTheorems
import all TCVFSection5.IntegralsRepresentatives
import all TCVFSection5.IntegralsChangeVariables
import all TCVFSection4.FormGraph
import all TCVFSection5.DefinableFunctions
import all TCVFSection4.DiamondIsoLift

/-!
# Addition in the proper category

Disjoint sums of proper families preserve the bounded classes and the classes
of their lifts.
-/

public section
noncomputable section

/-! ## Proper addition of representatives -/

section

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4 GeneralizedEuler.Section5
  IntegrationTCVF.Section2 IntegrationTCVF.Section3 IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O} {n : ℕ}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "⊤ₛ" => topSubstructure (L := L) (O := O) (hO := hO.out) (power := P)
local notation "Pt" => fun (m : ℕ) => (Fin n → K) × (Fin m → RV0 O)
variable {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)} {A : Set (Fin n → K)}

private theorem properInvariant_union {m : ℕ} {U V : Set (Pt m)}
    (hU : IsProperInvariant O U) (hV : IsProperInvariant O V) : IsProperInvariant O (U ∪ V) := by
  obtain ⟨β, hβ, hb⟩ := (isBoundedVF_iff _).mp hU.bounded
  obtain ⟨β', _, hb'⟩ := (isBoundedVF_iff _).mp hV.bounded
  obtain ⟨δ, hδ, hd⟩ := (isDoublyBoundedRV_iff _).mp hU.doublyBounded
  obtain ⟨δ', hδ', hd'⟩ := (isDoublyBoundedRV_iff _).mp hV.doublyBounded
  obtain ⟨γ, hγ, hi⟩ := hU.radius
  obtain ⟨γ', hγ', hi'⟩ := hV.radius
  have hmin := lt_min (zero_lt_iff.mpr hδ) (zero_lt_iff.mpr hδ')
  refine ⟨(isBoundedVF_iff _).mpr ⟨max β β', ((zero_lt_iff.mpr hβ).trans_le (le_max_left _ _)).ne', ?_⟩,
    (isDoublyBoundedRV_iff _).mpr ⟨min δ δ', hmin.ne', ?_⟩,
    min γ γ', (lt_min (zero_lt_iff.mpr hγ) (zero_lt_iff.mpr hγ')).ne', fun t => ?_⟩
  · rintro _ ⟨p, hp | hp, rfl⟩ i
    · exact (hb _ ⟨p, hp, rfl⟩ i).trans (le_max_left _ _)
    · exact (hb' _ ⟨p, hp, rfl⟩ i).trans (le_max_right _ _)
  · rintro _ ⟨p, hp | hp, rfl⟩ i
    · exact ⟨(min_le_left _ _).trans (hd _ ⟨p, hp, rfl⟩ i).1,
        (hd _ ⟨p, hp, rfl⟩ i).2.trans (inv_anti₀ hmin (min_le_left _ _))⟩
    · exact ⟨(min_le_right _ _).trans (hd' _ ⟨p, hp, rfl⟩ i).1,
        (hd' _ ⟨p, hp, rfl⟩ i).2.trans (inv_anti₀ hmin (min_le_right _ _))⟩
  · exact isInvariant_iff.mpr fun x y hxy => or_congr
      (isInvariant_iff.mp ((hi t).mono fun _ => min_le_left _ _) _ _ hxy)
      (isInvariant_iff.mp ((hi' t).mono fun _ => min_le_right _ _) _ _ hxy)

private theorem properInvariant_tagPreimage {r s : ℕ} {U : Set (Pt r)}
    (hU : IsProperInvariant O U) (f : (Fin s → RV0 O) → Fin r → RV0 O)
    (guard : (Fin s → RV0 O) → Prop)
    (hcoord : ∀ t, guard t → ∀ j, unsignedValue O (t j) = 1 ∨ ∃ i, t j = f t i) :
    IsProperInvariant O {p : Pt s | guard p.2 ∧ (p.1, f p.2) ∈ U} := by
  obtain ⟨β, hβ, hb⟩ := (isBoundedVF_iff _).mp hU.bounded
  obtain ⟨δ, hδ, hd⟩ := (isDoublyBoundedRV_iff _).mp hU.doublyBounded
  obtain ⟨γ, hγ, hi⟩ := hU.radius
  have hmin := lt_min (zero_lt_iff.mpr hδ) (zero_lt_one' O.ValueGroup)
  refine ⟨(isBoundedVF_iff _).mpr ⟨β, hβ, ?_⟩,
    (isDoublyBoundedRV_iff _).mpr ⟨min δ 1, hmin.ne', ?_⟩, γ, hγ, fun t => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩ i
    exact hb _ ⟨(p.1, f p.2), hp.2, rfl⟩ i
  · rintro _ ⟨p, hp, rfl⟩ i
    rcases hcoord p.2 hp.1 i with he | ⟨j, he⟩
    · rw [he]
      exact ⟨min_le_right _ _, by simpa using inv_anti₀ hmin (min_le_right δ 1)⟩
    · rw [he]
      have h := hd _ ⟨(p.1, f p.2), hp.2, rfl⟩ j
      exact ⟨(min_le_left _ _).trans h.1, h.2.trans (inv_anti₀ hmin (min_le_left _ _))⟩
  · exact isInvariant_iff.mpr fun x y hxy => and_congr_right fun _ =>
      isInvariant_iff.mp (hi (f t)) x y hxy

private theorem properInvariantPair_of_graph {F : OrderedFieldTerms L} {m k : ℕ}
    (cov : CovarianceInputs (L := L) O P F) (Q : ContractionPair (L := L) (P := P) S n m k)
    (hG : IsProperInvariant O Q.graphFamily.carrier) :
    IsProperInvariantPair (L := L) (P := P) Q.carrier Q.form := by
  have hfst : Prod.fst '' Q.graphFamily.carrier = Prod.fst '' Q.carrier := by
    change Prod.fst '' (IntegrationTCVF.Section4.formGraph Q.form '' Q.carrier) = _
    rw [Set.image_image]
    rfl
  refine Q.proper_of_form_radius cov (hfst ▸ hG.bounded) ?_ ?_
  · obtain ⟨δ, hδ, hd⟩ := (isDoublyBoundedRV_iff _).mp hG.doublyBounded
    refine (isDoublyBoundedRV_iff _).mpr ⟨δ, hδ, ?_⟩
    rintro _ ⟨p, hp, rfl⟩ j
    have h := hd _ ⟨IntegrationTCVF.Section4.formGraph Q.form p, ⟨p, hp, rfl⟩, rfl⟩ j.castSucc
    simpa only [IntegrationTCVF.Section4.formGraph, Fin.snoc_castSucc] using h
  · obtain ⟨γ, hγ, hi⟩ := hG.radius
    refine ⟨γ, hγ, fun p hp b hb => ?_⟩
    let t := Fin.snoc (α := fun _ => RV0 O) p.2 (Q.form p)
    have hp' : p.1 ∈ vfFiber Q.graphFamily.carrier t := ⟨p, hp, rfl⟩
    have h := (isInvariant_const_iff hγ).mp (hi t) p.1 hp' hb
    change b ∈ vfFiber (IntegrationTCVF.Section4.formGraph Q.form '' Q.carrier) t at h
    rw [vfFiber_formGraph_image] at h
    have hinit : Fin.init t = p.2 := Fin.init_snoc _ _
    have hlast : t (Fin.last m) = Q.form p := Fin.snoc_last (α := fun _ => RV0 O) _ _
    have he : (b, Fin.init t) = (b, p.2) := Prod.ext rfl hinit
    have hw : Q.form (b, Fin.init t) = t (Fin.last m) := congrFun h.2 0
    exact ⟨he ▸ h.1, (congrArg Q.form he).symm.trans (hw.trans hlast)⟩

private theorem DefFnRep.addPatternBranch_proper {F : OrderedFieldTerms L}
    (cov : CovarianceInputs (L := L) O P F) (R T Z : DefFnRep (L := L) (O := O) (P := P) S A)
    (hm : Z.m ≤ max R.m T.m) (hl : Z.l ≤ max R.l T.l) (c : RV0 O) (hc : unsignedValue O c = 1)
    (hsub : ∀ a t, Z.addBranch hm hl c a t → (a, t) ∈ (R.add T).carrier)
    (hw : ∀ a t (ht : Z.addBranch hm hl c a t),
      (R.add T).form ⟨(a, t), hsub a t ht⟩ = Z.form ⟨(a, Z.addDecode hm hl t), ht.1⟩)
    (hp : ∀ J, IsProperInvariantPair (L := L) (P := P) (Z.patternPair J).carrier (Z.patternPair J).form)
    (J : Finset (Fin (R.add T).m)) :
    IsProperInvariant O {p | p ∈ ((R.add T).patternPair J).graphFamily.carrier ∧
      Z.addBranch hm hl c p.1 ((R.add T).unpackPattern J (Fin.init p.2))} := by
  classical
  let Q := R.add T
  let hm' : Z.m ≤ Q.m := hm
  let J' : Finset (Fin Z.m) := J.preimage (Fin.castLE hm') (Fin.castLE_injective hm').injOn
  let V := Q.patternPair J
  let U := Z.patternPair J'
  let u (t : Fin (J.card + Q.l + 1) → RV0 O) := Q.unpackPattern J (Fin.init t)
  let v (t : Fin (J.card + Q.l + 1) → RV0 O) := Z.addDecode hm hl (u t)
  let f (t : Fin (J.card + Q.l + 1) → RV0 O) : Fin (J'.card + Z.l + 1) → RV0 O :=
    Fin.snoc (α := fun _ => RV0 O) (Z.packPattern J' (v t)) (t (Fin.last (J.card + Q.l)))
  let G (t : Fin (J.card + Q.l + 1) → RV0 O) :=
    Z.addTuple c (v t) = u t ∧ ∀ j : Fin J.card, Fin.init t (Fin.castAdd Q.l j) ≠ 0
  have hs (t) (ht : G t) : RVLeObject.support (v t ∘ Fin.castAdd Z.l) = J' := by
    have hJ := Q.support_unpackPattern J (Fin.init t) ht.2
    ext j
    have hindex : Z.addIndex hm hl (Fin.castAdd Z.l j) = Fin.castAdd Q.l (Fin.castLE hm j) :=
      Fin.addCases_left j
    calc
      j ∈ RVLeObject.support (v t ∘ Fin.castAdd Z.l) ↔ Z.addDecode hm hl (u t) (Fin.castAdd Z.l j) ≠ 0 :=
        RVLeObject.mem_support
      _ ↔ u t (Fin.castAdd Q.l (Fin.castLE hm j)) ≠ 0 :=
        iff_of_eq (congrArg (fun i => u t i ≠ 0) hindex)
      _ ↔ Fin.castLE hm j ∈ RVLeObject.support (u t ∘ Fin.castAdd Q.l) :=
        (RVLeObject.mem_support (y := u t ∘ Fin.castAdd Q.l) (i := Fin.castLE hm j)).symm
      _ ↔ Fin.castLE hm j ∈ J := iff_of_eq (congrArg (fun s => Fin.castLE hm j ∈ s) hJ)
      _ ↔ j ∈ J' := Finset.mem_preimage.symm
  have hchart (a : Fin n → K) (t) (ht : G t) :
      (a, f t) ∈ U.graphFamily.carrier ↔
      ∃ h : (a, v t) ∈ Z.carrier, Z.form ⟨_, h⟩ = t (Fin.last (J.card + Q.l)) := by
    change a ∈ vfFiber (IntegrationTCVF.Section4.formGraph U.form '' U.carrier) (f t) ↔ _
    rw [vfFiber_formGraph_image]
    have he := Z.unpack_packPattern J' (v t) (hs t ht)
    have hhead (j : Fin J'.card) : Z.packPattern J' (v t) (Fin.castAdd Z.l j) ≠ 0 := by
      rw [DefFnRep.packPattern, Fin.append_left]
      have hj : J'.orderEmbOfFin rfl j ∈ RVLeObject.support (v t ∘ Fin.castAdd Z.l) :=
        (hs t ht).symm ▸ J'.orderEmbOfFin_mem rfl j
      exact (RVLeObject.mem_support (y := v t ∘ Fin.castAdd Z.l) (i := J'.orderEmbOfFin rfl j)).mp hj
    change ((a, Fin.init (f t)) ∈ U.carrier ∧
      (fun _ : Fin 1 => U.form (a, Fin.init (f t))) = fun _ : Fin 1 => f t (Fin.last (J'.card + Z.l))) ↔ _
    simp only [f, Fin.init_snoc, Fin.snoc_last]
    constructor
    · rintro ⟨hU, hw⟩
      have hz : (a, v t) ∈ Z.carrier := he ▸ hU.1
      refine ⟨hz, ?_⟩
      let p := (a, Z.packPattern J' (v t))
      have h := Z.patternPair_form_of_mem J' p hU.1
      have heq : (⟨(a, v t), hz⟩ : Z.carrier) = ⟨(p.1, Z.unpackPattern J' p.2), hU.1⟩ :=
        Subtype.ext (Prod.ext rfl he.symm)
      exact (congrArg Z.form heq).trans (h.symm.trans (congrFun hw 0))
    · rintro ⟨hz, hw⟩
      have hz' : (a, Z.unpackPattern J' (Z.packPattern J' (v t))) ∈ Z.carrier := he.symm ▸ hz
      refine ⟨⟨hz', hhead⟩, funext fun _ => ?_⟩
      let p := (a, Z.packPattern J' (v t))
      have heq : (⟨(p.1, Z.unpackPattern J' p.2), hz'⟩ : Z.carrier) = ⟨(a, v t), hz⟩ :=
        Subtype.ext (Prod.ext rfl he)
      exact (Z.patternPair_form_of_mem J' p hz').trans ((congrArg Z.form heq).trans hw)
  have heq : {p : Pt (J.card + Q.l + 1) | p ∈ V.graphFamily.carrier ∧ Z.addBranch hm hl c p.1 (u p.2)} =
      {p : Pt (J.card + Q.l + 1) | G p.2 ∧ (p.1, f p.2) ∈ U.graphFamily.carrier} := by
    ext p
    change (p.1 ∈ vfFiber (IntegrationTCVF.Section4.formGraph V.form '' V.carrier) p.2 ∧ Z.addBranch hm hl c p.1 (u p.2)) ↔ _
    rw [vfFiber_formGraph_image]
    constructor
    · rintro ⟨⟨hV, hVf⟩, hz⟩
      have hg : G p.2 := ⟨hz.2, hV.2⟩
      exact ⟨hg, (hchart _ _ hg).mpr ⟨hz.1, (hw _ _ hz).symm.trans
        ((Q.patternPair_form_of_mem J _ hV.1).symm.trans (congrFun hVf 0))⟩⟩
    · rintro ⟨hg, hU⟩
      obtain ⟨hz, hzform⟩ := (hchart _ _ hg).mp hU
      have hb : Z.addBranch hm hl c p.1 (u p.2) := ⟨hz, hg.1⟩
      exact ⟨⟨⟨hsub _ _ hb, hg.2⟩, funext fun _ =>
        (Q.patternPair_form_of_mem J _ (hsub _ _ hb)).trans ((hw _ _ hb).trans hzform)⟩, hb⟩
  refine heq.symm ▸ properInvariant_tagPreimage ((hp J').isProperInvariant_formGraph cov) f G ?_
  intro t ht j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · exact Or.inr ⟨Fin.last _, (Fin.snoc_last (α := fun _ => RV0 O) _ _).symm⟩
  · refine Fin.addCases (motive := fun i => unsignedValue O (t i.castSucc) = 1 ∨
        ∃ p, t i.castSucc = f t p) (fun i => ?_) (fun i => ?_) i
    · let b := J.orderIsoOfFin rfl i
      have hval : u t (Fin.castAdd Q.l b.val) = t (Fin.castAdd Q.l i).castSucc := by
        simp only [u, unpackPattern, Fin.addCases_left, dite_eq_left b.property,
          show (J.orderIsoOfFin rfl).symm ⟨b.val, b.property⟩ = i from (J.orderIsoOfFin rfl).symm_apply_apply i]
        rfl
      have htag : (if h : b.val.val < Z.m then v t (Fin.castAdd Z.l ⟨b.val.val, h⟩) else 0) =
          t (Fin.castAdd Q.l i).castSucc :=
        (Z.addTuple_struct (m := max R.m T.m) (l := max R.l T.l) c (v t) b.val).symm.trans
          ((congrFun ht.1 (Fin.castAdd Q.l b.val)).trans hval)
      have hnz : t (Fin.castAdd Q.l i).castSucc ≠ 0 := ht.2 i
      have hb : b.val.val < Z.m := by
        by_contra hn
        exact hnz ((dite_eq_right hn).symm.trans htag).symm
      let b' : Fin Z.m := ⟨b.val.val, hb⟩
      have he' : v t (Fin.castAdd Z.l b') = t (Fin.castAdd Q.l i).castSucc :=
        (dite_eq_left hb).symm.trans htag
      have hj : b' ∈ J' := by
        rw [← hs t ht, RVLeObject.mem_support]
        exact fun h => hnz (he'.symm.trans h)
      let i' := (J'.orderIsoOfFin rfl).symm ⟨b', hj⟩
      refine Or.inr ⟨(Fin.castAdd Z.l i').castSucc, ?_⟩
      have hf : f t (Fin.castAdd Z.l i').castSucc = Z.packPattern J' (v t) (Fin.castAdd Z.l i') :=
        Fin.snoc_castSucc (α := fun _ => RV0 O) _ _ _
      have hp : Z.packPattern J' (v t) (Fin.castAdd Z.l i') = v t (Fin.castAdd Z.l (J'.orderEmbOfFin rfl i')) :=
        Fin.append_left _ _ _
      have hi : J'.orderEmbOfFin rfl i' = b' := congrArg Subtype.val ((J'.orderIsoOfFin rfl).apply_symm_apply ⟨b', hj⟩)
      exact he'.symm.trans ((hf.trans (hp.trans (congrArg (v t ∘ Fin.castAdd Z.l) hi))).symm)
    · let L' := max R.l T.l
      have hval (i : Fin Q.l) : u t (Fin.natAdd Q.m i) = t (Fin.natAdd J.card i).castSucc :=
        Fin.addCases_right i
      refine Fin.lastCases (motive := fun i : Fin (L' + 1) => unsignedValue O (t (Fin.natAdd J.card i).castSucc) = 1 ∨
        ∃ p, t (Fin.natAdd J.card i).castSucc = f t p) ?_ (fun i => ?_) i
      · left
        have h : c = t (Fin.natAdd J.card (Fin.last L')).castSucc :=
          (Z.addTuple_last (m := max R.m T.m) (l := L') c (v t)).symm.trans
            ((congrFun ht.1 (Fin.natAdd Q.m (Fin.last L'))).trans (hval (Fin.last L')))
        exact (congrArg (unsignedValue O) h.symm).trans hc
      · have h : (if h : i.val < Z.l then v t (Fin.natAdd Z.m ⟨i.val, h⟩) else 1) =
            t (Fin.natAdd J.card i.castSucc).castSucc :=
          (Z.addTuple_tag (m := max R.m T.m) (l := L') c (v t) i).symm.trans
            ((congrFun ht.1 (Fin.natAdd Q.m i.castSucc)).trans (hval i.castSucc))
        by_cases hi : i.val < Z.l
        · let i' : Fin Z.l := ⟨i.val, hi⟩
          have htag : v t (Fin.natAdd Z.m i') = t (Fin.natAdd J.card i.castSucc).castSucc :=
            (dite_eq_left hi).symm.trans h
          have hf : f t (Fin.natAdd J'.card i').castSucc = Z.packPattern J' (v t) (Fin.natAdd J'.card i') :=
            Fin.snoc_castSucc (α := fun _ => RV0 O) _ _ _
          have hp : Z.packPattern J' (v t) (Fin.natAdd J'.card i') = v t (Fin.natAdd Z.m i') :=
            Fin.append_right _ _ _
          exact Or.inr ⟨(Fin.natAdd J'.card i').castSucc, htag.symm.trans (hf.trans hp).symm⟩
        · have htag : 1 = t (Fin.natAdd J.card i.castSucc).castSucc := (dite_eq_right hi).symm.trans h
          exact Or.inl ((congrArg (unsignedValue O) htag.symm).trans (map_one _))

theorem DefFnRep.add_patternPair_proper {F : OrderedFieldTerms L}
    (cov : CovarianceInputs (L := L) O P F) (R T : DefFnRep (L := L) (O := O) (P := P) S A)
    (hR : ∀ J, IsProperInvariantPair (L := L) (P := P) (R.patternPair J).carrier (R.patternPair J).form)
    (hT : ∀ J, IsProperInvariantPair (L := L) (P := P) (T.patternPair J).carrier (T.patternPair J).form)
    (J : Finset (Fin (R.add T).m)) :
    IsProperInvariantPair (L := L) (P := P) ((R.add T).patternPair J).carrier ((R.add T).patternPair J).form := by
  apply properInvariantPair_of_graph cov ((R.add T).patternPair J)
  have hLeft := addPatternBranch_proper cov R T R (le_max_left _ _) (le_max_left _ _) 1 (map_one _)
    (fun _ _ => Or.inl) (fun _ _ => R.add_form_left T) hR J
  have hRight := addPatternBranch_proper cov R T T (le_max_right _ _) (le_max_right _ _) (rv O (-1))
    (by simp [unsignedValue_rv])
    (fun _ _ => Or.inr) (fun _ _ => R.add_form_right T) hT J
  let Q := R.add T
  let V := Q.patternPair J
  let D₁ : Set (Pt (J.card + Q.l + 1)) := {p | p ∈ V.graphFamily.carrier ∧
    R.addBranch (le_max_left R.m T.m) (le_max_left R.l T.l) 1 p.1 (Q.unpackPattern J (Fin.init p.2))}
  let D₂ : Set (Pt (J.card + Q.l + 1)) := {p | p ∈ V.graphFamily.carrier ∧
    T.addBranch (le_max_right R.m T.m) (le_max_right R.l T.l) (rv O (-1)) p.1 (Q.unpackPattern J (Fin.init p.2))}
  have hUnion : D₁ ∪ D₂ = V.graphFamily.carrier := by
    ext p
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hp
      have h := hp
      change p.1 ∈ vfFiber (IntegrationTCVF.Section4.formGraph V.form '' V.carrier) p.2 at h
      rw [vfFiber_formGraph_image] at h
      exact h.1.1.elim (fun h => Or.inl ⟨hp, h⟩) (fun h => Or.inr ⟨hp, h⟩)
  exact hUnion ▸ (properInvariant_union (U := D₁) (V := D₂) hLeft hRight)

end IntegrationTCVF.Section5

end

/-! ## Addition of proper lift classes -/

section

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
variable {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)} {n : ℕ}
  {A : Set (Fin n → K)}

attribute [local instance] Preorder.topology

private theorem orderEmbOfFin_map_castLE {m M : ℕ} (h : m ≤ M) (J : Finset (Fin m)) :
    ((J.map (Fin.castLEEmb h)).orderEmbOfFin (Finset.card_map (Fin.castLEEmb h)) : Fin J.card → Fin M) =
      Fin.castLE h ∘ J.orderEmbOfFin rfl := by
  symm
  exact Finset.orderEmbOfFin_unique _
    (fun i => Finset.mem_map.mpr ⟨_, J.orderEmbOfFin_mem rfl i, rfl⟩)
    ((Fin.strictMono_castLE h).comp (J.orderEmbOfFin rfl).strictMono)

private theorem DefFnRep.support_addTuple (Z : DefFnRep S A) {m l : ℕ} (hm : Z.m ≤ m)
    (c : RV0 O) (t : Fin (Z.m + Z.l) → RV0 O) :
    RVLeObject.support (Z.addTuple (m := m) (l := l) c t ∘ Fin.castAdd (l + 1)) =
      (RVLeObject.support (t ∘ Fin.castAdd Z.l)).map (Fin.castLEEmb hm) := by
  apply support_eq_map_of_padding hm
  · intro j
    simpa only [Function.comp_apply, Z.addTuple_struct, Fin.val_castLE, dite_eq_left j.isLt]
  · intro j hj
    simp only [Function.comp_apply, Z.addTuple_struct, dite_eq_right (Nat.not_lt.mpr hj)]

private theorem DefFnRep.addPatternBranch_valid (R T Z : DefFnRep S A)
    (hm : Z.m ≤ max R.m T.m) (hl : Z.l ≤ max R.l T.l) (c : RV0 O)
    (J : Finset (Fin (R.add T).m)) {a : Fin n → K}
    {t : Fin (J.card + (R.add T).l) → RV0 O}
    (hn : ∀ i : Fin J.card, t (Fin.castAdd (R.add T).l i) ≠ 0)
    (hb : Z.addBranch hm hl c a ((R.add T).unpackPattern J t)) :
    J = (RVLeObject.support
      (Z.addDecode hm hl ((R.add T).unpackPattern J t) ∘ Fin.castAdd Z.l)).map (Fin.castLEEmb hm) := by
  refine ((R.add T).support_unpackPattern J t hn).symm.trans ?_
  exact (congrArg (fun u => RVLeObject.support (u ∘ Fin.castAdd (R.add T).l)) hb.2).symm.trans
    (Z.support_addTuple hm c _)

private theorem tag_recode_cls_of_cast {k k' : ℕ} (h : k = k')
    (U : (muVFDiamond S).Obj k) (V : (muVFDiamond S).Obj k')
    (f : (Fin U.1.rvArity → RV0 O) → Fin V.1.rvArity → RV0 O)
    (hb : BijOn (fun p => (p.1 ∘ Fin.cast h.symm, f p.2))
      (fromSorted U.1.carrier) (fromSorted V.1.carrier))
    (hd : MixedPred S (GraphOn (fromSorted U.1.carrier) fun p => (p.1 ∘ Fin.cast h.symm, f p.2)))
    (hw : ∀ p ∈ fromSorted U.1.carrier, MuVFObject.formExt U.1 p =
      MuVFObject.formExt V.1 (p.1 ∘ Fin.cast h.symm, f p.2)) :
    (muVFDiamond S).cls U = (muVFDiamond S).cls V := by
  subst k'
  apply GradedScissors.cls_eq_of_iso (C := muVFDiamond S)
  exact ⟨diamondRecodingStep U.2.1 V.2.1 f hd hb.injOn hb.image_eq hw⟩

private def tagCutCarrier {k : ℕ} (U : MuVFObject M₀ S k) (D : Set (Fin U.rvArity → RV0 O)) :=
  U.carrier ∩ {p | p .rv ∈ D}

private theorem tagCut_definable {k : ℕ} (U : MuVFObject M₀ S k)
    {D : Set (Fin U.rvArity → RV0 O)} (hD : isRVSet M₀ S D) :
    SortedDefinableOver M₀ S.carrier (tagCutCarrier U D) :=
  U.definable.inter (DefFnRep.mixedOfRV (I := Fin k) hD)

private abbrev tagCut {k : ℕ} (U : MuVFObject M₀ S k)
    {D : Set (Fin U.rvArity → RV0 O)} (hD : isRVSet M₀ S D) :=
  Section3.MuVFObject.restrict U (tagCutCarrier U D) (tagCut_definable U hD) inter_subset_left

private theorem tagCut_formExt {k : ℕ} (U : MuVFObject M₀ S k)
    {D : Set (Fin U.rvArity → RV0 O)} (hD : isRVSet M₀ S D)
    {p : (Fin k → K) × (Fin U.rvArity → RV0 O)}
    (hp : p ∈ fromSorted (tagCut U hD).carrier) :
    MuVFObject.formExt (tagCut U hD) p = MuVFObject.formExt U p := by
  have h : p ∈ fromSorted U.carrier := hp.1
  exact (MuVFObject.formExt_of_mem (tagCut U hD) hp).trans (MuVFObject.formExt_of_mem U h).symm

private theorem tagCut_proper {F : OrderedFieldTerms L} (cov : CovarianceInputs (L := L) O P F)
    {k : ℕ} (U : (muVFDiamond S).Obj k)
    {D : Set (Fin U.1.rvArity → RV0 O)} (hD : isRVSet M₀ S D) (j : Fin U.1.rvArity)
    (hw : ∀ p ∈ fromSorted U.1.carrier, MuVFObject.formExt U.1 p = p.2 j) :
    MuVFObject.IsProperInvariantObject (tagCut U.1 hD) := by
  apply isProperInvariantObject_of_const cov
  · obtain ⟨γ, hγ, hI⟩ := U.2.1.radius
    exact U.2.1.subset_bounded (fun _ h => h.1) ⟨γ, hγ, fun t =>
      isInvariant_iff.mpr fun a b hab => and_congr_left (fun _ => isInvariant_iff.mp (hI t) a b hab)⟩
  · exact ⟨1, one_ne_zero, fun p hp b _ hb =>
      (tagCut_formExt U.1 hD hb).trans ((hw _ hb.1).trans
        (((tagCut_formExt U.1 hD hp).trans (hw _ hp.1)).symm))⟩

private def DefFnRep.addPatternIndex (Z R T : DefFnRep (L := L) (O := O) (P := P) S A)
    (hm : Z.m ≤ max R.m T.m) (hl : Z.l ≤ max R.l T.l) (J : Finset (Fin Z.m)) :
    Fin (J.card + Z.l) → Fin ((J.map (Fin.castLEEmb hm)).card + (R.add T).l) :=
  Fin.addCases (fun i => Fin.castAdd _ (Fin.cast (Finset.card_map (Fin.castLEEmb hm)).symm i))
    (fun i => Fin.natAdd _ (Fin.castLE (hl.trans (Nat.le_succ _)) i))

private theorem DefFnRep.addPatternIndex_left (Z R T : DefFnRep (L := L) (O := O) (P := P) S A)
    (hm : Z.m ≤ max R.m T.m) (hl : Z.l ≤ max R.l T.l) (J : Finset (Fin Z.m)) (i : Fin J.card) :
    Z.addPatternIndex R T hm hl J (Fin.castAdd Z.l i) =
      Fin.castAdd (R.add T).l (Fin.cast (Finset.card_map (Fin.castLEEmb hm)).symm i) :=
  Fin.addCases_left i

private theorem DefFnRep.addPatternIndex_right (Z R T : DefFnRep (L := L) (O := O) (P := P) S A)
    (hm : Z.m ≤ max R.m T.m) (hl : Z.l ≤ max R.l T.l) (J : Finset (Fin Z.m)) (i : Fin Z.l) :
    Z.addPatternIndex R T hm hl J (Fin.natAdd J.card i) =
      Fin.natAdd (J.map (Fin.castLEEmb hm)).card (Fin.castSucc (Fin.castLE hl i)) := by
  unfold addPatternIndex
  rw [Fin.addCases_right]
  rfl

private theorem DefFnRep.unpackPattern_init_tag (Q : DefFnRep (L := L) (O := O) (P := P) S A)
    (J : Finset (Fin Q.m)) (t : Fin (J.card + Q.l + 1) → RV0 O) (j : Fin Q.l) :
    Q.unpackPattern J (Fin.init t) (Fin.natAdd Q.m j) = t (Fin.natAdd J.card j).castSucc := by
  rw [unpackPattern, Fin.addCases_right]
  rfl

private theorem DefFnRep.add_decode_pattern (Z R T : DefFnRep (L := L) (O := O) (P := P) S A)
    (hm : Z.m ≤ max R.m T.m) (hl : Z.l ≤ max R.l T.l) (J : Finset (Fin Z.m))
    (t : Fin ((J.map (Fin.castLEEmb hm)).card + (R.add T).l) → RV0 O) :
    Z.addDecode hm hl ((R.add T).unpackPattern (J.map (Fin.castLEEmb hm)) t) =
      Z.unpackPattern J (t ∘ Z.addPatternIndex R T hm hl J) := by
  classical
  let Q := R.add T
  let hm' : Z.m ≤ Q.m := hm
  let J' : Finset (Fin Q.m) := J.map (Fin.castLEEmb hm')
  let t' : Fin (J'.card + Q.l) → RV0 O := t
  funext i
  induction i using Fin.addCases with
  | left i =>
    have hidx : Z.addIndex hm hl (Fin.castAdd Z.l i) = Fin.castAdd Q.l (Fin.castLE hm' i) :=
      Fin.addCases_left i
    change Q.unpackPattern J' t' (Z.addIndex hm hl (Fin.castAdd Z.l i)) =
      Z.unpackPattern J (t ∘ Z.addPatternIndex R T hm hl J) (Fin.castAdd Z.l i)
    refine (congrArg (Q.unpackPattern J' t') hidx).trans ?_
    simp only [unpackPattern, Fin.addCases_left, Function.comp_apply]
    have hmemb : Fin.castLE hm' i ∈ J' ↔ i ∈ J := by
      simp only [J', Finset.mem_map, Fin.coe_castLEEmb]
      exact ⟨fun ⟨j, hj, h⟩ => Fin.castLE_injective hm' h ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩
    by_cases hi : i ∈ J
    · rw [dite_eq_left hi, dite_eq_left (hmemb.mpr hi), Z.addPatternIndex_left]
      refine congrArg (t ∘ Fin.castAdd Q.l) (Fin.ext ?_)
      apply (Finset.orderEmbOfFin_eq_orderEmbOfFin_iff
        (s := J') (h := rfl) (h' := Finset.card_map (Fin.castLEEmb hm'))).mp
      rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
      have he := congrFun (orderEmbOfFin_map_castLE hm' J) ((J.orderIsoOfFin rfl).symm ⟨i, hi⟩)
      simpa only [Function.comp_apply, ← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply] using he.symm
    · rw [dite_eq_right hi, dite_eq_right (fun h => hi (hmemb.mp h))]
  | right i =>
    let u : Fin Q.l := Fin.castSucc (Fin.castLE hl i)
    have hidx : Z.addIndex hm hl (Fin.natAdd Z.m i) = Fin.natAdd Q.m u :=
      Fin.addCases_right i
    change Q.unpackPattern J' t' (Z.addIndex hm hl (Fin.natAdd Z.m i)) =
      Z.unpackPattern J (t ∘ Z.addPatternIndex R T hm hl J) (Fin.natAdd Z.m i)
    refine (congrArg (Q.unpackPattern J' t') hidx).trans ?_
    simp only [unpackPattern, Fin.addCases_right, Function.comp_apply, Z.addPatternIndex_right]
    rfl

private theorem DefFnRep.addPatternBranch_cls {F : OrderedFieldTerms L}
    (cov : CovarianceInputs (L := L) O P F) (R T Z : DefFnRep (L := L) (O := O) (P := P) S A)
    (hm : Z.m ≤ max R.m T.m) (hl : Z.l ≤ max R.l T.l) (c : RV0 O)
    (hsub : ∀ a t, Z.addBranch hm hl c a t → (a, t) ∈ (R.add T).carrier)
    (hw : ∀ a t (h : Z.addBranch hm hl c a t), (R.add T).form ⟨_, hsub a t h⟩ =
      Z.form ⟨_, h.1⟩)
    (htag : ∀ a t, (a, t) ∈ (R.add T).carrier →
      t (Fin.natAdd (R.add T).m (Fin.last (max R.l T.l))) = c → Z.addBranch hm hl c a t)
    (J : Finset (Fin Z.m))
    (hU : MuVFObject.IsProperInvariantObject (Z.patternPair J).sharp)
    (hV : MuVFObject.IsProperInvariantObject ((R.add T).patternPair (J.map (Fin.castLEEmb hm))).sharp)
    (hD : isRVSet M₀ S {t : Fin ((J.map (Fin.castLEEmb hm)).card + (R.add T).l + 1) → RV0 O |
      t (Fin.natAdd (J.map (Fin.castLEEmb hm)).card (Fin.last (max R.l T.l))).castSucc = c}) :
    let V : (muVFDiamond S).Obj (n + (J.map (Fin.castLEEmb hm)).card) := ⟨_, hV⟩
    (muVFDiamond S).cls ⟨tagCut V.1 hD,
      tagCut_proper cov V hD (Fin.last _) (fun p hp => MuVFObject.formExt_of_mem _ hp)⟩ =
      (muVFDiamond S).cls ⟨(Z.patternPair J).sharp, hU⟩ := by
  classical
  let Q := R.add T
  let J' := J.map (Fin.castLEEmb hm)
  let V := Q.patternPair J'
  let U := Z.patternPair J
  let Y := tagCut V.sharp hD
  let ρ := Z.addPatternIndex R T hm hl J
  let ψ (t : Fin (J'.card + Q.l + 1) → RV0 O) :=
    Fin.snoc (α := fun _ => RV0 O) (Fin.init t ∘ ρ) (t (Fin.last (J'.card + Q.l)))
  have hlast (t) : ψ t (Fin.last (J.card + Z.l)) = t (Fin.last (J'.card + Q.l)) :=
    Fin.snoc_last (α := fun _ => RV0 O) _ _
  have hd : J'.card = J.card := Finset.card_map _
  have hdeg : n + J'.card = n + J.card := congrArg (n + ·) hd
  let f (p : (Fin (n + J'.card) → K) × (Fin (J'.card + Q.l + 1) → RV0 O)) :=
    (p.1 ∘ Fin.cast hdeg.symm, ψ p.2)
  let aV (p : (Fin (n + J'.card) → K) × (Fin (J'.card + Q.l + 1) → RV0 O)) :=
    p.1 ∘ Fin.castAdd J'.card
  have hfield (p) : (f p).1 ∘ Fin.castAdd J.card = aV p := rfl
  have hdecode (t : Fin (J'.card + Q.l + 1) → RV0 O) :
      Z.unpackPattern J (Fin.init (ψ t)) = Z.addDecode hm hl (Q.unpackPattern J' (Fin.init t)) := by
    rw [show Fin.init (ψ t) = Fin.init t ∘ ρ from Fin.init_snoc _ _]
    exact (Z.add_decode_pattern R T hm hl J (Fin.init t)).symm
  have hfhead (t : Fin (J'.card + Q.l + 1) → RV0 O) (i : Fin J.card) :
      Fin.init (ψ t) (Fin.castAdd Z.l i) = Fin.init t (Fin.castAdd Q.l (Fin.cast hd.symm i)) := by
    exact (congrFun (Fin.init_snoc _ _) _).trans
      (congrArg (Fin.init t) (Z.addPatternIndex_left R T hm hl J i))
  have hbranch {p} (hp : p ∈ fromSorted Y.carrier) :
      Z.addBranch hm hl c (aV p) (Q.unpackPattern J' (Fin.init p.2)) := by
    have h := (V.mem_sharp_change p.1 p.2).mp hp.1
    refine htag _ _ h.1.1 ?_
    exact (Q.unpackPattern_init_tag J' p.2 (Fin.last (max R.l T.l))).trans hp.2
  have hmap : MapsTo f (fromSorted Y.carrier) (fromSorted U.sharp.carrier) := by
    intro p hp
    obtain ⟨hV, hhead, hform⟩ := (V.mem_sharp_change p.1 p.2).mp hp.1
    have hb := hbranch hp
    have hz : ((f p).1 ∘ Fin.castAdd J.card, Z.unpackPattern J (Fin.init (f p).2)) ∈ Z.carrier := by
      rw [hfield, show (f p).2 = ψ p.2 from rfl, hdecode]
      exact hb.1
    refine (U.mem_sharp_change (f p).1 (f p).2).mpr ⟨⟨hz, fun i => ?_⟩, fun i => ?_, ?_⟩
    · exact fun h => hV.2 (Fin.cast hd.symm i) ((hfhead p.2 i).symm.trans h)
    · exact (hhead (Fin.cast hd.symm i)).trans (hfhead p.2 i).symm
    · have he : (⟨(aV p, Z.addDecode hm hl (Q.unpackPattern J' (Fin.init p.2))), hb.1⟩ : Z.carrier) =
          ⟨((f p).1 ∘ Fin.castAdd J.card, Z.unpackPattern J (Fin.init (f p).2)), hz⟩ :=
        Subtype.ext (Prod.ext (hfield p).symm (hdecode p.2).symm)
      exact (hlast p.2).trans (hform.trans ((Q.patternPair_form_of_mem J' _ hV.1).trans
        ((hw _ _ hb).trans ((congrArg Z.form he).trans
          (Z.patternPair_form_of_mem J ((f p).1 ∘ Fin.castAdd J.card, Fin.init (f p).2) hz).symm))))
  have hi : InjOn f (fromSorted Y.carrier) := by
    intro p hp q hq he
    have hv : p.1 = q.1 := by
      funext i
      exact congrFun (congrArg Prod.fst he) (Fin.cast hdeg i)
    have ht : Fin.init p.2 = Fin.init q.2 := by
      apply Q.unpackPattern_injective J'
      have he' : Fin.init (ψ p.2) = Fin.init (ψ q.2) := congrArg (Fin.init ∘ Prod.snd) he
      exact (hbranch hp).2.symm.trans ((congrArg (Z.addTuple c)
        ((hdecode p.2).symm.trans ((congrArg (Z.unpackPattern J) he').trans (hdecode q.2)))).trans
        (hbranch hq).2)
    exact V.eq_of_sharp_coords hp.1 hq.1 hv ht
  have hsurj : SurjOn f (fromSorted Y.carrier) (fromSorted U.sharp.carrier) := by
    rintro ⟨v, t⟩ ht
    obtain ⟨hU, hhead, hform⟩ := (U.mem_sharp_change v t).mp ht
    let a := v ∘ Fin.castAdd J.card
    let w := Z.unpackPattern J (Fin.init t)
    let y := Q.packPattern J' (Z.addTuple (m := Q.m) (l := max R.l T.l) c w)
    have hs : RVLeObject.support (Z.addTuple (m := Q.m) (l := max R.l T.l) c w ∘
        Fin.castAdd Q.l) = J' := (Z.support_addTuple hm c w).trans
      (congrArg (Finset.map (Fin.castLEEmb hm)) (Z.support_unpackPattern J _ hU.2))
    have hy : Q.unpackPattern J' y = Z.addTuple (m := Q.m) (l := max R.l T.l) c w :=
      Q.unpack_packPattern J' _ hs
    have hb : Z.addBranch hm hl c a (Q.unpackPattern J' y) := by
      rw [hy]
      exact Z.addBranch_tuple hm hl c hU.1
    let p : (Fin (n + J'.card) → K) × (Fin (J'.card + Q.l + 1) → RV0 O) :=
      (v ∘ Fin.cast hdeg, Fin.snoc (α := fun _ => RV0 O) y (t (Fin.last (J.card + Z.l))))
    have hz : Fin.init p.2 = y := Fin.init_snoc _ _
    have ha : aV p = a := rfl
    have hraw : Z.addDecode hm hl (Q.unpackPattern J' y) = w :=
      (congrArg (Z.addDecode hm hl) hy).trans (Z.addDecode_addTuple hm hl c w)
    have hψ : Fin.init (ψ p.2) = Fin.init t := Z.unpackPattern_injective J
      ((hdecode p.2).trans ((congrArg (Z.addDecode hm hl ∘ Q.unpackPattern J') hz).trans hraw))
    have hψlast : ψ p.2 (Fin.last (J.card + Z.l)) = t (Fin.last (J.card + Z.l)) :=
      (hlast p.2).trans (Fin.snoc_last (α := fun _ => RV0 O) _ _)
    have he : f p = (v, t) := Prod.ext (by
      funext i
      change v (Fin.cast hdeg (Fin.cast hdeg.symm i)) = v i
      simp) (by
        change ψ p.2 = t
        exact (Fin.snoc_init_self (ψ p.2)).symm.trans
          ((congrArg₂ (Fin.snoc (α := fun _ => RV0 O)) hψ hψlast).trans
            (Fin.snoc_init_self t)))
    refine ⟨p, ⟨(V.mem_sharp_change p.1 p.2).mpr ⟨?_, fun i => ?_, ?_⟩, ?_⟩, he⟩
    · have hyV : (a, y) ∈ V.carrier := ⟨hsub _ _ hb, fun i => by
        let z : Fin (Q.m + Q.l) → RV0 O := Z.addTuple (m := Q.m) (l := max R.l T.l) c w
        have hval : y (Fin.castAdd Q.l i) = (z ∘ Fin.castAdd Q.l) (J'.orderEmbOfFin rfl i) :=
          Fin.append_left (z ∘ Fin.castAdd Q.l ∘ J'.orderEmbOfFin rfl) (z ∘ Fin.natAdd Q.m) i
        have hj : J'.orderEmbOfFin rfl i ∈ RVLeObject.support (z ∘ Fin.castAdd Q.l) :=
          (show RVLeObject.support (z ∘ Fin.castAdd Q.l) = J' from hs).symm ▸
            J'.orderEmbOfFin_mem rfl i
        have hn : (z ∘ Fin.castAdd Q.l) (J'.orderEmbOfFin rfl i) ≠ 0 := RVLeObject.mem_support.mp hj
        exact fun hz => hn (hval.symm.trans hz)⟩
      have he : (a, y) = (p.1 ∘ Fin.castAdd J'.card, Fin.init p.2) := Prod.ext ha.symm hz.symm
      exact he ▸ hyV
    · have hh := (congrFun hψ (Fin.castAdd Z.l (Fin.cast hd i))).symm.trans (hfhead p.2 (Fin.cast hd i))
      change rv O (v (Fin.cast hdeg (Fin.natAdd n i))) = Fin.init p.2 (Fin.castAdd Q.l i)
      exact (hhead (Fin.cast hd i)).trans (hh.trans (congrArg (fun j => Fin.init p.2 (Fin.castAdd Q.l j))
        (Fin.ext rfl)))
    · have hVF := Q.patternPair_form_of_mem J' (a, y) (hsub _ _ hb)
      have hZF : Z.form ⟨(a, w), hU.1⟩ =
          Z.form ⟨(a, Z.addDecode hm hl (Q.unpackPattern J' y)), hb.1⟩ :=
        congrArg Z.form (Subtype.ext (Prod.ext rfl hraw.symm))
      calc
        p.2 (Fin.last (J'.card + Q.l)) = t (Fin.last (J.card + Z.l)) :=
          Fin.snoc_last (α := fun _ => RV0 O) _ _
        _ = U.form (a, Fin.init t) := hform
        _ = Z.form ⟨(a, w), hU.1⟩ := Z.patternPair_form_of_mem J (a, Fin.init t) hU.1
        _ = Z.form ⟨(a, Z.addDecode hm hl (Q.unpackPattern J' y)), hb.1⟩ := hZF
        _ = Q.form ⟨(a, Q.unpackPattern J' y), hsub _ _ hb⟩ := (hw _ _ hb).symm
        _ = V.form (a, y) := hVF.symm
        _ = V.form (p.1 ∘ Fin.castAdd J'.card, Fin.init p.2) :=
          congrArg V.form (Prod.ext ha.symm hz.symm)
    · exact (Q.unpackPattern_init_tag J' p.2 (Fin.last (max R.l T.l))).symm.trans
        ((congrArg (fun u => Q.unpackPattern J' u (Fin.natAdd Q.m (Fin.last (max R.l T.l)))) hz).trans
          (Z.addBranch_last hb))
  have hg : MixedPred S (GraphOn (fromSorted Y.carrier) f) := by
    have hv : MixedPred S (I := Fin (n + J'.card) ⊕ Fin (n + J.card))
        (R := Fin Y.rvArity ⊕ Fin U.sharp.rvArity) (fun v _ => v ∘ Sum.inr = v ∘ Sum.inl ∘ Fin.cast hdeg.symm) :=
      (MixedPred.iInter fun i : Fin (n + J.card) => MixedPred.eq_vf (.inr i) (.inl (Fin.cast hdeg.symm i))).congr
        fun _ _ => funext_iff.symm
    let g : Fin (J.card + Z.l + 1) → Fin (J'.card + Q.l + 1) :=
      Fin.lastCases (Fin.last _) (Fin.castSucc ∘ ρ)
    have hψ (t : Fin Y.rvArity → RV0 O) : ψ t = t ∘ g := by
      funext i
      refine Fin.lastCases (motive := fun i => ψ t i = t (g i)) ?_ (fun j => ?_) i
      · have he : g (Fin.last (J.card + Z.l)) = Fin.last (J'.card + Q.l) := Fin.lastCases_last
        have hs : ψ t (Fin.last (J.card + Z.l)) = t (Fin.last (J'.card + Q.l)) :=
          Fin.snoc_last (α := fun _ => RV0 O) _ _
        exact hs.trans (congrArg t he).symm
      · have he : g j.castSucc = (ρ j).castSucc := Fin.lastCases_castSucc j
        have hs : ψ t j.castSucc = t (ρ j).castSucc := Fin.snoc_castSucc (α := fun _ => RV0 O) _ _ j
        exact hs.trans (congrArg t he).symm
    have ht : MixedPred S (I := Fin (n + J'.card) ⊕ Fin (n + J.card))
        (R := Fin Y.rvArity ⊕ Fin U.sharp.rvArity) (fun _ t => t ∘ Sum.inr = ψ (t ∘ Sum.inl)) := by
      refine (MixedPred.iInter fun i : Fin U.sharp.rvArity => MixedPred.eq_rv (.inr i) (.inl (g i))).congr ?_
      intro _ t
      exact ⟨fun h => (funext h).trans (hψ (t ∘ Sum.inl)).symm,
        fun h => congrFun (h.trans (hψ (t ∘ Sum.inl)))⟩
    exact (((MixedPred.of_set Y.definable).comap Sum.inl Sum.inl).and (hv.and ht)).congr fun _ _ =>
      and_congr_right fun _ => ⟨fun ⟨hv, ht⟩ => Prod.ext hv.symm ht.symm,
        fun h => ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩⟩
  refine tag_recode_cls_of_cast hdeg ⟨Y, _⟩ ⟨U.sharp, hU⟩ ψ ⟨hmap, hi, hsurj⟩ hg ?_
  intro p hp
  change MuVFObject.formExt Y p = MuVFObject.formExt U.sharp (f p)
  calc
    _ = MuVFObject.formExt V.sharp p := tagCut_formExt V.sharp hD hp
    _ = p.2 (Fin.last _) := MuVFObject.formExt_of_mem V.sharp hp.1
    _ = (f p).2 (Fin.last _) := (hlast p.2).symm
    _ = _ := (MuVFObject.formExt_of_mem U.sharp (hmap hp)).symm

private theorem cls_tagCut_add_of_cover {F : OrderedFieldTerms L}
    (cov : CovarianceInputs (L := L) O P F) {k : ℕ} (U : (muVFDiamond S).Obj k)
    {D E : Set (Fin U.1.rvArity → RV0 O)}
    (hD : isRVSet M₀ S D) (hE : isRVSet M₀ S E) (j : Fin U.1.rvArity)
    (hw : ∀ p ∈ fromSorted U.1.carrier, MuVFObject.formExt U.1 p = p.2 j)
    (hdisj : Disjoint D E) (hcover : ∀ p ∈ U.1.carrier, p .rv ∈ D ∨ p .rv ∈ E) :
    (muVFDiamond S).cls U =
      (muVFDiamond S).cls ⟨tagCut U.1 hD, tagCut_proper cov U hD j hw⟩ +
        (muVFDiamond S).cls ⟨tagCut U.1 hE, tagCut_proper cov U hE j hw⟩ := by
  apply GradedScissors.cls_eq_add (C := muVFDiamond S)
  refine ⟨tagCutCarrier U.1 D, tagCutCarrier U.1 E, tagCut_definable U.1 hD,
    tagCut_definable U.1 hE, inter_subset_left, inter_subset_left,
    disjoint_left.mpr (fun _ hd he => disjoint_left.mp hdisj hd.2 he.2), ?_,
    ⟨DiamondStep.refl _ (tagCut_proper cov U hD j hw)⟩,
    ⟨DiamondStep.refl _ (tagCut_proper cov U hE j hw)⟩⟩
  ext p
  exact ⟨fun h => h.elim And.left And.left, fun h =>
    (hcover p h).elim (fun hd => Or.inl ⟨h, hd⟩) (fun he => Or.inr ⟨h, he⟩)⟩

/-- Disjoint tagged union adds the classes of the proper sharp lifts. -/
theorem DefFnRep.sum_patternSharp_add_diamond {F : OrderedFieldTerms L}
    (cov : CovarianceInputs (L := L) O P F) (R T : DefFnRep S A)
    (hR : ∀ J, MuVFObject.IsProperInvariantObject (R.patternPair J).sharp)
    (hT : ∀ J, MuVFObject.IsProperInvariantObject (T.patternPair J).sharp)
    (hQ : ∀ J, MuVFObject.IsProperInvariantObject ((R.add T).patternPair J).sharp) :
    (∑ J : Finset (Fin (R.add T).m), (muVFDiamond S).cls ⟨_, hQ J⟩) =
      (∑ J : Finset (Fin R.m), (muVFDiamond S).cls ⟨_, hR J⟩) +
        (∑ J : Finset (Fin T.m), (muVFDiamond S).cls ⟨_, hT J⟩) := by
  classical
  let Q := R.add T
  let b := max R.l T.l
  let V (J : Finset (Fin Q.m)) : (muVFDiamond S).Obj (n + J.card) :=
    ⟨(Q.patternPair J).sharp, hQ J⟩
  let label (J : Finset (Fin Q.m)) : Fin (J.card + Q.l + 1) :=
    (Fin.natAdd J.card (Fin.last b)).castSucc
  let D (J : Finset (Fin Q.m)) (c : RV0 O) : Set (Fin (J.card + Q.l + 1) → RV0 O) :=
    {t | t (label J) = c}
  have hD₁ (J : Finset (Fin Q.m)) : isRVSet M₀ S (D J 1) :=
    isRVSet_of_mixedPred (DefFnRep.mixedRVOne (label J))
  have hD₂ (J : Finset (Fin Q.m)) : isRVSet M₀ S (D J (rv O (-1))) :=
    isRVSet_of_mixedPred (DefFnRep.mixedRVNegOne (label J))
  let cut (J : Finset (Fin Q.m)) (c : RV0 O) (hc : isRVSet M₀ S (D J c)) :
      (muVFDiamond S).Obj (n + J.card) :=
    ⟨tagCut (V J).1 hc, tagCut_proper cov (V J) hc (Fin.last _) (fun p hp =>
      MuVFObject.formExt_of_mem _ hp)⟩
  have hlabel (J : Finset (Fin Q.m)) (t : Fin (J.card + Q.l + 1) → RV0 O) :
      Q.unpackPattern J (Fin.init t) (Fin.natAdd Q.m (Fin.last b)) = t (label J) := by
    exact Q.unpackPattern_init_tag J t (Fin.last b)
  have hcover (J : Finset (Fin Q.m))
      (p : (Fin (n + J.card) → K) × (Fin (J.card + Q.l + 1) → RV0 O))
      (hp : p ∈ fromSorted (V J).1.carrier) :
      p.2 ∈ D J 1 ∨ p.2 ∈ D J (rv O (-1)) := by
    have h := ((Q.patternPair J).mem_sharp_change p.1 p.2).mp hp
    rcases h.1.1 with hb | hb
    · exact Or.inl ((hlabel J p.2).symm.trans (R.addBranch_last hb))
    · exact Or.inr ((hlabel J p.2).symm.trans (T.addBranch_last hb))
  have hleft a t (h : (a, t) ∈ Q.carrier)
      (ht : t (Fin.natAdd Q.m (Fin.last b)) = 1) :
      R.addBranch (le_max_left R.m T.m) (le_max_left R.l T.l) 1 a t := by
    rcases h with h | h
    · exact h
    · exact (rvNegOne_ne_one ((T.addBranch_last h).symm.trans ht)).elim
  have hright a t (h : (a, t) ∈ Q.carrier)
      (ht : t (Fin.natAdd Q.m (Fin.last b)) = rv O (-1)) :
      T.addBranch (le_max_right R.m T.m) (le_max_right R.l T.l) (rv O (-1)) a t := by
    rcases h with h | h
    · exact (rvNegOne_ne_one (ht.symm.trans (R.addBranch_last h))).elim
    · exact h
  have hsum (Z : DefFnRep S A) (hm : Z.m ≤ Q.m) (hl : Z.l ≤ b) (c : RV0 O)
      (hc : ∀ J, isRVSet M₀ S (D J c)) (hZ : ∀ J, MuVFObject.IsProperInvariantObject (Z.patternPair J).sharp)
      (hsub : ∀ a t, Z.addBranch hm hl c a t → (a,t) ∈ Q.carrier)
      (hw : ∀ a t (h : Z.addBranch hm hl c a t), Q.form ⟨_, hsub a t h⟩ = Z.form ⟨_, h.1⟩)
      (htag : ∀ a t, (a,t) ∈ Q.carrier →
        t (Fin.natAdd Q.m (Fin.last b)) = c → Z.addBranch hm hl c a t) :
      (∑ J : Finset (Fin Q.m), (muVFDiamond S).cls (cut J c (hc J))) =
        ∑ J : Finset (Fin Z.m), (muVFDiamond S).cls ⟨_, hZ J⟩ := by
    let e : Finset (Fin Z.m) ↪ Finset (Fin Q.m) :=
      ⟨Finset.map (Fin.castLEEmb hm), Finset.map_injective _⟩
    let w (J : Finset (Fin Q.m)) := (muVFDiamond S).cls (cut J c (hc J))
    have hzero (J) (hJ : J ∉ Finset.univ.map e) : w J = 0 := by
      apply GradedScissors.cls_eq_zero (C := muVFDiamond S)
      apply Set.eq_empty_of_forall_notMem
      intro p hp
      let x : (Fin (n + J.card) → K) × (Fin (J.card + Q.l + 1) → RV0 O) := (p .vf, p .rv)
      have hx : x ∈ fromSorted (V J).1.carrier := (mem_fromSorted_iff p).mp hp.1
      have ht : x.2 (label J) = c := hp.2
      let t := Fin.init x.2
      obtain ⟨⟨hmem, hn⟩, _, _⟩ := ((Q.patternPair J).mem_sharp_change x.1 x.2).mp hx
      have hb := htag _ _ hmem ((hlabel J x.2).trans ht)
      have he := DefFnRep.addPatternBranch_valid R T Z hm hl c J hn hb
      apply hJ
      exact Finset.mem_map.mpr ⟨_, Finset.mem_univ _, he.symm⟩
    calc
      _ = ∑ J ∈ Finset.univ.map e, w J :=
        (Finset.sum_subset (Finset.subset_univ _) (fun J _ hJ => hzero J hJ)).symm
      _ = ∑ J : Finset (Fin Z.m), w (e J) := Finset.sum_map _ _ _
      _ = _ := Finset.sum_congr rfl fun J _ =>
        DefFnRep.addPatternBranch_cls cov R T Z hm hl c hsub hw htag J (hZ J) (hQ (e J)) (hc (e J))
  calc
    _ = ∑ J : Finset (Fin Q.m),
          ((muVFDiamond S).cls (cut J 1 (hD₁ J)) +
            (muVFDiamond S).cls (cut J (rv O (-1)) (hD₂ J))) := by
      refine Finset.sum_congr rfl fun J _ => ?_
      refine cls_tagCut_add_of_cover cov (V J) (hD₁ J) (hD₂ J) (Fin.last _)
        (fun p hp => MuVFObject.formExt_of_mem (V J).1 hp) ?_ ?_
      · exact disjoint_left.mpr fun _ h₁ h₂ => rvNegOne_ne_one (h₂.symm.trans h₁)
      · exact fun p hp => hcover J (p .vf, p .rv) ((mem_fromSorted_iff p).mp hp)
    _ = _ := by
      rw [Finset.sum_add_distrib]
      exact congrArg₂ (· + ·)
        (hsum R (le_max_left _ _) (le_max_left _ _) 1 hD₁ hR
          (fun _ _ => Or.inl) (fun _ _ => R.add_form_left T) hleft)
        (hsum T (le_max_right _ _) (le_max_right _ _) (rv O (-1)) hD₂ hT
          (fun _ _ => Or.inr) (fun _ _ => R.add_form_right T) hright)

end IntegrationTCVF.Section5

end

/-! ## Classes of bounded RV fibers -/

section

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
variable {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

@[expose] def forgetBoundedLevel (S : SortedSubstructure M₀) (k : ℕ) :
    (muRVdb M₀ S).LevelPlus k →+ (muRV M₀ S).LevelPlus k :=
  GradedScissors.levelPlusMap (muRV M₀ S) (fun U => U.1) (fun _ _ h => h)
    (fun _ _ _ h => h) (fun _ h => h)

private theorem forgetBoundedLevel_cls {k : ℕ} (U : (muRVdb M₀ S).Obj k) :
    forgetBoundedLevel S k ((muRVdb M₀ S).lpcls U) = (muRV M₀ S).lpcls U.1 :=
  GradedScissors.levelPlusMap_lpcls _ _ _ _ _ U

private theorem boundedLevel_hasRepresentative (I : RVAlgebraInputs (L := L) (O := O) (P := P) S)
    (k : ℕ) :
    Function.Surjective (fun U : (muRVdb M₀ S).Obj k => (muRVdb M₀ S).lpcls U) := by
  let C := muRVdb M₀ S
  let M : AddSubmonoid (C.LevelPlus k) :=
    { carrier := range (fun U : C.Obj k => C.lpcls U)
      zero_mem' := by
        let U : Fin 0 → C.Obj k := Fin.elim0
        exact ⟨_, (lpcls_tagSum_db I U).trans (by simp)⟩
      add_mem' := by
        rintro _ _ ⟨U, rfl⟩ ⟨V, rfl⟩
        exact ⟨_, (lpcls_tagSum_db I ![U, V]).trans (by simp [Fin.sum_univ_two])⟩ }
  have hM : M = ⊤ := top_unique (by
    rw [← GradedScissors.LevelPlus.closure_lpcls k]
    exact AddSubmonoid.closure_le.mpr Subset.rfl)
  intro x
  exact show x ∈ M from hM.symm ▸ AddSubmonoid.mem_top x

/-- Inclusion of doubly bounded formed RV classes into ordinary formed RV classes. -/
@[expose] def forgetBoundedClass (I : RVAlgebraInputs (L := L) (O := O) (P := P) S) :
    (muRVdb M₀ S).Semiring →+ (muRV M₀ S).Semiring :=
  directSumLift (muRVdbPlusProducts I.laws I.sat) (forgetBoundedLevel S)

@[simp] theorem forgetBoundedClass_cls (I : RVAlgebraInputs (L := L) (O := O) (P := P) S) {k : ℕ}
    (U : (muRVdb M₀ S).Obj k) :
    forgetBoundedClass I ((muRVdb M₀ S).cls U) = (muRV M₀ S).cls U.1 := by
  change (muRV M₀ S).fromPlusGraded
    (DirectSum.map (forgetBoundedLevel S) ((muRVdbPlusProducts I.laws I.sat).toPlusGraded
      ((muRVdb M₀ S).cls U))) = _
  rw [GradedScissors.PlusProducts.toPlusGraded_cls, DirectSum.map_of, forgetBoundedLevel_cls,
    GradedScissors.fromPlusGraded_of]

theorem forgetBoundedClass_mul (I : RVAlgebraInputs (L := L) (O := O) (P := P) S)
    (x y : (muRVdb M₀ S).Semiring) :
    forgetBoundedClass I (x * y) = forgetBoundedClass I x * forgetBoundedClass I y := by
  let C := muRVdb M₀ S
  let Q := muRVdbPlusProducts I.laws I.sat
  let F := forgetBoundedClass I
  have h {l : ℕ} (V : C.Obj l) (z : C.Semiring) :
      F (z * C.cls V) = F z * F (C.cls V) :=
    DFunLike.congr_fun (Q.semiring_addHom_ext
      (f := F.comp (AddMonoidHom.mulRight (C.cls V)))
      (g := (AddMonoidHom.mulRight (F (C.cls V))).comp F) fun U => by
        change F (C.cls U * C.cls V) = F (C.cls U) * F (C.cls V)
        rw [← GradedScissors.cls_eq_mul (Q.isProduct U V)]
        simp only [F, C, forgetBoundedClass_cls]
        exact cls_prod_rv I.laws I.sat U.1 V.1) z
  exact DFunLike.congr_fun (Q.semiring_addHom_ext
    (f := F.comp (AddMonoidHom.mulLeft x))
    (g := (AddMonoidHom.mulLeft (F x)).comp F) fun V => h V x) y

theorem forgetBoundedClass_injective (I : RVAlgebraInputs (L := L) (O := O) (P := P) S) :
    Function.Injective (forgetBoundedClass I) := by
  have hinj (k : ℕ) : Function.Injective (forgetBoundedLevel S k) := by
    intro x y h
    obtain ⟨U, rfl⟩ := boundedLevel_hasRepresentative I k x
    obtain ⟨V, rfl⟩ := boundedLevel_hasRepresentative I k y
    rw [forgetBoundedLevel_cls, forgetBoundedLevel_cls] at h
    exact (muRVdb_lpcls_eq_iff I).2 ((muRV_lpcls_eq_iff I).1 h)
  exact ((muRVPlusProducts I.laws I.sat).semiringEquiv.symm.injective.comp
    ((DirectSum.map_injective (forgetBoundedLevel S)).2 hinj)).comp
    (muRVdbPlusProducts I.laws I.sat).semiringEquiv.injective

end IntegrationTCVF.Section5

end
