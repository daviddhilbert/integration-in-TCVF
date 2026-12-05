module

public import TCVFSection5.Blowups
public import TCVFSection5.RVProducts
public import TCVFSection5.RVMorphisms
public import TCVFSection5.RVMorphismAlgebra
public import Section5.BlowupCongruence
import TCVFSection3.ZeroPatterns
import TCVFSection3.MonomialSigns
import TCVFSection3.DegreeZeroCategories
import all Section3.TorsorRegularity

/-!
# Elementary measured RV blowups

The shell and marked point describe the fibers of an elementary blowup.
Deletion labels and normalized partial derivatives determine how volume forms
transform when comparing elementary blowups.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5
  IntegrationTCVF.Section2 IntegrationTCVF.Section3 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O} {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

private theorem rv_eq_negOne_iff (t : RV0 O) :
    t = rv O (-1) ↔ t * t = 1 ∧ t ≠ 1 := by
  constructor
  · rintro rfl
    refine ⟨by rw [← map_mul, neg_mul_neg, one_mul, map_one], ?_⟩
    let rvOrder := rvLinearOrder O hO.out
    have hn : rv O (-1) < 0 := (rv_lt_zero_iff O hO.out).mpr neg_one_lt_zero
    have hp : 0 < (1 : RV0 O) := by
      rw [← map_one (rv O)]
      exact (zero_lt_rv_iff O hO.out).mpr zero_lt_one
    exact (hn.trans hp).ne
  · rintro ⟨ht, hne⟩
    have hv : unsignedValue O t ^ 2 = 1 := by
      rw [pow_two, ← map_mul, ht, map_one]
    have hval := (pow_eq_one_iff_of_nonneg (zero_le : 0 ≤ unsignedValue O t)
      (by decide : (2 : ℕ) ≠ 0)).mp hv
    obtain ⟨r, rfl⟩ : t ∈ Set.range (residueRV O) := by
      rw [range_residueRV]
      exact Or.inr hval
    have hr := (residueRV_injective O) (by
      rw [residueRV_mul, residueRV_one]
      exact ht : residueRV O (r * r) = residueRV O 1)
    rcases mul_self_eq_one_iff.mp hr with rfl | rfl
    · exact (hne (residueRV_one O)).elim
    · exact residueRV_neg_one O

private theorem isRVSet_eq_rvSign {J : Type} (i : J) (s : ℤˣ) :
    isRVSet M₀ S {w : J → RV0 O | w i = rvSign (O := O) s} := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · rw [rvSign_one]
    exact isRVSet_eq_param i 1 one_mem_base
  · rw [rvSign_neg_one]
    have hs : isRVSet M₀ S {w : J → RV0 O | w i * w i = 1} := by
      have h := isRVSet_project (isRVSet_inter
        (isRVSet_mul (S := S) (.inl i) (.inl i) (.inr () : J ⊕ Unit))
        (isRVSet_eq_param (.inr () : J ⊕ Unit) 1 one_mem_base))
      convert h using 1
      ext w
      change w i * w i = 1 ↔ ∃ z : Unit → RV0 O, z () = w i * w i ∧ z () = 1
      exact ⟨fun h => ⟨fun _ => 1, h.symm, rfl⟩, fun ⟨_, h₁, h₂⟩ => h₁.symm.trans h₂⟩
    have he : {w : J → RV0 O | w i = rv O (-1)} =
        {w | w i * w i = 1} ∩ {w | w i = 1}ᶜ :=
      Set.ext fun w => rv_eq_negOne_iff (w i)
    rw [he]
    exact isRVSet_inter hs (isRVSet_compl (isRVSet_eq_param (S := S) i 1 one_mem_base))

private theorem multiplier_shell_iff {t s : RV0 O} :
    (s, 1) ∈ multiplierSet O t ↔
      s ≠ 0 ∧ unsignedValue O t ≤ unsignedValue O s ∧ unsignedValue O s < 1 := by
  classical
  by_cases h : t = 0
  · simp [multiplierSet, h, zero_le]
  · simp [multiplierSet, h, rv_one_ne_zero]

private theorem multiplier_mark_iff {t s : RV0 O} :
    (s, 0) ∈ multiplierSet O t ↔ t ≠ 0 ∧ s = markedPoint O t := by
  classical
  by_cases h : t = 0
  · simp [multiplierSet, h, (show (0 : RV0 O) ≠ 1 from Ne.symm rv_one_ne_zero)]
  · simp [multiplierSet, h, (show (0 : RV0 O) ≠ 1 from Ne.symm rv_one_ne_zero)]

private theorem multiplier_tag {t s e : RV0 O} (h : (s, e) ∈ multiplierSet O t) :
    e = 0 ∨ e = 1 := by
  classical
  by_cases ht : t = 0
  · have hs : s ≠ 0 ∧ unsignedValue O s < 1 ∧ e = 1 := by
      simpa only [multiplierSet, ht, if_true, mem_ofPred_eq] using h
    exact Or.inr hs.2.2
  · rcases (show (s ≠ 0 ∧ unsignedValue O t ≤ unsignedValue O s ∧
          unsignedValue O s < 1 ∧ e = 1) ∨ (s = markedPoint O t ∧ e = 0) from by
      simpa only [multiplierSet, if_neg ht, mem_ofPred_eq] using h) with hs | hs
    · exact Or.inr hs.2.2.2
    · exact Or.inl hs.2

private theorem markedPoint_value (a : RV0 O) :
    unsignedValue O (markedPoint O a) = unsignedValue O a := by
  classical
  by_cases h : unsignedValue O a = 1 <;> simp [markedPoint, h]

private theorem markedPoint_ne_zero {a : RV0 O} (ha : a ≠ 0) : markedPoint O a ≠ 0 := by
  classical
  unfold markedPoint
  split
  · exact rv_one_ne_zero
  · exact ha

private abbrev multiplierIndex (a : ℕ) : Fin (a + 2) := Fin.natAdd a (0 : Fin 2)

private abbrev multiplierTagIndex (a : ℕ) : Fin (a + 2) := Fin.natAdd a (1 : Fin 2)

private theorem blowup_point_ext {k : ℕ} {U : MuRVObject M₀ S k} {t : Aperture U}
    {w w' : blowupCarrier U t} (hb : blowupBase U t w = blowupBase U t w')
    (hs : w.val (multiplierIndex U.arity) = w'.val (multiplierIndex U.arity))
    (he : w.val (multiplierTagIndex U.arity) = w'.val (multiplierTagIndex U.arity)) :
    w = w' := by
  apply Subtype.ext
  refine funext (Fin.addCases (fun i => ?_) (Fin.cases hs fun i => ?_))
  · have h := congrArg Subtype.val hb
    rw [blowupBase_val, blowupBase_val] at h
    exact congrFun h i
  · rw [Fin.fin_one_eq_zero i]
    exact he

private def blowup_point {k : ℕ} (U : MuRVObject M₀ S k) (t : Aperture U)
    (x : U.carrier) (s e : RV0 O) (h : (s, e) ∈ multiplierSet O (t.point x)) :
    blowupCarrier U t := by
  refine ⟨Fin.append x.val ![s, e], x, ?_, ?_⟩
  · funext i
    exact (Fin.append_left _ _ i).symm
  · simpa only [Fin.append_right, Matrix.cons_val_zero, Matrix.cons_val_one] using h

private theorem blowupBase_point {k : ℕ} (U : MuRVObject M₀ S k) (t : Aperture U)
    (x : U.carrier) (s e : RV0 O) (h : (s, e) ∈ multiplierSet O (t.point x)) :
    blowupBase U t (blowup_point U t x s e h) = x := by
  apply Subtype.ext
  rw [blowupBase_val]
  funext i
  exact Fin.append_left _ _ i

private theorem finiteDelete_base {d : ℕ} {U : MuRVObject M₀ S (d + 1)}
    {j : Fin (d + 1)} (hj : FiniteDelete U j) (y : Fin d → RV0 O) :
    {x : U.carrier | U.label x ∘ j.succAbove = y}.Finite := by
  apply ((hj y).biUnion (fun a _ => U.finiteFibers a)).subset
  intro x hx
  exact mem_iUnion₂.mpr ⟨U.label x, ⟨mem_range_self x, hx⟩, rfl⟩

private def restrictAperture {k : ℕ} {U : MuRVObject M₀ S k} (t : Aperture U)
    {A : Set (Fin U.arity → RV0 O)} (hA : isRVSet M₀ S A) (hAU : A ⊆ U.carrier) :
    Aperture (U.restrict A hA hAU) where
  point x := t.point ⟨x.val, hAU x.property⟩
  graph := rvGraph_restrict hAU (fun x (_ : Fin 1) => t.point x) t.graph hA
  nonneg _ := t.nonneg _

private theorem finiteDelete_restrict {d : ℕ} {U : MuRVObject M₀ S (d + 1)}
    {j : Fin (d + 1)} (hj : FiniteDelete U j) {A : Set (Fin U.arity → RV0 O)}
    (hA : isRVSet M₀ S A) (hAU : A ⊆ U.carrier) : FiniteDelete (U.restrict A hA hAU) j := by
  intro y
  exact (hj y).subset fun z ⟨⟨x, hx⟩, hz⟩ => ⟨⟨⟨x.val, hAU x.property⟩, hx⟩, hz⟩

private theorem isRVSet_blowup_piece {d : ℕ} {U : MuRVObject M₀ S (d + 1)}
    (j : Fin (d + 1)) (hj : FiniteDelete U j) (t : Aperture U)
    {A : Set (Fin U.arity → RV0 O)} (hA : isRVSet M₀ S A) :
    isRVSet M₀ S ((elementaryBlowup U j hj t).carrier ∩
      {w | w ∘ Fin.castAdd 2 ∈ A}) :=
  isRVSet_inter (elementaryBlowup U j hj t).definable (isRVSet_precomp (Fin.castAdd 2) hA)

private theorem elementaryBlowup_restrict_isomorphic (I : RVRegularityInputs S) {d : ℕ}
    {U : MuRVObject M₀ S (d + 1)} (j : Fin (d + 1)) (hj : FiniteDelete U j) (t : Aperture U)
    {A : Set (Fin U.arity → RV0 O)} (hA : isRVSet M₀ S A) (hAU : A ⊆ U.carrier) :
    ((elementaryBlowup U j hj t).restrict _ (isRVSet_blowup_piece j hj t hA) inter_subset_left).Isomorphic
      (elementaryBlowup (U.restrict A hA hAU) j (finiteDelete_restrict hj hA hAU)
        (restrictAperture t hA hAU)) := by
  let Z := U.restrict A hA hAU
  let t' := restrictAperture t hA hAU
  let B := elementaryBlowup U j hj t
  let C := B.restrict (B.carrier ∩ {w | w ∘ Fin.castAdd 2 ∈ A})
    (isRVSet_blowup_piece j hj t hA) inter_subset_left
  let D := elementaryBlowup Z j (finiteDelete_restrict hj hA hAU) t'
  have he : C.carrier = D.carrier := by
    ext w
    change (w ∈ B.carrier ∧ w ∘ Fin.castAdd 2 ∈ A) ↔ w ∈ blowupCarrier Z t'
    constructor
    · rintro ⟨⟨x, hx, hm⟩, hw⟩
      exact ⟨⟨x.val, hx.symm ▸ hw⟩, hx, hm⟩
    · rintro ⟨x, hx, hm⟩
      exact ⟨⟨⟨x.val, hAU x.property⟩, hx, hm⟩, hx ▸ x.property⟩
  let e : C.carrier ≃ D.carrier := Set.equivOfEq he
  have hg : SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) fun x => (e x).val) :=
    definable_identity_label M₀ S C.definable
  have hbase (x : C.carrier) :
      (⟨(blowupBase Z t' (e x)).val, hAU (blowupBase Z t' (e x)).property⟩ : U.carrier) =
        blowupBase U t ⟨x.val, x.property.1⟩ := by
    apply Subtype.ext
    exact (blowupBase_val Z t' (e x)).trans (blowupBase_val U t ⟨x.val, x.property.1⟩).symm
  refine rvHom_of_perm I.laws I.sat C D e hg 1 (fun x => ?_) (fun x => ?_)
  · change Function.update (U.label ⟨(blowupBase Z t' (e x)).val, _⟩) j
      (x.val (multiplierIndex U.arity) * U.label ⟨(blowupBase Z t' (e x)).val, _⟩ j) =
      Function.update (U.label (blowupBase U t ⟨x.val, x.property.1⟩)) j
        (x.val (multiplierIndex U.arity) * U.label (blowupBase U t ⟨x.val, x.property.1⟩) j) ∘
          (1 : Equiv.Perm (Fin (d + 1)))
    rw [hbase x]
    rfl
  · have hsign : ((Equiv.Perm.sign (1 : Equiv.Perm (Fin (d + 1))) : ℤ) : Residue O) = 1 := by simp
    rw [hsign, residueRV_one, mul_one (M := RV0 O)]
    exact congrArg U.form (hbase x).symm

private theorem lpcls_elementaryBlowup_partition (I : RVAlgebraInputs S) {d n : ℕ}
    {U : MuRVObject M₀ S (d + 1)} (j : Fin (d + 1)) (hj : FiniteDelete U j) (t : Aperture U)
    (A : Fin n → Set (Fin U.arity → RV0 O)) (hA : ∀ i, isRVSet M₀ S (A i))
    (hd : Pairwise fun i i' => Disjoint (A i) (A i')) (hc : (⋃ i, A i) = U.carrier) :
    (muRV M₀ S).lpcls (elementaryBlowup U j hj t) =
      ∑ i, (muRV M₀ S).lpcls (elementaryBlowup (U.restrict (A i) (hA i) (hc ▸ subset_iUnion A i)) j
        (finiteDelete_restrict hj (hA i) (hc ▸ subset_iUnion A i))
        (restrictAperture t (hA i) (hc ▸ subset_iUnion A i))) := by
  let B := elementaryBlowup U j hj t
  let Q (i : Fin n) : Set (Fin B.arity → RV0 O) := B.carrier ∩ {x | x ∘ Fin.castAdd 2 ∈ A i}
  have hQ (i) : isRVSet M₀ S (Q i) := isRVSet_blowup_piece j hj t (hA i)
  have hdQ : Pairwise fun i i' => Disjoint (Q i) (Q i') :=
    fun _ _ hi => Set.disjoint_left.mpr fun _ hx hy => Set.disjoint_left.mp (hd hi) hx.2 hy.2
  have hcQ : (⋃ i, Q i) = B.carrier := by
    apply Subset.antisymm (iUnion_subset fun _ => inter_subset_left)
    intro x hx
    let z : blowupCarrier U t := ⟨x, hx⟩
    have h : x ∘ Fin.castAdd 2 ∈ U.carrier :=
      (blowupBase_val U t z) ▸ (blowupBase U t z).property
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hc.symm ▸ h)
    exact mem_iUnion.mpr ⟨i, hx, hi⟩
  rw [lpcls_rv_partition I B Q hQ hdQ hcQ]
  exact Finset.sum_congr rfl fun i _ => GradedScissors.lpcls_eq_of_iso (C := muRV M₀ S)
    (elementaryBlowup_restrict_isomorphic I.toRVRegularityInputs j hj t (hA i) (hc ▸ subset_iUnion A i))

private def deleteLabel {d : ℕ} (U : MuRVObject M₀ S (d + 1)) (j : Fin (d + 1))
    (hj : FiniteDelete U j) : RVObject M₀ S d where
  arity := U.arity
  carrier := U.carrier
  definable := U.definable
  label x := U.label x ∘ j.succAbove
  graph := rvGraph_comp_coords U.label U.graph j.succAbove
  nonzero x i := U.nonzero x (j.succAbove i)
  finiteFibers y := by
    refine ((hj y).biUnion fun z _ => U.finiteFibers z).subset fun x hx => ?_
    exact mem_iUnion₂.mpr ⟨U.label x, ⟨mem_range_self x, hx⟩, rfl⟩

/-- The projected bijection carries a definable volume form obtained from its normalized
Jacobian, using the same volume form as the source before deletion. -/
theorem exists_deleteLabel_volume (I : RVAlgebraInputs S)
    {T : OrderedFieldTerms L} (hT : InterpretsOrderedFieldTerms (A := K) T)
    {d : ℕ} {U V : MuRVObject M₀ S (d + 1)} (F : U.Hom V) (j j' : Fin (d + 1))
    (hj : FiniteDelete U j) (hj' : FiniteDelete V j') :
    ∃ (ω : V.carrier → RV0 O), (∀ y, ω y ≠ 0) ∧
      SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) fun y (_ : Fin 1) => ω y) ∧
      (∀ x : U.carrier, unsignedValue O (U.form x) = unsignedValue O (ω (F.toEquiv x)) *
        absGammaJacobian O (U.label x ∘ j.succAbove) (V.label (F.toEquiv x) ∘ j'.succAbove)) ∧
      ∃ B : Set (Fin U.arity → RV0 O), isRVSet M₀ S B ∧ RVDimLT O B d ∧
        ∀ x : U.carrier, x.val ∉ B → ∃ J,
          HasNormalizedJacobian O (range fun y : U.carrier =>
            (U.label y ∘ j.succAbove, V.label (F.toEquiv y) ∘ j'.succAbove))
            (U.label x ∘ j.succAbove) (V.label (F.toEquiv x) ∘ j'.succAbove) J ∧
          U.form x = ω (F.toEquiv x) *
            rvJacobian O (U.label x ∘ j.succAbove) (V.label (F.toEquiv x) ∘ j'.succAbove) J := by
  let X : MuRVObject M₀ S d := ⟨deleteLabel U j hj, U.form, U.form_ne_zero, U.form_graph⟩
  let Y := deleteLabel V j' hj'
  let e : X.carrier ≃ Y.carrier := F.toEquiv
  have he : SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) fun x => (e x).val) :=
    F.definable
  have hω (x : X.carrier) : rvJacobian O (X.label x) (X.label x) 1 = 1 := by
    have hn : (∏ i, (X.label x i : RV0 O)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => X.nonzero x i
    rw [rvJacobian, inv_mul_cancel₀ (G₀ := RV0 O) hn, residueRV_one, mul_one (M := RV0 O)]
  let f : X.Hom X := by
    refine ⟨Equiv.refl _, definable_identity_label M₀ S X.definable,
      ⟨labelBoundary X.toRVObject, isRVSet_labelBoundary _, rvDimLT_labelBoundary I.laws I.sat _, ?_⟩, ?_⟩
    · intro x hx
      let x' : X.carrier := x
      refine ⟨1, ?_, ?_⟩
      · have hsign : ((Equiv.Perm.sign (1 : Equiv.Perm (Fin d)) : ℤ) : Residue O) = 1 := by simp
        change HasNormalizedJacobian O (range fun y : X.carrier => (X.label y, X.label y))
          (X.label x') (X.label x') 1
        simpa only [hsign] using hasNormalizedJacobian_perm X.label X.label 1 (fun _ => rfl)
          x' (X.nonzero x') (label_mem_interior X.toRVObject x' hx)
      · change X.form x' = X.form x' * rvJacobian O (X.label x') (X.label x') 1
        rw [hω x', mul_one (M := RV0 O)]
    · intro x
      let x' : X.carrier := x
      change unsignedValue O (X.form x') = unsignedValue O (X.form x') *
        absGammaJacobian O (X.label x') (X.label x')
      have he := absGammaJacobian_perm O (X.nonzero x') (1 : Equiv.Perm (Fin d))
      change absGammaJacobian O (X.label x') (X.label x') = 1 at he
      rw [he, mul_one]
  obtain ⟨ω, hnz, hdef, H, -, hH, -⟩ := IntegrationTCVF.Section4.exists_rvFactorizationHom
    I.laws I.sat I.tsmooth I.section_ I.separate I.rdi I.pure hT f Y e e.symm he
    (definable_rvGraph_inverse e he) (e.self_trans_symm)
  obtain ⟨B, hB, hk, hgen⟩ := H.generic
  refine ⟨ω, hnz, hdef, fun x => ?_, B, hB, hk, fun x hx => ?_⟩
  · have h := H.everywhere x
    rw [hH] at h
    exact h
  · obtain ⟨J, hJ, hw⟩ := hgen x hx
    rw [hH] at hJ hw
    exact ⟨J, hJ, hw⟩

/-- The finite-to-one deletion label is injective on a finite definable partition. -/
theorem exists_delete_partition (I : RVRegularityInputs S) {d : ℕ}
    (U : MuRVObject M₀ S (d + 1)) (j : Fin (d + 1)) (hj : FiniteDelete U j) :
    ∃ (n : ℕ) (A : Fin n → Set (Fin U.arity → RV0 O)),
      (∀ i, isRVSet M₀ S (A i)) ∧ (Pairwise fun i i' => Disjoint (A i) (A i')) ∧
      (⋃ i, A i) = U.carrier ∧ ∀ i (x y : U.carrier), x.val ∈ A i → y.val ∈ A i →
        U.label x ∘ j.succAbove = U.label y ∘ j.succAbove → x = y := by
  let W := deleteLabel U j hj
  let rvOrder := rvLinearOrder O hO.out
  let lt (x y : Fin U.arity → RV0 O) := toLex x < toLex y
  have hlt := canonical_lex_definable (J := L) O hO.out P S (n := U.arity)
  obtain ⟨n, hd, hc⟩ := W.tag_partition lt (fun D hD hanti hne => I.sat D hD hanti hne)
  refine ⟨n, fun i => W.tagPiece lt i.val, fun i => W.tagPiece_definable lt hlt i.val, hd, hc, ?_⟩
  intro i x y hx hy h
  have he := W.tagPiece_injective lt (fun a b => lt_trans a b) (fun _ => lt_irrefl _)
    (fun a b hne => lt_or_gt_of_ne (fun eq => hne (toLex.injective eq))) i.val
    (a₁ := ⟨x.val, hx⟩) (a₂ := ⟨y.val, hy⟩) h
  exact Subtype.ext (congrArg (fun z : W.tagPiece lt i.val => z.val) he)

private theorem interior_delete_preimage {X : Type*} [TopologicalSpace X] {d : ℕ}
    (j : Fin (d + 1)) {B : Set (Fin d → X)} (hB : interior B = ∅) :
    interior ((fun w : Fin (d + 1) → X => w ∘ j.succAbove) ⁻¹' B) = ∅ := by
  let e : X × (Fin d → X) ≃ₜ (Fin (d + 1) → X) :=
    { toEquiv := Fin.insertNthEquiv (fun _ => X) j
      continuous_toFun := continuous_pi (Fin.succAboveCases j
        (by simpa using (continuous_fst : Continuous (Prod.fst : X × (Fin d → X) → X)))
        (fun i => by
          change Continuous (fun a : X × (Fin d → X) =>
            j.insertNth (α := fun _ => X) a.1 a.2 (j.succAbove i))
          simp only [Fin.insertNth_apply_succAbove]
          exact (continuous_apply (A := fun _ : Fin d => X) i).comp (continuous_snd (X := X))))
      continuous_invFun := (continuous_apply j).prodMk (continuous_pi fun i => continuous_apply (j.succAbove i)) }
  have hπ : IsOpenMap (fun w : Fin (d + 1) → X => w ∘ j.succAbove) :=
    isOpenMap_snd.comp e.symm.isOpenMap
  have hπc : Continuous (fun w : Fin (d + 1) → X => w ∘ j.succAbove) :=
    continuous_pi fun _ => continuous_apply _
  rw [← hπ.preimage_interior_eq_interior_preimage hπc, hB, preimage_empty]

open GeneralizedEuler.Section3 in
/-- A small set of deletion labels pulls back to a small set in the elementary blowup. -/
theorem rvDimLT_blowup_delete_preimage (I : RVRegularityInputs S) {d : ℕ}
    (U : MuRVObject M₀ S (d + 1)) (j : Fin (d + 1)) (hj : FiniteDelete U j) (t : Aperture U)
    {B : Set (Fin d → RV0 O)} (hB : isRVSet M₀ S B) (hdB : RVDimLT O B d) :
    ∃ D : Set (Fin (U.arity + 2) → RV0 O), isRVSet M₀ S D ∧ RVDimLT O D (d + 1) ∧
      ∀ x : (elementaryBlowup U j hj t).carrier,
        U.label (blowupBase U t x) ∘ j.succAbove ∈ B → x.val ∈ D := by
  let W := (elementaryBlowup U j hj t).toRVObject
  let C := (fun w : Fin (d + 1) → RV0 O => w ∘ j.succAbove) ⁻¹' B
  have hC : isRVSet M₀ S C := isRVSet_precomp j.succAbove hB
  have hdC : RVDimLT O C (d + 1) := rvDimLT_of_interior_eq_empty
    (interior_delete_preimage j (interior_eq_empty_of_rvDimLT hdB))
  refine ⟨_, isRVSet_label_preimage W hC, rvDimLT_label_preimage_small I.laws I.sat W hC hdC, ?_⟩
  intro x hx
  refine ⟨x.property, ?_⟩
  change (Function.update (U.label (blowupBase U t x)) j _) ∘ j.succAbove ∈ B
  convert hx using 1
  funext i
  exact Function.update_of_ne (Fin.succAbove_ne j i) _ _

private theorem exists_ordinaryBlowup_equiv {d : ℕ} {U V : MuRVObject M₀ S (d + 1)}
    (F : U.Hom V) (j j' : Fin (d + 1)) (hj : FiniteDelete U j) (hj' : FiniteDelete V j') :
    ∃ e : blowupCarrier U (Aperture.zero U) ≃ blowupCarrier V (Aperture.zero V),
      SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) fun x => (e x).val) ∧
      (∀ x, blowupBase V (Aperture.zero V) (e x) = F.toEquiv (blowupBase U (Aperture.zero U) x)) ∧
      ∀ x, (e x).val (multiplierIndex V.arity) = x.val (multiplierIndex U.arity) := by
  let t := Aperture.zero U
  let t' := Aperture.zero V
  let E : U.carrier ≃ V.carrier := F.toEquiv
  let f (x : blowupCarrier U t) : blowupCarrier V t' :=
    blowup_point V t' (E (blowupBase U t x)) (x.val (multiplierIndex U.arity))
      (x.val (multiplierTagIndex U.arity)) x.property.choose_spec.2
  let g (y : blowupCarrier V t') : blowupCarrier U t :=
    blowup_point U t (E.symm (blowupBase V t' y)) (y.val (multiplierIndex V.arity))
      (y.val (multiplierTagIndex V.arity)) y.property.choose_spec.2
  have hf (x) : blowupBase V t' (f x) = E (blowupBase U t x) :=
    blowupBase_point _ _ _ _ _ _
  have hg (y) : blowupBase U t (g y) = E.symm (blowupBase V t' y) :=
    blowupBase_point _ _ _ _ _ _
  have hfs (x) : (f x).val (multiplierIndex V.arity) = x.val (multiplierIndex U.arity) := by
    simp [f, blowup_point]
  have hfe (x) : (f x).val (multiplierTagIndex V.arity) = x.val (multiplierTagIndex U.arity) := by
    simp [f, blowup_point]
  have hgs (y) : (g y).val (multiplierIndex U.arity) = y.val (multiplierIndex V.arity) := by
    simp [g, blowup_point]
  have hge (y) : (g y).val (multiplierTagIndex U.arity) = y.val (multiplierTagIndex V.arity) := by
    simp [g, blowup_point]
  let e : blowupCarrier U t ≃ blowupCarrier V t' :=
    ⟨f, g, fun x => blowup_point_ext
      (by rw [hg, hf, E.symm_apply_apply]) ((hgs (f x)).trans (hfs x)) ((hge (f x)).trans (hfe x)),
      fun y => blowup_point_ext
        (by rw [hf, hg, E.apply_symm_apply]) ((hfs (g y)).trans (hgs y)) ((hfe (g y)).trans (hge y))⟩
  refine ⟨e, ?_, hf, hfs⟩
  let J := Fin (U.arity + 2) ⊕ Fin (V.arity + 2)
  let p : Fin U.arity ⊕ Fin V.arity → J := Sum.map (Fin.castAdd 2) (Fin.castAdd 2)
  have hU : isRVSet M₀ S (blowupCarrier U t) := (elementaryBlowup U j hj t).definable
  have hV : isRVSet M₀ S (blowupCarrier V t') := (elementaryBlowup V j' hj' t').definable
  have hF : isRVSet M₀ S {w : Fin U.arity ⊕ Fin V.arity → RV0 O |
      ∃ x : U.carrier, x.val = w ∘ Sum.inl ∧ (E x).val = w ∘ Sum.inr} := F.definable
  have hD := isRVSet_inter
    (isRVSet_precomp Sum.inl hU)
    (isRVSet_inter (isRVSet_precomp Sum.inr hV)
      (isRVSet_inter (isRVSet_precomp p hF)
        (isRVSet_inter (isRVSet_eq (.inr (multiplierIndex V.arity) : J) (.inl (multiplierIndex U.arity)))
          (isRVSet_eq (.inr (multiplierTagIndex V.arity) : J) (.inl (multiplierTagIndex U.arity))))))
  change isRVSet M₀ S {w : J → RV0 O | ∃ x : blowupCarrier U t,
    x.val = w ∘ Sum.inl ∧ (e x).val = w ∘ Sum.inr}
  convert hD using 1
  ext w
  change (∃ x : blowupCarrier U t, x.val = w ∘ Sum.inl ∧ (e x).val = w ∘ Sum.inr) ↔
    w ∘ Sum.inl ∈ blowupCarrier U t ∧ w ∘ Sum.inr ∈ blowupCarrier V t' ∧
      (∃ u : U.carrier, u.val = w ∘ Sum.inl ∘ Fin.castAdd 2 ∧
        (E u).val = w ∘ Sum.inr ∘ Fin.castAdd 2) ∧
      w (.inr (multiplierIndex V.arity)) = w (.inl (multiplierIndex U.arity)) ∧
      w (.inr (multiplierTagIndex V.arity)) = w (.inl (multiplierTagIndex U.arity))
  constructor
  · rintro ⟨x, hx, hy⟩
    refine ⟨hx ▸ x.property, hy ▸ (e x).property, ⟨blowupBase U t x, ?_, ?_⟩, ?_, ?_⟩
    · exact (blowupBase_val U t x).trans (congrArg (· ∘ Fin.castAdd 2) hx)
    · rw [← hf x, blowupBase_val]
      exact congrArg (· ∘ Fin.castAdd 2) hy
    · exact (congrFun hy _).symm.trans ((hfs x).trans (congrFun hx _))
    · exact (congrFun hy _).symm.trans ((hfe x).trans (congrFun hx _))
  · rintro ⟨hx, hy, ⟨u, hu, hFu⟩, hs, he⟩
    let x : blowupCarrier U t := ⟨w ∘ Sum.inl, hx⟩
    let y : blowupCarrier V t' := ⟨w ∘ Sum.inr, hy⟩
    have hu' : blowupBase U t x = u := Subtype.ext ((blowupBase_val U t x).trans hu.symm)
    have hb : blowupBase V t' (e x) = blowupBase V t' y := by
      rw [show blowupBase V t' (e x) = E (blowupBase U t x) from hf x, hu']
      exact Subtype.ext (hFu.trans (blowupBase_val V t' y).symm)
    exact ⟨x, rfl, congrArg Subtype.val
      (blowup_point_ext hb ((hfs x).trans hs.symm) ((hfe x).trans he.symm))⟩

private theorem exists_ordinaryBlowup_scaled_equiv {d : ℕ}
    {U V : MuRVObject M₀ S (d + 1)} (F : U.Hom V) (j j' : Fin (d + 1))
    (hj : FiniteDelete U j) (hj' : FiniteDelete V j') (m : U.carrier → RV0 O)
    (hm : SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) fun x (_ : Fin 1) => m x))
    (hval : ∀ x, unsignedValue O (m x) = 1) :
    ∃ e : blowupCarrier U (Aperture.zero U) ≃ blowupCarrier V (Aperture.zero V),
      SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) fun x => (e x).val) ∧
      (∀ x, blowupBase V (Aperture.zero V) (e x) = F.toEquiv (blowupBase U (Aperture.zero U) x)) ∧
      ∀ x, (e x).val (multiplierIndex V.arity) =
        m (blowupBase U (Aperture.zero U) x) * x.val (multiplierIndex U.arity) := by
  obtain ⟨e, he, heb, hes⟩ := exists_ordinaryBlowup_equiv F j j' hj hj'
  let t := Aperture.zero U
  let B := blowupCarrier U t
  let s := multiplierIndex U.arity
  let tag := multiplierTagIndex U.arity
  have hne {a : RV0 O} (ha : unsignedValue O a = 1) : a ≠ 0 := by
    intro hz
    exact zero_ne_one ((map_zero (unsignedValue O)).symm.trans (hz ▸ ha))
  have hmul {a q r : RV0 O} (ha : unsignedValue O a = 1)
      (h : (q, r) ∈ multiplierSet O 0) : (a * q, r) ∈ multiplierSet O 0 := by
    have h₀ : (q, r) ∈ multiplierSet O 0 ↔ q ≠ 0 ∧ unsignedValue O q < 1 ∧ r = 1 := by
      simp [multiplierSet]
    have h₁ : (a * q, r) ∈ multiplierSet O 0 ↔
        a * q ≠ 0 ∧ unsignedValue O (a * q) < 1 ∧ r = 1 := by
      simp [multiplierSet]
    obtain ⟨hq, hl, hr⟩ := h₀.mp h
    exact h₁.mpr ⟨mul_ne_zero (hne ha) hq, by rwa [map_mul, ha, one_mul], hr⟩
  let f (x : B) : B :=
    blowup_point U t (blowupBase U t x) (m (blowupBase U t x) * x.val s) (x.val tag)
      (hmul (hval (blowupBase U t x)) x.property.choose_spec.2)
  let g (x : B) : B :=
    blowup_point U t (blowupBase U t x) ((m (blowupBase U t x))⁻¹ * x.val s) (x.val tag)
      (hmul (by rw [unsignedValue_inv, hval, inv_one]) x.property.choose_spec.2)
  have hfb (x : B) : blowupBase U t (f x) = blowupBase U t x := blowupBase_point _ _ _ _ _ _
  have hgb (x : B) : blowupBase U t (g x) = blowupBase U t x := blowupBase_point _ _ _ _ _ _
  have hfs (x : B) : (f x).val s = m (blowupBase U t x) * x.val s := by
    simp [f, blowup_point, s]
  have hgs (x : B) : (g x).val s = (m (blowupBase U t x))⁻¹ * x.val s := by
    simp [g, blowup_point, s]
  have hft (x : B) : (f x).val tag = x.val tag := by simp [f, blowup_point, tag]
  have hgt (x : B) : (g x).val tag = x.val tag := by simp [g, blowup_point, tag]
  let p : B ≃ B :=
    ⟨f, g, fun x => blowup_point_ext ((hgb _).trans (hfb x))
      (by
        show (g (f x)).val s = x.val s
        rw [hgs, hfb, hfs, ← mul_assoc (G := RV0 O),
          inv_mul_cancel₀ (G₀ := RV0 O) (hne (hval (blowupBase U t x))), one_mul (M := RV0 O)])
      ((hgt _).trans (hft x)),
      fun x => blowup_point_ext ((hfb _).trans (hgb x))
        (by
          show (f (g x)).val s = x.val s
          rw [hfs, hgb, hgs, ← mul_assoc (G := RV0 O),
            mul_inv_cancel₀ (G₀ := RV0 O) (hne (hval (blowupBase U t x))), one_mul (M := RV0 O)])
        ((hft _).trans (hgt x))⟩
  have hp : SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) fun x => (p x).val) := by
    let J := Fin (U.arity + 2) ⊕ Fin (U.arity + 2)
    let r : Fin U.arity ⊕ Fin 1 → J ⊕ Fin 1 :=
      Sum.elim (fun i => .inl (.inl (Fin.castAdd 2 i))) Sum.inr
    have hm' : isRVSet M₀ S {w : Fin U.arity ⊕ Fin 1 → RV0 O |
        ∃ u : U.carrier, u.val = w ∘ Sum.inl ∧ (fun _ : Fin 1 => m u) = w ∘ Sum.inr} := hm
    have hB : isRVSet M₀ S B := (elementaryBlowup U j hj t).definable
    have hprod := isRVSet_project (isRVSet_inter (isRVSet_precomp r hm')
      (isRVSet_mul (S := S) (.inr 0 : J ⊕ Fin 1) (.inl (.inl s)) (.inl (.inr s))))
    have hD := isRVSet_inter (isRVSet_precomp (Sum.inl : Fin (U.arity + 2) → J) hB)
      (isRVSet_inter (isRVSet_precomp (Sum.inr : Fin (U.arity + 2) → J) hB)
        (isRVSet_inter (isRVSet_iInter fun i : Fin U.arity =>
          isRVSet_eq (.inr (Fin.castAdd 2 i) : J) (.inl (Fin.castAdd 2 i)))
          (isRVSet_inter (isRVSet_eq (.inr tag : J) (.inl tag)) hprod)))
    change isRVSet M₀ S {w : J → RV0 O | ∃ x : B,
      x.val = w ∘ Sum.inl ∧ (p x).val = w ∘ Sum.inr}
    convert hD using 1
    ext w
    change (∃ x : B, x.val = w ∘ Sum.inl ∧ (p x).val = w ∘ Sum.inr) ↔
      w ∘ Sum.inl ∈ B ∧ w ∘ Sum.inr ∈ B ∧
        w ∈ (⋂ i : Fin U.arity, {v : J → RV0 O | v (.inr (Fin.castAdd 2 i)) = v (.inl (Fin.castAdd 2 i))}) ∧
        w (.inr tag) = w (.inl tag) ∧
        ∃ c : Fin 1 → RV0 O, (∃ u : U.carrier,
          u.val = w ∘ Sum.inl ∘ Fin.castAdd 2 ∧ (fun _ : Fin 1 => m u) = c) ∧
          w (.inr s) = c 0 * w (.inl s)
    simp only [mem_iInter, mem_ofPred_eq]
    constructor
    · rintro ⟨x, hx, hy⟩
      have hb : (p x).val ∘ Fin.castAdd 2 = x.val ∘ Fin.castAdd 2 :=
        (blowupBase_val U t (p x)).symm.trans
          ((congrArg Subtype.val (hfb x)).trans (blowupBase_val U t x))
      refine ⟨hx ▸ x.property, hy ▸ (p x).property, fun i => ?_, ?_,
        fun _ => m (blowupBase U t x), ⟨blowupBase U t x, ?_, rfl⟩, ?_⟩
      · exact (congrFun hy _).symm.trans ((congrFun hb i).trans (congrFun hx _))
      · exact (congrFun hy _).symm.trans ((hft x).trans (congrFun hx _))
      · exact (blowupBase_val U t x).trans (congrArg (· ∘ Fin.castAdd 2) hx)
      · exact (congrFun hy _).symm.trans ((hfs x).trans (congrArg (m (blowupBase U t x) * ·) (congrFun hx _)))
    · rintro ⟨hx, hy, hb, ht, c, ⟨u, hu, hc⟩, hs⟩
      let x : B := ⟨w ∘ Sum.inl, hx⟩
      let y : B := ⟨w ∘ Sum.inr, hy⟩
      have hbu : blowupBase U t x = u :=
        Subtype.ext ((blowupBase_val U t x).trans hu.symm)
      have hby : blowupBase U t (p x) = blowupBase U t y := by
        change blowupBase U t (f x) = blowupBase U t y
        rw [hfb]
        apply Subtype.ext
        rw [blowupBase_val, blowupBase_val]
        exact funext fun i => (hb i).symm
      have hpval : (p x).val s = y.val s := by
        change (f x).val s = w (.inr s)
        rw [hfs, hbu]
        exact (congrArg (· * w (.inl s)) (congrFun hc 0)).trans hs.symm
      exact ⟨x, rfl, congrArg Subtype.val (blowup_point_ext hby hpval ((hft x).trans ht.symm))⟩
  refine ⟨p.trans e, ?_, fun x => ?_, fun x => ?_⟩
  · change SortedDefinableOver M₀ S.carrier
      (rvGraph (X := CanonicalSort O) fun x : B => (e (p x)).val)
    exact definable_rvGraph_comp (M := M₀) (A := S.carrier) (D := B) (B := B)
      (C := blowupCarrier V (Aperture.zero V)) (fun x : B => p x) (fun x : B => e x) hp he
  · exact (heb (p x)).trans (congrArg F.toEquiv (hfb x))
  · exact (hes (p x)).trans (hfs x)

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem prod_update_mul {d : ℕ} (a : Fin (d + 1) → RV0 O) (j : Fin (d + 1)) (s : RV0 O) :
    (∏ i, Function.update a j (s * a j) i) = s * ∏ i, a i := by
  calc
    _ = (s * a j) * ∏ i : Fin d, a (j.succAbove i) := by
      rw [Fin.prod_univ_succAbove _ j, Function.update_self]
      congr 1
      exact Finset.prod_congr rfl fun i _ => Function.update_of_ne (j.succAbove_ne i) _ _
    _ = _ := by rw [Fin.prod_univ_succAbove _ j, mul_assoc (G := RV0 O)]

section BlowupPartials

open GeneralizedEuler.Section3 Filter Topology
open scoped IntegrationTCVF.Section3

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem normalizedChart_update_eq {n : ℕ} (a : Fin n → RV0 O) (i : Fin n) (r : Residue O) :
    normalizedChart O a (Function.update 1 i r) = Function.update a i (a i * residueRV O r) := by
  funext j
  by_cases h : j = i
  · subst j
    simp only [normalizedChart, Function.update_self]
  · simp only [normalizedChart, Function.update_of_ne h, Pi.one_apply, residueRV_one, mul_one (M := RV0 O)]

private theorem tendsto_normalizedChart_update {n : ℕ} {a : Fin n → RV0 O} (ha : ∀ i, a i ≠ 0)
    (i : Fin n) : Tendsto (fun r => normalizedChart O a (Function.update 1 i r)) (𝓝 1) (𝓝 a) := by
  refine tendsto_pi_nhds.mpr fun j => ?_
  by_cases h : j = i
  · subst j
    have h₁ : Tendsto (residueRV O) (𝓝 1) (𝓝 (residueRV O 1)) :=
      (continuousAt_residueRV (O := O) (r := 1) one_ne_zero).tendsto
    rw [residueRV_one] at h₁
    have h₂ := ((continuous_rv_mul (ha i)).tendsto 1).comp h₁
    simpa only [normalizedChart, Function.update_self, Function.comp_def, mul_one (M := RV0 O)] using h₂
  · simp only [normalizedChart, Function.update_of_ne h, Pi.one_apply, residueRV_one, mul_one (M := RV0 O)]
    exact tendsto_const_nhds

/-- The column for the blown-up source coordinate is zero off the blown-up target row.
Deleting that row and column leaves the projected derivative. -/
theorem det_normalizedPartials_of_blowup {d : ℕ} (j j' : Fin (d + 1))
    {a b : Fin (d + 1) → RV0 O} (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    {C : Set ((Fin (d + 1) → RV0 O) × (Fin (d + 1) → RV0 O))}
    {Z : Set ((Fin d → RV0 O) × (Fin d → RV0 O))} (hab : (a, b) ∈ C)
    (hZ : ∀ p ∈ C, (p.1 ∘ j.succAbove, p.2 ∘ j'.succAbove) ∈ Z)
    {c : RV0 O} (hline : ∀ p ∈ C, p.1 ∘ j.succAbove = a ∘ j.succAbove → p.2 j' = c * p.1 j)
    {f : (Fin (d + 1) → RV0 O) → Fin (d + 1) → RV0 O}
    {g : (Fin d → RV0 O) → Fin d → RV0 O}
    (hf : IsLocalFunctionAt O C a b f) (hfc : ContinuousAt f a)
    (hg : IsLocalFunctionAt O Z (a ∘ j.succAbove) (b ∘ j'.succAbove) g)
    {D : Matrix (Fin (d + 1)) (Fin (d + 1)) (Residue O)}
    {E : Matrix (Fin d) (Fin d) (Residue O)}
    (hD : HasNormalizedPartials O f a D) (hE : HasNormalizedPartials O g (a ∘ j.succAbove) E) :
    D.det = (-1 : Residue O) ^ (j'.val + j.val) * E.det := by
  classical
  obtain ⟨A, B, oA, _, haA, hbB, hfB, hfg⟩ := hf
  obtain ⟨A', B', oA', oB', haA', hbB', _, hgg⟩ := hg
  have hfa : f a = b := ((hfg a haA b hbB).mp hab).symm
  have hga : g (a ∘ j.succAbove) = b ∘ j'.succAbove :=
    ((hgg _ haA' _ hbB').mp (hZ _ hab)).symm
  have hπ : Continuous (fun u : Fin (d + 1) → RV0 O => u ∘ j.succAbove) :=
    continuous_pi fun i => continuous_apply (j.succAbove i)
  have hπ' : Continuous (fun u : Fin (d + 1) → RV0 O => u ∘ j'.succAbove) :=
    continuous_pi fun i => continuous_apply (j'.succAbove i)
  have hB' : (fun u => f u ∘ j'.succAbove) ⁻¹' B' ∈ 𝓝 a :=
    (hπ'.continuousAt.comp hfc).preimage_mem_nhds (by simpa only [Function.comp_apply, hfa] using oB'.mem_nhds hbB')
  have hproj : (fun u => f u ∘ j'.succAbove) =ᶠ[𝓝 a] (fun u => g (u ∘ j.succAbove)) := by
    filter_upwards [oA.mem_nhds haA, hπ.continuousAt.preimage_mem_nhds (oA'.mem_nhds haA'), hB'] with u hu hu' hv'
    exact (hgg _ hu' _ hv').mp (hZ _ ((hfg _ hu _ (hfB hu)).mpr rfl))
  have hminor : D.submatrix j'.succAbove j.succAbove = E := by
    ext i l
    have hd := hD (j'.succAbove i) (j.succAbove l)
    rw [hfa] at hd
    have he := hE i l
    rw [hga] at he
    refine (hasOrderDerivativeAt_congr_nhds hd ?_).unique he
    filter_upwards [hproj.comp_tendsto (tendsto_normalizedChart_update ha (j.succAbove l))] with r hr
    have hsrc : normalizedChart O a (Function.update 1 (j.succAbove l) r) ∘ j.succAbove =
        normalizedChart O (a ∘ j.succAbove) (Function.update 1 l r) := by
      rw [normalizedChart_update_eq, normalizedChart_update_eq]
      funext i
      by_cases hi : i = l
      · subst i
        simp only [Function.comp_apply, Function.update_self]
      · simp only [Function.comp_apply, Function.update_of_ne hi,
          Function.update_of_ne (fun h => hi (Fin.succAbove_right_injective h))]
    exact congrArg (fun y : Fin d → RV0 O => rvResidue O (y i / b (j'.succAbove i)))
      ((congrArg id hr).trans (congrArg g hsrc))
  have hsrc (r : Residue O) : normalizedChart O a (Function.update 1 j r) ∘ j.succAbove =
      a ∘ j.succAbove := by
    rw [normalizedChart_update_eq]
    exact funext fun i => Function.update_of_ne (j.succAbove_ne i) _ _
  have hzero (i : Fin d) : D (j'.succAbove i) j = 0 := by
    have hd := hD (j'.succAbove i) j
    rw [hfa] at hd
    refine (hasOrderDerivativeAt_congr_nhds hd ?_).unique (hasOrderDerivativeAt_const (1 : Residue O) 1)
    filter_upwards [hproj.comp_tendsto (tendsto_normalizedChart_update ha j)] with r hr
    have he : (f (normalizedChart O a (Function.update 1 j r))) (j'.succAbove i) = b (j'.succAbove i) := by
      exact congrFun (hr.trans ((congrArg g (hsrc r)).trans hga)) i
    rw [he, div_self (G₀ := RV0 O) (hb _)]
    exact (residueRV_one O) ▸ rvResidue_residueRV O 1
  have hone : D j' j = 1 := by
    have hd := hD j' j
    rw [hfa] at hd
    refine (hasOrderDerivativeAt_congr_nhds hd ?_).unique (hasOrderDerivativeAt_id (1 : Residue O))
    filter_upwards [tendsto_normalizedChart_update ha j (oA.mem_nhds haA)] with r hr
    have hq := hline _ ((hfg _ hr _ (hfB hr)).mpr rfl) (hsrc r)
    change f (normalizedChart O a (Function.update 1 j r)) j' =
      c * normalizedChart O a (Function.update 1 j r) j at hq
    have he : b j' = c * a j := hline _ hab rfl
    rw [hq, normalizedChart_update_eq, Function.update_self, ← mul_assoc (G := RV0 O),
      ← he, rv_mul_div_cancel_left O (hb j'), rvResidue_residueRV]
  rw [Matrix.det_succ_column D j, Finset.sum_eq_single j', hone, mul_one, hminor]
  · intro i _ hi
    obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hi
    rw [hzero, mul_zero, zero_mul]
  · simp

private theorem exists_local_normalized_partials {k : ℕ}
    {C : Set ((Fin k → RV0 O) × (Fin k → RV0 O))} {u v : Fin k → RV0 O}
    (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0) (hC : (u, v) ∈ C)
    (hloc : IsLocalBijectionAt C u v) {J : Residue O} (hJ : HasNormalizedJacobian O C u v J) :
    ∃ f D, IsLocalFunctionAt O C u v f ∧ ContinuousAt f u ∧ HasNormalizedPartials O f u D ∧ D.det = J := by
  obtain ⟨A, B, f, -, oA, oB, huA, hvB, hfB, -, -, hf, -, hfg⟩ := hloc
  have hf₀ : IsLocalFunctionAt O C u v f := ⟨A, B, oA, oB, huA, hvB, hfB, hfg⟩
  have hfc := hf.continuousAt (oA.mem_nhds huA)
  have he := ((hfg u huA v hvB).mp hC).symm
  have hD := (IntegrationTCVF.Section4.normalizedRVDet_iff_hasNormalizedJacobian hu hv hC hf₀ hfc J).mpr hJ
  obtain ⟨D, hD, hdet⟩ := hD
  refine ⟨f, D, hf₀, hfc, fun i j => ?_, (residueRV_injective O hdet).symm⟩
  rw [he]
  have ht (r : Fin k → Residue O) : torChart O u r = normalizedChart O u r := by
    unfold torChart normalizedChart
    rfl
  have hfun : (fun s : Residue O => torConj O u v f (Function.update 1 j s) i) =
      fun s => rvResidue O (f (normalizedChart O u (Function.update 1 j s)) i / v i) := by
    funext s
    unfold torConj torCoord
    rw [ht]
  exact hfun ▸
    (IntegrationTCVF.Section4.normalizedRVSlope_iff_of_local hu hv hC hf₀ hfc i j (D i j)).mp (hD i j)

end BlowupPartials

private theorem rvGraph_scalar_op {n : ℕ} {A : Set (Fin n → RV0 O)} {f g : A → RV0 O}
    (hf : SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) fun x (_ : Fin 1) => f x))
    (hg : SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) fun x (_ : Fin 1) => g x))
    (op : RV0 O → RV0 O → RV0 O)
    (hop : ∀ {J : Type} (a b c : J), isRVSet M₀ S {w : J → RV0 O | w c = op (w a) (w b)}) :
    SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) fun x (_ : Fin 1) => op (f x) (g x)) := by
  let I := Fin n ⊕ Fin 1
  let J := I ⊕ Bool
  let a : J := .inr false
  let b : J := .inr true
  let c : J := .inl (.inr 0)
  have hf' : isRVSet M₀ S {w : I → RV0 O | ∃ h : w ∘ Sum.inl ∈ A, w (.inr 0) = f ⟨_, h⟩} := by
    rw [DegreeZero.rvGraph_form_eq] at hf
    exact hf
  have hg' : isRVSet M₀ S {w : I → RV0 O | ∃ h : w ∘ Sum.inl ∈ A, w (.inr 0) = g ⟨_, h⟩} := by
    rw [DegreeZero.rvGraph_form_eq] at hg
    exact hg
  have h := isRVSet_project (I := I) (J := Bool)
    (isRVSet_inter (isRVSet_precomp (Sum.elim (Sum.inl ∘ Sum.inl) (fun _ => a)) hf')
      (isRVSet_inter (isRVSet_precomp (Sum.elim (Sum.inl ∘ Sum.inl) (fun _ => b)) hg') (hop a b c)))
  rw [DegreeZero.rvGraph_form_eq]
  change isRVSet M₀ S {w : I → RV0 O | ∃ h : w ∘ Sum.inl ∈ A, w (.inr 0) = op (f ⟨_, h⟩) (g ⟨_, h⟩)}
  convert h using 1
  ext w
  change (∃ h : w ∘ Sum.inl ∈ A, w (.inr 0) = op (f ⟨_, h⟩) (g ⟨_, h⟩)) ↔
    ∃ y : Bool → RV0 O, (∃ h : w ∘ Sum.inl ∈ A, y false = f ⟨_, h⟩) ∧
      (∃ h : w ∘ Sum.inl ∈ A, y true = g ⟨_, h⟩) ∧ w (.inr 0) = op (y false) (y true)
  constructor
  · rintro ⟨hw, he⟩
    exact ⟨fun t => if t then g ⟨_, hw⟩ else f ⟨_, hw⟩, ⟨hw, rfl⟩, ⟨hw, rfl⟩, he⟩
  · rintro ⟨_, ⟨hf, h₀⟩, ⟨hg, h₁⟩, h₂⟩
    rw [h₀, h₁] at h₂
    exact ⟨hf, h₂⟩

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem absGammaJacobian_delete {d : ℕ} (u v : Fin (d + 1) → RV0 O) (j j' : Fin (d + 1)) :
    absGammaJacobian O u v = unsignedValue O (v j' / u j) *
      absGammaJacobian O (u ∘ j.succAbove) (v ∘ j'.succAbove) := by
  simp only [IntegrationTCVF.Section4.absGammaJacobian_eq]
  rw [Fin.prod_univ_succAbove v j', Fin.prod_univ_succAbove u j, ← map_mul]
  congr 1
  simp only [Function.comp_apply, div_eq_mul_inv (G := RV0 O), mul_inv_rev (G := RV0 O), mul_assoc (G := RV0 O),
    mul_left_comm (G := RV0 O), mul_comm (G := RV0 O)]

/-- The multiplier correction has unsigned value one. Its generic identity compensates for
the projected Jacobian and the sign from deleting different coordinates. -/
theorem exists_blowup_multiplier (I : RVAlgebraInputs S)
    {T : OrderedFieldTerms L} (hT : InterpretsOrderedFieldTerms (A := K) T)
    {d : ℕ} {U V : MuRVObject M₀ S (d + 1)} (F : U.Hom V) (j j' : Fin (d + 1))
    (hj : FiniteDelete U j) (hj' : FiniteDelete V j') (s : ℤˣ) :
    ∃ m : U.carrier → RV0 O, (∀ x, unsignedValue O (m x) = 1) ∧
      SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) fun x (_ : Fin 1) => m x) ∧
      ∃ B : Set (Fin U.arity → RV0 O), isRVSet M₀ S B ∧ RVDimLT O B d ∧
        ∀ x : U.carrier, x.val ∉ B → ∃ J,
          HasNormalizedJacobian O (range fun y : U.carrier =>
            (U.label y ∘ j.succAbove, V.label (F.toEquiv y) ∘ j'.succAbove))
            (U.label x ∘ j.succAbove) (V.label (F.toEquiv x) ∘ j'.succAbove) J ∧
          U.form x * U.label x j = V.form (F.toEquiv x) * (m x * V.label (F.toEquiv x) j') *
            (rvJacobian O (U.label x ∘ j.succAbove) (V.label (F.toEquiv x) ∘ j'.succAbove) J * rvSign s) := by
  obtain ⟨ω, hn, hω, hval, B, hB, hk, hgen⟩ := exists_deleteLabel_volume I hT F j j' hj hj'
  let e : U.carrier ≃ V.carrier := F.toEquiv
  let c : RV0 O := rvSign s
  have hc : unsignedValue O c = 1 := unsignedValue_residueRV_units O s
  have hcn : c ≠ 0 := fun h => zero_ne_one (by simpa only [h, map_zero] using hc)
  let D (x : U.carrier) : RV0 O := V.form (e x) * V.label (e x) j' * c
  let m (x : U.carrier) : RV0 O := ω (e x) * U.label x j / D x
  have hd (x : U.carrier) : D x ≠ 0 := by
    have hz : (V.form (e x) * V.label (e x) j' : RV0 O) ≠ 0 :=
      mul_ne_zero (V.form_ne_zero (e x)) (V.nonzero (e x) j')
    exact mul_ne_zero hz hcn
  refine ⟨m, ?_, ?_, B, hB, hk, ?_⟩
  · intro x
    have h := (hval x).symm.trans (F.everywhere x)
    change unsignedValue O (ω (e x)) *
      absGammaJacobian O (U.label x ∘ j.succAbove) (V.label (e x) ∘ j'.succAbove) =
      unsignedValue O (V.form (e x)) * absGammaJacobian O (U.label x) (V.label (e x)) at h
    rw [absGammaJacobian_delete _ _ j j', ← mul_assoc] at h
    have hJ : absGammaJacobian O (U.label x ∘ j.succAbove) (V.label (e x) ∘ j'.succAbove) ≠ 0 := by
      rw [IntegrationTCVF.Section4.absGammaJacobian_eq]
      apply (map_ne_zero (G₀ := RV0 O) (unsignedValue O)).mpr
      exact div_ne_zero (G₀ := RV0 O) (Finset.prod_ne_zero_iff.mpr fun i _ => V.nonzero (e x) _)
        (Finset.prod_ne_zero_iff.mpr fun i _ => U.nonzero x _)
    have hω' := mul_right_cancel₀ hJ h
    have hv : unsignedValue O (V.form (e x)) * unsignedValue O (V.label (e x) j') ≠ 0 :=
      mul_ne_zero (unsignedValue_ne_zero O (V.form_ne_zero _)) (unsignedValue_ne_zero O (V.nonzero _ _))
    have hD : unsignedValue O (D x) = unsignedValue O (V.form (e x)) * unsignedValue O (V.label (e x) j') := by
      simp only [D, map_mul, hc, mul_one]
    have he : m x * D x = ω (e x) * U.label x j := div_mul_cancel₀ (G₀ := RV0 O) _ (hd x)
    have hprod := ((unsignedValue O).map_mul (m x) (D x)).symm.trans
      ((congrArg (unsignedValue O) he).trans ((unsignedValue O).map_mul (ω (e x)) (U.label x j)))
    have hq : unsignedValue O (V.label (e x) j' / U.label x j) * unsignedValue O (U.label x j) =
        unsignedValue O (V.label (e x) j') :=
      (((unsignedValue O).map_mul _ _).symm.trans
        (congrArg (unsignedValue O) (div_mul_cancel₀ (G₀ := RV0 O) _ (U.nonzero x j))))
    rw [hD, hω', mul_assoc, hq] at hprod
    exact mul_right_cancel₀ hv (hprod.trans (one_mul _).symm)
  · have comp {f : V.carrier → RV0 O}
        (hf : SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) fun y (_ : Fin 1) => f y)) :
        SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) fun x (_ : Fin 1) => f (e x)) := by
      let g (y : V.carrier) : (univ : Set (Fin 1 → RV0 O)) := ⟨fun _ => f y, mem_univ _⟩
      exact definable_rvGraph_comp e g F.definable hf
    have hU := rvGraph_comp_coords U.label U.graph (fun _ : Fin 1 => j)
    have hV := comp (rvGraph_comp_coords V.label V.graph (fun _ : Fin 1 => j'))
    have hC : SortedDefinableOver M₀ S.carrier
        (rvGraph (X := CanonicalSort O) fun (_ : U.carrier) (_ : Fin 1) => c) := by
      rw [DegreeZero.rvGraph_form_eq]
      change isRVSet M₀ S {w : Fin U.arity ⊕ Fin 1 → RV0 O |
        ∃ h : w ∘ Sum.inl ∈ U.carrier, w (.inr 0) = c}
      let I := Fin U.arity ⊕ Fin 1
      have he : {w : I → RV0 O | ∃ h : w ∘ Sum.inl ∈ U.carrier, w (.inr 0) = c} =
          {w : I → RV0 O | w ∘ Sum.inl ∈ U.carrier} ∩ {w : I → RV0 O | w (.inr 0) = c} := by
        ext w
        exact exists_prop
      rw [he]
      exact isRVSet_inter (isRVSet_precomp Sum.inl U.definable) (isRVSet_eq_rvSign (.inr 0 : I) s)
    have mulGraph {f g : U.carrier → RV0 O}
        (hf : SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) fun x (_ : Fin 1) => f x))
        (hg : SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) fun x (_ : Fin 1) => g x)) :=
      rvGraph_scalar_op hf hg (fun a b => a * b) (fun i j l => isRVSet_mul i j l)
    exact rvGraph_scalar_op (mulGraph (comp hω) hU) (mulGraph (mulGraph (comp V.form_graph) hV) hC)
      (fun a b => a / b) (fun i j l => isRVSet_div i j l)
  · intro x hx
    obtain ⟨J, hJ, h⟩ := hgen x hx
    refine ⟨J, hJ, ?_⟩
    let q := rvJacobian O (U.label x ∘ j.succAbove) (V.label (e x) ∘ j'.succAbove) J
    change U.form x = ω (e x) * q at h
    change U.form x * U.label x j = V.form (e x) * (m x * V.label (e x) j') * (q * c)
    have hm : m x * D x = ω (e x) * U.label x j := div_mul_cancel₀ (G₀ := RV0 O) _ (hd x)
    calc
      _ = (ω (e x) * U.label x j) * q := by
        rw [h]
        exact mul_right_comm (G := RV0 O) _ _ _
      _ = _ := by
        rw [← hm]
        have permute (a b c d q : RV0 O) : a * (b * c * d) * q = b * (a * c) * (q * d) := by
          simp only [mul_assoc (G := RV0 O), mul_left_comm (G := RV0 O), mul_comm (G := RV0 O)]
        exact permute _ _ _ _ _

open IntegrationTCVF.Section4 in
/-- The ordinary blowup comparison on a piece of dimension below the deletion arity. -/
theorem elementaryBlowup_isomorphic_of_small (I : RVRegularityInputs S) {d : ℕ}
    {U V : MuRVObject M₀ S (d + 1)} (F : U.Hom V) (j j' : Fin (d + 1))
    (hj : FiniteDelete U j) (hj' : FiniteDelete V j') (hsmall : RVDimLT O U.carrier d) :
    (elementaryBlowup U j hj (Aperture.zero U)).Isomorphic (elementaryBlowup V j' hj' (Aperture.zero V)) := by
  let t := Aperture.zero U
  let t' := Aperture.zero V
  let W := deleteLabel U j hj
  have hR := definable_range_of_rvGraph W.label W.graph
  have hdR := rvDimLT_label_range I.laws I.sat W hsmall
  obtain ⟨D, hD, hdD, hpre⟩ := rvDimLT_blowup_delete_preimage I U j hj t hR hdR
  obtain ⟨e, he, hb, hs⟩ := exists_ordinaryBlowup_equiv F j j' hj hj'
  refine ⟨⟨e, he, ⟨D, hD, hdD, fun x hx => (hx (hpre x ⟨blowupBase U t x, rfl⟩)).elim⟩, ?_⟩⟩
  intro x
  let u := blowupBase U t x
  let v : V.carrier := F.toEquiv u
  let s := x.val (multiplierIndex U.arity)
  have hω := F.everywhere u
  change unsignedValue O (U.form u) = unsignedValue O (V.form v) *
    absGammaJacobian O (U.label u) (V.label v) at hω
  have hB : blowupBase V t' (e x) = v := hb x
  have hS : (e x).val (multiplierIndex V.arity) = s := hs x
  change unsignedValue O (U.form u) = unsignedValue O (V.form (blowupBase V t' (e x))) *
    absGammaJacobian O (Function.update (U.label u) j (s * U.label u j))
      (Function.update (V.label (blowupBase V t' (e x))) j'
        ((e x).val (multiplierIndex V.arity) * V.label (blowupBase V t' (e x)) j'))
  have hm : (s, x.val (multiplierTagIndex U.arity)) ∈ multiplierSet O 0 := x.property.choose_spec.2
  have hn : s ≠ 0 := by simpa [multiplierSet] using hm.1
  rw [hB, hS, absGammaJacobian_eq, prod_update_mul, prod_update_mul,
    mul_div_mul_left (G₀ := RV0 O) _ _ hn, ← absGammaJacobian_eq]
  exact hω

private theorem elementaryBlowup_label_delete {d : ℕ} (U : MuRVObject M₀ S (d + 1))
    (j : Fin (d + 1)) (hj : FiniteDelete U j) (t : Aperture U) (x : (elementaryBlowup U j hj t).carrier) :
    (elementaryBlowup U j hj t).label x ∘ j.succAbove = U.label (blowupBase U t x) ∘ j.succAbove := by
  funext i
  exact Function.update_of_ne (j.succAbove_ne i) _ _

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem rv_mul_div_cancel_right (a b : RV0 O) (hb : b ≠ 0) : a * b / b = a :=
  (congrArg (fun z : RV0 O => z / b) (mul_comm (G := RV0 O) a b)).trans
    (rv_mul_div_cancel_left O hb a)

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem rvJacobian_blowup {d : ℕ} (u v : Fin (d + 1) → RV0 O) (j j' : Fin (d + 1))
    (s t : RV0 O) (hu : u j ≠ 0) (J : Residue O) (ε : ℤˣ) :
    rvJacobian O (Function.update u j (s * u j)) (Function.update v j' (t * v j'))
      (((ε : ℤ) : Residue O) * J) * u j =
      (t / s * v j') * (rvJacobian O (u ∘ j.succAbove) (v ∘ j'.succAbove) J * rvSign ε) := by
  have he : (∏ i, u i) = u j * ∏ i : Fin d, u (j.succAbove i) := Fin.prod_univ_succAbove u j
  have hf : (∏ i, v i) = v j' * ∏ i : Fin d, v (j'.succAbove i) := Fin.prod_univ_succAbove v j'
  have cancel (a b A B s t c r : RV0 O) (ha : a ≠ 0) :
      (s * (a * A))⁻¹ * (t * (b * B)) * (c * r) * a = (t / s * b) * (A⁻¹ * B * r * c) := by
    calc
      _ = ((t / s * b) * (A⁻¹ * B * r * c)) * (a⁻¹ * a) := by
        simp only [div_eq_mul_inv (G := RV0 O), mul_inv_rev (G := RV0 O), mul_assoc (G := RV0 O),
          mul_left_comm (G := RV0 O), mul_comm (G := RV0 O)]
      _ = _ := by rw [inv_mul_cancel₀ (G₀ := RV0 O) ha, mul_one (M := RV0 O)]
  simpa only [rvJacobian, prod_update_mul, he, hf, residueRV_mul, Function.comp_apply] using
    cancel (u j) (v j') (∏ i, u (j.succAbove i)) (∏ i, v (j'.succAbove i)) s t (rvSign ε) (residueRV O J) hu

private theorem exists_ordinaryBlowup_hom_of_injective (I : RVAlgebraInputs S)
    {T : OrderedFieldTerms L} (hT : InterpretsOrderedFieldTerms (A := K) T) {d : ℕ}
    {U V : MuRVObject M₀ S (d + 1)} (F : U.Hom V) (j j' : Fin (d + 1))
    (hj : FiniteDelete U j) (hj' : FiniteDelete V j')
    (hinj : Function.Injective (fun x : U.carrier => U.label x ∘ j.succAbove)) :
    ∃ (F₀ : (elementaryBlowup U j hj (Aperture.zero U)).Hom
        (elementaryBlowup V j' hj' (Aperture.zero V))) (m : U.carrier → RV0 O),
      (∀ x, unsignedValue O (m x) = 1) ∧
      (∀ x, blowupBase V (Aperture.zero V) (F₀.toEquiv x) =
        F.toEquiv (blowupBase U (Aperture.zero U) x)) ∧
      ∀ x, (F₀.toEquiv x).val (multiplierIndex V.arity) =
        m (blowupBase U (Aperture.zero U) x) * x.val (multiplierIndex U.arity) := by
  let U₀ := deleteLabel U j hj
  let V₀ := deleteLabel V j' hj'
  let f : U₀.carrier ≃ V₀.carrier := F.toEquiv
  let t := Aperture.zero U
  let t' := Aperture.zero V
  let X := elementaryBlowup U j hj t
  let Y := elementaryBlowup V j' hj' t'
  let ε : ℤˣ := (-1) ^ (j'.val + j.val)
  have hε : ((ε : ℤ) : Residue O) = (-1 : Residue O) ^ (j'.val + j.val) := by
    simp [ε]
  obtain ⟨m, hm, hmd, B, hB, hdB, hJ⟩ := exists_blowup_multiplier I hT F j j' hj hj' ε
  obtain ⟨e₀, he₀, heb₀, hes₀⟩ := exists_ordinaryBlowup_scaled_equiv F j j' hj hj' m hmd hm
  let e : X.carrier ≃ Y.carrier := e₀
  have he : SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) fun x => (e x).val) := he₀
  have heb (x : X.carrier) : blowupBase V t' (e x) = f (blowupBase U t x) := heb₀ x
  have hes (x : X.carrier) : (e x).val (multiplierIndex V.arity) =
      m (blowupBase U t x) * x.val (multiplierIndex U.arity) := hes₀ x
  obtain ⟨N₀, hN₀, hd₀, hloc₀⟩ := rvCorrespondence_isLocalBijectionAt
    I.laws I.sat I.tsmooth I.section_ I.separate U₀ V₀ f F.definable
  obtain ⟨N₁, hN₁, hd₁, hloc₁⟩ := rvCorrespondence_isLocalBijectionAt
    I.laws I.sat I.tsmooth I.section_ I.separate X.toRVObject Y.toRVObject e he
  obtain ⟨N₂, hN₂, hd₂, hchain⟩ := exists_small_normalizedJacobianChain I hT
    (U := X.toRVObject) (V := Y.toRVObject) (W := Y.toRVObject) e (Equiv.refl _)
    he (definable_identity_label M₀ S Y.definable)
  let A := (B ∪ N₀) ∩ U₀.carrier
  have hA : isRVSet M₀ S A := isRVSet_inter (hB.union hN₀) U₀.definable
  have hdA : RVDimLT O A d := RVDimLT.mono O (rvDimLT_union I.laws hB hN₀ hdB hd₀) inter_subset_left
  let R := restrictRVObject U₀ A hA inter_subset_right
  obtain ⟨N, hN, hdN, hpre⟩ := rvDimLT_blowup_delete_preimage I.toRVRegularityInputs U j hj t
    (definable_range_of_rvGraph R.label R.graph) (rvDimLT_label_range I.laws I.sat R hdA)
  refine ⟨⟨e, he, ⟨N ∪ (N₁ ∪ N₂), hN.union (hN₁.union hN₂),
    rvDimLT_union I.laws hN (hN₁.union hN₂) hdN (rvDimLT_union I.laws hN₁ hN₂ hd₁ hd₂), ?_⟩, ?_⟩, m, hm, heb, hes⟩
  · intro x hx
    let x' : X.carrier := x
    let u : U.carrier := blowupBase U t x'
    let v : V.carrier := f u
    have huv : u.val ∉ B ∪ N₀ := fun h => hx (Or.inl (hpre x' ⟨⟨u.val, h, u.property⟩, rfl⟩))
    have hy : blowupBase V t' (e x') = v := heb x'
    let a := X.label x'
    let b := Y.label (e x')
    let C := rvCorrespondence X.toRVObject Y.toRVObject e
    let Z := rvCorrespondence U₀ V₀ f
    have ha : a ∘ j.succAbove = U₀.label u := elementaryBlowup_label_delete U j hj t x'
    have hb : b ∘ j'.succAbove = V₀.label v := by
      rw [show b ∘ j'.succAbove = V.label (blowupBase V t' (e x')) ∘ j'.succAbove from
        elementaryBlowup_label_delete V j' hj' t' (e x'), hy]
      rfl
    obtain ⟨J, hJ₀, hvol⟩ := hJ u (fun h => huv (Or.inl h))
    have hJ' : HasNormalizedJacobian O Z (U₀.label u) (V₀.label v) J := hJ₀
    obtain ⟨J', _, H⟩ := hchain x' (fun h => hx (Or.inr (Or.inr h)))
    have hJ₁ : HasNormalizedJacobian O C a b J' := (H J').1.mpr rfl
    have hC : (a, b) ∈ C := ⟨x', rfl⟩
    have hZ : (U₀.label u, V₀.label v) ∈ Z := ⟨u, rfl⟩
    obtain ⟨φ, D, hφ, hφc, hD, hdet⟩ := exists_local_normalized_partials
      (X.nonzero x') (Y.nonzero (e x')) hC (hloc₁ x' (fun h => hx (Or.inr (Or.inl h)))) hJ₁
    obtain ⟨ψ, E, hψ, -, hE, hdet'⟩ := exists_local_normalized_partials
      (U₀.nonzero u) (V₀.nonzero v) hZ (hloc₀ u (fun h => huv (Or.inr h))) hJ'
    have hproj (p) (hp : p ∈ C) : (p.1 ∘ j.succAbove, p.2 ∘ j'.succAbove) ∈ Z := by
      obtain ⟨w, rfl⟩ := hp
      refine ⟨blowupBase U t w, Prod.ext (elementaryBlowup_label_delete U j hj t w).symm ?_⟩
      change V₀.label (f (blowupBase U t w)) = Y.label (e w) ∘ j'.succAbove
      rw [show Y.label (e w) ∘ j'.succAbove = V.label (blowupBase V t' (e w)) ∘ j'.succAbove from
        elementaryBlowup_label_delete V j' hj' t' (e w), heb w]
      rfl
    have hline (p) (hp : p ∈ C) (hp' : p.1 ∘ j.succAbove = a ∘ j.succAbove) :
        p.2 j' = (m u * V.label v j' / U.label u j) * p.1 j := by
      obtain ⟨w, rfl⟩ := hp
      change X.label w ∘ j.succAbove = a ∘ j.succAbove at hp'
      have hw : blowupBase U t w = u := hinj
        ((elementaryBlowup_label_delete U j hj t w).symm.trans (hp'.trans ha))
      change Function.update (V.label (blowupBase V t' (e w))) j' _ j' =
        (m u * V.label v j' / U.label u j) * Function.update (U.label (blowupBase U t w)) j _ j
      rw [Function.update_self, Function.update_self, heb w, hes w, hw]
      change (m u * w.val (multiplierIndex U.arity)) * V.label v j' =
        (m u * V.label v j' / U.label u j) * (w.val (multiplierIndex U.arity) * U.label u j)
      rw [mul_comm (G := RV0 O) (w.val (multiplierIndex U.arity)) (U.label u j), ← mul_assoc (G := RV0 O),
        div_mul_cancel₀ (G₀ := RV0 O) _ (U.nonzero u j)]
      simp only [mul_assoc (G := RV0 O), mul_left_comm (G := RV0 O), mul_comm (G := RV0 O)]
    rw [← ha] at hE
    rw [← ha, ← hb] at hψ
    have hDJ := det_normalizedPartials_of_blowup j j' (X.nonzero x') (Y.nonzero (e x'))
      hC hproj hline hφ hφc hψ hD hE
    rw [hdet, hdet', ← hε] at hDJ
    refine ⟨J', hJ₁, ?_⟩
    have hs : x'.val (multiplierIndex U.arity) ≠ 0 := by
      have h : (x'.val (multiplierIndex U.arity), x'.val (multiplierTagIndex U.arity)) ∈
          multiplierSet O (0 : RV0 O) := x'.property.choose_spec.2
      simpa [multiplierSet] using h.1
    change U.form u = V.form (blowupBase V t' (e x')) * rvJacobian O a b J'
    rw [hy, hDJ]
    let q := rvJacobian O a b (((ε : ℤ) : Residue O) * J)
    have hprod : U.form u * U.label u j = (V.form v * q) * U.label u j := by
      rw [mul_assoc (G := RV0 O)]
      change U.form u * U.label u j = V.form v *
        (rvJacobian O (Function.update (U.label u) j (x'.val (multiplierIndex U.arity) * U.label u j))
          (Function.update (V.label (blowupBase V t' (e x'))) j'
            ((e x').val (multiplierIndex V.arity) * V.label (blowupBase V t' (e x')) j')) _ * U.label u j)
      rw [hy, rvJacobian_blowup _ _ _ _ _ _ (U.nonzero u j), hes x', rv_mul_div_cancel_right (m u) _ hs,
        ← mul_assoc (G := RV0 O)]
      exact hvol
    calc
      _ = U.form u * U.label u j / U.label u j := (rv_mul_div_cancel_right _ _ (U.nonzero u j)).symm
      _ = (V.form v * q) * U.label u j / U.label u j := congrArg (fun z : RV0 O => z / U.label u j) hprod
      _ = _ := rv_mul_div_cancel_right _ _ (U.nonzero u j)
  · intro x
    let x' : X.carrier := x
    let u := blowupBase U t x'
    let v : V.carrier := F.toEquiv u
    let s := x'.val (multiplierIndex U.arity)
    have hs : s ≠ 0 := by
      have h : (s, x'.val (multiplierTagIndex U.arity)) ∈ multiplierSet O 0 := x'.property.choose_spec.2
      simpa [multiplierSet] using h.1
    have hv : blowupBase V t' (e x') = v := heb x'
    have h := F.everywhere u
    change unsignedValue O (U.form u) = unsignedValue O (V.form v) *
      absGammaJacobian O (U.label u) (V.label v) at h
    change unsignedValue O (U.form u) = unsignedValue O (V.form (blowupBase V t' (e x'))) *
      absGammaJacobian O (Function.update (U.label u) j (s * U.label u j))
        (Function.update (V.label (blowupBase V t' (e x'))) j'
          ((e x').val (multiplierIndex V.arity) * V.label (blowupBase V t' (e x')) j'))
    rw [hv, IntegrationTCVF.Section4.absGammaJacobian_eq, prod_update_mul, prod_update_mul, hes x']
    have he : (m u * s * ∏ i, V.label v i) / (s * ∏ i, U.label u i) =
        m u * ((∏ i, V.label v i) / ∏ i, U.label u i) := by
      rw [mul_assoc (G := RV0 O), mul_div_assoc (G := RV0 O), mul_div_mul_left (G₀ := RV0 O) _ _ hs]
    rw [he]
    rw [map_mul, hm, one_mul, ← IntegrationTCVF.Section4.absGammaJacobian_eq]
    exact h

/-- The corrected ordinary comparison when the deletion label on the source is injective. -/
theorem elementaryBlowup_isomorphic_of_injective (I : RVAlgebraInputs S)
    {T : OrderedFieldTerms L} (hT : InterpretsOrderedFieldTerms (A := K) T) {d : ℕ}
    {U V : MuRVObject M₀ S (d + 1)} (F : U.Hom V) (j j' : Fin (d + 1))
    (hj : FiniteDelete U j) (hj' : FiniteDelete V j')
    (hinj : Function.Injective (fun x : U.carrier => U.label x ∘ j.succAbove)) :
    (elementaryBlowup U j hj (Aperture.zero U)).Isomorphic (elementaryBlowup V j' hj' (Aperture.zero V)) := by
  obtain ⟨F₀, -⟩ := exists_ordinaryBlowup_hom_of_injective I hT F j j' hj hj' hinj
  exact ⟨F₀⟩

private def markedLocus {d : ℕ} (U : MuRVObject M₀ S (d + 1)) (j : Fin (d + 1))
    (hj : FiniteDelete U j) (t : Aperture U) : Set (Fin (U.arity + 2) → RV0 O) :=
  (elementaryBlowup U j hj t).carrier ∩ {w | w (multiplierTagIndex U.arity) = 0}

private theorem isRVSet_markedLocus {d : ℕ} (U : MuRVObject M₀ S (d + 1))
    (j : Fin (d + 1)) (hj : FiniteDelete U j) (t : Aperture U) :
    isRVSet M₀ S (markedLocus U j hj t) :=
  (elementaryBlowup U j hj t).definable.inter
    (isRVSet_eq_param (S := S) (multiplierTagIndex U.arity) 0 zero_mem_base)

private def markedObj {d : ℕ} (U : MuRVObject M₀ S (d + 1)) (j : Fin (d + 1))
    (hj : FiniteDelete U j) (t : Aperture U) : MuRVObject M₀ S (d + 1) :=
  (elementaryBlowup U j hj t).restrict (markedLocus U j hj t)
    (isRVSet_markedLocus U j hj t) inter_subset_left

private theorem markedObj_multiplier {d : ℕ} {U : MuRVObject M₀ S (d + 1)} {j : Fin (d + 1)}
    {hj : FiniteDelete U j} {t : Aperture U} (w : (markedObj U j hj t).carrier) :
    w.val (multiplierIndex U.arity) = markedPoint O
      (t.point (blowupBase U t ⟨w.val, w.property.1⟩)) := by
  have hm := (show (w.val (multiplierIndex U.arity), w.val (multiplierTagIndex U.arity)) ∈
      multiplierSet O (t.point (blowupBase U t ⟨w.val, w.property.1⟩)) from
    (show w.val ∈ blowupCarrier U t from w.property.1).choose_spec.2)
  rw [w.property.2] at hm
  exact (multiplier_mark_iff.mp hm).2

private theorem markedObj_finiteDelete {d : ℕ} {U : MuRVObject M₀ S (d + 1)}
    {j : Fin (d + 1)} (hj : FiniteDelete U j) (t : Aperture U) :
    FiniteDelete (markedObj U j hj t) j := by
  intro y
  apply ((finiteDelete_base hj y).image (fun x : U.carrier =>
    Function.update (U.label x) j (markedPoint O (t.point x) * U.label x j))).subset
  rintro _ ⟨⟨w, rfl⟩, hw⟩
  let x := blowupBase U t ⟨w.val, w.property.1⟩
  change Function.update (U.label x) j (w.val (multiplierIndex U.arity) * U.label x j) ∘
      j.succAbove = y at hw
  refine ⟨x, ?_, ?_⟩
  · change U.label x ∘ j.succAbove = y
    rw [← hw]
    funext i
    exact (Function.update_of_ne (Fin.succAbove_ne _ _) _ _).symm
  · change _ = Function.update (U.label x) j (w.val (multiplierIndex U.arity) * U.label x j)
    rw [markedObj_multiplier w]


private def shellObj {d : ℕ} (U : MuRVObject M₀ S (d + 1)) (j : Fin (d + 1))
    (hj : FiniteDelete U j) (t : Aperture U) : MuRVObject M₀ S (d + 1) :=
  let B := elementaryBlowup U j hj t
  B.restrict (B.carrier ∩ {w | w (multiplierTagIndex U.arity) = 1})
    (B.definable.inter (isRVSet_eq_param (S := S) _ 1 one_mem_base)) inter_subset_left

private def shellInclusion {d : ℕ} (U : MuRVObject M₀ S (d + 1)) (j : Fin (d + 1))
    (hj : FiniteDelete U j) (t : Aperture U) (w : (shellObj U j hj t).carrier) :
    (elementaryBlowup U j hj (Aperture.zero U)).carrier := by
  let x : blowupCarrier U t := ⟨w.val, w.property.1⟩
  refine ⟨w.val, blowupBase U t x, blowupBase_val U t x, ?_⟩
  let base := blowupBase U t x
  have hm : (w.val (multiplierIndex U.arity), w.val (multiplierTagIndex U.arity)) ∈
      multiplierSet O (t.point base) := x.property.choose_spec.2
  show (w.val (multiplierIndex U.arity), w.val (multiplierTagIndex U.arity)) ∈
    multiplierSet O 0
  rw [w.property.2, multiplier_shell_iff] at hm ⊢
  exact ⟨hm.1, by simp, hm.2.2⟩

private theorem shellInclusion_base {d : ℕ} {U : MuRVObject M₀ S (d + 1)} {j : Fin (d + 1)}
    {hj : FiniteDelete U j} {t : Aperture U} (w : (shellObj U j hj t).carrier) :
    blowupBase U (Aperture.zero U) (shellInclusion U j hj t w) =
      blowupBase U t ⟨w.val, w.property.1⟩ := by
  apply Subtype.ext
  exact (blowupBase_val U (Aperture.zero U) (shellInclusion U j hj t w)).trans
    (blowupBase_val U t (⟨w.val, w.property.1⟩ : blowupCarrier U t)).symm

private theorem mem_shellObj_iff {d : ℕ} {U : MuRVObject M₀ S (d + 1)}
    {j : Fin (d + 1)} {hj : FiniteDelete U j} (t : Aperture U)
    (x : blowupCarrier U (Aperture.zero U)) :
    x.val ∈ (shellObj U j hj t).carrier ↔
      unsignedValue O (t.point (blowupBase U (Aperture.zero U) x)) ≤
        unsignedValue O (x.val (multiplierIndex U.arity)) := by
  constructor
  · intro hx
    let w : (shellObj U j hj t).carrier := ⟨x.val, hx⟩
    have h := (show x.val ∈ blowupCarrier U t from hx.1).choose_spec.2
    change (_, x.val (multiplierTagIndex U.arity)) ∈
      multiplierSet O (t.point (blowupBase U t ⟨x.val, hx.1⟩)) at h
    rw [hx.2, multiplier_shell_iff] at h
    have hb : blowupBase U (Aperture.zero U) x = blowupBase U t ⟨x.val, hx.1⟩ :=
      shellInclusion_base w
    rw [hb]
    exact h.2.1
  · intro h
    have hm : (x.val (multiplierIndex U.arity), x.val (multiplierTagIndex U.arity)) ∈
      multiplierSet O 0 := x.property.choose_spec.2
    have hs : x.val (multiplierIndex U.arity) ≠ 0 ∧
        unsignedValue O (x.val (multiplierIndex U.arity)) < 1 ∧
        x.val (multiplierTagIndex U.arity) = 1 := by
      simpa [multiplierSet] using hm
    refine ⟨⟨blowupBase U (Aperture.zero U) x, blowupBase_val _ _ _, ?_⟩, hs.2.2⟩
    rw [hs.2.2, multiplier_shell_iff]
    exact ⟨hs.1, h, hs.2.1⟩

private theorem shellObj_isomorphic_restrict (I : RVRegularityInputs S) {d : ℕ}
    {U : MuRVObject M₀ S (d + 1)} (j : Fin (d + 1)) (hj : FiniteDelete U j) (t : Aperture U) :
    (shellObj U j hj t).Isomorphic
      ((elementaryBlowup U j hj (Aperture.zero U)).restrict (shellObj U j hj t).carrier
        (shellObj U j hj t).definable (fun _ h => (shellInclusion U j hj t ⟨_, h⟩).property)) := by
  refine rvHom_of_perm I.laws I.sat _ _ (Equiv.refl _)
    (definable_identity_label M₀ S (shellObj U j hj t).definable) 1 (fun x => ?_) (fun x => ?_)
  · let u := blowupBase U (Aperture.zero U) (shellInclusion U j hj t x)
    let v := blowupBase U t ⟨x.val, x.property.1⟩
    let s := x.val (multiplierIndex U.arity)
    change Function.update (U.label u) j (s * U.label u j) =
      Function.update (U.label v) j (s * U.label v j)
    rw [show u = v from shellInclusion_base x]
  · change U.form (blowupBase U t ⟨x.val, x.property.1⟩) =
      U.form (blowupBase U (Aperture.zero U) (shellInclusion U j hj t x)) * residueRV O _
    simp only [shellInclusion_base, Equiv.Perm.sign_one, Units.val_one, Int.cast_one,
      residueRV_one, mul_one (M := RV0 O)]

private def markedBase {d : ℕ} {U : MuRVObject M₀ S (d + 1)} {j : Fin (d + 1)}
    {hj : FiniteDelete U j} {r : Aperture U} (w : (markedObj U j hj r).carrier) : U.carrier :=
  blowupBase U r ⟨w.val, w.property.1⟩

private def markedAt {d : ℕ} {U : MuRVObject M₀ S (d + 1)} {j : Fin (d + 1)}
    {hj : FiniteDelete U j} {r : Aperture U} (hr : r.IsAnnular) (x : U.carrier) :
    (markedObj U j hj r).carrier := by
  let w := blowup_point U r x (markedPoint O (r.point x)) 0
    (multiplier_mark_iff.mpr ⟨hr x, rfl⟩)
  exact ⟨w.val, w.property, by
    simp only [mem_ofPred_eq, w, blowup_point, multiplierTagIndex, Fin.append_right, Matrix.cons_val_one,
      Matrix.cons_val_zero]⟩

private theorem markedBase_markedAt {d : ℕ} {U : MuRVObject M₀ S (d + 1)}
    {j : Fin (d + 1)} {hj : FiniteDelete U j} {r : Aperture U}
    (hr : r.IsAnnular) (x : U.carrier) :
    markedBase (markedAt (hj := hj) hr x) = x :=
  blowupBase_point U r x _ _ (multiplier_mark_iff.mpr ⟨hr x, rfl⟩)

private theorem markedBase_injective {d : ℕ} {U : MuRVObject M₀ S (d + 1)}
    {j : Fin (d + 1)} {hj : FiniteDelete U j} {r : Aperture U} :
    Function.Injective (markedBase (hj := hj) (r := r)) := by
  intro w w' h
  apply Subtype.ext
  exact congrArg (fun v : blowupCarrier U r => v.val) (blowup_point_ext h
    ((markedObj_multiplier w).trans
      ((congrArg (fun x => markedPoint O (r.point x)) h).trans (markedObj_multiplier w').symm))
    (w.property.2.trans w'.property.2.symm))

private theorem exists_markedBase_equiv {d : ℕ} {U : MuRVObject M₀ S (d + 1)}
    (j : Fin (d + 1)) (hj : FiniteDelete U j) (t : Aperture U) (ht : t.IsAnnular) :
    ∃ e : (markedObj U j hj t).carrier ≃ U.carrier,
      SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) fun x => (e x).val) ∧
      ∀ x, e x = blowupBase U t ⟨x.val, x.property.1⟩ := by
  let e := Equiv.ofBijective (markedBase (hj := hj) (r := t))
    ⟨markedBase_injective, fun x => ⟨markedAt ht x, markedBase_markedAt ht x⟩⟩
  refine ⟨e, ?_, fun _ => rfl⟩
  have heq : (fun x => (e x).val) = fun x => x.val ∘ Fin.castAdd 2 :=
    funext fun x => blowupBase_val U t ⟨x.val, x.property.1⟩
  rw [heq]
  exact rvGraph_comp_coords (fun x : (markedObj U j hj t).carrier => x.val)
    (definable_identity_label M₀ S (markedObj U j hj t).definable) (Fin.castAdd 2)

private theorem markedObj_isomorphic_of_value_eq (I : RVRegularityInputs S)
    {d : ℕ} {U V : MuRVObject M₀ S (d + 1)} (F : U.Hom V) (j j' : Fin (d + 1))
    (hj : FiniteDelete U j) (hj' : FiniteDelete V j') (t : Aperture U) (t' : Aperture V)
    (ht : t.IsAnnular) (ht' : t'.IsAnnular)
    (hval : ∀ x, unsignedValue O (t.point x) = unsignedValue O (t'.point (F.toEquiv x)))
    (hinj : Function.Injective (fun x : U.carrier => U.label x ∘ j.succAbove)) :
    (markedObj U j hj t).Isomorphic (markedObj V j' hj' t') := by
  obtain ⟨f, hf, hfb⟩ := exists_markedBase_equiv j hj t ht
  obtain ⟨g, hg, hgb⟩ := exists_markedBase_equiv j' hj' t' ht'
  let X := markedObj U j hj t
  let Y := markedObj V j' hj' t'
  let e := (f.trans F.toEquiv).trans g.symm
  have he := definable_rvGraph_comp (f.trans F.toEquiv) g.symm
    (definable_rvGraph_comp f F.toEquiv hf F.definable) (definable_rvGraph_inverse g hg)
  let D := deleteLabel U j hj
  let q := D.label ∘ f
  let p := Equiv.ofInjective q (hinj.comp f.injective)
  have hp := definable_rvGraph_comp f
    (fun u : U.carrier => (⟨D.label u, mem_range_self u⟩ : range D.label)) hf D.graph
  have hd : RVDimLT O X.carrier (d + 1) := by
    unfold RVDimLT
    rw [OrdinaryRVProjectionLaws.dim_eq I.laws (A := X.carrier) (B := range q)
      ⟨p, hp.mono fun _ => subset_univ _⟩]
    rcases (range q).eq_empty_or_nonempty with hr | hr
    · simp [hr, projectionDimensionWithBot]
    · rw [projectionDimensionWithBot, dimensionWithBot_of_nonempty hr]
      exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le (projectionDimension_le_iff.mpr fun i _ hi =>
        (not_lt_of_ge (Nat.le_of_lt_succ i.isLt) hi).elim))
  refine ⟨⟨e, he, ⟨X.carrier, X.definable, hd, fun x hx => (hx x.property).elim⟩, ?_⟩⟩
  intro x
  let u := f x
  let v : V.carrier := F.toEquiv u
  let y : Y.carrier := e x
  have hxb : blowupBase U t ⟨x.val, x.property.1⟩ = u := (hfb x).symm
  have hyb : blowupBase V t' ⟨y.val, y.property.1⟩ = v :=
    (hgb y).symm.trans (g.apply_symm_apply v)
  have hxv : unsignedValue O (x.val (multiplierIndex U.arity)) = unsignedValue O (t.point u) :=
    (congrArg (unsignedValue O) ((markedObj_multiplier x).trans (congrArg (markedPoint O ∘ t.point) hxb))).trans
      (markedPoint_value _)
  have hyv : unsignedValue O (y.val (multiplierIndex V.arity)) = unsignedValue O (t'.point v) :=
    (congrArg (unsignedValue O) ((markedObj_multiplier y).trans (congrArg (markedPoint O ∘ t'.point) hyb))).trans
      (markedPoint_value _)
  let a := blowupBase U t ⟨x.val, x.property.1⟩
  let b := blowupBase V t' ⟨y.val, y.property.1⟩
  let s : RV0 O := x.val (multiplierIndex U.arity)
  let s' : RV0 O := y.val (multiplierIndex V.arity)
  change unsignedValue O (U.form a) = unsignedValue O (V.form b) *
    absGammaJacobian O (Function.update (U.label a) j (s * U.label a j))
      (Function.update (V.label b) j' (s' * V.label b j'))
  change a = u at hxb
  change b = v at hyb
  change unsignedValue O s = unsignedValue O (t.point u) at hxv
  change unsignedValue O s' = unsignedValue O (t'.point v) at hyv
  rw [hxb, hyb, IntegrationTCVF.Section4.absGammaJacobian_eq, prod_update_mul, prod_update_mul]
  have hquot (A B : RV0 O) : unsignedValue O ((s' * B) / (s * A)) = unsignedValue O (B / A) := by
    calc
      _ = (unsignedValue O s' * unsignedValue O B) /
          (unsignedValue O s * unsignedValue O A) := by
        rw [map_div₀ (unsignedValue O) (s' * B) (s * A), map_mul, map_mul]
      _ = unsignedValue O B / unsignedValue O A := by
        rw [hxv, hyv, ← hval u,
          mul_div_mul_left (G₀ := O.ValueGroup) _ _ (unsignedValue_ne_zero O (ht u))]
      _ = _ := (map_div₀ (unsignedValue O) B A).symm
  rw [hquot, ← IntegrationTCVF.Section4.absGammaJacobian_eq]
  exact F.everywhere u

private theorem shell_mark_partition {d : ℕ} (U : MuRVObject M₀ S (d + 1))
    (j : Fin (d + 1)) (hj : FiniteDelete U j) (t : Aperture U) :
    Disjoint (shellObj U j hj t).carrier (markedObj U j hj t).carrier ∧
      (shellObj U j hj t).carrier ∪ (markedObj U j hj t).carrier =
        (elementaryBlowup U j hj t).carrier := by
  constructor
  · exact Set.disjoint_left.mpr fun _ hs hm => rv_one_ne_zero (hs.2.symm.trans hm.2)
  · apply Subset.antisymm (union_subset inter_subset_left inter_subset_left)
    intro w hw
    rcases multiplier_tag (show w ∈ blowupCarrier U t from hw).choose_spec.2 with h | h
    · exact Or.inr ⟨hw, h⟩
    · exact Or.inl ⟨hw, h⟩

private theorem elementaryBlowup_annular_isomorphic_of_injective (I : RVAlgebraInputs S)
    {d : ℕ} {U V : MuRVObject M₀ S (d + 1)} (F : U.Hom V) (j j' : Fin (d + 1))
    (hj : FiniteDelete U j) (hj' : FiniteDelete V j') (t : Aperture U) (t' : Aperture V)
    (ht : t.IsAnnular) (ht' : t'.IsAnnular)
    (hval : ∀ x, unsignedValue O (t.point x) = unsignedValue O (t'.point (F.toEquiv x)))
    (hinj : Function.Injective (fun x : U.carrier => U.label x ∘ j.succAbove)) :
    (elementaryBlowup U j hj t).Isomorphic (elementaryBlowup V j' hj' t') := by
  let A := shellObj U j hj t
  let B := shellObj V j' hj' t'
  obtain ⟨F₀, m, hm, hb, hs⟩ := exists_ordinaryBlowup_hom_of_injective I I.interpret F j j' hj hj' hinj
  have hsub : A.carrier ⊆ (elementaryBlowup U j hj (Aperture.zero U)).carrier :=
    fun _ h => (shellInclusion U j hj t ⟨_, h⟩).property
  have himage : rvHomImage F₀ A.carrier = B.carrier := by
    have hmem (x : blowupCarrier U (Aperture.zero U)) :
        (F₀.toEquiv x).val ∈ B.carrier ↔ x.val ∈ A.carrier := by
      refine (mem_shellObj_iff (j := j') (hj := hj') t' (F₀.toEquiv x)).trans
        (Iff.trans ?_ (mem_shellObj_iff (j := j) (hj := hj) t x).symm)
      let u := blowupBase U (Aperture.zero U) x
      let v := blowupBase V (Aperture.zero V) (F₀.toEquiv x)
      let s : RV0 O := x.val (multiplierIndex U.arity)
      let s' : RV0 O := (F₀.toEquiv x).val (multiplierIndex V.arity)
      change unsignedValue O (t'.point v) ≤ unsignedValue O s' ↔
        unsignedValue O (t.point u) ≤ unsignedValue O s
      have hv : v = F.toEquiv u := hb x
      have hscale : s' = m u * s := hs x
      rw [hv, hscale, map_mul, hm, one_mul, ← hval u]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hmem x).mpr hx
    · intro hy
      obtain ⟨x, ex⟩ := F₀.toEquiv.surjective (shellInclusion V j' hj' t' ⟨y, hy⟩)
      refine ⟨x, (hmem x).mp ?_, congrArg Subtype.val ex⟩
      rw [ex]
      exact hy
  obtain ⟨G, -⟩ := exists_restrict_rvHom I.toRVRegularityInputs F₀ A.carrier A.definable hsub
  have hshell : A.Isomorphic B := by
    have hG := (show (Nonempty _) from ⟨G⟩)
    simp only [himage] at hG
    exact MuRVObject.isomorphic_trans' I (shellObj_isomorphic_restrict I.toRVRegularityInputs j hj t)
      (MuRVObject.isomorphic_trans' I hG (MuRVObject.isomorphic_symm' I
        (shellObj_isomorphic_restrict I.toRVRegularityInputs j' hj' t')))
  obtain ⟨Gₛ⟩ := hshell
  obtain ⟨Gₘ⟩ := markedObj_isomorphic_of_value_eq I.toRVRegularityInputs F j j' hj hj' t t' ht ht' hval hinj
  obtain ⟨hd, hc⟩ := shell_mark_partition U j hj t
  obtain ⟨hd', hc'⟩ := shell_mark_partition V j' hj' t'
  obtain ⟨H, -⟩ := exists_glue_rvHom (U := elementaryBlowup U j hj t)
    (V := elementaryBlowup V j' hj' t') I.toRVRegularityInputs A.definable (markedObj U j hj t).definable
    inter_subset_left inter_subset_left hd hc B.definable (markedObj V j' hj' t').definable
    inter_subset_left inter_subset_left hd' hc' Gₛ Gₘ
  exact ⟨H⟩

end IntegrationTCVF.Section5
