module

public import TCVFSection4.DiamondMorphisms
import all TCVFSection4.DiamondPreparation

/-!
# Remark 4.27 · Nontrivial diamond morphisms

In every positive degree, a nonzero small field parameter gives a translation automorphism
of the open unit polydisc with one fixed RV coordinate and volume form one. The same
translation gives an automorphism with the signed value form.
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

private def unitPolydisc (k : ℕ) : Set ((Fin k → K) × (Fin 1 → RV0 O)) :=
  {x | (∀ i, O.valuation (x.1 i) < 1) ∧ x.2 = fun _ => 1}

private theorem unitPolydisc_definable {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := K) F) {S : SortedSubstructure M₀} {k : ℕ} :
    MixedPred (J := L) S (fun v t => (v, t) ∈ unitPolydisc (O := O) k) := by
  have hrv (i : Fin k) : MixedPred (J := L) S
      (fun (v : Fin k → K) (t : Fin 1 → RV0 O) => t 0 = rv O (v i + 1)) := by
    let w : SortedTerm L E (fun s => (S.carrier s : Type u) ⊕ VRVars (Fin k) (Fin 1) s) .vf :=
      vfAddTerm F (.var (.inr i)) (vfOneTerm F)
    have h := SortedDefinableOver.coordinate_eq_term (M := M₀) (A := S.carrier)
      (Var := VRVars (Fin k) (Fin 1)) .rv 0 (rvOfVF w)
    unfold MixedPred
    convert h using 1
    ext x
    change x .rv 0 = rv O (x .vf i + 1) ↔
      x .rv 0 = (rvOfVF w).realize M₀ (fun s => Sum.elim Subtype.val (x s))
    simp only [eval_rvOfVF, w, realize_vfAddTerm O hO.out P hF, realize_vfOneTerm O hO.out P hF]
    rfl
  have htag : MixedPred (J := L) S
      (fun (_ : Fin k → K) (t : Fin 1 → RV0 O) => t = fun _ => 1) :=
    (IntegrationTCVF.Section4.mixedPred_rv_eq_param (0 : Fin 1) 1 one_mem_base).congr
      fun _ t => ⟨fun h => funext fun j => (Fin.fin_one_eq_zero j).symm ▸ h,
        fun h => congrFun h 0⟩
  refine ((MixedPred.iInter hrv).and htag).congr fun v t => ?_
  change ((∀ i, t 0 = rv O (v i + 1)) ∧ t = (fun _ => 1)) ↔
    (∀ i, O.valuation (v i) < 1) ∧ t = (fun _ => 1)
  refine and_congr_left fun ht => forall_congr' fun i => ?_
  rw [ht]
  change (1 = rv O (v i + 1)) ↔ O.valuation (v i) < 1
  rw [eq_comm, ← map_one (rv O), rv_eq_rv_iff_valuation O one_ne_zero,
    add_sub_cancel_right, map_one]

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem unitPolydisc_proper (k : ℕ) :
    IsProperInvariant O (unitPolydisc (O := O) k) := by
  refine ⟨(isBoundedVF_iff _).mpr ⟨1, one_ne_zero, ?_⟩,
    (isDoublyBoundedRV_iff _).mpr ⟨1, one_ne_zero, ?_⟩, 1, one_ne_zero, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ i
    exact (hx.1 i).le
  · rintro _ ⟨x, hx, rfl⟩ j
    rw [hx.2]
    simp
  · intro t
    refine (IntegrationTCVF.Section4.isInvariant_const_iff one_ne_zero).mpr fun a ha b hb => ?_
    change (∀ i, O.valuation (a i) < 1) ∧ t = (fun _ => 1) at ha
    refine ⟨fun i => ?_, ha.2⟩
    have hi := (mem_openPolydisc.mp hb) i
    simpa only [sub_add_cancel] using O.valuation.map_add_lt hi (ha.1 i)

private def translationOffset {k : ℕ} (i : Fin k) (c : K) (j : Fin k) : K :=
  if j = i then c else 0

private theorem translationGraph {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := K) F) {S : SortedSubstructure M₀}
    {k : ℕ} (i : Fin k) {c : K} (hc : c ∈ S.carrier .vf) :
    MixedPred (J := L) S (I := Fin k ⊕ Fin k) (R := Fin 1 ⊕ Fin 1)
      (fun v t => prepTranslate (fun _ => translationOffset i c) (v ∘ Sum.inl, t ∘ Sum.inl) =
        (v ∘ Sum.inr, t ∘ Sum.inr)) := by
  let q : ({c} : Set K) := ⟨c, rfl⟩
  have hsub : MixedPred (J := L) S (I := Fin k ⊕ Fin k) (R := Fin 1 ⊕ Fin 1)
      (fun v _ => v (.inr i) - v (.inl i) = c) :=
    (IntegrationTCVF.Section4.mixedPredS_eq_term hF (singleton_subset_iff.mpr hc)
      (cSub F.toFieldTerms (.var (.inr 0)) (.var (.inr 1))) (.var (.inl q))
        ![.inr i, .inl i]).congr
      fun v _ => by simp [realize_cSub (O := O) hF.toInterpretsFieldTerms, q]
  have hv (j : Fin k) : MixedPred (J := L) S (I := Fin k ⊕ Fin k) (R := Fin 1 ⊕ Fin 1)
      (fun v _ => v (.inl j) + translationOffset i c j = v (.inr j)) := by
    by_cases hj : j = i
    · subst j
      exact hsub.congr fun v _ => by
        rw [show translationOffset i c i = c by simp [translationOffset], sub_eq_iff_eq_add,
          add_comm c]
        exact eq_comm
    · simpa only [translationOffset, ite_eq_right hj, add_zero] using
        (MixedPred.eq_vf (S := S) (I := Fin k ⊕ Fin k) (R := Fin 1 ⊕ Fin 1) (.inl j) (.inr j))
  have hr (j : Fin 1) : MixedPred (J := L) S (I := Fin k ⊕ Fin k) (R := Fin 1 ⊕ Fin 1)
      (fun _ t => t (.inl j) = t (.inr j)) :=
    MixedPred.eq_rv (R := Fin 1 ⊕ Fin 1) (.inl j) (.inr j)
  exact ((MixedPred.iInter hv).and (MixedPred.iInter hr)).congr fun _ _ => by
    simp only [prepTranslate, Prod.ext_iff, funext_iff, Pi.add_apply, Function.comp_apply]

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem translate_unitPolydisc_image {k : ℕ} (i : Fin k)
    {c : K} (hc : O.valuation c < 1) :
    prepTranslate (fun _ => translationOffset i c) '' unitPolydisc (O := O) k =
      unitPolydisc (O := O) k := by
  have hshift (j : Fin k) : O.valuation (translationOffset i c j) < 1 := by
    by_cases hj : j = i <;> simp [translationOffset, hj, hc]
  ext ⟨a, t⟩
  rw [IntegrationTCVF.Section4.prepTranslate_mem]
  change ((∀ j, O.valuation (a j - translationOffset i c j) < 1) ∧ t = (fun _ => 1)) ↔
    (∀ j, O.valuation (a j) < 1) ∧ t = (fun _ => 1)
  refine and_congr (forall_congr' fun j => ?_) Iff.rfl
  exact ⟨fun h => by simpa only [sub_add_cancel] using O.valuation.map_add_lt h (hshift j),
    fun h => O.valuation.map_sub_lt h (hshift j)⟩

private theorem exists_translation_step {F : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P F) {S : SortedSubstructure M₀} {k : ℕ}
    (hk : 1 ≤ k) {c : K} (hc : c ∈ S.carrier .vf) (hc₀ : c ≠ 0)
    (hc₁ : O.valuation c < 1) :
    ∃ (𝒜 : MuVFObject M₀ S k) (_ : MuVFObject.IsProperInvariantObject 𝒜)
      (s : DiamondStep 𝒜 𝒜), ∃ x ∈ fromSorted 𝒜.carrier, s.map x ≠ x := by
  let A := unitPolydisc (O := O) k
  let i : Fin k := ⟨0, hk⟩
  let f := prepTranslate (O := O) (r := 1) (fun _ => translationOffset i c)
  have hdef : MixedPred (J := L) S (fun v t => (v, t) ∈ A) :=
    unitPolydisc_definable I.section2.terms
  have hproper : IsProperInvariant O A := unitPolydisc_proper k
  have hfinite (a : Fin k → K) : {t : Fin 1 → RV0 O | (a, t) ∈ A}.Finite :=
    (Set.finite_singleton (fun _ : Fin 1 => (1 : RV0 O))).subset fun _ ht => ht.2
  have hnz : ∀ x ∈ A, x.2 0 ≠ 0 := fun x hx => by
    rw [hx.2]
    exact rv_one_ne_zero
  let 𝒜 := prepFormedObject hdef hfinite 0 hnz
  have h𝒜 := IntegrationTCVF.Section4.prepFormedObject_proper I hdef hfinite 0 hnz hproper
  have himage : f '' A = A := translate_unitPolydisc_image i hc₁
  have hgraph := translationGraph I.section2.terms i hc
  have hform : ∀ x ∈ A, MuVFObject.formExt 𝒜 x = MuVFObject.formExt 𝒜 (f x) := by
    intro x hx
    have hy : f x ∈ A := himage ▸ mem_image_of_mem f hx
    rw [IntegrationTCVF.Section4.prepFormedObject_formExt hdef hfinite 0 hnz hx,
      IntegrationTCVF.Section4.prepFormedObject_formExt hdef hfinite 0 hnz hy]
    rfl
  let s : DiamondStep 𝒜 𝒜 := diamondStepOfJacobianOne (f := f)
    (Or.inl ⟨i, fun x _ j hj => by simp [f, prepTranslate, translationOffset, hj]⟩)
    (IntegrationTCVF.Section4.prepTranslate_injective _).injOn himage
    ((hdef.comap Sum.inl Sum.inl).and hgraph)
    (fun t _ => (IntegrationTCVF.Section4.prepTranslate_continuous _ t).continuousOn)
    (IntegrationTCVF.Section4.prepTranslate_covariant I hproper (himage.symm ▸ hproper) hdef
      (IntegrationTCVF.Section4.MixedPred.toTop hgraph))
    (fun x _ _ hJ => IntegrationTCVF.Section4.jacobian_eq_one_of_translation isOpen_univ
      (mem_univ x.1) (translationOffset i c) (fun _ _ => rfl) hJ)
    hform
  refine ⟨𝒜, h𝒜, s, (0, fun _ => 1), ?_, ?_⟩
  · change (0, fun _ => 1) ∈ A
    simp [A, unitPolydisc]
  · intro he
    have hi : 0 + translationOffset i c i = 0 := congrArg (fun x => x.1 i) he
    exact hc₀ (by simpa [translationOffset] using hi)

/-- **Remark 4.27.** In positive degree, translation by a nonzero small base parameter gives a
nonidentity endomorphism of a proper invariant object of `μVF^◇[k]`. -/
theorem exists_nontrivial_diamondHom {F : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P F) {S : SortedSubstructure M₀} {k : ℕ}
    (hk : 1 ≤ k) {c : K} (hc : c ∈ S.carrier .vf) (hc₀ : c ≠ 0)
    (hc₁ : O.valuation c < 1) :
    ∃ (𝒜 : MuVFObject M₀ S k) (_ : MuVFObject.IsProperInvariantObject 𝒜)
      (f : DiamondHom 𝒜 𝒜), ∃ x ∈ fromSorted 𝒜.carrier, f.map x ≠ x := by
  obtain ⟨𝒜, h𝒜, s, x, hx, hne⟩ := exists_translation_step I hk hc hc₀ hc₁
  let f : DiamondHom 𝒜 𝒜 :=
    ⟨s.map, DiamondChain.cons h𝒜 s (DiamondChain.refl 𝒜 h𝒜)⟩
  exact ⟨𝒜, h𝒜, f, x, hx, hne⟩

/-- **Remark 4.27.** In positive degree, translation by a nonzero small base parameter gives a
nonidentity endomorphism of a proper invariant object of `μΓVF^◇[k]` with the signed value
form. -/
theorem exists_nontrivial_gammaDiamondHom {F : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P F) {S : SortedSubstructure M₀} {k : ℕ}
    (hk : 1 ≤ k) {c : K} (hc : c ∈ S.carrier .vf) (hc₀ : c ≠ 0)
    (hc₁ : O.valuation c < 1) :
    ∃ (𝒜 : MuGammaVFObject M₀ S k) (_ : MuGammaVFObject.IsProperInvariantObject 𝒜)
      (f : GammaDiamondHom 𝒜 𝒜), ∃ x ∈ fromSorted 𝒜.carrier, f.map x ≠ x := by
  obtain ⟨𝒜, h𝒜, s, x, hx, hne⟩ := exists_translation_step I hk hc hc₀ hc₁
  let B := IntegrationTCVF.Section4.MuVFObject.toGamma 𝒜
  have hB := IntegrationTCVF.Section4.MuVFObject.IsProperInvariantObject.toGamma I h𝒜
  let t : GammaDiamondStep B B := IntegrationTCVF.Section4.DiamondStep.toGamma s
  let f : GammaDiamondHom B B :=
    ⟨t.map, GammaDiamondChain.cons hB t (GammaDiamondChain.refl B hB)⟩
  exact ⟨B, hB, f, x, hx, hne⟩

private theorem exists_tag_swap_step {F : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P F) {S : SortedSubstructure M₀} :
    ∃ (A : MuVFObject M₀ S 0) (_ : MuVFObject.IsProperInvariantObject A)
      (s : DiamondStep A A), ∃ x ∈ fromSorted A.carrier, s.map x ≠ x := by
  classical
  let d := rv O (-1 : K)
  have hdS : d ∈ S.carrier .rv := by
    let B := vfReductOfSortedSubstructure O hO.out P S
    have h : (-1 : K) ∈ S.carrier .vf :=
      (mem_subfieldOfFieldSubstructure F I.section2.terms B _).mp (neg_mem (one_mem _))
    change rv O (-1 : K) ∈ S.carrier .rv
    rw [← canonicalStructure_rvMap (L := L) O hO.out P]
    exact S.rvMap_mem h
  have hd : d ≠ 1 := by
    have hn : ¬ IsPositiveRV O d := by
      change ¬ IsPositiveRV O (rv O (-1 : K))
      rw [isPositiveRV_rv_iff O hO.out]
      exact not_lt.mpr (neg_nonpos.mpr zero_le_one)
    exact fun h => hn (h.symm ▸ isPositiveRV_one O)
  let A : Set ((Fin 0 → K) × (Fin 2 → RV0 O)) :=
    {x | x.2 0 = 1 ∧ (x.2 1 = 1 ∨ x.2 1 = d)}
  let tag (r : RV0 O) : Fin 2 → RV0 O := ![1, r]
  have eqTag (t : Fin 2 → RV0 O) (r : RV0 O) : t = tag r ↔ t 0 = 1 ∧ t 1 = r := by
    simp [funext_iff, Fin.forall_fin_two, tag]
  let f (x : (Fin 0 → K) × (Fin 2 → RV0 O)) :=
    (x.1, tag (if x.2 1 = 1 then d else 1))
  have hf : LeftInvOn f f A := by
    rintro ⟨v, t⟩ ⟨h0, h1 | h1⟩
    · have ht := (eqTag t 1).mpr ⟨h0, h1⟩
      subst t
      simp [f, tag, hd]
    · have ht := (eqTag t d).mpr ⟨h0, h1⟩
      subst t
      simp [f, tag, hd]
  have hmaps : MapsTo f A A := by
    intro x hx
    by_cases h : x.2 1 = 1 <;> simp [A, f, tag, h]
  have himage : f '' A = A := by
    refine Subset.antisymm hmaps.image_subset ?_
    exact fun x hx => ⟨f x, hmaps hx, hf hx⟩
  have hdef : MixedPred (J := L) S (fun v t => (v, t) ∈ A) :=
    (IntegrationTCVF.Section4.mixedPred_rv_eq_param 0 1 one_mem_base).and
      ((IntegrationTCVF.Section4.mixedPred_rv_eq_param 1 1 one_mem_base).or
        (IntegrationTCVF.Section4.mixedPred_rv_eq_param 1 d hdS))
  have hgraph : MixedPred (J := L) S (I := Fin 0 ⊕ Fin 0) (R := Fin 2 ⊕ Fin 2)
      (fun v t => f (v ∘ Sum.inl, t ∘ Sum.inl) = (v ∘ Sum.inr, t ∘ Sum.inr)) := by
    have h₁ := IntegrationTCVF.Section4.mixedPred_rv_eq_param (S := S) (I := Fin 0 ⊕ Fin 0)
      (.inl 1 : Fin 2 ⊕ Fin 2) 1 one_mem_base
    have h₀ := IntegrationTCVF.Section4.mixedPred_rv_eq_param (S := S) (I := Fin 0 ⊕ Fin 0)
      (.inr 0 : Fin 2 ⊕ Fin 2) 1 one_mem_base
    have hneg := IntegrationTCVF.Section4.mixedPred_rv_eq_param (I := Fin 0 ⊕ Fin 0)
      (.inr 1 : Fin 2 ⊕ Fin 2) d hdS
    have hone := IntegrationTCVF.Section4.mixedPred_rv_eq_param (S := S) (I := Fin 0 ⊕ Fin 0)
      (.inr 1 : Fin 2 ⊕ Fin 2) 1 one_mem_base
    refine (h₀.and ((h₁.and hneg).or (h₁.not.and hone))).congr fun v t => ?_
    have hv : v ∘ Sum.inl = v ∘ Sum.inr := Subsingleton.elim _ _
    by_cases h : t (.inl 1) = 1 <;>
      simp [h, f, Prod.ext_iff, hv, eq_comm (a := tag _), eqTag]
  have hinv (D : Set (Fin 0 → K)) : IsInvariant O (fun _ => 1) D :=
    IntegrationTCVF.Section4.isInvariant_iff.mpr fun a b _ => (Subsingleton.elim a b) ▸ Iff.rfl
  have hproper : IsProperInvariant O A := by
    refine ⟨(isBoundedVF_iff _).mpr ⟨1, one_ne_zero, fun _ _ j => j.elim0⟩,
      (isDoublyBoundedRV_iff _).mpr ⟨1, one_ne_zero, ?_⟩, 1, one_ne_zero, fun _ => hinv _⟩
    rintro _ ⟨x, hx, rfl⟩ j
    have hval : unsignedValue O (x.2 j) = 1 := by
      rcases hx with ⟨h0, h1 | h1⟩ <;> fin_cases j <;> simp [h0, h1, d, unsignedValue_rv]
    simp [hval]
  have hfinite (v : Fin 0 → K) : {t | (v, t) ∈ A}.Finite := by
    apply ((Set.finite_singleton (tag d)).insert (tag 1)).subset
    rintro t ⟨h0, h1 | h1⟩
    · exact Or.inl ((eqTag t 1).mpr ⟨h0, h1⟩)
    · exact Or.inr ((eqTag t d).mpr ⟨h0, h1⟩)
  have hnz : ∀ x ∈ A, x.2 0 ≠ 0 := fun _ hx => hx.1.trans_ne rv_one_ne_zero
  let B := IntegrationTCVF.Section4.prepFormedObject hdef hfinite 0 hnz
  have hB := IntegrationTCVF.Section4.prepFormedObject_proper I hdef hfinite 0 hnz hproper
  have hcov : IsProperCovariant (L := L) O P A f := by
    have hval := IntegrationTCVF.Section4.valueGraphDefinable_const
      (IntegrationTCVF.Section4.MixedPred.toTop hdef)
      (IntegrationTCVF.Section4.MixedPred.toTop hgraph) 1
    exact ⟨hproper.bounded, himage.symm ▸ hproper.bounded, hproper.doublyBounded,
      himage.symm ▸ hproper.doublyBounded, 1, 1, hval, hval,
      fun _ _ => ⟨one_ne_zero, one_ne_zero, fun _ _ _ _ _ j => j.elim0, hinv _, hinv _⟩⟩
  let s : DiamondStep B B := IntegrationTCVF.Section4.diamondStepOfFieldFixed
    (f := f) (fun _ => rfl) hf.injOn himage ((hdef.comap Sum.inl Sum.inl).and hgraph)
    hcov (fun x hx => by
      rw [IntegrationTCVF.Section4.prepFormedObject_formExt hdef hfinite 0 hnz hx,
        IntegrationTCVF.Section4.prepFormedObject_formExt hdef hfinite 0 hnz (hmaps hx)]
      exact hx.1)
  refine ⟨B, hB, s, (0, tag 1), ?_, ?_⟩
  · change (0, tag 1) ∈ A
    simp [A, tag]
  · change f (0, tag 1) ≠ (0, tag 1)
    intro h
    exact hd (by simpa [f, tag] using congrArg (fun x => x.2 1) h)

/-- Remark 4.27 in degree zero. Swapping the nonzero tags `rv(1)` and `rv(-1)` gives a
nonidentity endomorphism of a proper invariant object with constant RV-volume form. -/
theorem exists_nontrivial_diamondHom_zero {F : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P F) {S : SortedSubstructure M₀} :
    ∃ (A : MuVFObject M₀ S 0) (_ : MuVFObject.IsProperInvariantObject A)
      (f : DiamondHom A A), ∃ x ∈ fromSorted A.carrier, f.map x ≠ x := by
  obtain ⟨A, hA, s, x, hx, hne⟩ := exists_tag_swap_step I (S := S)
  let f : DiamondHom A A := ⟨s.map, DiamondChain.cons hA s (DiamondChain.refl A hA)⟩
  exact ⟨A, hA, f, x, hx, hne⟩

/-- Remark 4.27 in degree zero. Swapping the nonzero tags `rv(1)` and `rv(-1)` gives a
nonidentity endomorphism of a proper invariant object with constant signed value form. -/
theorem exists_nontrivial_gammaDiamondHom_zero {F : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P F) {S : SortedSubstructure M₀} :
    ∃ (A : MuGammaVFObject M₀ S 0) (_ : MuGammaVFObject.IsProperInvariantObject A)
      (f : GammaDiamondHom A A), ∃ x ∈ fromSorted A.carrier, f.map x ≠ x := by
  obtain ⟨A, hA, s, x, hx, hne⟩ := exists_tag_swap_step I (S := S)
  let B := IntegrationTCVF.Section4.MuVFObject.toGamma A
  have hB := IntegrationTCVF.Section4.MuVFObject.IsProperInvariantObject.toGamma I hA
  let t : GammaDiamondStep B B := IntegrationTCVF.Section4.DiamondStep.toGamma s
  let f : GammaDiamondHom B B := ⟨t.map, GammaDiamondChain.cons hB t (GammaDiamondChain.refl B hB)⟩
  exact ⟨B, hB, f, x, hx, hne⟩

end IntegrationTCVF.Section4
