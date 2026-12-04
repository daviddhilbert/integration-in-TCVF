module

public import TCVFSection3.GenericContinuity

/-!
# Value classes along a definable relation with finite fibres

`valueClasses A` is the set of tuples of value classes `|vrv|` (with `0 ↦ 1`) of the tuples in
`A`. By the orthogonality of the residue field and the value group (the hypothesis `separate` of
Lemma 3.16), a definable relation whose fibres over the first block of coordinates are finite
carries a set of tuples with finitely many value classes to a set with finitely many value classes
(`finite_valueClasses_inr`).
-/

public section

noncomputable section

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5 FirstOrder
open FirstOrder.Language Set

namespace IntegrationTCVF.Section3

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]
variable {L : Language} [L.Structure K] [L.Structure (Residue O)] {E : Type*}
  {P : E → RV0 O → RV0 O} {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "vc" => RVValueSection.valueCoordinate

/-- The value classes `|vrv|` (with `0 ↦ 1`) of a set of tuples. -/
@[expose]
def valueClasses {I : Type} (A : Set (I → RV0 O)) : Set (I → O.ValueGroupˣ) :=
  (fun x i => RVValueSection.valueCoordinate (x i)) '' A

variable (T : RVValueSection O)
  (separate : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)),
    isRVSet (canonicalStructure (L := L) O hO.out P) S D →
    SeparatedSets (fun _ => True) (fun _ => True)
      {w : (I → O.ValueGroupˣ) × (I → Residue O) | (fun i => T.join (w.1 i) (w.2 i)) ∈ D})

theorem valueCoordinate_join_eq_ite (γ : O.ValueGroupˣ) (r : Residue O) :
    RVValueSection.valueCoordinate (T.join γ r) = if r = 0 then 1 else γ := by
  split_ifs with h
  · rw [h, T.join_zero, RVValueSection.valueCoordinate_zero]
  · exact T.valueCoordinate_join γ h

include separate in
/-- **Orthogonality transfers finiteness of value classes along a definable relation with
finite fibers.** -/
theorem finite_valueClasses_inr {n m : ℕ} {D : Set (Fin n ⊕ Fin m → RV0 O)}
    (hD : isRVSet M₀ S D)
    (hfib : ∀ u : Fin n → RV0 O, {v : Fin m → RV0 O | Sum.elim u v ∈ D}.Finite)
    (hsrc : (valueClasses ((fun w => w ∘ Sum.inl) '' D)).Finite) :
    (valueClasses ((fun w => w ∘ Sum.inr) '' D)).Finite := by
  classical
  let D' : Set ((Fin n ⊕ Fin m → O.ValueGroupˣ) × (Fin n ⊕ Fin m → Residue O)) :=
    {w | (fun i => T.join (w.1 i) (w.2 i)) ∈ D}
  let Z : (Fin n ⊕ Fin m → O.ValueGroupˣ) × (Fin n ⊕ Fin m → Residue O) →
      (Fin m → O.ValueGroupˣ) :=
    fun p j => vc (T.join (p.1 (.inr j)) (p.2 (.inr j)))
  let pat : (Fin n ⊕ Fin m → Residue O) → Fin m → Bool := fun r j => decide (r (.inr j) = 0)
  have hZ (γ : Fin n ⊕ Fin m → O.ValueGroupˣ) (r : Fin n ⊕ Fin m → Residue O) :
      Z (γ, r) = fun j => if pat r j then 1 else γ (.inr j) := by
    funext j
    simp only [Z, pat, decide_eq_true_eq]
    exact valueCoordinate_join_eq_ite T _ _
  -- one residue tuple of a rectangle contributes finitely many value classes
  have hfixed (U : Set (Fin n ⊕ Fin m → O.ValueGroupˣ)) (r : Fin n ⊕ Fin m → Residue O)
      (hU : ∀ γ ∈ U, (γ, r) ∈ D') : ((fun γ => Z (γ, r)) '' U).Finite := by
    let w : (Fin n ⊕ Fin m → O.ValueGroupˣ) → Fin n ⊕ Fin m → RV0 O :=
      fun γ i => T.join (γ i) (r i)
    let Φ : (Fin n → O.ValueGroupˣ) → Fin n → RV0 O := fun α i => T.join (α i) (r (.inl i))
    have hsrcpts : ((fun γ => w γ ∘ Sum.inl) '' U).Finite := by
      refine (hsrc.image Φ).subset ?_
      rintro _ ⟨γ, hγ, rfl⟩
      refine ⟨fun i => vc (w γ (.inl i)), ⟨w γ ∘ Sum.inl, ⟨w γ, hU γ hγ, rfl⟩, rfl⟩, ?_⟩
      funext i
      simp only [Φ, w, Function.comp_apply, valueCoordinate_join_eq_ite]
      split_ifs with h
      · rw [h, T.join_zero, T.join_zero]
      · rfl
    have htgt : ((fun γ => w γ ∘ Sum.inr) '' U).Finite := by
      refine (hsrcpts.biUnion fun u _ => hfib u).subset ?_
      rintro _ ⟨γ, hγ, rfl⟩
      refine mem_biUnion (x := w γ ∘ Sum.inl) ⟨γ, hγ, rfl⟩ ?_
      change Sum.elim (w γ ∘ Sum.inl) (w γ ∘ Sum.inr) ∈ D
      rw [Sum.elim_comp_inl_inr]
      exact hU γ hγ
    refine (htgt.image fun v j => vc (v j)).subset ?_
    rintro _ ⟨γ, hγ, rfl⟩
    exact ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩
  have key : ∀ E', SeparatedSets (fun _ => True) (fun _ => True) E' → E' ⊆ D' →
      (Z '' E').Finite := by
    intro E' hE'
    induction hE' with
    | empty => intro _; simp
    | @insert U V E'' _ _ _ ih =>
      intro hsub
      rw [Set.image_union]
      refine Set.Finite.union ?_ (ih fun p hp => hsub (Or.inr hp))
      let piece (π : Fin m → Bool) : Set (Fin m → O.ValueGroupˣ) :=
        if h : ∃ r ∈ V, pat r = π then (fun γ => Z (γ, h.choose)) '' U else ∅
      refine (Set.finite_iUnion (f := piece) (fun π => ?_)).subset ?_
      · simp only [piece]
        split_ifs with h
        · exact hfixed U h.choose fun γ hγ => hsub (Or.inl ⟨hγ, h.choose_spec.1⟩)
        · exact Set.finite_empty
      · rintro _ ⟨⟨γ, r⟩, ⟨hγ, hr⟩, rfl⟩
        have h : ∃ r' ∈ V, pat r' = pat r := ⟨r, hr, rfl⟩
        refine mem_iUnion.mpr ⟨pat r, ?_⟩
        simp only [piece, dite_eq_left h]
        refine ⟨γ, hγ, ?_⟩
        change Z (γ, h.choose) = Z (γ, r)
        rw [hZ, hZ, h.choose_spec.2]
  refine (key D' (separate D hD) subset_rfl).subset ?_
  rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
  refine ⟨(fun i => vc (w i), fun i => T.residueCoordinate (w i)), ?_, ?_⟩
  · change (fun i => T.join (vc (w i)) (T.residueCoordinate (w i))) ∈ D
    simpa only [T.join_coordinates] using hw
  · funext j
    simp only [Z, T.join_coordinates, Function.comp_apply]

end IntegrationTCVF.Section3
