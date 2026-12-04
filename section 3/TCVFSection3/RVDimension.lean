module

public import TCVFSection3.CanonicalDefinability
public import TCVFSection3.RVCategories
public import TCVFSection3.Unfoldings
public import Section3.ExceptionalLabels

/-!
# Exceptional sets of small `RV`-dimension

The morphisms of Definition 3.10 must satisfy the Jacobian identity outside a definable set of
`RV`-dimension less than `k`. At a point `u`, the Jacobian of `F† ⊆ f(U) × g(V)` exists only if
`F†` is a local function at `(f(u), g(F(u)))`, so in particular `f(U)` is a neighbourhood of
`f(u)`. This module shows that the remaining points form a set of `RV`-dimension less than `k`:

* a set in `RV^k` with empty interior has `RV`-dimension less than `k`
  (`rvDimLT_of_interior_eq_empty`);
* the preimage under the label `f : U → RV^k` of a definable set with empty interior has
  `RV`-dimension less than `k` (`rvDimLT_label_preimage`). The label is split into finitely many
  injective pieces by the first paper's lexicographic tags (Remark 4.6 there, which uses the
  saturation of `RV` over the base), and the pieces are compared with their images by the
  weakly o-minimal dimension laws of Macpherson–Marker–Steinhorn, the first paper's literature
  hypothesis `OrdinaryRVProjectionLaws`.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5 FirstOrder Set

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]

/-- A set in `RV^k` with empty interior has `RV`-dimension less than `k`. -/
theorem rvDimLT_of_interior_eq_empty {k : ℕ} {X : Set (Fin k → RV0 O)}
    (h : interior X = ∅) : RVDimLT O X k :=
  GeneralizedEuler.Section3.dimensionWithBot_lt_arity_iff.mpr h

/-- `a < k` in `WithBot ℕ` is `a ≤ k - 1`, with `⊥` for `k = 0`. -/
theorem withBot_lt_iff_le_pred (a : WithBot ℕ) (k : ℕ) :
    a < (k : WithBot ℕ) ↔ a ≤ (if k = 0 then ⊥ else ((k - 1 : ℕ) : WithBot ℕ)) := by
  induction a with
  | bot => simp
  | coe m =>
    split_ifs with hk
    · subst hk
      simp
    · exact (WithBot.coe_lt_coe.trans (by omega : m < k ↔ m ≤ k - 1)).trans
        WithBot.coe_le_coe.symm

section Canonical

variable {L : Language} [L.Structure K] [L.Structure (Residue O)] {E : Type*}
  {P : E → RV0 O → RV0 O} {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

/-- The saturation of `RV` over the base used for the lexicographic tags (first paper,
`realizes_descending_rv_family`). -/
abbrev RVCountableSaturation (S : SortedSubstructure M₀) : Prop :=
  ∀ {n : ℕ} (D : ℕ → Set (Fin n → RV0 O)), (∀ i, isRVSet M₀ S (D i)) → Antitone D →
    (∀ i, (D i).Nonempty) → ∃ y, ∀ i, y ∈ D i

/-- Sets definable over the base are definable with all parameters. -/
theorem isRVSet_all {I : Type} {A : Set (I → RV0 O)} (h : isRVSet M₀ S A) :
    isRVSet M₀ (⟨fun _ => Set.univ, fun _ _ _ => mem_univ _⟩ : SortedSubstructure M₀) A :=
  SortedDefinableOver.mono h fun _ => subset_univ _

/-- The preimage under the label of an object of `RV[k]` of a definable set is definable. -/
theorem isRVSet_label_preimage {k : ℕ} (U : RVObject M₀ S k) {X : Set (Fin k → RV0 O)}
    (hX : isRVSet M₀ S X) : isRVSet M₀ S {x | ∃ h : x ∈ U.carrier, U.label ⟨x, h⟩ ∈ X} := by
  have hg : isRVSet M₀ S {w : Fin U.arity ⊕ Fin k → RV0 O | ∃ x : U.carrier,
      x.val = w ∘ Sum.inl ∧ U.label x = w ∘ Sum.inr} := U.graph
  have := isRVSet_project (M := M₀) (S := S) (isRVSet_inter hg (isRVSet_precomp Sum.inr hX))
  convert this using 1
  ext x
  simp only [mem_ofPred_eq, mem_inter_iff, Sum.elim_comp_inl, Sum.elim_comp_inr]
  constructor
  · rintro ⟨h, hx⟩
    exact ⟨_, ⟨⟨x, h⟩, rfl, rfl⟩, hx⟩
  · rintro ⟨y, ⟨x', hx', hy⟩, hyX⟩
    subst hx'
    exact ⟨x'.property, hy ▸ hyX⟩

theorem rvDimLT_iUnion (laws : OrdinaryRVProjectionLaws M₀) {n k N : ℕ}
    (Y : Fin N → Set (Fin n → RV0 O)) (hY : ∀ i, isRVSet M₀ S (Y i))
    (hYk : ∀ i, RVDimLT O (Y i) k) : RVDimLT O (⋃ i, Y i) k := by
  unfold RVDimLT
  rw [withBot_lt_iff_le_pred]
  have := OrdinaryRVProjectionLaws.union_le laws (I := ULift (Fin N)) Finset.univ
    (fun i => Y i.down) _ (fun i _ => isRVSet_all (hY i.down))
    (fun i _ => (withBot_lt_iff_le_pred _ _).mp (hYk i.down))
  have hU : (⋃ i ∈ (Finset.univ : Finset (ULift (Fin N))), Y i.down) = ⋃ i, Y i := by
    ext x
    simp only [Finset.mem_univ, iUnion_true, mem_iUnion]
    exact ⟨fun ⟨i, hi⟩ => ⟨i.down, hi⟩, fun ⟨i, hi⟩ => ⟨⟨i⟩, hi⟩⟩
  rwa [hU] at this

/-- The preimage under the label of an object of `RV[k]` of a definable set of `RV`-dimension
less than `k` has `RV`-dimension less than `k`. -/
theorem rvDimLT_label_preimage_small (laws : OrdinaryRVProjectionLaws M₀)
    (sat : RVCountableSaturation S) {k : ℕ} (U : RVObject M₀ S k)
    {X : Set (Fin k → RV0 O)} (hX : isRVSet M₀ S X) (hXk : RVDimLT O X k) :
    RVDimLT O {x | ∃ h : x ∈ U.carrier, U.label ⟨x, h⟩ ∈ X} k := by
  classical
  let _ := rvLinearOrder O hO.out
  let lt (x y : Fin U.arity → RV0 O) := toLex x < toLex y
  have hlt := canonical_lex_definable (J := L) O hO.out P S (n := U.arity)
  obtain ⟨N, -, cover⟩ := U.tag_partition lt (fun D hD hanti hne => sat D hD hanti hne)
  let B : Set (Fin U.arity → RV0 O) := {x | ∃ h : x ∈ U.carrier, U.label ⟨x, h⟩ ∈ X}
  have hB : isRVSet M₀ S B := isRVSet_label_preimage U hX
  let Y (i : Fin N) : Set (Fin U.arity → RV0 O) := U.tagPiece lt i.val ∩ B
  have hY (i : Fin N) : isRVSet M₀ S (Y i) :=
    isRVSet_inter (U.tagPiece_definable lt hlt i.val) hB
  have hcover : B = ⋃ i, Y i := by
    ext x
    simp only [mem_iUnion, Y, mem_inter_iff]
    constructor
    · intro hx
      obtain ⟨h, -⟩ := id hx
      have : x ∈ ⋃ i : Fin N, U.tagPiece lt i.val := cover ▸ h
      obtain ⟨i, hi⟩ := mem_iUnion.mp this
      exact ⟨i, hi, hx⟩
    · rintro ⟨i, -, hx⟩
      exact hx
  let f (x : Fin U.arity → RV0 O) : Fin k → RV0 O :=
    if h : x ∈ U.carrier then U.label ⟨x, h⟩ else fun _ => 0
  have hf (x : Fin U.arity → RV0 O) (h : x ∈ U.carrier) : f x = U.label ⟨x, h⟩ := dite_eq_left h
  have hinj (i : Fin N) : InjOn f (Y i) := by
    intro x hx y hy hxy
    have := U.tagPiece_injective lt (fun a b => lt_trans a b) (fun _ => lt_irrefl _)
      (fun a b ne => lt_or_gt_of_ne (fun he => ne (toLex.injective he))) i.val
      (a₁ := ⟨x, hx.1⟩) (a₂ := ⟨y, hy.1⟩) (by
        change U.label ⟨x, hx.1.1⟩ = U.label ⟨y, hy.1.1⟩
        rw [← hf x hx.1.1, ← hf y hy.1.1]
        exact hxy)
    exact congrArg Subtype.val this
  have hdim (i : Fin N) : RVDimLT O (Y i) k := by
    have hbij : BijOn f (Y i) (f '' Y i) := (hinj i).bijOn_image
    let e : Y i ≃ f '' Y i := hbij.equiv
    have himage : f '' Y i ⊆ X := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨h, hxX⟩ := hx.2
      rw [hf x h]
      exact hxX
    have hT : RVDimLT O (f '' Y i) k := RVDimLT.mono O hXk himage
    have hgraph : SortedDefinableOver M₀ S.carrier
        (rvGraph (X := CanonicalSort O) (fun x : Y i => (e x).val)) := by
      have hg : isRVSet M₀ S {w : Fin U.arity ⊕ Fin k → RV0 O | ∃ x : U.carrier,
          x.val = w ∘ Sum.inl ∧ U.label x = w ∘ Sum.inr} := U.graph
      have := isRVSet_inter hg (isRVSet_precomp Sum.inl (hY i))
      unfold isRVSet at this
      convert this using 1
      ext w
      simp only [mem_ofPred_eq, mem_inter_iff]
      constructor
      · rintro ⟨x, hx, hex⟩
        refine ⟨⟨⟨x.val, x.property.1.1⟩, hx, ?_⟩, hx ▸ x.property⟩
        rw [← hex]
        change U.label _ = f x.val
        rw [hf x.val x.property.1.1]
      · rintro ⟨⟨x, hx, hl⟩, hY'⟩
        refine ⟨⟨w .rv ∘ Sum.inl, hY'⟩, rfl, ?_⟩
        change f (w .rv ∘ Sum.inl) = _
        have hmem : w .rv ∘ Sum.inl ∈ U.carrier := hx ▸ x.property
        have hxe : (⟨w .rv ∘ Sum.inl, hmem⟩ : U.carrier) = x := Subtype.ext hx.symm
        rw [hf _ hmem, hxe]
        exact hl
    have heq := OrdinaryRVProjectionLaws.dim_eq laws (A := Y i) (B := f '' Y i)
      ⟨e, hgraph.mono fun _ => subset_univ _⟩
    unfold RVDimLT
    rw [heq]
    exact hT
  change RVDimLT O B k
  rw [hcover]
  exact rvDimLT_iUnion laws Y hY hdim

/-- The preimage under the label of an object of `RV[k]` of a definable set with empty interior
has `RV`-dimension less than `k`. -/
theorem rvDimLT_label_preimage (laws : OrdinaryRVProjectionLaws M₀)
    (sat : RVCountableSaturation S) {k : ℕ} (U : RVObject M₀ S k)
    {X : Set (Fin k → RV0 O)} (hX : isRVSet M₀ S X) (hint : interior X = ∅) :
    RVDimLT O {x | ∃ h : x ∈ U.carrier, U.label ⟨x, h⟩ ∈ X} k :=
  rvDimLT_label_preimage_small laws sat U hX (rvDimLT_of_interior_eq_empty hint)

/-- The points of an object of `RV[k]` at which the image of the label is not a neighbourhood
of the label: there the induced correspondences are not local functions. -/
@[expose]
def labelBoundary {k : ℕ} (U : RVObject M₀ S k) : Set (Fin U.arity → RV0 O) :=
  {x | ∃ h : x ∈ U.carrier,
    U.label ⟨x, h⟩ ∈ range (fun y : U.carrier => (U.label y : Fin k → RV0 O)) \
      interior (range fun y : U.carrier => (U.label y : Fin k → RV0 O))}

theorem isRVSet_labelBoundary {k : ℕ} (U : RVObject M₀ S k) :
    isRVSet M₀ S (labelBoundary U) := by
  have hR : isRVSet M₀ S (range fun y : U.carrier => (U.label y : Fin k → RV0 O)) :=
    definable_range_of_rvGraph U.label U.graph
  exact isRVSet_label_preimage U (isRVSet_inter hR (isRVSet_compl (isRVSet_interior hR)))

/-- The label boundary has `RV`-dimension less than `k`. -/
theorem rvDimLT_labelBoundary (laws : OrdinaryRVProjectionLaws M₀)
    (sat : RVCountableSaturation S) {k : ℕ} (U : RVObject M₀ S k) :
    RVDimLT O (labelBoundary U) k := by
  have hR : isRVSet M₀ S (range fun y : U.carrier => (U.label y : Fin k → RV0 O)) :=
    definable_range_of_rvGraph U.label U.graph
  refine rvDimLT_label_preimage laws sat U
    (isRVSet_inter hR (isRVSet_compl (isRVSet_interior hR))) ?_
  apply eq_empty_of_subset_empty
  intro z hz
  have h1 : z ∈ interior (range fun y : U.carrier => (U.label y : Fin k → RV0 O)) :=
    interior_mono sdiff_subset hz
  exact (interior_subset hz).2 h1

/-- Off the label boundary, the label lies in the interior of the image of the label. -/
theorem label_mem_interior {k : ℕ} (U : RVObject M₀ S k) (x : U.carrier)
    (hx : x.val ∉ labelBoundary U) :
    (U.label x : Fin k → RV0 O) ∈ interior (range fun y : U.carrier => (U.label y : Fin k → RV0 O)) := by
  by_contra h
  exact hx ⟨x.property, ⟨x, rfl⟩, h⟩

end Canonical

end IntegrationTCVF.Section3
