module

public import Section4.Factors
public import Mathlib.CategoryTheory.Groupoid
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import all Section4.Factors

/-!
# Definition 3.13 · The groupoids `Γ[k]` and `Γ^c[k]`

An object of `Γ[k]` is a finite disjoint union of definable subsets of `Γ^k`, encoded as in the
first paper by a `ValueObject.Over A k`: finitely many pieces `U.piece i ⊆ Γ^k` indexed by tags,
whose points are the tagged points `⟨i, x⟩ : Σ t, U.piece t` with `x ∈ U.piece i` (the first
paper's `ValueObject.points`, whose definition is not exposed, so the sigma type is written out
here). A morphism
is a bijection of the points that is definable, which is tested on each pair of tags: for every
tag `i` of the source and `j` of the target, the set of pairs `(x, y) ∈ Γ^k × Γ^k` with
`⟨i, x⟩ ↦ ⟨j, y⟩` is definable (`ValueCat.Hom`). This is the graph condition of the first paper's
`ValueObject.Isomorphic`.

* The identity, composites and inverses of such bijections are again definable
  (`ValueCat.definable_refl`, `ValueCat.definable_trans`, `ValueCat.definable_symm`): for a
  composite, the graph on a pair of tags is the finite union over the middle tags of the
  projections of the conjunctions of the two graphs; for an inverse, it is the graph of the
  bijection with the two blocks of coordinates swapped.
* So `Γ[k]` is a Mathlib groupoid (`ValueCat.instGroupoid`), in which two objects are isomorphic
  exactly when they are in the sense of the first paper (`ValueCat.nonempty_iso_iff`).
* `Γ^c[k]` is the full subcategory of the objects all of whose pieces are finite
  (`ValueCat.finite`, `ValueCatFinite`); it is again a groupoid (`ValueCatFinite.instGroupoid`),
  with the same isomorphisms (`ValueCatFinite.nonempty_iso_iff`).
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section4 FirstOrder Set CategoryTheory

variable {Γ : Type*} {J : Language} [J.Structure Γ] (A : Set Γ)

/-! ### Definability of graphs -/

namespace ValueCat

variable {A}

/-- The tuples whose coordinates `a` and `b` agree form a definable set. -/
theorem definable_apply_eq {α : Type*} (a b : α) :
    A.Definable J {v : α → Γ | v a = v b} := by
  have h := (Set.Definable.diagonal J A).preimage_comp ![a, b]
  convert h using 1
  ext v
  simp [Set.mem_diagonal_iff]

/-- The tuples whose two blocks of coordinates agree form a definable set. -/
theorem definable_inl_eq_inr {k : ℕ} :
    A.Definable J {v : Fin k ⊕ Fin k → Γ | v ∘ Sum.inl = v ∘ Sum.inr} := by
  convert definable_iInter_of_finite (fun a : Fin k => definable_apply_eq (A := A) (J := J)
    (Sum.inl a) (Sum.inr a)) using 1
  ext v
  simp [funext_iff]

/-- The identity bijection of an object of `Γ[k]` is definable on each pair of tags. -/
theorem definable_refl {k : ℕ} (U : ValueObject.Over (J := J) A k) (i j : Fin U.tags) :
    A.Definable J {v : Fin k ⊕ Fin k → Γ | ∃ x : U.piece i, x.val = v ∘ Sum.inl ∧
      ∃ y : U.piece j, y.val = v ∘ Sum.inr ∧ (Equiv.refl (Σ t, U.piece t)) ⟨i, x⟩ = ⟨j, y⟩} := by
  by_cases hij : i = j
  · subst hij
    convert ((U.isDefinable i).preimage_comp Sum.inl).inter
      (definable_inl_eq_inr (A := A) (J := J) (k := k)) using 1
    ext v
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, Equiv.refl_apply]
    constructor
    · rintro ⟨x, hx, y, hy, hxy⟩
      have hxy' : x = y := eq_of_heq (Sigma.mk.inj hxy).2
      subst hxy'
      exact ⟨hx ▸ x.property, hx.symm.trans hy⟩
    · rintro ⟨hv, hvv⟩
      exact ⟨⟨_, hv⟩, rfl, ⟨_, hv⟩, hvv, rfl⟩
  · convert (Set.definable_empty : A.Definable J (∅ : Set (Fin k ⊕ Fin k → Γ))) using 1
    ext v
    simp only [mem_ofPred_eq, Equiv.refl_apply, mem_empty_iff_false, iff_false]
    rintro ⟨x, -, y, -, hxy⟩
    exact hij (Sigma.mk.inj hxy).1

/-- The composite of two bijections that are definable on each pair of tags is definable on each
pair of tags: its graph on the tags `(i, t)` is the union over the middle tags `j` of the
projections of the conjunctions of the graphs on `(i, j)` and on `(j, t)`. -/
theorem definable_trans {k l m : ℕ} {U : ValueObject.Over (J := J) A k}
    {V : ValueObject.Over (J := J) A l} {W : ValueObject.Over (J := J) A m}
    (e : (Σ t, U.piece t) ≃ (Σ t, V.piece t)) (f : (Σ t, V.piece t) ≃ (Σ t, W.piece t))
    (he : ∀ i j, A.Definable J {v : Fin k ⊕ Fin l → Γ | ∃ x : U.piece i, x.val = v ∘ Sum.inl ∧
      ∃ y : V.piece j, y.val = v ∘ Sum.inr ∧ e ⟨i, x⟩ = ⟨j, y⟩})
    (hf : ∀ j t, A.Definable J {v : Fin l ⊕ Fin m → Γ | ∃ y : V.piece j, y.val = v ∘ Sum.inl ∧
      ∃ z : W.piece t, z.val = v ∘ Sum.inr ∧ f ⟨j, y⟩ = ⟨t, z⟩})
    (i : Fin U.tags) (t : Fin W.tags) :
    A.Definable J {v : Fin k ⊕ Fin m → Γ | ∃ x : U.piece i, x.val = v ∘ Sum.inl ∧
      ∃ z : W.piece t, z.val = v ∘ Sum.inr ∧ (e.trans f) ⟨i, x⟩ = ⟨t, z⟩} := by
  have key : ∀ j : Fin V.tags, A.Definable J {v : Fin k ⊕ Fin m → Γ | ∃ w : Fin l → Γ,
      Sum.elim v w ∈
        (fun u : (Fin k ⊕ Fin m) ⊕ Fin l → Γ => u ∘ Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr) ⁻¹'
          {v : Fin k ⊕ Fin l → Γ | ∃ x : U.piece i, x.val = v ∘ Sum.inl ∧
            ∃ y : V.piece j, y.val = v ∘ Sum.inr ∧ e ⟨i, x⟩ = ⟨j, y⟩} ∩
        (fun u : (Fin k ⊕ Fin m) ⊕ Fin l → Γ => u ∘ Sum.elim Sum.inr (Sum.inl ∘ Sum.inr)) ⁻¹'
          {v : Fin l ⊕ Fin m → Γ | ∃ y : V.piece j, y.val = v ∘ Sum.inl ∧
            ∃ z : W.piece t, z.val = v ∘ Sum.inr ∧ f ⟨j, y⟩ = ⟨t, z⟩}} := fun j =>
    Set.Definable.exists_of_finite (((he i j).preimage_comp _).inter ((hf j t).preimage_comp _))
  convert definable_iUnion_of_finite key using 1
  ext v
  simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage]
  constructor
  · rintro ⟨x, hx, z, hz, hxz⟩
    exact ⟨(e ⟨i, x⟩).1, (e ⟨i, x⟩).2.val, ⟨x, hx, (e ⟨i, x⟩).2, rfl, rfl⟩,
      ⟨(e ⟨i, x⟩).2, rfl, z, hz, hxz⟩⟩
  · rintro ⟨j, w, ⟨x, hx, y, hy, hxy⟩, ⟨y', hy', z, hz, hyz⟩⟩
    obtain rfl : y = y' := Subtype.ext (hy.trans hy'.symm)
    exact ⟨x, hx, z, hz, (congrArg f hxy).trans hyz⟩

/-- The inverse of a bijection that is definable on each pair of tags is definable on each pair
of tags: its graph is the graph of the bijection with the two blocks of coordinates swapped. -/
theorem definable_symm {k l : ℕ} {U : ValueObject.Over (J := J) A k}
    {V : ValueObject.Over (J := J) A l} (e : (Σ t, U.piece t) ≃ (Σ t, V.piece t))
    (he : ∀ i j, A.Definable J {v : Fin k ⊕ Fin l → Γ | ∃ x : U.piece i, x.val = v ∘ Sum.inl ∧
      ∃ y : V.piece j, y.val = v ∘ Sum.inr ∧ e ⟨i, x⟩ = ⟨j, y⟩})
    (j : Fin V.tags) (i : Fin U.tags) :
    A.Definable J {v : Fin l ⊕ Fin k → Γ | ∃ y : V.piece j, y.val = v ∘ Sum.inl ∧
      ∃ x : U.piece i, x.val = v ∘ Sum.inr ∧ e.symm ⟨j, y⟩ = ⟨i, x⟩} := by
  convert (he i j).preimage_comp Sum.swap using 1
  ext v
  simp only [mem_ofPred_eq, mem_preimage]
  constructor
  · rintro ⟨y, hy, x, hx, h⟩
    exact ⟨x, hx, y, hy, (e.symm_apply_eq.mp h).symm⟩
  · rintro ⟨x, hx, y, hy, h⟩
    exact ⟨y, hy, x, hx, e.symm_apply_eq.mpr h.symm⟩

end ValueCat

/-! ### The groupoid `Γ[k]` -/

/-- **Definition 3.13**, as a category: an object of `Γ[k]`, a finite disjoint union of definable
subsets of `Γ^k`, encoded as the first paper's `ValueObject.Over A k`. The morphisms are the
definable bijections between the sets of points (`ValueCat.Hom`). -/
structure ValueCat (k : ℕ) where
  /-- The object of `Γ[k]`. -/
  obj : ValueObject.Over (J := J) A k

/-- A morphism `U → V` of `Γ[k]`: a bijection between the points that is definable on each pair
of tags, the graph condition of the first paper's `ValueObject.Isomorphic`. The points are the
tagged points `Σ t, U.piece t`, which is the first paper's `U.points A` by definition. -/
@[ext]
structure ValueCat.Hom {k : ℕ} (U V : ValueObject.Over (J := J) A k) where
  /-- The bijection. -/
  toEquiv : (Σ t, U.piece t) ≃ (Σ t, V.piece t)
  definable : ∀ i j, A.Definable J {v : Fin k ⊕ Fin k → Γ | ∃ x : U.piece i,
    x.val = v ∘ Sum.inl ∧ ∃ y : V.piece j, y.val = v ∘ Sum.inr ∧ toEquiv ⟨i, x⟩ = ⟨j, y⟩}

/-- **`Γ[k]` is a groupoid**, with the composites and inverses of the definable bijections. -/
instance ValueCat.instGroupoid {k : ℕ} : Groupoid (ValueCat (J := J) A k) where
  Hom U V := ValueCat.Hom A U.obj V.obj
  id U := ⟨Equiv.refl _, ValueCat.definable_refl U.obj⟩
  comp F G := ⟨F.toEquiv.trans G.toEquiv,
    ValueCat.definable_trans F.toEquiv G.toEquiv F.definable G.definable⟩
  inv F := ⟨F.toEquiv.symm, ValueCat.definable_symm F.toEquiv F.definable⟩
  id_comp F := ValueCat.Hom.ext (Equiv.refl_trans F.toEquiv)
  comp_id F := ValueCat.Hom.ext (Equiv.trans_refl F.toEquiv)
  assoc F G H := ValueCat.Hom.ext (Equiv.trans_assoc F.toEquiv G.toEquiv H.toEquiv)
  inv_comp F := ValueCat.Hom.ext (Equiv.symm_trans_self F.toEquiv)
  comp_inv F := ValueCat.Hom.ext (Equiv.self_trans_symm F.toEquiv)

/-- Two objects are isomorphic in the groupoid `Γ[k]` exactly when they are isomorphic in the
sense of the first paper. -/
theorem ValueCat.nonempty_iso_iff {k : ℕ} (U V : ValueCat (J := J) A k) :
    Nonempty (U ≅ V) ↔ ValueObject.Isomorphic A U.obj V.obj := by
  constructor
  · rintro ⟨e⟩
    exact ⟨e.hom.toEquiv, e.hom.definable⟩
  · rintro ⟨e, he⟩
    exact ⟨(Groupoid.isoEquivHom U V).symm ⟨e, he⟩⟩

/-! ### The full subcategory `Γ^c[k]` -/

/-- The objects of `Γ[k]` all of whose pieces are finite, the objects of `Γ^c[k]`. -/
def ValueCat.finite (k : ℕ) : ObjectProperty (ValueCat (J := J) A k) :=
  fun U => U.obj.IsFinite

/-- An object lies in `Γ^c[k]` exactly when all of its pieces are finite. -/
@[simp]
theorem ValueCat.finite_iff {k : ℕ} (U : ValueCat (J := J) A k) :
    ValueCat.finite A k U ↔ U.obj.IsFinite :=
  Iff.rfl

/-- **Definition 3.13**, the category `Γ^c[k]`: the full subcategory of `Γ[k]` of the objects all
of whose pieces are finite. -/
abbrev ValueCatFinite (k : ℕ) := (ValueCat.finite (J := J) A k).FullSubcategory

/-- **`Γ^c[k]` is a groupoid**, as a full subcategory of the groupoid `Γ[k]`. -/
instance ValueCatFinite.instGroupoid {k : ℕ} : Groupoid (ValueCatFinite (J := J) A k) :=
  inferInstanceAs (Groupoid (InducedCategory (ValueCat (J := J) A k)
    ObjectProperty.FullSubcategory.obj))

/-- Two objects are isomorphic in `Γ^c[k]` exactly when they are isomorphic in the sense of the
first paper. -/
theorem ValueCatFinite.nonempty_iso_iff {k : ℕ} (U V : ValueCatFinite (J := J) A k) :
    Nonempty (U ≅ V) ↔ ValueObject.Isomorphic A U.obj.obj V.obj.obj :=
  ((ValueCat.finite (J := J) A k).fullyFaithfulι.isoEquiv.nonempty_congr).trans
    (ValueCat.nonempty_iso_iff A _ _)

end IntegrationTCVF.Section3
