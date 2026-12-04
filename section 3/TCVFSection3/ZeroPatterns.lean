module

public import TCVFSection3.DoublyBoundedRV
public import TCVFSection3.LevelSemigroups
public import TCVFSection3.CanonicalDefinability
public import Section5.ObjectBlowupIsp
public import Section5.GradedSpecialBlowupLength
import all Section4.Objects

/-!
# Notation 3.7 · Objects of `RV[≤k]` given by a map to `RV₀^k`

An object `(U, f)` of `RV[k]` (Definition 3.6, the first paper's `RVObject`) has a label
`f : U → RV^k` whose coordinates are nonzero. Notation 3.7 also allows a definable finite-to-one
function `f : U → RV₀^k` whose coordinates may vanish (`RVLeObject`). Then `(U, f)` is the object
of `RV[≤k] = ⊕_{i ≤ k} RV[i]` whose summand of degree `i` is `(U_i, f_i)`
(`RVLeObject.component`): `U_i` is the set of the points `u` at which exactly `i` coordinates of
`f(u)` are nonzero (`RVLeObject.degreeSet`), and `f_i(u)` lists these coordinates in their order.
The sets `U_i` partition `U` (`RVLeObject.iUnion_degreeSet`, `RVLeObject.degreeSet_disjoint`);
each is a finite union of the sets of points with a given zero pattern (`RVLeObject.patternSet`).

The class of `(U, f)` is `∑_{i ≤ k} [(U_i, f_i)]`, in `K₊ RV[≤k] = ⊕_{i ≤ k} K₊ RV[i]`
(`RVLeObject.leClass`, with the semigroups `GradedScissors.LevelPlus` of `rvScissors`) and in
`K₊ RV[*]` (`RVLeObject.cls`). The first paper's object of `RV[≤k]` is the tagged family of the
components (`RVLeObject.toTagged`); its class is the image of `RVLeObject.cls` under `rvToFirst`.

For `k ≤ n` and a definable set `U ⊆ RV₀^n` on which the projection `pr_{≤k}` to the first `k`
coordinates is finite-to-one, `U_{≤k} = (U, pr_{≤k})` is `RVLeObject.ofProj`, with class
`[U]_{≤k}` (`RVLeObject.projClass`). Every object is isomorphic to one of this form:

* an object `(V, g)` of `RV[k]` is isomorphic to the summand of degree `k` of `(Γ_g)_{≤k}`, where
  `Γ_g = {(g(v), v)}` is the graph of `g`, and the other summands are empty
  (`RVObject.graphLe`, `RVObject.exists_proj_presentation`);
* an object of `RV[≤k]`, a family `(W_i)_{i ≤ k}` with `W_i` in `RV[i]`, has its summands
  isomorphic to the components of `D_{≤k}`, where `D` is the first paper's padded set of the
  family (`RVLeObject.ofFamily`, `RVLeObject.exists_family_proj_presentation`); in particular
  this holds for the components of any `(U, f)` (`RVLeObject.exists_proj_presentation`).

Here the morphisms of `RV[i]` are the definable bijections of the sets (`RVObject.Isomorphic`).
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5 FirstOrder Set

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]

/-- **Notation 3.7**: a pair `(U, f)` with `U` a definable set in `RV₀` and `f : U → RV₀^k` a
definable finite-to-one function. Unlike the labels of `RVObject`, the coordinates of `f` may
vanish. -/
structure RVLeObject {L : Language} {E : Type*} (M : SortedStructure L E (CanonicalSort O))
    (S : SortedSubstructure M) (k : ℕ) where
  /-- The number of coordinates of `U`. -/
  arity : ℕ
  carrier : Set (Fin arity → RV0 O)
  definable : isRVSet M S carrier
  /-- The function `f : U → RV₀^k`. -/
  label : carrier → Fin k → RV0 O
  graph : SortedDefinableOver M S.carrier (rvGraph (X := CanonicalSort O) label)
  finiteFibers : ∀ y, (label ⁻¹' {y}).Finite

variable {L : Language} [L.Structure K] [L.Structure (Residue O)]
  {E : Type*} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

/-- Reading some coordinates of the values of a definable function keeps its graph definable. -/
theorem rvGraph_comp_coords {n m l : ℕ} {D : Set (Fin n → RV0 O)} (g : D → Fin m → RV0 O)
    (hg : SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) g))
    (p : Fin l → Fin m) :
    SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) (fun x => g x ∘ p)) := by
  have hg' : isRVSet M₀ S {w : Fin n ⊕ Fin m → RV0 O | ∃ x : D,
      x.val = w ∘ Sum.inl ∧ g x = w ∘ Sum.inr} := hg
  have h1 := isRVSet_precomp (M := M₀) (S := S)
    (Sum.elim (fun i => Sum.inl (Sum.inl i)) Sum.inr : Fin n ⊕ Fin m → (Fin n ⊕ Fin l) ⊕ Fin m) hg'
  have h2 : ∀ j : Fin l, isRVSet M₀ S {z : (Fin n ⊕ Fin l) ⊕ Fin m → RV0 O |
      z (Sum.inl (Sum.inr j)) = z (Sum.inr (p j))} := fun j => isRVSet_eq _ _
  have := isRVSet_project (M := M₀) (S := S) (isRVSet_inter h1 (isRVSet_iInter h2))
  show isRVSet M₀ S {w : Fin n ⊕ Fin l → RV0 O | ∃ x : D,
      x.val = w ∘ Sum.inl ∧ g x ∘ p = w ∘ Sum.inr}
  convert this using 1
  ext w
  constructor
  · rintro ⟨x, hx, hl⟩
    refine ⟨g x, ⟨x, hx, rfl⟩, mem_iInter.mpr fun j => ?_⟩
    simpa using (congrFun hl j).symm
  · rintro ⟨y, ⟨x, hx, hl⟩, hj⟩
    refine ⟨x, hx, funext fun j => ?_⟩
    have := mem_iInter.mp hj j
    simp only [mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr] at this
    have hl' := congrFun hl (p j)
    simp only [Function.comp_apply, Sum.elim_inr] at hl' ⊢
    rw [hl', this]

/-- A definable set is definably equivalent to its image under a coordinate map `x ↦ x ∘ p`
that is injective on it. -/
theorem rvDefinablyEquivalent_of_coords {n m : ℕ} {D : Set (Fin n → RV0 O)}
    {B : Set (Fin m → RV0 O)} (hD : isRVSet M₀ S D) (p : Fin m → Fin n)
    (hmaps : ∀ x ∈ D, x ∘ p ∈ B) (hinj : InjOn (· ∘ p) D) (hsurj : ∀ y ∈ B, ∃ x ∈ D, x ∘ p = y) :
    RVDefinablyEquivalent M₀ S.carrier D B := by
  let f : D → B := fun x => ⟨x.val ∘ p, hmaps _ x.property⟩
  have hf : Function.Bijective f := by
    refine ⟨fun x y h => Subtype.ext (hinj x.property y.property (congrArg Subtype.val h)),
      fun y => ?_⟩
    obtain ⟨x, hx, hxy⟩ := hsurj y.val y.property
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  exact ⟨Equiv.ofBijective f hf,
    rvGraph_comp_coords (fun x : D => x.val) (definable_identity_label M₀ S hD) p⟩

/-- Equal definable sets are definably equivalent. -/
theorem rvDefinablyEquivalent_of_eq {n : ℕ} {D B : Set (Fin n → RV0 O)} (hD : isRVSet M₀ S D)
    (h : D = B) : RVDefinablyEquivalent M₀ S.carrier D B :=
  rvDefinablyEquivalent_of_coords hD id (fun _ hx => h ▸ hx) (fun _ _ _ _ h => h)
    (fun y hy => ⟨y, h ▸ hy, rfl⟩)

namespace RVLeObject

/-! ### Zero patterns and components -/

/-- The nonzero coordinates of a tuple. -/
@[expose]
def support {k : ℕ} (y : Fin k → RV0 O) : Finset (Fin k) := by
  classical exact Finset.univ.filter fun i => y i ≠ 0

omit [LinearOrder K] [IsStrictOrderedRing K] in
@[simp]
theorem mem_support {k : ℕ} {y : Fin k → RV0 O} {i : Fin k} : i ∈ support y ↔ y i ≠ 0 := by
  classical
  unfold support
  simp

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem card_support_le {k : ℕ} (y : Fin k → RV0 O) : (support y).card ≤ k := by
  simpa using (support y).card_le_univ

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem support_eq_univ {k : ℕ} {y : Fin k → RV0 O} (h : ∀ i, y i ≠ 0) :
    support y = Finset.univ :=
  Finset.eq_univ_of_forall fun i => mem_support.mpr (h i)

variable {k : ℕ} (U : RVLeObject (canonicalStructure (L := L) O hO.out P) S k)

/-- The points `u` with zero pattern `J`: `f(u)_i ≠ 0` exactly for `i ∈ J`. -/
@[expose]
def patternSet (J : Finset (Fin k)) : Set (Fin U.arity → RV0 O) :=
  {x | ∃ h : x ∈ U.carrier, ∀ i, U.label ⟨x, h⟩ i ≠ 0 ↔ i ∈ J}

theorem patternSet_subset (J : Finset (Fin k)) : U.patternSet J ⊆ U.carrier :=
  fun _ ⟨h, _⟩ => h

theorem isRVSet_patternSet (J : Finset (Fin k)) : isRVSet M₀ S (U.patternSet J) := by
  classical
  have hg : isRVSet M₀ S {w : Fin U.arity ⊕ Fin k → RV0 O | ∃ x : U.carrier,
      x.val = w ∘ Sum.inl ∧ U.label x = w ∘ Sum.inr} := U.graph
  have hz : ∀ i : Fin k,
      isRVSet M₀ S {w : Fin U.arity ⊕ Fin k → RV0 O | w (Sum.inr i) ≠ 0 ↔ i ∈ J} := by
    intro i
    have h0 := isRVSet_eq_param (S := S) (I := Fin U.arity ⊕ Fin k) (Sum.inr i) 0
      (S.closed .rvZero (fun i => i.elim0) (fun i => i.elim0))
    by_cases hi : i ∈ J
    · convert isRVSet_compl h0 using 1
      ext w; simp [hi]
    · convert h0 using 1
      ext w; simp [hi]
  have := isRVSet_project (M := M₀) (S := S) (isRVSet_inter hg (isRVSet_iInter hz))
  convert this using 1
  ext x
  constructor
  · rintro ⟨h, hJ⟩
    exact ⟨U.label ⟨x, h⟩, ⟨⟨x, h⟩, rfl, rfl⟩, mem_iInter.mpr fun i => hJ i⟩
  · rintro ⟨y, ⟨⟨u, hu, hl⟩, hJ⟩⟩
    have hx : u.val = x := by simpa using hu
    subst hx
    refine ⟨u.property, fun i => ?_⟩
    have := (mem_iInter.mp hJ) i
    simp only [mem_ofPred_eq, Sum.elim_inr] at this
    have hl' : U.label u i = y i := by simpa using congrFun hl i
    simpa [hl'] using this

theorem mem_patternSet_iff {J : Finset (Fin k)} {x : Fin U.arity → RV0 O} :
    x ∈ U.patternSet J ↔ ∃ h : x ∈ U.carrier, support (U.label ⟨x, h⟩) = J := by
  constructor
  · rintro ⟨h, hJ⟩
    exact ⟨h, Finset.ext fun i => by simp [hJ i]⟩
  · rintro ⟨h, rfl⟩
    exact ⟨h, fun i => by simp⟩

/-- The points of degree `i`: those at which exactly `i` coordinates of `f` are nonzero. -/
@[expose]
def degreeSet (i : ℕ) : Set (Fin U.arity → RV0 O) :=
  {x | ∃ h : x ∈ U.carrier, (support (U.label ⟨x, h⟩)).card = i}

theorem degreeSet_subset (i : ℕ) : U.degreeSet i ⊆ U.carrier := fun _ ⟨h, _⟩ => h

theorem degreeSet_eq_iUnion (i : ℕ) :
    U.degreeSet i = ⋃ J : {J : Finset (Fin k) // J.card = i}, U.patternSet J.1 := by
  ext x
  simp only [mem_iUnion, mem_patternSet_iff, degreeSet, mem_ofPred_eq]
  constructor
  · rintro ⟨h, hc⟩
    exact ⟨⟨_, hc⟩, h, rfl⟩
  · rintro ⟨⟨J, hJ⟩, h, rfl⟩
    exact ⟨h, hJ⟩

theorem isRVSet_degreeSet (i : ℕ) : isRVSet M₀ S (U.degreeSet i) := by
  rw [degreeSet_eq_iUnion]
  exact isRVSet_iUnion fun J => U.isRVSet_patternSet J.1

/-- **The components partition `U`**: the sets `U_i` are pairwise disjoint. -/
theorem degreeSet_disjoint {i j : ℕ} (h : i ≠ j) : Disjoint (U.degreeSet i) (U.degreeSet j) := by
  rw [Set.disjoint_left]
  rintro x ⟨hx, hi⟩ ⟨hx', hj⟩
  exact h (hi.symm.trans hj)

/-- **The components partition `U`**: every point has some degree `i ≤ k`. -/
theorem iUnion_degreeSet : ⋃ i : Fin (k + 1), U.degreeSet i = U.carrier := by
  ext x
  simp only [mem_iUnion]
  constructor
  · rintro ⟨i, h, _⟩
    exact h
  · intro h
    exact ⟨⟨_, Nat.lt_succ_of_le (card_support_le (U.label ⟨x, h⟩))⟩, h, rfl⟩

theorem degreeSet_eq_empty {i : ℕ} (h : k < i) : U.degreeSet i = ∅ :=
  eq_empty_of_forall_notMem fun x ⟨hx, hi⟩ => by
    have := card_support_le (U.label ⟨x, hx⟩)
    omega

/-- If no coordinate of `f` vanishes, every point has degree `k`. -/
theorem degreeSet_self_of_ne_zero (h : ∀ x i, U.label x i ≠ 0) : U.degreeSet k = U.carrier :=
  Subset.antisymm (U.degreeSet_subset k) fun x hx =>
    ⟨hx, by rw [support_eq_univ (h ⟨x, hx⟩), Finset.card_univ, Fintype.card_fin]⟩

theorem degreeSet_eq_empty_of_ne_zero (h : ∀ x i, U.label x i ≠ 0) {i : ℕ} (hi : i ≠ k) :
    U.degreeSet i = ∅ := by
  have hd := U.degreeSet_disjoint hi
  rw [U.degreeSet_self_of_ne_zero h] at hd
  exact eq_empty_of_subset_empty fun x hx => disjoint_left.mp hd hx (U.degreeSet_subset i hx)

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem orderEmbOfFin_congr {s t : Finset (Fin k)} (h : s = t) {i : ℕ} (hs : s.card = i)
    (ht : t.card = i) : s.orderEmbOfFin hs = t.orderEmbOfFin ht := by
  subst h; rfl

theorem graph_component (i : ℕ) :
    isRVSet M₀ S {w : Fin U.arity ⊕ Fin i → RV0 O | ∃ x : U.degreeSet i,
      x.val = w ∘ Sum.inl ∧ U.label ⟨x.val, x.property.1⟩ ∘
        (support (U.label ⟨x.val, x.property.1⟩)).orderEmbOfFin x.property.2 = w ∘ Sum.inr} := by
  have hJ : ∀ J : {J : Finset (Fin k) // J.card = i}, isRVSet M₀ S
      {w : Fin U.arity ⊕ Fin i → RV0 O | ∃ x : U.patternSet J.1, x.val = w ∘ Sum.inl ∧
        U.label ⟨x.val, U.patternSet_subset J.1 x.property⟩ ∘ J.1.orderEmbOfFin J.2 =
          w ∘ Sum.inr} := fun J =>
    rvGraph_comp_coords _ (rvGraph_restrict (U.patternSet_subset J.1) U.label U.graph
      (U.isRVSet_patternSet J.1)) (J.1.orderEmbOfFin J.2)
  convert isRVSet_iUnion hJ using 1
  ext w
  simp only [mem_iUnion, mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx, hl⟩
    exact ⟨⟨_, x.property.2⟩, ⟨x.val, (U.mem_patternSet_iff).mpr ⟨x.property.1, rfl⟩⟩, hx, hl⟩
  · rintro ⟨J, x, hx, hl⟩
    obtain ⟨h, hs⟩ := (U.mem_patternSet_iff).mp x.property
    refine ⟨⟨x.val, h, by rw [hs]; exact J.2⟩, hx, ?_⟩
    rw [← hl, orderEmbOfFin_congr hs]

/-- **Notation 3.7**: the component `(U_i, f_i)` of degree `i` of `(U, f)`, an object of `RV[i]`:
the points at which exactly `i` coordinates of `f` are nonzero, labelled by these coordinates in
their order. -/
@[expose]
def component (i : ℕ) : RVObject M₀ S i where
  arity := U.arity
  carrier := U.degreeSet i
  definable := U.isRVSet_degreeSet i
  label x := U.label ⟨x.val, x.property.1⟩ ∘
    (support (U.label ⟨x.val, x.property.1⟩)).orderEmbOfFin x.property.2
  graph := U.graph_component i
  nonzero x j := (mem_support (y := U.label ⟨x.val, x.property.1⟩)).mp
    ((support (U.label ⟨x.val, x.property.1⟩)).orderEmbOfFin_mem x.property.2 j)
  finiteFibers y := by
    classical
    -- on the points of pattern `J`, the value of `f` is `y` placed on `J` and zero elsewhere
    let c (J : {J : Finset (Fin k) // J.card = i}) : Fin k → RV0 O := fun j =>
      if h : j ∈ J.1 then y ((J.1.orderIsoOfFin J.2).symm ⟨j, h⟩) else 0
    apply ((Set.finite_iUnion fun J => (U.finiteFibers (c J)).image
      (fun x : U.carrier => x.val)).preimage
      (f := fun x : U.degreeSet i => x.val) (fun a _ b _ h => Subtype.ext h)).subset
    intro x hx
    simp only [mem_preimage, mem_singleton_iff] at hx
    refine mem_iUnion.mpr ⟨⟨_, x.property.2⟩, ⟨x.val, x.property.1⟩, ?_, rfl⟩
    simp only [mem_preimage, mem_singleton_iff]
    funext j
    by_cases hj : j ∈ support (U.label ⟨x.val, x.property.1⟩)
    · have he : (support (U.label ⟨x.val, x.property.1⟩)).orderEmbOfFin x.property.2
          (((support (U.label ⟨x.val, x.property.1⟩)).orderIsoOfFin x.property.2).symm
            ⟨j, hj⟩) = j := by
        rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
      show _ = dite _ _ _
      rw [dite_eq_left hj, ← hx]
      exact (congrArg (U.label ⟨x.val, x.property.1⟩) he).symm
    · show _ = dite _ _ _
      rw [dite_eq_right hj]
      simpa using hj

@[simp]
theorem component_carrier (i : ℕ) : (U.component i).carrier = U.degreeSet i := rfl

/-! ### Classes -/

/-- The class of `(U, f)` in `K₊ RV[*]`: the sum of the classes of its components. -/
@[expose]
def cls : (rvScissors M₀ S).Semiring :=
  ∑ i : Fin (k + 1), (rvScissors M₀ S).cls (U.component i)

/-- **Notation 3.7**: the class of `(U, f)` in `K₊ RV[≤k] = ⊕_{i ≤ k} K₊ RV[i]`, with the class
of the component `(U_i, f_i)` in the summand of degree `i`. -/
@[expose]
def leClass : DirectSum (Fin (k + 1)) (fun i => (rvScissors M₀ S).LevelPlus i) :=
  ∑ i : Fin (k + 1), DirectSum.of (fun i : Fin (k + 1) => (rvScissors M₀ S).LevelPlus i) i
    (GradedScissors.lpcls (C := rvScissors M₀ S) (U.component i))

/-- If no coordinate of `f` vanishes, the class of `(U, f)` is that of its component of
degree `k`. -/
theorem cls_of_ne_zero (h : ∀ x i, U.label x i ≠ 0) :
    U.cls = (rvScissors M₀ S).cls (U.component k) := by
  rw [cls, Finset.sum_eq_single (Fin.last k)]
  · rfl
  · intro i _ hi
    exact GradedScissors.cls_eq_zero (C := rvScissors M₀ S)
      (U.degreeSet_eq_empty_of_ne_zero h fun h' => hi (Fin.ext h'))
  · intro h'
    exact absurd (Finset.mem_univ _) h'

theorem leClass_of_ne_zero (h : ∀ x i, U.label x i ≠ 0) :
    U.leClass = DirectSum.of (fun i : Fin (k + 1) => (rvScissors M₀ S).LevelPlus i) (Fin.last k)
      (GradedScissors.lpcls (C := rvScissors M₀ S) (U.component k)) := by
  rw [leClass, Finset.sum_eq_single (Fin.last k)]
  · rfl
  · intro i _ hi
    rw [GradedScissors.lpcls_eq_zero (C := rvScissors M₀ S) (U := U.component i)
      (U.degreeSet_eq_empty_of_ne_zero h fun h' => hi (Fin.ext h')), map_zero]
  · intro h'
    exact absurd (Finset.mem_univ _) h'

/-- The object of the first paper's `RV[≤k]` given by `(U, f)`: the tagged family of its
components. -/
@[expose]
def toTagged : RVTaggedObject M₀ S := ⟨k + 1, fun i => ⟨i, U.component i⟩⟩

theorem toTagged_degreeAtMost : U.toTagged.DegreeAtMost k :=
  fun i _ => Nat.lt_succ_iff.mp i.isLt

/-- The class of the tagged family is the image of the class of `(U, f)` in the first paper's
semiring. -/
theorem toTagged_toClass : U.toTagged.toClass = rvToFirst M₀ S U.cls := by
  rw [cls, map_sum, RVTaggedObject.toClass]
  simp only [rvToFirst_cls]
  rfl

/-! ### Coordinate projections -/

/-- **Notation 3.7**: `U_{≤k} = (U, pr_{≤k})` for a definable set `U ⊆ RV₀^n`, `k ≤ n`, on which
the projection to the first `k` coordinates is finite-to-one. -/
@[expose]
def ofProj {n : ℕ} (hk : k ≤ n) (D : Set (Fin n → RV0 O))
    (hD : isRVSet (canonicalStructure (L := L) O hO.out P) S D)
    (hfin : ∀ y : Fin k → RV0 O, {x ∈ D | x ∘ Fin.castLE hk = y}.Finite) :
    RVLeObject (canonicalStructure (L := L) O hO.out P) S k where
  arity := n
  carrier := D
  definable := hD
  label x := x.val ∘ Fin.castLE hk
  graph := rvGraph_comp_coords (fun x : D => x.val) (definable_identity_label M₀ S hD)
    (Fin.castLE hk)
  finiteFibers y := by
    apply ((hfin y).preimage (f := fun x : D => x.val) (fun a _ b _ h => Subtype.ext h)).subset
    intro x hx
    exact ⟨x.property, hx⟩

/-- **Notation 3.7**: the class `[U]_{≤k}` of `U_{≤k}` in `K₊ RV[≤k]`. -/
@[expose]
def projClass {n : ℕ} (hk : k ≤ n) (D : Set (Fin n → RV0 O))
    (hD : isRVSet (canonicalStructure (L := L) O hO.out P) S D)
    (hfin : ∀ y : Fin k → RV0 O, {x ∈ D | x ∘ Fin.castLE hk = y}.Finite) :
    DirectSum (Fin (k + 1)) (fun i => (rvScissors M₀ S).LevelPlus i) :=
  (ofProj hk D hD hfin).leClass

end RVLeObject

/-! ### Objects of `RV[k]` as coordinate projections -/

namespace RVObject

variable {k : ℕ} (V : RVObject (canonicalStructure (L := L) O hO.out P) S k)

/-- An object of `RV[k]` viewed as an object of `RV[≤k]`. -/
@[expose]
def toLe : RVLeObject M₀ S k where
  arity := V.arity
  carrier := V.carrier
  definable := V.definable
  label := V.label
  graph := V.graph
  finiteFibers := V.finiteFibers

theorem toLe_component_isomorphic : ((toLe V).component k).Isomorphic M₀ S V :=
  rvDefinablyEquivalent_of_eq ((toLe V).isRVSet_degreeSet k)
    ((toLe V).degreeSet_self_of_ne_zero V.nonzero)

theorem toLe_component_eq_empty {i : ℕ} (hi : i ≠ k) : ((toLe V).component i).carrier = ∅ :=
  (toLe V).degreeSet_eq_empty_of_ne_zero V.nonzero hi

theorem toLe_cls : (toLe V).cls = (rvScissors M₀ S).cls V := by
  rw [RVLeObject.cls_of_ne_zero _ V.nonzero]
  exact GradedScissors.cls_eq_of_iso (C := rvScissors M₀ S) (toLe_component_isomorphic V)

theorem toLe_leClass : (toLe V).leClass =
    DirectSum.of (fun i : Fin (k + 1) => (rvScissors M₀ S).LevelPlus i) (Fin.last k)
      (GradedScissors.lpcls (C := rvScissors M₀ S) V) := by
  rw [RVLeObject.leClass_of_ne_zero _ V.nonzero]
  exact congrArg _ (GradedScissors.lpcls_eq_of_iso (C := rvScissors M₀ S)
    (toLe_component_isomorphic V))

/-- The graph `Γ_g = {(g(v), v)}` of the label `g` of `V`, in `RV₀^{k + n}`. -/
@[expose]
def graphSet : Set (Fin (k + V.arity) → RV0 O) :=
  {w | ∃ x : V.carrier, x.val = w ∘ Fin.natAdd k ∧ V.label x = w ∘ Fin.castAdd V.arity}

theorem isRVSet_graphSet : isRVSet M₀ S (graphSet V) := by
  have hg : isRVSet M₀ S {w : Fin V.arity ⊕ Fin k → RV0 O | ∃ x : V.carrier,
      x.val = w ∘ Sum.inl ∧ V.label x = w ∘ Sum.inr} := V.graph
  exact isRVSet_precomp (M := M₀) (S := S)
    (Sum.elim (Fin.natAdd k) (Fin.castAdd V.arity) : Fin V.arity ⊕ Fin k → Fin (k + V.arity)) hg

/-- A point of the graph is determined by its last coordinates. -/
theorem graphSet_ext {w w' : Fin (k + V.arity) → RV0 O} (hw : w ∈ graphSet V)
    (hw' : w' ∈ graphSet V) (h : w ∘ Fin.natAdd k = w' ∘ Fin.natAdd k) : w = w' := by
  obtain ⟨x, hx, hl⟩ := hw
  obtain ⟨x', hx', hl'⟩ := hw'
  have hxx : x = x' := Subtype.ext (hx.trans (h.trans hx'.symm))
  subst hxx
  funext j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · exact (congrFun hl j).symm.trans (congrFun hl' j)
  · exact congrFun h j

/-- An object of `RV[k]` is definably equivalent to the graph of its label. -/
theorem isomorphic_graphSet : RVDefinablyEquivalent M₀ S.carrier (graphSet V) V.carrier := by
  refine rvDefinablyEquivalent_of_coords (isRVSet_graphSet V) (Fin.natAdd k)
    (fun w ⟨x, hx, _⟩ => hx ▸ x.property) (fun w hw w' hw' h => graphSet_ext V hw hw' h)
    fun y hy => ⟨Fin.append (V.label ⟨y, hy⟩) y, ⟨⟨y, hy⟩, ?_, ?_⟩, ?_⟩
  · funext j; simp
  · funext j; simp
  · funext j; simp

/-- `(Γ_g)_{≤k}`: the graph of the label of `V` with the projection to its first `k`
coordinates. -/
@[expose]
def graphLe : RVLeObject M₀ S k :=
  RVLeObject.ofProj (Nat.le_add_right k V.arity) (graphSet V) (isRVSet_graphSet V) (by
    intro y
    refine Finite.of_finite_image (f := (· ∘ Fin.natAdd k))
      (((V.finiteFibers y).image Subtype.val).subset ?_)
      (fun w hw w' hw' h => graphSet_ext V hw.1 hw'.1 h)
    rintro _ ⟨w, ⟨⟨x, hx, hl⟩, hy⟩, rfl⟩
    refine ⟨x, ?_, hx⟩
    simp only [mem_preimage, mem_singleton_iff]
    rw [hl, ← hy]
    rfl)

theorem graphLe_label_ne_zero (x : (graphLe V).carrier) (i : Fin k) :
    (graphLe V).label x i ≠ 0 := by
  obtain ⟨u, -, hl⟩ := x.property
  have := V.nonzero u i
  rw [hl] at this
  exact this

theorem graphLe_degreeSet_self : (graphLe V).degreeSet k = graphSet V :=
  (graphLe V).degreeSet_self_of_ne_zero (graphLe_label_ne_zero V)

theorem graphLe_component_eq_empty {i : ℕ} (hi : i ≠ k) : ((graphLe V).component i).carrier = ∅ :=
  (graphLe V).degreeSet_eq_empty_of_ne_zero (graphLe_label_ne_zero V) hi

/-- The summand of degree `k` of `(Γ_g)_{≤k}` is isomorphic to `V`. -/
theorem graphLe_component_isomorphic : ((graphLe V).component k).Isomorphic M₀ S V := by
  change RVDefinablyEquivalent M₀ S.carrier ((graphLe V).degreeSet k) V.carrier
  rw [graphLe_degreeSet_self]
  exact isomorphic_graphSet V

/-- **Notation 3.7**: `[Γ_g]_{≤k} = [(V, g)]` in `K₊ RV[*]`. -/
theorem graphLe_cls : (graphLe V).cls = (rvScissors M₀ S).cls V := by
  rw [RVLeObject.cls_of_ne_zero _ (graphLe_label_ne_zero V)]
  exact GradedScissors.cls_eq_of_iso (C := rvScissors M₀ S) (graphLe_component_isomorphic V)

/-- **Notation 3.7**: in `K₊ RV[≤k] = ⊕_{i ≤ k} K₊ RV[i]`, `[Γ_g]_{≤k}` is the class of `(V, g)`
in degree `k`. -/
theorem graphLe_leClass : (graphLe V).leClass =
    DirectSum.of (fun i : Fin (k + 1) => (rvScissors M₀ S).LevelPlus i) (Fin.last k)
      (GradedScissors.lpcls (C := rvScissors M₀ S) V) := by
  rw [RVLeObject.leClass_of_ne_zero _ (graphLe_label_ne_zero V)]
  exact congrArg _ (GradedScissors.lpcls_eq_of_iso (C := rvScissors M₀ S)
    (graphLe_component_isomorphic V))

/-- **Notation 3.7**: every object of `RV[k]` is isomorphic to the summand of degree `k` of an
object `D_{≤k}` given by a coordinate projection, whose other summands are empty. -/
theorem exists_proj_presentation :
    ∃ (n : ℕ) (hk : k ≤ n) (D : Set (Fin n → RV0 O)) (hD : isRVSet M₀ S D)
      (hfin : ∀ y : Fin k → RV0 O, {x ∈ D | x ∘ Fin.castLE hk = y}.Finite),
      ((RVLeObject.ofProj hk D hD hfin).component k).Isomorphic M₀ S V ∧
        ∀ i ≠ k, ((RVLeObject.ofProj hk D hD hfin).component i).carrier = ∅ :=
  ⟨_, _, _, _, _, graphLe_component_isomorphic V, fun _ hi => graphLe_component_eq_empty V hi⟩

end RVObject

/-! ### Objects of `RV[≤k]` as coordinate projections -/

namespace RVLeObject

variable {k : ℕ} (W : (i : Fin (k + 1)) → RVObject (canonicalStructure (L := L) O hO.out P) S i)

/-- The coordinates `Fin k ⊕ J` of the first paper's padded set of a family `W`, listed as
`Fin (k + |J|)` with those of `Fin k` first. -/
@[expose]
def familyIndex : Fin (k + Fintype.card (paddedTags W)) ≃ Fin k ⊕ paddedTags W :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) (Fintype.equivFin _).symm)

theorem familyIndex_symm_inl (j : Fin k) :
    (familyIndex W).symm (Sum.inl j) = Fin.castLE (Nat.le_add_right k _) j :=
  Fin.ext rfl

/-- The first paper's padded set of the family `W`, in `RV₀^{k + |J|}`. -/
@[expose]
def familySet : Set (Fin (k + Fintype.card (paddedTags W)) → RV0 O) :=
  {x | x ∘ (familyIndex W).symm ∈ paddedLabels W}

theorem isRVSet_familySet : isRVSet M₀ S (familySet W) :=
  isRVSet_precomp _ (paddedLabels_definable O hO.out P S W)

theorem familySet_finite (y : Fin k → RV0 O) :
    {x ∈ familySet W | x ∘ Fin.castLE (Nat.le_add_right k _) = y}.Finite := by
  have hy : ∀ x ∈ {x ∈ familySet W | x ∘ Fin.castLE (Nat.le_add_right k _) = y},
      x ∘ (familyIndex W).symm = Sum.elim y (x ∘ (familyIndex W).symm ∘ Sum.inr) := by
    rintro x ⟨-, hx⟩
    funext j
    rcases j with j | j
    · rw [← hx]
      simp [familyIndex_symm_inl]
    · rfl
  refine Finite.of_finite_image (f := fun x => x ∘ (familyIndex W).symm ∘ Sum.inr)
    ((paddedLabels_finite W y).subset ?_) fun x hx x' hx' h => ?_
  · rintro _ ⟨x, hx, rfl⟩
    change Sum.elim y _ ∈ paddedLabels W
    rw [← hy x hx]
    exact hx.1
  · have := (hy x hx).trans ((congrArg (Sum.elim y) h).trans (hy x' hx').symm)
    exact (familyIndex W).symm.surjective.injective_comp_right this

/-- **Notation 3.7** for an object of `RV[≤k]`: the family `W` presented as `D_{≤k}`, with `D` the
first paper's padded set of `W`. -/
@[expose]
def ofFamily : RVLeObject M₀ S k :=
  ofProj (Nat.le_add_right k _) (familySet W) (isRVSet_familySet W) (familySet_finite W)

theorem mem_ofFamily_degreeSet {i : Fin (k + 1)}
    {x : Fin (k + Fintype.card (paddedTags W)) → RV0 O} :
    x ∈ (ofFamily W).degreeSet i ↔ x ∘ (familyIndex W).symm ∈ paddedSummandLabels W i := by
  have hsupp : ∀ i' : Fin (k + 1), x ∘ (familyIndex W).symm ∈ paddedSummandLabels W i' →
      support (x ∘ Fin.castLE (Nat.le_add_right k _)) = degreeSegment i' := by
    intro i' hx
    ext j
    rw [mem_support, ← paddedSummandLabels_support hx j]
    simp [familyIndex_symm_inl]
  change (∃ _ : x ∈ familySet W, (support (x ∘ Fin.castLE (Nat.le_add_right k _))).card = i) ↔ _
  constructor
  · rintro ⟨hx, hc⟩
    obtain ⟨i', hi'⟩ := mem_iUnion.mp (show x ∘ (familyIndex W).symm ∈ paddedLabels W from hx)
    rw [hsupp i' hi', degreeSegment_card] at hc
    rwa [show i = i' from Fin.ext hc.symm]
  · intro hx
    exact ⟨mem_iUnion.mpr ⟨i, hx⟩, by rw [hsupp i hx, degreeSegment_card]⟩

/-- **Notation 3.7**: the summand of degree `i` of `D_{≤k}` is isomorphic to `W i`. -/
theorem ofFamily_component_isomorphic (i : Fin (k + 1)) :
    ((ofFamily W).component i).Isomorphic M₀ S (W i) := by
  change RVDefinablyEquivalent M₀ S.carrier ((ofFamily W).degreeSet i) (W i).carrier
  refine rvDefinablyEquivalent_of_coords ((ofFamily W).isRVSet_degreeSet i)
    (fun c => (familyIndex W).symm (Sum.inr ⟨i, c⟩)) ?_ ?_ ?_
  · intro x hx
    obtain ⟨⟨u, hu, -⟩, -, -⟩ := (mem_ofFamily_degreeSet W).mp hx
    have h : u.val = (x ∘ fun c => (familyIndex W).symm (Sum.inr ⟨i, c⟩)) := hu
    exact h ▸ u.property
  · intro x hx x' hx' h
    have := paddedSummandLabels_eq ((mem_ofFamily_degreeSet W).mp hx)
      ((mem_ofFamily_degreeSet W).mp hx') fun c => congrFun h c
    exact (familyIndex W).symm.surjective.injective_comp_right this
  · intro y hy
    refine ⟨paddedPointLabels W i ⟨y, hy⟩ ∘ familyIndex W, (mem_ofFamily_degreeSet W).mpr ?_, ?_⟩
    · have h : (paddedPointLabels W i ⟨y, hy⟩ ∘ familyIndex W) ∘ (familyIndex W).symm =
          paddedPointLabels W i ⟨y, hy⟩ := by
        funext j
        simp
      exact (congrArg (· ∈ paddedSummandLabels W i) h).mpr (paddedPointLabels_mem W i ⟨y, hy⟩)
    · funext c
      show paddedPointLabels W i ⟨y, hy⟩ (familyIndex W ((familyIndex W).symm (Sum.inr ⟨i, c⟩))) =
        y c
      rw [Equiv.apply_symm_apply]
      exact paddedPointLabels_block W i ⟨y, hy⟩ c

/-- The class of `D_{≤k}` in `K₊ RV[≤k]` is that of the family `W`. -/
theorem ofFamily_leClass : (ofFamily W).leClass =
    ∑ i : Fin (k + 1), DirectSum.of (fun i : Fin (k + 1) => (rvScissors M₀ S).LevelPlus i) i
      (GradedScissors.lpcls (C := rvScissors M₀ S) (W i)) :=
  Finset.sum_congr rfl fun i _ => congrArg _ (GradedScissors.lpcls_eq_of_iso
    (C := rvScissors M₀ S) (ofFamily_component_isomorphic W i))

/-- The class of `D_{≤k}` in `K₊ RV[*]` is that of the family `W`. -/
theorem ofFamily_cls : (ofFamily W).cls = ∑ i : Fin (k + 1), (rvScissors M₀ S).cls (W i) :=
  Finset.sum_congr rfl fun i _ => GradedScissors.cls_eq_of_iso (C := rvScissors M₀ S)
    (ofFamily_component_isomorphic W i)

/-- **Notation 3.7**: every object of `RV[≤k]`, a family `(W_i)_{i ≤ k}` with `W_i` in `RV[i]`,
is isomorphic, summand by summand, to an object `D_{≤k}` given by a coordinate projection. -/
theorem exists_family_proj_presentation :
    ∃ (n : ℕ) (hk : k ≤ n) (D : Set (Fin n → RV0 O)) (hD : isRVSet M₀ S D)
      (hfin : ∀ y : Fin k → RV0 O, {x ∈ D | x ∘ Fin.castLE hk = y}.Finite),
      ∀ i : Fin (k + 1), ((ofProj hk D hD hfin).component i).Isomorphic M₀ S (W i) :=
  ⟨_, _, _, _, _, ofFamily_component_isomorphic W⟩

/-- **Notation 3.7**: the components of every `(U, f)` are, degree by degree, isomorphic to those
of an object `D_{≤k}` given by a coordinate projection. -/
theorem exists_proj_presentation (U : RVLeObject M₀ S k) :
    ∃ (n : ℕ) (hk : k ≤ n) (D : Set (Fin n → RV0 O)) (hD : isRVSet M₀ S D)
      (hfin : ∀ y : Fin k → RV0 O, {x ∈ D | x ∘ Fin.castLE hk = y}.Finite),
      ∀ i : Fin (k + 1), ((ofProj hk D hD hfin).component i).Isomorphic M₀ S (U.component i) :=
  exists_family_proj_presentation fun i => U.component i

end RVLeObject

end IntegrationTCVF.Section3
