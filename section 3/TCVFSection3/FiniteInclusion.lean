module

public import TCVFSection3.ResidueBoxes

/-!
# Remark 3.18 · The restriction `K₊ μΓ^c[*] → K₊ μΓRES[*]` is injective

Every element of `K₊ μΓ^c[*]` is a finite sum of classes of objects with a single point
(`exists_sum_singlePoints`): products of classes are classes, and a finite object is cut into its
points. Two such objects of the same degree are isomorphic as soon as their weight classes agree
(`SinglePoint.isomorphic`): in positive degree the identity of total weights is the only condition
at an isolated point, in degree `0` the volume forms must agree. So an element of `K₊ μΓ^c[*]` is
determined by the numbers of its points of each degree and weight class.

These numbers are read off from the image in `K₊ μΓRES[*]`: the Euler characteristic of the points
of weight class `t` in degree `k` (`weightEuler`) takes the value `ordinary 1^♯ ^ k` on the image
of a single point of degree `k` and weight class `t`, and `0` on the other single points
(`weightEuler_single`); with the first paper's hypothesis that the Euler characteristic of the unit
line is `-1` this value is `(-1)^k ≠ 0`, which gives the injectivity
(`muGammaFiniteToRES_injective`).
This is the argument of the paper (Remark 2.9 and Theorem 2.12).
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
open GeneralizedEuler.Section5 ValueObject FirstOrder Set

set_option backward.isDefEq.respectTransparency false

namespace GradedScissors

universe u

/-- In a presented semiring in which the products of classes are classes and `1` is a class, every
element is a finite sum of classes. -/
theorem exists_sum_cls (C : GradedScissors.{u})
    (hmul : ∀ {k l : ℕ} (U : C.Obj k) (V : C.Obj l), ∃ W : C.Obj (k + l),
      C.cls U * C.cls V = C.cls W)
    (U1 : C.Obj 0) (h1 : C.cls U1 = 1) (x : C.Semiring) :
    ∃ (n : ℕ) (g : Fin n → C.Generator), x = ∑ i, C.cls (g i).2 := by
  obtain ⟨a, rfl⟩ := RingCon.mk'_surjective (c := ringConGen (C.Rel ℕ)) x
  induction a using FreeAlgebra.induction with
  | grade0 r =>
    refine ⟨r, fun _ => ⟨0, U1⟩, ?_⟩
    rw [eq_natCast (algebraMap ℕ (FreeAlgebra ℕ C.Generator)) r, map_natCast]
    simp [h1]
  | grade1 g =>
    exact ⟨1, fun _ => g, by simp [GradedScissors.cls]⟩
  | mul a b ha hb =>
    obtain ⟨n, g, hg⟩ := ha
    obtain ⟨m, h, hh⟩ := hb
    choose W hW using fun (i : Fin (n * m)) =>
      hmul (g (finProdFinEquiv.symm i).1).2 (h (finProdFinEquiv.symm i).2).2
    refine ⟨n * m, fun i => ⟨_, W i⟩, ?_⟩
    rw [map_mul, hg, hh, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv finProdFinEquiv _ _ fun p => ?_
    have key : ∀ (q : Fin n × Fin m) (i : Fin (n * m)), finProdFinEquiv.symm i = q →
        C.cls (g q.1).2 * C.cls (h q.2).2 = C.cls (W i) := by
      rintro q i rfl
      exact hW i
    exact key p _ (Equiv.symm_apply_apply _ _)
  | add a b ha hb =>
    obtain ⟨n, g, hg⟩ := ha
    obtain ⟨m, h, hh⟩ := hb
    refine ⟨n + m, Fin.append g h, ?_⟩
    rw [map_add, hg, hh, Fin.sum_univ_add]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by rw [Fin.append_left]
    · exact Finset.sum_congr rfl fun i _ => by rw [Fin.append_right]

end GradedScissors

variable {K F : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]

/-! ### Objects with a single point -/

section Single

variable [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Module F (Additive O.ValueGroupˣ)]
  [DenselyOrdered O.ValueGroupˣ] [Nontrivial O.ValueGroupˣ]
  {JS : Language} [JS.Structure (SignedValueGroup O)] (A : Set (SignedValueGroup O))

/-- An object of `μΓ[k]` with exactly one point. -/
structure SinglePoint (k : ℕ) where
  /-- The object. -/
  obj : MuValueObject (J := JS) A k
  /-- Its point. -/
  pt : obj.data.points
  eq_pt : ∀ q, q = pt

variable {A}

omit [LinearOrder K] [IsStrictOrderedRing K] hO [DenselyOrdered O.ValueGroupˣ]
  [Nontrivial O.ValueGroupˣ] in
theorem SinglePoint.mem_piece {k : ℕ} (s : SinglePoint (JS := JS) A k) {t : Fin s.obj.tags}
    {x : Fin k → SignedValueGroup O} (hx : x ∈ s.obj.piece t) : t = s.pt.1 ∧ x = s.pt.2.val :=
  have h := s.eq_pt ⟨t, ⟨x, hx⟩⟩
  ⟨congrArg Sigma.fst h, congrArg (fun q : s.obj.data.points => (q.2 : Fin k → SignedValueGroup O)) h⟩

omit [LinearOrder K] [IsStrictOrderedRing K] hO [DenselyOrdered O.ValueGroupˣ]
  [Nontrivial O.ValueGroupˣ] in
theorem SinglePoint.isFinite {k : ℕ} (s : SinglePoint (JS := JS) A k) : s.obj.IsFinite :=
  (MuValueObject.isFinite_iff _).mpr fun _ =>
    (Set.finite_singleton s.pt.2.val).subset fun _ hx => (s.mem_piece hx).2

omit [LinearOrder K] [IsStrictOrderedRing K] hO [DenselyOrdered O.ValueGroupˣ]
  [Nontrivial O.ValueGroupˣ] in
theorem SinglePoint.piece_eq {k : ℕ} (s : SinglePoint (JS := JS) A k) :
    s.obj.piece s.pt.1 = {s.pt.2.val} := by
  ext x
  constructor
  · intro hx
    exact (s.mem_piece hx).2
  · rintro rfl
    exact s.pt.2.property

omit [LinearOrder K] [IsStrictOrderedRing K] hO [DenselyOrdered O.ValueGroupˣ]
  [Nontrivial O.ValueGroupˣ] in
theorem SinglePoint.definable {k : ℕ} (s : SinglePoint (JS := JS) A k) :
    A.Definable JS ({s.pt.2.val} : Set (Fin k → SignedValueGroup O)) :=
  s.piece_eq ▸ s.obj.isDefinable s.pt.1

/-- The weight class `ω(α) Π α` of the point of a single point object, in `Γ` in degree `0` and in
`|Γ|` in positive degree. -/
@[expose]
def SinglePoint.weight {k : ℕ} (s : SinglePoint (JS := JS) A k) : SignedValueGroup O :=
  weightClass O k (s.obj.data.formAt s.pt * ∏ i, s.pt.2.val i)

/-- `x a = y b` gives `x = y (a⁻¹ b)` in a commutative group. -/
theorem eq_mul_inv_mul_of_mul_eq {Γ' : Type*} [CommGroup Γ'] {x y a b : Γ'} (h : x * a = y * b) :
    x = y * (a⁻¹ * b) := by
  calc x = x * a * a⁻¹ := (mul_inv_cancel_right x a).symm
    _ = y * b * a⁻¹ := by rw [h]
    _ = y * (a⁻¹ * b) := by rw [mul_comm a⁻¹ b, mul_assoc]

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- **Two single points of the same degree and weight class are isomorphic.** -/
theorem SinglePoint.isomorphic {k : ℕ} (s s' : SinglePoint (JS := JS) A k)
    (h : s.weight = s'.weight) : s.obj.Isomorphic F s'.obj := by
  let e : s.obj.data.points ≃ s'.obj.data.points :=
    ⟨fun _ => s'.pt, fun _ => s.pt, fun x => (s.eq_pt x).symm, fun y => (s'.eq_pt y).symm⟩
  have hk0 (hk : k = 0) : s.obj.data.formAt s.pt = s'.obj.data.formAt s'.pt := by
    subst hk
    have := h
    simp only [SinglePoint.weight, weightClass_zero, Finset.univ_eq_empty, Finset.prod_empty,
      mul_one] at this
    exact this
  have hweight : (s.obj.data.formAt s.pt).2 = (s'.obj.data.formAt s'.pt).2 *
      (valueJacobian O s.pt.2.val s'.pt.2.val).2 := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      rw [hk0 rfl]
      simp [valueJacobian]
    · have h' := (weightClass_eq_pos_iff hk).mp h
      rw [Prod.snd_mul, Prod.snd_mul] at h'
      rw [eq_mul_inv_mul_of_mul_eq h']
      simp only [valueJacobian, Prod.snd_mul, Prod.snd_inv]
  refine ⟨⟨e, fun i j => ?_, fun p => ?_, ?_⟩⟩
  · convert ((s.obj.isDefinable i).preimage_comp Sum.inl).inter
      ((s'.obj.isDefinable j).preimage_comp Sum.inr) using 1
    ext v
    constructor
    · rintro ⟨x, hx, y, hy, -⟩
      exact ⟨show v ∘ Sum.inl ∈ s.obj.piece i from hx ▸ x.property,
        show v ∘ Sum.inr ∈ s'.obj.piece j from hy ▸ y.property⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨_, h1⟩, rfl, ⟨_, h2⟩, rfl, (s'.eq_pt _).symm⟩
  · rw [s.eq_pt p]
    exact hweight
  · rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      refine ⟨fun _ => ∅, fun _ => Set.definable_empty, fun _ => gammaDimLT_empty 0,
        fun p _ => ⟨1, 1, ?_, ?_, ?_⟩⟩
      · exact ⟨univ, @isOpen_univ _ (@Pi.topologicalSpace (Fin 0) _ fun _ => gammaTopology O),
          mem_univ _, 0, fun q _ _ _ =>
          ⟨rfl, fun i => i.elim0, fun i => i.elim0⟩⟩
      · simp [Matrix.det_isEmpty]
      · rw [s.eq_pt p, hk0 rfl]
        change s'.obj.data.formAt s'.pt = s'.obj.data.formAt s'.pt *
          valueJacobian O s.pt.2.val s'.pt.2.val * ((1 : SignTypeˣ), (1 : O.ValueGroupˣ))
        simp [valueJacobian]
    · refine ⟨s.obj.piece, s.obj.isDefinable,
        fun t => gammaDimLT_of_finite ((MuValueObject.isFinite_iff _).mp s.isFinite t) hk,
        fun p hp => absurd p.2.property hp⟩

end Single

/-! ### Cutting a finite object into its points -/

section Decomposition

variable [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Module F (Additive O.ValueGroupˣ)]
  [DenselyOrdered O.ValueGroupˣ] [Nontrivial O.ValueGroupˣ]
  {JS : Language} [JS.Structure (SignedValueGroup O)] {A : Set (SignedValueGroup O)}

/-- The part at the point `p` of the pieces of an object. -/
@[expose]
def pointSets {k : ℕ} (U : MuValueObject (J := JS) A k) (p : U.data.points) (t : Fin U.tags) :
    Set (Fin k → SignedValueGroup O) :=
  if t = p.1 then {p.2.val} else ∅

omit [LinearOrder K] [IsStrictOrderedRing K] hO [DenselyOrdered O.ValueGroupˣ]
  [Nontrivial O.ValueGroupˣ] in
theorem pointSets_definable {k : ℕ} (U : MuValueObject (J := JS) A k) (p : U.data.points)
    (hp : A.Definable JS ({p.2.val} : Set (Fin k → SignedValueGroup O))) (t : Fin U.tags) :
    A.Definable JS (pointSets U p t) := by
  unfold pointSets
  split_ifs
  · exact hp
  · exact Set.definable_empty

omit [LinearOrder K] [IsStrictOrderedRing K] hO [DenselyOrdered O.ValueGroupˣ]
  [Nontrivial O.ValueGroupˣ] in
theorem pointSets_subset {k : ℕ} (U : MuValueObject (J := JS) A k) (p : U.data.points)
    (t : Fin U.tags) : pointSets U p t ⊆ U.piece t := by
  unfold pointSets
  split_ifs with h
  · rw [h]
    exact Set.singleton_subset_iff.mpr p.2.property
  · exact Set.empty_subset _

/-- The restriction of an object to one of its points. -/
@[expose]
def pointPart {k : ℕ} (U : MuValueObject (J := JS) A k) (p : U.data.points)
    (hp : A.Definable JS ({p.2.val} : Set (Fin k → SignedValueGroup O))) :
    MuValueObject (J := JS) A k :=
  U.restrict (pointSets U p) (pointSets_definable U p hp) (pointSets_subset U p)

/-- The restriction of an object to its other points. -/
@[expose]
def pointRest {k : ℕ} (U : MuValueObject (J := JS) A k) (p : U.data.points)
    (hp : A.Definable JS ({p.2.val} : Set (Fin k → SignedValueGroup O))) :
    MuValueObject (J := JS) A k :=
  U.restrict (fun t => U.piece t \ pointSets U p t)
    (fun t => (U.isDefinable t).sdiff (pointSets_definable U p hp t)) (fun _ => sdiff_subset)

/-- The restriction of an object to one of its points is a single point. -/
@[expose]
def pointSingle {k : ℕ} (U : MuValueObject (J := JS) A k) (p : U.data.points)
    (hp : A.Definable JS ({p.2.val} : Set (Fin k → SignedValueGroup O))) :
    SinglePoint (JS := JS) A k where
  obj := pointPart U p hp
  pt := ⟨p.1, ⟨p.2.val, by
    change p.2.val ∈ pointSets U p p.1
    simp [pointSets]⟩⟩
  eq_pt := by
    rintro ⟨t, x, hx⟩
    change x ∈ pointSets U p t at hx
    unfold pointSets at hx
    split_ifs at hx with h
    · exact Sigma.subtype_ext h hx
    · exact absurd hx (Set.notMem_empty _)

omit [LinearOrder K] [IsStrictOrderedRing K] hO [DenselyOrdered O.ValueGroupˣ]
  [Nontrivial O.ValueGroupˣ] in
theorem fcls_point_add_rest {k : ℕ} (U : MuValueObject (J := JS) A k) (hU : U.IsFinite)
    (p : U.data.points) (hp : A.Definable JS ({p.2.val} : Set (Fin k → SignedValueGroup O)))
    (hP : (pointPart U p hp).IsFinite) (hR : (pointRest U p hp).IsFinite) :
    fcls F U hU = fcls F (pointPart U p hp) hP + fcls F (pointRest U p hp) hR :=
  GradedScissors.cls_eq_add (C := muGammaFinite (J := JS) A F)
    ⟨pointSets U p, fun t => U.piece t \ pointSets U p t, pointSets_definable U p hp,
      fun t => (U.isDefinable t).sdiff (pointSets_definable U p hp t), pointSets_subset U p,
      fun _ => sdiff_subset, fun _ => Set.disjoint_sdiff_right,
      fun t => Set.union_sdiff_cancel (pointSets_subset U p t),
      MuValueObject.isomorphic_refl F _, MuValueObject.isomorphic_refl F _⟩

omit [LinearOrder K] [IsStrictOrderedRing K] hO [DenselyOrdered O.ValueGroupˣ]
  [Nontrivial O.ValueGroupˣ] in
theorem card_pointRest_lt {k : ℕ} (U : MuValueObject (J := JS) A k) (hU : U.IsFinite)
    (p : U.data.points) (hp : A.Definable JS ({p.2.val} : Set (Fin k → SignedValueGroup O))) :
    Nat.card (pointRest U p hp).data.points < Nat.card U.data.points := by
  classical
  have hfU := finite_points hU
  have hfR := finite_points (U := pointRest U p hp) ((MuValueObject.isFinite_iff _).mpr
    fun t => ((MuValueObject.isFinite_iff U).mp hU t).subset sdiff_subset)
  let := Fintype.ofFinite U.data.points
  let := Fintype.ofFinite (pointRest U p hp).data.points
  let f : (pointRest U p hp).data.points → U.data.points := fun q => ⟨q.1, ⟨q.2.val, q.2.property.1⟩⟩
  have hf : Function.Injective f := by
    intro q q' h
    have h1 : (f q).1 = (f q').1 := congrArg Sigma.fst h
    have h2 : ((f q).2 : Fin k → SignedValueGroup O) = (f q').2 :=
      congrArg (fun z : U.data.points => (z.2 : Fin k → SignedValueGroup O)) h
    exact Sigma.subtype_ext h1 h2
  have hp' : p ∉ Set.range f := by
    rintro ⟨q, hq⟩
    have h1 : q.1 = p.1 := congrArg Sigma.fst hq
    have h2 : (q.2 : Fin k → SignedValueGroup O) = p.2.val :=
      congrArg (fun z : U.data.points => (z.2 : Fin k → SignedValueGroup O)) hq
    apply q.2.property.2
    simp [pointSets, h1, h2]
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_lt_of_injective_of_notMem f hf hp'

variable {J JG : Language} [J.Structure K] [J.Structure (Residue O)] [JG.Structure O.ValueGroupˣ]
  {P : F → RV0 O → RV0 O} {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}
  {G : Submodule F (Additive O.ValueGroupˣ)}

local instance decompositionAdditiveStructure : JG.Structure (Additive O.ValueGroupˣ) :=
  inferInstanceAs (JG.Structure O.ValueGroupˣ)

local instance decompositionSignedStructure : JS.Structure (SignTypeˣ × Additive O.ValueGroupˣ) :=
  inferInstanceAs (JS.Structure (SignedValueGroup O))

variable (interpret : SignedInterpretation (J := JG) (H := JS) (G : Set (Additive O.ValueGroupˣ)) A)
  (defSharp : ∀ {k} {D : Set (Fin k → SignedValueGroup O)}, A.Definable JS D →
    isRVSet (canonicalStructure (L := J) O hO.out P) S
      (sharp (canonicalStructure (L := J) O hO.out P) (signedLabel O hO.out) D))
  (witness : ∀ {n} (D : Set (Fin n → RV0 O)),
    isRVSet (canonicalStructure (L := J) O hO.out P) S D → D.Nonempty →
    ∃ x ∈ D, ∀ i, x i ∈ S.carrier .rv)
  (base : ∀ t : S.carrier .rv, Additive.ofMul (RVValueSection.valueCoordinate t.val) ∈ G)

include interpret defSharp witness base in
omit [DenselyOrdered O.ValueGroupˣ] [Nontrivial O.ValueGroupˣ] in
/-- **A finite object is the sum of its points** in `K₊ μΓ^c[k]`. -/
theorem exists_single_decomposition {k : ℕ} : ∀ (n : ℕ) (U : MuValueObject (J := JS) A k)
    (hU : U.IsFinite), Nat.card U.data.points = n →
    ∃ (m : ℕ) (s : Fin m → SinglePoint (JS := JS) A k),
      fcls F U hU = ∑ i, fcls F (s i).obj (s i).isFinite := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U hU hn
    rcases isEmpty_or_nonempty U.data.points with he | hne
    · refine ⟨0, Fin.elim0, ?_⟩
      rw [Finset.univ_eq_empty, Finset.sum_empty]
      exact GradedScissors.cls_eq_zero (C := muGammaFinite (J := JS) A F) he
    · obtain ⟨p⟩ := hne
      have hp := definable_singleton_of_finite interpret defSharp witness base
        (U.isDefinable p.1) ((MuValueObject.isFinite_iff U).mp hU p.1) p.2.property
      have hR : (pointRest U p hp).IsFinite := (MuValueObject.isFinite_iff _).mpr
        fun t => ((MuValueObject.isFinite_iff U).mp hU t).subset sdiff_subset
      obtain ⟨m, s, hs⟩ := ih _ (hn ▸ card_pointRest_lt U hU p hp) (pointRest U p hp) hR rfl
      refine ⟨m + 1, Fin.cons (pointSingle U p hp) s, ?_⟩
      rw [fcls_point_add_rest U hU p hp (pointSingle U p hp).isFinite hR, hs, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rfl

end Decomposition

/-! ### Normal form and injectivity -/

section Injective

variable [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Module F (Additive O.ValueGroupˣ)]
  [DenselyOrdered O.ValueGroupˣ] [Nontrivial O.ValueGroupˣ]
  {J JG JS : Language} [J.Structure K] [J.Structure (Residue O)] [JG.Structure O.ValueGroupˣ]
  [JS.Structure (SignedValueGroup O)] {P : F → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}
  {G : Submodule F (Additive O.ValueGroupˣ)} {A : Set (SignedValueGroup O)}

local instance injectiveAdditiveStructure : JG.Structure (Additive O.ValueGroupˣ) :=
  inferInstanceAs (JG.Structure O.ValueGroupˣ)

local instance injectiveSignedStructure : JS.Structure (SignTypeˣ × Additive O.ValueGroupˣ) :=
  inferInstanceAs (JS.Structure (SignedValueGroup O))

variable (hmul : A.Definable JS {v : Fin 3 → SignedValueGroup O | v 2 = v 0 * v 1})

/-- The product of two single points. -/
@[expose]
def SinglePoint.prod {k l : ℕ} (s : SinglePoint (JS := JS) A k) (s' : SinglePoint (JS := JS) A l) :
    SinglePoint (JS := JS) A (k + l) where
  obj := s.obj.prod hmul s'.obj
  pt := valuePairPoint hmul s.obj s'.obj (s.pt, s'.pt)
  eq_pt q := by
    obtain ⟨⟨a, b⟩, rfl⟩ := (valuePairPoint_bijective hmul s.obj s'.obj).2 q
    rw [s.eq_pt a, s'.eq_pt b]

/-- The point of degree `0` with the volume form `1`. -/
@[expose]
def unitSingle : SinglePoint (JS := JS) A 0 where
  obj := MuValueObject.point 1 (gdef_one hmul)
  pt := ⟨(0 : Fin 1), ⟨Fin.elim0, mem_univ _⟩⟩
  eq_pt _ := Sigma.subtype_ext (Subsingleton.elim (α := Fin 1) _ _) (funext fun i => i.elim0)

/-- The class of a single point of any degree. -/
abbrev scls (s : Σ k, SinglePoint (JS := JS) A k) : (muGammaFinite (J := JS) A F).Semiring :=
  fcls F s.2.obj s.2.isFinite

variable (interpret : SignedInterpretation (J := JG) (H := JS) (G : Set (Additive O.ValueGroupˣ)) A)
  (defSharp : ∀ {k} {D : Set (Fin k → SignedValueGroup O)}, A.Definable JS D →
    isRVSet (canonicalStructure (L := J) O hO.out P) S
      (sharp (canonicalStructure (L := J) O hO.out P) (signedLabel O hO.out) D))
  (witness : ∀ {n} (D : Set (Fin n → RV0 O)),
    isRVSet (canonicalStructure (L := J) O hO.out P) S D → D.Nonempty →
    ∃ x ∈ D, ∀ i, x i ∈ S.carrier .rv)
  (base : ∀ t : S.carrier .rv, Additive.ofMul (RVValueSection.valueCoordinate t.val) ∈ G)

include hmul interpret defSharp witness base in
omit [DenselyOrdered O.ValueGroupˣ] [Nontrivial O.ValueGroupˣ] in
/-- **Every element of `K₊ μΓ^c[*]` is a finite sum of classes of single points.** -/
theorem exists_sum_singlePoints (x : (muGammaFinite (J := JS) A F).Semiring) :
    ∃ (n : ℕ) (s : Fin n → Σ k, SinglePoint (JS := JS) A k), x = ∑ i, scls (F := F) (s i) := by
  obtain ⟨a, rfl⟩ := RingCon.mk'_surjective (c := ringConGen ((muGammaFinite (J := JS) A F).Rel ℕ)) x
  induction a using FreeAlgebra.induction with
  | grade0 r =>
    refine ⟨r, fun _ => ⟨0, unitSingle hmul⟩, ?_⟩
    rw [eq_natCast (algebraMap ℕ (FreeAlgebra ℕ (muGammaFinite (J := JS) A F).Generator)) r,
      map_natCast]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, scls,
      unitSingle]
    rw [fcls_point_one F (gdef_one hmul), mul_one]
  | grade1 g =>
    obtain ⟨k, U, hU⟩ := g
    obtain ⟨m, s, hs⟩ := exists_single_decomposition interpret defSharp witness base _ U hU rfl
    exact ⟨m, fun i => ⟨k, s i⟩, hs⟩
  | mul a b ha hb =>
    obtain ⟨n, s, hs⟩ := ha
    obtain ⟨m, s', hs'⟩ := hb
    refine ⟨n * m, fun i => ⟨_, (s (finProdFinEquiv.symm i).1).2.prod hmul
      (s' (finProdFinEquiv.symm i).2).2⟩, ?_⟩
    rw [map_mul, hs, hs', Finset.sum_mul_sum, ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv finProdFinEquiv _ _ fun p => ?_
    have key : ∀ (q : Fin n × Fin m) (i : Fin (n * m)), finProdFinEquiv.symm i = q →
        scls (F := F) (s q.1) * scls (F := F) (s' q.2) =
          scls (F := F) ⟨_, (s (finProdFinEquiv.symm i).1).2.prod hmul
            (s' (finProdFinEquiv.symm i).2).2⟩ := by
      rintro q i rfl
      exact fcls_prod F hmul _ _ _ _
    exact key p _ (Equiv.symm_apply_apply _ _)
  | add a b ha hb =>
    obtain ⟨n, s, hs⟩ := ha
    obtain ⟨m, s', hs'⟩ := hb
    refine ⟨n + m, Fin.append s s', ?_⟩
    rw [map_add, hs, hs', Fin.sum_univ_add]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by rw [Fin.append_left]
    · exact Finset.sum_congr rfl fun i _ => by rw [Fin.append_right]

/-- The degree and the weight class of a single point. -/
@[expose]
def singleType (s : Σ k, SinglePoint (JS := JS) A k) : ℕ × SignedValueGroup O :=
  (s.1, s.2.weight)

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- Single points with the same degree and weight class have the same class. -/
theorem scls_eq_of_singleType {s s' : Σ k, SinglePoint (JS := JS) A k}
    (h : singleType s = singleType s') : scls (F := F) s = scls (F := F) s' := by
  obtain ⟨k, s⟩ := s
  obtain ⟨k', s'⟩ := s'
  simp only [singleType, Prod.mk.injEq] at h
  obtain ⟨rfl, hw⟩ := h
  exact GradedScissors.cls_eq_of_iso (C := muGammaFinite (J := JS) A F) (s.isomorphic s' hw)

variable (laws : OrdinaryRVProjectionLaws (canonicalStructure (L := J) O hO.out P))
  (sat : RVCountableSaturation S)
  (neg : rv O (-1) ∈ S.carrier .rv) (hres : ResidueFieldQE O J)
  (trace : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)),
    isRVSet (canonicalStructure (L := J) O hO.out P) S D →
      (residueRV O ⁻¹' S.carrier .rv).Definable J (residueTrace O D))
  (cells : HasCellDecomposition J (residueRV O ⁻¹' S.carrier .rv))
  (smooth : HasOMinimalGenericSmoothness J (Residue O))
  (T : RVValueSection O)
  (separate : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)),
    isRVSet (canonicalStructure (L := J) O hO.out P) S D →
    SeparatedSets (fun _ => True) (fun _ => True)
      {w : (I → O.ValueGroupˣ) × (I → Residue O) | (fun i => T.join (w.1 i) (w.2 i)) ∈ D})
  (ordinary : ResidueSemiring (canonicalStructure (L := J) O hO.out P) S (signedLabel O hO.out) →+* ℤ)
  (he : A.Definable JS ({1} : Set (Fin 1 → SignedValueGroup O)))

omit [DenselyOrdered O.ValueGroupˣ] [Nontrivial O.ValueGroupˣ] in
/-- The image of a single point is its atom. -/
theorem muGammaFiniteToRES_single {k : ℕ} (s : SinglePoint (JS := JS) A k) :
    muGammaFiniteToRES defSharp interpret laws sat witness base neg hres trace cells smooth T
        separate hmul (fcls F s.obj s.isFinite) =
      (muGammaRES (canonicalStructure (L := J) O hO.out P) S).cls
        ⟨atomObject defSharp s.definable (s.obj.data.formAt s.pt)
          (definable_formAt_singleton s.obj s.pt s.definable),
          atomObject_isResidue defSharp s.definable _ _⟩ := by
  rw [muGammaFiniteToRES_cls]
  have : Unique s.obj.data.points := ⟨⟨s.pt⟩, s.eq_pt⟩
  unfold finiteValue
  rw [finsum_unique, show (default : s.obj.data.points) = s.pt from s.eq_pt _]
  exact atomOf_eq defSharp s.definable _ _

include he in
omit [DenselyOrdered O.ValueGroupˣ] [Nontrivial O.ValueGroupˣ] in
/-- **The Euler characteristic of the points of degree `k'` and weight class `t` of the image of a
single point** is `ordinary(1^♯)^k` when the single point has degree `k'` and weight class `t`,
and `0` otherwise. -/
theorem weightEuler_single (k' : ℕ) (t : SignedValueGroup O) (s : Σ k, SinglePoint (JS := JS) A k) :
    weightEuler T separate witness ordinary laws sat k' t
        (muGammaFiniteToRES defSharp interpret laws sat witness base neg hres trace cells smooth T
          separate hmul (scls (F := F) s)) =
      if singleType s = (k', t) then ordinary (unitLineClass defSharp he) ^ k' else 0 := by
  obtain ⟨k, s⟩ := s
  change weightEuler T separate witness ordinary laws sat k' t
    (muGammaFiniteToRES defSharp interpret laws sat witness base neg hres trace cells smooth T
      separate hmul (fcls F s.obj s.isFinite)) = _
  rw [muGammaFiniteToRES_single, weightEuler_cls]
  by_cases hk : k = k'
  · subst hk
    simp only [↓reduceDIte]
    change weightEulerObj T separate witness ordinary t
      ⟨atomObject defSharp s.definable (s.obj.data.formAt s.pt)
        (definable_formAt_singleton s.obj s.pt s.definable), _⟩ = _
    rw [weightEulerObj_atom defSharp he T separate witness ordinary]
    simp only [singleType, Prod.mk.injEq, true_and]
    rfl
  · have hne : singleType (⟨k, s⟩ : Σ k, SinglePoint (JS := JS) A k) ≠ (k', t) :=
      fun h => hk (congrArg Prod.fst h)
    simp only [hk, hne, ↓reduceDIte, ↓reduceIte]

include he in
/-- **Remark 3.18: the restriction `K₊ μΓ^c[*] → K₊ μΓRES[*]` is injective**, under the first
paper's hypotheses on the Euler characteristic of the residue field (the hypothesis `ordinary` with
the value `-1` on the unit line, as in its Lemma 4.22). -/
theorem muGammaFiniteToRES_injective (unitLine : ordinary (unitLineClass defSharp he) = -1) :
    Function.Injective (muGammaFiniteToRES defSharp interpret laws sat witness base neg hres trace
      cells smooth T separate hmul) := by
  classical
  intro x y hxy
  obtain ⟨n, s, rfl⟩ := exists_sum_singlePoints hmul interpret defSharp witness base x
  obtain ⟨m, s', rfl⟩ := exists_sum_singlePoints hmul interpret defSharp witness base y
  -- the numbers of points of each degree and weight class agree
  have hcount (τ : ℕ × SignedValueGroup O) :
      (Finset.univ.filter fun i => singleType (s i) = τ).card =
        (Finset.univ.filter fun j => singleType (s' j) = τ).card := by
    obtain ⟨k, t⟩ := τ
    have h := congrArg (weightEuler T separate witness ordinary laws sat k t) hxy
    simp only [map_sum, weightEuler_single hmul interpret defSharp witness base laws sat neg hres
      trace cells smooth T separate ordinary he, unitLine] at h
    rw [Finset.sum_ite, Finset.sum_ite, Finset.sum_const_zero, Finset.sum_const_zero, add_zero,
      add_zero, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul] at h
    have hne : ((-1 : ℤ) ^ k) ≠ 0 := pow_ne_zero _ (by norm_num)
    exact_mod_cast mul_right_cancel₀ hne h
  have hms : Multiset.map (singleType ∘ s) Finset.univ.val =
      Multiset.map (singleType ∘ s') Finset.univ.val := by
    ext τ
    rw [Multiset.count_map, Multiset.count_map]
    have h1 := hcount τ
    simp only [Finset.card_def, Finset.filter_val] at h1
    simpa [eq_comm] using h1
  -- an element is the sum of the classes attached to its degrees and weight classes
  let c : ℕ × SignedValueGroup O → (muGammaFinite (J := JS) A F).Semiring := fun τ =>
    if h : ∃ r : Σ k, SinglePoint (JS := JS) A k, singleType r = τ then scls (F := F) h.choose
    else 0
  have hc (r : Σ k, SinglePoint (JS := JS) A k) : scls (F := F) r = c (singleType r) := by
    have h : ∃ r' : Σ k, SinglePoint (JS := JS) A k, singleType r' = singleType r := ⟨r, rfl⟩
    simp only [c, h, ↓reduceDIte]
    exact (scls_eq_of_singleType h.choose_spec).symm
  calc ∑ i, scls (F := F) (s i) = ∑ i, c (singleType (s i)) := Finset.sum_congr rfl fun i _ => hc _
    _ = (Multiset.map c (Multiset.map (singleType ∘ s) Finset.univ.val)).sum := by
        rw [Multiset.map_map, Finset.sum_eq_multiset_sum]
        rfl
    _ = (Multiset.map c (Multiset.map (singleType ∘ s') Finset.univ.val)).sum := by rw [hms]
    _ = ∑ j, c (singleType (s' j)) := by
        rw [Multiset.map_map, Finset.sum_eq_multiset_sum]
        rfl
    _ = ∑ j, scls (F := F) (s' j) := Finset.sum_congr rfl fun j _ => (hc _).symm

end Injective

end IntegrationTCVF.Section3
