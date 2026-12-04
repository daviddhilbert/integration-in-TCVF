module

public import TCVFSection3.Jacobians
public import Section4.FiniteScissors
public import Section4.WholeFiberRelation
public import Section4.LexicographicTags
public import Section2.RVMonomials
public import Section5.BlowupMultiplierDefinability
public import Section2.PositiveRVMonomials

/-!
# Definable sets in `RV` for the canonical structure

Elementary definability facts for the canonical two-sorted structure of the first paper
(`canonicalStructure`), used to show that the objects built in this section are definable:
products and quotients of coordinates, equality of signed values, the order, and the interior of
a definable set in the order topology of `RV`.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 FirstOrder Set

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {L : Language}
  [L.Structure K] {O : ValuationSubring K} [L.Structure (Residue O)] [hO : Fact (IsOrderConvex O)]
  {E : Type*} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

/-- The term of an `RV`-coordinate. -/
abbrev rvVar {I : Type} (i : I) :
    SortedTerm L E (fun s => (S.carrier s : Type _) ⊕ RVVariables I s) .rv :=
  .var (.inr i)

/-- The product of two coordinates is a definable relation. -/
theorem isRVSet_mul {I : Type} (i j l : I) :
    isRVSet M₀ S {x : I → RV0 O | x l = x i * x j} := by
  have h := SortedDefinableOver.coordinate_eq_term (M := M₀) (A := S.carrier)
    (Var := RVVariables I) .rv l (rvMulTerm (rvVar (S := S) i) (rvVar (S := S) j))
  unfold isRVSet
  convert h using 1
  ext a
  change a .rv l = a .rv i * a .rv j ↔ _
  rw [Set.mem_ofPred_eq, realize_rvMulTerm]
  rfl

/-- The quotient of two coordinates is a definable relation. -/
theorem isRVSet_div {I : Type} (i j l : I) :
    isRVSet M₀ S {x : I → RV0 O | x l = x i / x j} := by
  have h := SortedDefinableOver.coordinate_eq_term (M := M₀) (A := S.carrier)
    (Var := RVVariables I) .rv l (rvDivTerm (rvVar (S := S) i) (rvVar (S := S) j))
  unfold isRVSet
  convert h using 1
  ext a
  change a .rv l = a .rv i / a .rv j ↔ _
  rw [Set.mem_ofPred_eq, realize_rvDivTerm]
  rfl

/-- Equality of the signed values of two coordinates is definable. -/
theorem isRVSet_signedValue_eq {I : Type} (i j : I) :
    isRVSet M₀ S {x : I → RV0 O | signedValue O hO.out (x i) = signedValue O hO.out (x j)} :=
  ⟨rvSameSignedValueFormula (rvVar (S := S) i) (rvVar (S := S) j), fun a => by
    have h := realize_rvSameSignedValueFormula O hO.out P (rvVar (S := S) i) (rvVar (S := S) j)
      (fun s => Sum.elim Subtype.val (a s))
    exact h.symm⟩

/-- Equality of the signed value of a coordinate with that of a parameter of the base is
definable. -/
theorem isRVSet_signedValue_eq_param {I : Type} (i : I) (c : RV0 O) (hc : c ∈ S.carrier .rv) :
    isRVSet M₀ S {x : I → RV0 O | signedValue O hO.out (x i) = signedValue O hO.out c} :=
  ⟨rvSameSignedValueFormula (rvVar (S := S) i) (.var (.inl ⟨c, hc⟩)), fun a => by
    have h := realize_rvSameSignedValueFormula O hO.out P (rvVar (S := S) i)
      (.var (.inl ⟨c, hc⟩)) (fun s => Sum.elim Subtype.val (a s))
    exact h.symm⟩

/-- A coordinate equal to a parameter of the base is definable. -/
theorem isRVSet_eq_param {I : Type} (i : I) (c : RV0 O) (hc : c ∈ S.carrier .rv) :
    isRVSet M₀ S {x : I → RV0 O | x i = c} :=
  SortedDefinableOver.coordinate_eq_parameter (M := M₀) (A := S.carrier) (Var := RVVariables I)
    .rv i ⟨c, hc⟩

/-- Equality of two coordinates is definable. -/
theorem isRVSet_eq {I : Type} (i j : I) : isRVSet M₀ S {x : I → RV0 O | x i = x j} :=
  SortedDefinableOver.coordinate_eq (M := M₀) (A := S.carrier) (Var := RVVariables I) .rv i j

/-- The strict order of two coordinates is definable. -/
theorem isRVSet_lt {I : Type} (i j : I) :
    isRVSet M₀ S {x : I → RV0 O | (rvLinearOrder O hO.out).lt (x i) (x j)} :=
  canonical_lt_coordinates O hO.out P S i j

theorem isRVSet_compl {I : Type} {A : Set (I → RV0 O)} (h : isRVSet M₀ S A) :
    isRVSet M₀ S Aᶜ :=
  SortedDefinableOver.compl h

theorem isRVSet_iInter {I J : Type} [Finite J] {D : J → Set (I → RV0 O)}
    (h : ∀ j, isRVSet M₀ S (D j)) : isRVSet M₀ S (⋂ j, D j) := by
  have hc : isRVSet M₀ S (⋃ j, (D j)ᶜ) := isRVSet_iUnion fun j => isRVSet_compl (h j)
  have := isRVSet_compl hc
  rwa [compl_iUnion, show (fun j => (D j)ᶜᶜ) = D from funext fun j => compl_compl _] at this

section Interior

set_option linter.style.haveILetI false

set_option linter.style.haveILetI false in
/-- A point is interior to a set in `RV^n` exactly when an open box around it lies in the set. -/
theorem mem_interior_iff_box {n : ℕ} (D : Set (Fin n → RV0 O)) (x : Fin n → RV0 O) :
    letI := rvLinearOrder O hO.out
    x ∈ interior D ↔ ∃ a b : Fin n → RV0 O, (∀ i, a i < x i ∧ x i < b i) ∧
      ∀ y : Fin n → RV0 O, (∀ i, a i < y i ∧ y i < b i) → y ∈ D := by
  letI := rvLinearOrder O hO.out
  haveI : OrderTopology (RV0 O) := ⟨rfl⟩
  haveI : NoMinOrder (RV0 O) := (rv_noEndpoints (O := O) hO.out).1
  haveI : NoMaxOrder (RV0 O) := (rv_noEndpoints (O := O) hO.out).2
  constructor
  · intro hx
    have hn : interior D ∈ nhds x := isOpen_interior.mem_nhds hx
    rw [nhds_pi, Filter.mem_pi'] at hn
    obtain ⟨I, t, ht, hsub⟩ := hn
    have box (i : Fin n) : ∃ p : RV0 O × RV0 O, p.1 < x i ∧ x i < p.2 ∧ Ioo p.1 p.2 ⊆ t i := by
      obtain ⟨l, u, ⟨hl, hu⟩, hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ht i)
      exact ⟨(l, u), hl, hu, hs⟩
    choose p hp using box
    refine ⟨fun i => (p i).1, fun i => (p i).2, fun i => ⟨(hp i).1, (hp i).2.1⟩, fun y hy => ?_⟩
    apply interior_subset
    apply hsub
    intro i _
    exact (hp i).2.2 (hy i)
  · rintro ⟨a, b, hx, hy⟩
    have hopen : IsOpen (Set.pi univ fun i => Ioo (a i) (b i)) :=
      isOpen_set_pi finite_univ fun i _ => isOpen_Ioo
    refine interior_maximal (fun y hy' => hy y fun i => (Set.mem_univ_pi.mp hy') i) hopen ?_
    exact fun i _ => hx i

/-- The interior of a definable set in `RV^n` is definable. -/
theorem isRVSet_interior {n : ℕ} {D : Set (Fin n → RV0 O)} (hD : isRVSet M₀ S D) :
    isRVSet M₀ S (letI := rvTopology (O := O); interior D) := by
  letI := rvLinearOrder O hO.out
  -- coordinates: `x`, the box `(a, b)`, and a point `y`
  let lt (u v : (Fin n ⊕ (Fin n ⊕ Fin n)) ⊕ Fin n) :
      Set (((Fin n ⊕ (Fin n ⊕ Fin n)) ⊕ Fin n) → RV0 O) := {w | w u < w v}
  have hlt (u v) : isRVSet M₀ S (lt u v) := isRVSet_lt u v
  let a (i : Fin n) : (Fin n ⊕ (Fin n ⊕ Fin n)) ⊕ Fin n := .inl (.inr (.inl i))
  let b (i : Fin n) : (Fin n ⊕ (Fin n ⊕ Fin n)) ⊕ Fin n := .inl (.inr (.inr i))
  let xx (i : Fin n) : (Fin n ⊕ (Fin n ⊕ Fin n)) ⊕ Fin n := .inl (.inl i)
  let yy (i : Fin n) : (Fin n ⊕ (Fin n ⊕ Fin n)) ⊕ Fin n := .inr i
  -- the points `y` of the box outside `D`
  let Bad : Set (((Fin n ⊕ (Fin n ⊕ Fin n)) ⊕ Fin n) → RV0 O) :=
    (⋂ i, lt (a i) (yy i) ∩ lt (yy i) (b i)) ∩ {w | w ∘ Sum.inr ∈ D}ᶜ
  have hBad : isRVSet M₀ S Bad :=
    isRVSet_inter (isRVSet_iInter fun i => isRVSet_inter (hlt _ _) (hlt _ _))
      (isRVSet_compl (isRVSet_precomp Sum.inr hD))
  have hBadProj := isRVSet_project (M := M₀) (S := S) hBad
  -- the boxes around `x` with no bad point
  let Good : Set ((Fin n ⊕ (Fin n ⊕ Fin n)) → RV0 O) :=
    (⋂ i, {w | w (.inr (.inl i)) < w (.inl i)} ∩ {w | w (.inl i) < w (.inr (.inr i))}) ∩
      {w | ∃ y : Fin n → RV0 O, Sum.elim w y ∈ Bad}ᶜ
  have hGood : isRVSet M₀ S Good :=
    isRVSet_inter (isRVSet_iInter fun i => isRVSet_inter (isRVSet_lt _ _) (isRVSet_lt _ _))
      (isRVSet_compl hBadProj)
  have hGoodProj := isRVSet_project (M := M₀) (S := S) hGood
  convert hGoodProj using 1
  ext x
  letI := rvTopology (O := O)
  change x ∈ interior D ↔ _
  rw [mem_interior_iff_box]
  simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨a', b', hx, hy⟩
    refine ⟨Sum.elim a' b', ?_, ?_⟩
    · simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq, Sum.elim_inr, Sum.elim_inl]
      exact fun i => ⟨(hx i).1, (hx i).2⟩
    · rintro ⟨y, hyB⟩
      simp only [Bad, lt, a, b, yy, mem_inter_iff, mem_iInter, mem_ofPred_eq, mem_compl_iff,
        Sum.elim_inl, Sum.elim_inr] at hyB
      obtain ⟨hbox, hyD⟩ := hyB
      exact hyD (by simpa [Function.comp_def] using hy y fun i => hbox i)
  · rintro ⟨ab, hgood, hbad⟩
    simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr] at hgood
    refine ⟨fun i => ab (.inl i), fun i => ab (.inr i), fun i => hgood i, fun y hy => ?_⟩
    by_contra hyD
    apply hbad
    refine ⟨y, ?_⟩
    simp only [Bad, lt, a, b, yy, mem_inter_iff, mem_iInter, mem_ofPred_eq, mem_compl_iff,
      Sum.elim_inl, Sum.elim_inr]
    exact ⟨fun i => hy i, by simpa [Function.comp_def] using hyD⟩

end Interior

section Order

/-- The formula `x ≤ y` of the order of `RV`. -/
@[expose]
def rvLEFormula {Var : TCsort → Type*} (x y : SortedTerm L E Var .rv) : SortedFormula L E Var :=
  .rel .rvLE (Fin.cases x (Fin.cases y (fun i => i.elim0)))

theorem realize_rvLEFormula {Var : TCsort → Type*} (x y : SortedTerm L E Var .rv)
    (a : ∀ s, Var s → CanonicalSort O s) :
    (rvLEFormula x y).realize M₀ a ↔ (rvLinearOrder O hO.out).le (x.realize M₀ a) (y.realize M₀ a) :=
  Iff.rfl

/-- Positivity of a coordinate is definable. -/
theorem isRVSet_pos {I : Type} (i : I) : isRVSet M₀ S {x : I → RV0 O | IsPositiveRV O (x i)} := by
  refine ⟨(rvLEFormula (rvVar (S := S) i) rvZeroTerm).neg, fun a => ?_⟩
  rw [SortedFormula.realize_neg, realize_rvLEFormula, realize_rvZeroTerm]
  exact (isPositiveRV_iff_pos O hO.out).trans (@not_le _ (rvLinearOrder O hO.out) _ _).symm

/-- A coordinate of unsigned value `1` (`0` in the additive notation) is definable. -/
theorem isRVSet_unit {I : Type} (i : I) :
    isRVSet M₀ S {x : I → RV0 O | unsignedValue O (x i) = 1} :=
  ⟨.rel .residueNonzero (Fin.cases (rvVar (S := S) i) (fun j => j.elim0)), fun _ => Iff.rfl⟩

/-- A coordinate of unsigned value less than `1` (in the maximal ideal) is definable when `rv(-1)`
is in the base. -/
theorem isRVSet_small (neg : rv O (-1) ∈ S.carrier .rv) {I : Type} (i : I) :
    isRVSet M₀ S {x : I → RV0 O | unsignedValue O (x i) < 1} := by
  let φ : SortedFormula L E (fun s => (S.carrier s : Type _) ⊕ RVVariables I s) :=
    ((rvLEFormula (SortedTerm.var (Var := fun s => (S.carrier s : Type _) ⊕ RVVariables I s)
      (.inl ⟨rv O (-1), neg⟩)) (rvVar (S := S) i)).conjunction
      (rvLEFormula (rvVar (S := S) i) rvOneTerm)).conjunction
      (SortedFormula.rel .residueNonzero (Fin.cases (rvVar (S := S) i) (fun j => j.elim0))).neg
  refine ⟨φ, fun a => ?_⟩
  simp only [φ, SortedFormula.realize_conjunction, SortedFormula.realize_neg, realize_rvLEFormula]
  exact GeneralizedEuler.Section5.small_multiplier_iff_signed_bounds O hO.out (a .rv i)

/-- For positive leading terms, the order of unsigned values is the order of `RV` on
leading terms of distinct values. -/
theorem unsignedValue_lt_iff_of_pos {s t : RV0 O} (hs : IsPositiveRV O s)
    (ht : IsPositiveRV O t) :
    unsignedValue O s < unsignedValue O t ↔
      (rvLinearOrder O hO.out).lt s t ∧ unsignedValue O s ≠ unsignedValue O t := by
  let _ := rvLinearOrder O hO.out
  constructor
  · intro h
    exact ⟨rv_lt_of_value_lt_positive O hO.out ((isPositiveRV_iff_pos O hO.out).mp ht) h, h.ne⟩
  · rintro ⟨hlt, hne⟩
    rcases lt_or_gt_of_ne hne with h | h
    · exact h
    · exact absurd hlt (not_lt.mpr
        (rv_lt_of_value_lt_positive O hO.out ((isPositiveRV_iff_pos O hO.out).mp hs) h).le)

/-- Equality of the unsigned values of two coordinates is definable. -/
theorem isRVSet_unsignedValue_eq {I : Type} (i j : I) :
    isRVSet M₀ S {x : I → RV0 O | unsignedValue O (x i) = unsignedValue O (x j)} :=
  ⟨rvSameUnsignedValueFormula (rvVar (S := S) i) (rvVar (S := S) j), fun a => by
    have h := realize_rvSameUnsignedValueFormula O hO.out P (rvVar (S := S) i) (rvVar (S := S) j)
      (fun s => Sum.elim Subtype.val (a s))
    exact h.symm⟩

/-- The strict order of the unsigned values of two positive coordinates is definable. -/
theorem isRVSet_pos_unsignedValue_lt {I : Type} (i j : I) :
    isRVSet M₀ S {x : I → RV0 O | IsPositiveRV O (x i) ∧ IsPositiveRV O (x j) ∧
      unsignedValue O (x i) < unsignedValue O (x j)} := by
  have h := isRVSet_inter (isRVSet_inter (isRVSet_pos (S := S) i) (isRVSet_pos (S := S) j))
    (isRVSet_inter (isRVSet_lt (S := S) i j) (isRVSet_compl (isRVSet_unsignedValue_eq (S := S) i j)))
  convert h using 1
  ext x
  simp only [mem_ofPred_eq, mem_inter_iff, mem_compl_iff]
  constructor
  · rintro ⟨hi, hj, h⟩
    exact ⟨⟨hi, hj⟩, (unsignedValue_lt_iff_of_pos hi hj).mp h⟩
  · rintro ⟨⟨hi, hj⟩, h⟩
    exact ⟨hi, hj, (unsignedValue_lt_iff_of_pos hi hj).mpr h⟩

end Order

end IntegrationTCVF.Section3
