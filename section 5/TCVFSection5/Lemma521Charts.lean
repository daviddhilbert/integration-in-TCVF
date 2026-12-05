module

public import Section5.PositioningChartHypotheses
public import Mathlib.ModelTheory.ElementarySubstructures
public import TCVFSection2.AdjustC1Derived
public import Section5.StandardHeadContractions
public import Section3.FixedHolly
public import TCVFSection5.Lemma514Preparation
public import Section5.TwoCellAnnotation
import all Section2.ContinuousDefinitions
import all Section3.AtomicIntervals
import all Section3.PolydiscImages
import all Section5.PositioningChartHypotheses

/-!
# Positioning charts for two-cell decompositions

Calculus grids and their definability, charts over generated bases, and uniform
positioning schemes for families with mixed parameters.
-/

public section

namespace IntegrationTCVF.Section5

/-! ## Calculus grids -/

section

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section5 FirstOrder Set

/-- The set of field elements with the specified comparisons to a tuple of endpoints. -/
@[expose] def calculusGrid {K : Type*} [LinearOrder K] {N : ℕ}
    (b : Fin N → K) (u : Fin N → Bool × Bool) : Set K :=
  {x | ∀ i, (x < b i ↔ (u i).1 = true) ∧ (x ≤ b i ↔ (u i).2 = true)}

theorem calculusGrid_ordConnected {K : Type*} [LinearOrder K] {N : ℕ}
    (b : Fin N → K) (u : Fin N → Bool × Bool) : (calculusGrid b u).OrdConnected := by
  refine ⟨fun x hx y hy z hz i => ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  · exact fun h => (hx i).1.mp (hz.1.trans_lt h)
  · exact fun h => hz.2.trans_lt ((hy i).1.mpr h)
  · exact fun h => (hx i).2.mp (hz.1.trans h)
  · exact fun h => hz.2.trans ((hy i).2.mpr h)

/-- On a piece used by the unary calculus, the function is constant or has the monotonicity,
derivative, mean value and intermediate value properties. -/
@[expose] def IsGoodCalculusPiece {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (g : K → K) (D : Set K) : Prop :=
  (∀ x ∈ D, ∀ y ∈ D, g x = g y) ∨
    (MonotonePiece g D ∧ (∀ x ∈ D, ∃ h, HasOrderDerivativeAt g x h) ∧
      (∀ x ∈ D, ∀ y ∈ D, x ≠ y → ∃ z ∈ uIcc x y, ∃ h,
        HasOrderDerivativeAt g z h ∧ g x - g y = h * (x - y)) ∧
      (∀ x ∈ D, ∀ y ∈ D, ∀ w ∈ uIcc (g x) (g y), ∃ z ∈ uIcc x y, g z = w))

private theorem unaryCell_comparisons {K : Type*} [LinearOrder K] {C : Set K} (hc : IsUnaryCell C) :
    ∃ B : Finset K, ∀ x y : K,
      (∀ b ∈ B, (x < b ↔ y < b) ∧ (x ≤ b ↔ y ≤ b)) → (x ∈ C ↔ y ∈ C) := by
  classical
  have lower {x y b : K} (h : x ≤ b ↔ y ≤ b) : b < x ↔ b < y := by
    exact (not_le.symm.trans (not_congr h)).trans not_le
  rcases hc with rfl | ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
  · exact ⟨∅, fun _ _ _ => by simp⟩
  · refine ⟨{a}, fun x y h => ?_⟩
    have h' := h a (Finset.mem_singleton_self a)
    simp only [mem_singleton_iff]
    exact ⟨fun ex => le_antisymm (h'.2.mp ex.le)
      (le_of_not_gt (fun hn => ex.not_lt (h'.1.mpr hn))),
      fun ey => le_antisymm (h'.2.mpr ey.le)
        (le_of_not_gt (fun hn => ey.not_lt (h'.1.mp hn)))⟩
  · exact ⟨{a}, fun _ _ h => (h a (Finset.mem_singleton_self a)).1⟩
  · exact ⟨{a}, fun _ _ h => lower (h a (Finset.mem_singleton_self a)).2⟩
  · exact ⟨{a, b}, fun _ _ h => (lower (h a (by simp)).2).and (h b (by simp)).1⟩

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {O : ValuationSubring K} {hO : IsOrderConvex O} {L : Language.{u, u}}
  [L.Structure K] [L.Structure (Residue O)] {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO P)}

/-- The endpoints of o-minimal unary cells refine a smooth partition into one finite grid. -/
theorem exists_good_calculusGrid (omin : IsOMinimal (K := K) L) {g : K → K}
    (hg : PureSmoothPartition S g) :
    ∃ (N : ℕ) (b : Fin N → K), ∀ u, IsGoodCalculusPiece g (calculusGrid b u) := by
  classical
  obtain ⟨m, C, d, cover, data⟩ := hg
  choose cells hcell hcover using fun i => omin (C i) ((data i).1.mono (subset_univ _))
  choose cut hcut using fun (i : Fin m) (A : cells i) => unaryCell_comparisons (hcell i A.val A.property)
  let J := (i : Fin m) × (A : cells i) × cut i A
  let (i : Fin m) (A : cells i) : Fintype (cut i A) := FinsetCoe.fintype _
  let : Fintype J := inferInstanceAs (Fintype ((i : Fin m) × (A : cells i) × cut i A))
  let e := Fintype.equivFin J
  let b (i : Fin (Fintype.card J)) := (e.symm i).2.2.val
  refine ⟨_, b, fun u => ?_⟩
  let D := calculusGrid b u
  by_cases hD : D.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hD
    obtain ⟨i, hi, _⟩ := cover x₀
    have hsub : D ⊆ C i := by
      intro x hx
      obtain ⟨A, hA, hxA⟩ := mem_iUnion₂.mp (hcover i ▸ hi)
      have hxy := hcut i (⟨A, hA⟩ : cells i) x₀ x (fun a ha => by
        let j : J := ⟨i, ⟨A, hA⟩, ⟨a, ha⟩⟩
        have he : b (e j) = a := congrArg (fun j : J => j.2.2.val) (e.symm_apply_apply j)
        have hx' := hx (e j)
        have hx₀' := hx₀ (e j)
        rw [he] at hx' hx₀'
        exact ⟨hx₀'.1.trans hx'.1.symm, hx₀'.2.trans hx'.2.symm⟩)
      exact (hcover i).symm ▸ mem_iUnion₂.mpr ⟨A, hA, hxy.mp hxA⟩
    obtain ⟨_, hm, hder | hz, hmean, hivt⟩ := data i
    · refine Or.inr ⟨hm.restrict hsub, fun x hx => ⟨d i x, hder x (hsub hx)⟩, ?_,
        fun x hx y hy => hivt x (hsub hx) y (hsub hy)⟩
      intro x hx y hy hxy
      obtain ⟨z, hz, he⟩ := hmean x (hsub hx) y (hsub hy) hxy
      have hz' := (calculusGrid_ordConnected b u).uIcc_subset hx hy hz
      exact ⟨z, hz, d i z, hder z (hsub hz'), he⟩
    · refine Or.inl fun x hx y hy => ?_
      by_cases hxy : x = y
      · exact congrArg g hxy
      obtain ⟨z, hz', he⟩ := hmean x (hsub hx) y (hsub hy) hxy
      rw [hz z (hsub ((calculusGrid_ordConnected b u).uIcc_subset hx hy hz')), zero_mul] at he
      exact sub_eq_zero.mp he
  · exact Or.inl fun x hx _ _ => (hD ⟨x, hx⟩).elim

end

/-! ## Definability of calculus grids -/

noncomputable section

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section5
  FirstOrder FirstOrder.Language Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {L : Language.{u, u}} [L.Structure K] {F : OrderedFieldTerms L} {A : Set K}

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
private theorem definable_imp {I : Type*} {p q : (I → K) → Prop}
    (hp : A.Definable L {v | p v}) (hq : A.Definable L {v | q v}) :
    A.Definable L {v | p v → q v} := by
  convert hp.compl.union hq using 1
  ext v
  exact imp_iff_not_or

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
private theorem definable_test {I : Type*} {p : (I → K) → Prop}
    (h : A.Definable L {v | p v}) (b : Bool) : A.Definable L {v | p v ↔ b = true} := by
  cases b
  · simpa only [Bool.false_eq_true, iff_false, Set.compl_ofPred] using h.compl
  · simpa only [iff_true] using h

omit [IsStrictOrderedRing K] in
private theorem definable_grid_mem (hF : InterpretsOrderedFieldTerms (A := K) F)
    {I : Type*} {N : ℕ} (u : Fin N → Bool × Bool) (a : Fin N → I) (i : I) :
    A.Definable L {v : I → K | v i ∈ calculusGrid (v ∘ a) u} := by
  change A.Definable L {v : I → K |
    ∀ j, (v i < v (a j) ↔ (u j).1 = true) ∧ (v i ≤ v (a j) ↔ (u j).2 = true)}
  simp only [Set.ofPred_forall]
  apply definable_iInter_of_finite
  intro j
  exact (definable_test (definable_lt_of_definableFunctions F hF
    (DefinableFun.proj L) (DefinableFun.proj L)) (u j).1).inter
    (definable_test (definable_le_of_definableFunctions F hF
      (DefinableFun.proj L) (DefinableFun.proj L)) (u j).2)

omit [IsStrictOrderedRing K] in
private theorem definable_uIcc_mem (hF : InterpretsOrderedFieldTerms (A := K) F)
    {I : Type*} {x y z : (I → K) → K} (hx : A.DefinableFun L x) (hy : A.DefinableFun L y)
    (hz : A.DefinableFun L z) : A.Definable L {v | z v ∈ uIcc (x v) (y v)} := by
  convert ((definable_le_of_definableFunctions F hF hx hz).inter
      (definable_le_of_definableFunctions F hF hz hy)).union
    ((definable_le_of_definableFunctions F hF hy hz).inter
      (definable_le_of_definableFunctions F hF hz hx)) using 1
  ext v
  exact Set.mem_uIcc

omit [IsStrictOrderedRing K] in
private theorem definable_mul (hF : InterpretsOrderedFieldTerms (A := K) F)
    {I : Type*} {x y : (I → K) → K} (hx : A.DefinableFun L x) (hy : A.DefinableFun L y) :
    A.DefinableFun L (fun v => x v * y v) := by
  have hm : A.DefinableMap L (fun v => ![x v, y v]) := by
    intro i
    fin_cases i <;> assumption
  simpa only [hF.mul, Matrix.cons_val_zero, Matrix.cons_val_one] using
    (F.mul.definableFun_realize.of_empty (A := A)).comp hm

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
private theorem definable_at {g : K → K} (hg : A.DefinableFun L (fun v : Unit → K => g (v ())))
    {I : Type*} (i : I) : A.DefinableFun L (fun v : I → K => g (v i)) :=
  hg.comp (fun _ => DefinableFun.proj L)

private theorem definable_actualDerivative (hF : InterpretsOrderedFieldTerms (A := K) F)
    {g : K → K} (hg : A.DefinableFun L (fun v : Unit → K => g (v ())))
    {I : Type*} (i j : I) : A.Definable L {v : I → K | HasOrderDerivativeAt g (v i) (v j)} := by
  have hp : A.DefinableFun L (fun v : Empty ⊕ Unit → K => g (v (.inr ()))) :=
    definable_at hg (Sum.inr () : Empty ⊕ Unit)
  have hd := definable_order_derivative_family F hF (I := Empty) (fun _ => g) hp
  exact hd.preimage_comp (Sum.elim Empty.elim ![i, j])

private theorem definable_good_calculusGrid (hF : InterpretsOrderedFieldTerms (A := K) F)
    {g : K → K} (hg : A.DefinableFun L (fun v : Unit → K => g (v ())))
    {N : ℕ} (u : Fin N → Bool × Bool) :
    A.Definable L {b : Fin N → K | IsGoodCalculusPiece g (calculusGrid b u)} := by
  let W := Fin N ⊕ Fin 2
  let x : W := .inr 0
  let y : W := .inr 1
  let C (b : Fin N → K) := calculusGrid b u
  let Mem (v : W → K) := v x ∈ C (v ∘ Sum.inl) ∧ v y ∈ C (v ∘ Sum.inl)
  have hm : A.Definable L {v | Mem v} :=
    (definable_grid_mem hF u Sum.inl x).inter (definable_grid_mem hF u Sum.inl y)
  have hgx := definable_at hg x
  have hgy := definable_at hg y
  have hlt : A.Definable L {v : W → K | v x < v y} :=
    definable_lt_of_definableFunctions F hF (DefinableFun.proj L) (DefinableFun.proj L)
  have hne : A.Definable L {v : W → K | v x ≠ v y} :=
    (Set.DefinableFun.ofPred_eq (DefinableFun.proj L) (DefinableFun.proj L)).compl
  have hpair {P : K → K → Prop} (hp : A.Definable L {v : W → K | Mem v → P (v x) (v y)}) :
      A.Definable L {b | ∀ a ∈ C b, ∀ a' ∈ C b, P a a'} := by
    convert hp.forall_of_finite using 1
    ext b
    change (∀ a ∈ C b, ∀ a' ∈ C b, P a a') ↔ ∀ z : Fin 2 → K, (z 0 ∈ C b ∧ z 1 ∈ C b) → P (z 0) (z 1)
    exact ⟨fun h z hz => h _ hz.1 _ hz.2, fun h a ha a' ha' => h ![a, a'] ⟨ha, ha'⟩⟩
  have hc := hpair (P := fun x y => g x = g y) (definable_imp hm (hgx.ofPred_eq hgy))
  have hinc := hpair (P := fun x y => x < y → g x < g y)
    (definable_imp hm (definable_imp hlt (definable_lt_of_definableFunctions F hF hgx hgy)))
  have hdec := hpair (P := fun x y => x < y → g y < g x)
    (definable_imp hm (definable_imp hlt (definable_lt_of_definableFunctions F hF hgy hgx)))
  have hmono : A.Definable L {b | MonotonePiece g (C b)} := by
    convert hc.union (hinc.union hdec) using 1
    ext b
    exact ⟨fun h => by
      cases h with
      | const h => exact Or.inl h
      | increasing h => exact Or.inr (Or.inl h)
      | decreasing h => exact Or.inr (Or.inr h), fun h => by
      rcases h with h | h | h
      · exact .const h
      · exact .increasing h
      · exact .decreasing h⟩
  let X := Fin N ⊕ Unit
  have hd₀ : A.Definable L {v : X → K | ∃ h, HasOrderDerivativeAt g (v (.inr ())) h} := by
    convert (definable_actualDerivative hF hg (.inl (.inr ())) (.inr ())
      (I := X ⊕ Unit)).exists_of_finite using 1
    ext v
    change (∃ h, HasOrderDerivativeAt g (v (.inr ())) h) ↔
      ∃ w : Unit → K, HasOrderDerivativeAt g (v (.inr ())) (w ())
    exact ⟨fun ⟨h, hh⟩ => ⟨fun _ => h, hh⟩, fun ⟨w, hw⟩ => ⟨w (), hw⟩⟩
  have hd : A.Definable L {b | ∀ a ∈ C b, ∃ h, HasOrderDerivativeAt g a h} := by
    convert (definable_imp (definable_grid_mem hF u Sum.inl (.inr ())) hd₀).forall_of_finite using 1
    ext b
    change (∀ a ∈ C b, ∃ h, HasOrderDerivativeAt g a h) ↔ ∀ w : Unit → K,
      w () ∈ C b → ∃ h, HasOrderDerivativeAt g (w ()) h
    exact ⟨fun h w => h (w ()), fun h a => h (fun _ => a)⟩
  let M := W ⊕ Fin 2
  let l : M := .inl x
  let r : M := .inl y
  let z : M := .inr 0
  let m : M := .inr 1
  have hslope : A.Definable L {v : M → K | g (v l) - g (v r) = v m * (v l - v r)} :=
    (definable_sub_of_definableFunctions F hF (definable_at hg l) (definable_at hg r)).ofPred_eq
      (definable_mul hF (DefinableFun.proj L) (definable_sub_of_definableFunctions F hF
        (DefinableFun.proj L) (DefinableFun.proj L)))
  have hmvt₀ : A.Definable L {v : W → K | ∃ z ∈ uIcc (v x) (v y), ∃ h,
      HasOrderDerivativeAt g z h ∧ g (v x) - g (v y) = h * (v x - v y)} := by
    have hb : A.Definable L {v : M → K | v z ∈ uIcc (v l) (v r)} :=
      definable_uIcc_mem hF (DefinableFun.proj L) (DefinableFun.proj L) (DefinableFun.proj L)
    convert (hb.inter ((definable_actualDerivative hF hg z m).inter hslope)).exists_of_finite using 1
    ext v
    change (∃ z ∈ uIcc (v x) (v y), ∃ h, HasOrderDerivativeAt g z h ∧
      g (v x) - g (v y) = h * (v x - v y)) ↔ ∃ w : Fin 2 → K,
        w 0 ∈ uIcc (v x) (v y) ∧ HasOrderDerivativeAt g (w 0) (w 1) ∧
          g (v x) - g (v y) = w 1 * (v x - v y)
    exact ⟨fun ⟨z, hz, h, hd, he⟩ => ⟨![z,h], hz, hd, he⟩, fun ⟨w, hw, hd, he⟩ => ⟨_, hw, _, hd, he⟩⟩
  have hmvt := hpair (P := fun x y => x ≠ y → ∃ z ∈ uIcc x y, ∃ h,
    HasOrderDerivativeAt g z h ∧ g x - g y = h * (x - y))
    (definable_imp hm (definable_imp hne hmvt₀))
  let W' := W ⊕ Unit
  let v₀ : W' := .inr ()
  let W'' := W' ⊕ Unit
  let v₁ : W'' := .inr ()
  have hivt₀ : A.Definable L {v : W' → K | ∃ z ∈ uIcc (v (.inl x)) (v (.inl y)), g z = v v₀} := by
    have hb : A.Definable L {v : W'' → K | v v₁ ∈ uIcc (v (.inl (.inl x))) (v (.inl (.inl y)))} :=
      definable_uIcc_mem hF (DefinableFun.proj L) (DefinableFun.proj L) (DefinableFun.proj L)
    have he : A.Definable L {v : W'' → K | g (v v₁) = v (.inl v₀)} :=
      (definable_at hg v₁).ofPred_eq (DefinableFun.proj L)
    convert (hb.inter he).exists_of_finite using 1
    ext v
    change (∃ z ∈ uIcc (v (.inl x)) (v (.inl y)), g z = v v₀) ↔
      ∃ w : Unit → K, w () ∈ uIcc (v (.inl x)) (v (.inl y)) ∧ g (w ()) = v v₀
    exact ⟨fun ⟨z, hz, he⟩ => ⟨fun _ => z, hz, he⟩, fun ⟨w, hw, he⟩ => ⟨w (), hw, he⟩⟩
  have hivt₁ : A.Definable L {v : W' → K | v v₀ ∈ uIcc (g (v (.inl x))) (g (v (.inl y)))} :=
    definable_uIcc_mem hF (definable_at hg _) (definable_at hg _) (DefinableFun.proj L)
  have hivt₂ : A.Definable L {v : W → K | ∀ w ∈ uIcc (g (v x)) (g (v y)), ∃ z ∈ uIcc (v x) (v y), g z = w} :=
    definable_forall_scalar (definable_imp hivt₁ hivt₀)
  have hivt := hpair (P := fun x y => ∀ w ∈ uIcc (g x) (g y), ∃ z ∈ uIcc x y, g z = w)
    (definable_imp hm hivt₂)
  exact hc.union (hmono.inter (hd.inter (hmvt.inter hivt)))

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
private theorem elementary_tuple_point (T : L.ElementarySubstructure K) {N : ℕ}
    {D : Set (Fin N → K)} (hD : (T : Set K).Definable L D) (hne : D.Nonempty) :
    ∃ v ∈ D, ∀ i, v i ∈ (T : Set K) := by
  obtain ⟨w, hw⟩ := hne
  obtain ⟨φ, hφ⟩ := hD
  have hw' : φ.Realize w := by simpa only [hφ, mem_ofPred_eq] using hw
  let ψ : L[[(T : Set K)]].Sentence := (φ.relabel Sum.inr).iExs
  have hψK : ψ.Realize K := by
    simpa only [Sentence.Realize, SetLike.coe_sort_coe, Formula.realize_iExs,
      Formula.realize_relabel, Sum.elim_comp_inr, ψ] using
        (⟨w, hw'⟩ : ∃ v : Fin N → K, φ.Realize v)
  have hψT : ψ.Realize T := by
    rwa [← Formula.realize_equivSentence_symm_con, ← T.subtype.map_formula,
      Formula.realize_equivSentence_symm]
  simp only [Sentence.Realize, SetLike.coe_sort_coe, Formula.realize_iExs,
    Formula.realize_relabel, Sum.elim_comp_inr, ψ] at hψT
  obtain ⟨v, hv⟩ := hψT
  have hv' : φ.Realize (Subtype.val ∘ v) := by
    simp only [Formula.Realize, ← BoundedFormula.realize_constantsVarsEquiv,
      ← T.subtype.map_boundedFormula] at hv
    simp only [Formula.Realize, ← BoundedFormula.realize_constantsVarsEquiv]
    convert hv using 1
    funext i
    cases i <;> rfl
  exact ⟨Subtype.val ∘ v, by simpa only [hφ, mem_ofPred_eq] using hv', fun i => (v i).property⟩

attribute [local instance] Preorder.topology

/-- A pure smooth partition can be chosen over the elementary reduct of the named base. -/
theorem pureSmoothPartition_of_elementary
    {O : ValuationSubring K} [hO : Fact (IsOrderConvex O)] [L.Structure (Residue O)]
    {E : Type u} {P : E → RV0 O → RV0 O}
    (I : IntegrationTCVF.Section2.Section2Inputs K L O hO.out P F)
    (T : SortedSubstructure (canonicalStructure (L := L) O hO.out P))
    (hT : (vfReductOfSortedSubstructure O hO.out P T).IsElementary)
    (g : K → K) (hg : (T.carrier .vf).DefinableFun L (fun v : Unit → K => g (v ()))) :
    PureSmoothPartition T g := by
  classical
  let B : L.ElementarySubstructure K := ⟨vfReductOfSortedSubstructure O hO.out P T, hT⟩
  obtain ⟨N, a, ha⟩ := exists_good_calculusGrid I.omin (I.calculus g (hg.mono (subset_univ _)))
  let U := Fin N → Bool × Bool
  let D : Set (Fin N → K) := {b | ∀ u : U, IsGoodCalculusPiece g (calculusGrid b u)}
  have hd : (B : Set K).Definable L D := by
    change (T.carrier .vf).Definable L D
    simp only [D, Set.ofPred_forall]
    exact definable_iInter_of_finite (definable_good_calculusGrid I.terms hg)
  obtain ⟨b, hb, hb₀⟩ := elementary_tuple_point B hd ⟨a, ha⟩
  let e := (Fintype.equivFin U).symm
  let C (j : Fin (Fintype.card U)) := calculusGrid b (e j)
  let d (j : Fin (Fintype.card U)) : K → K := if ∀ x ∈ C j, ∀ y ∈ C j, g x = g y then
    fun _ => 0 else IntegrationTCVF.Section2.derivFun g
  have profile (x : K) (j : Fin (Fintype.card U)) :
      x ∈ C j ↔ e j = fun i => (decide (x < b i), decide (x ≤ b i)) := by
    change (∀ i, (x < b i ↔ (e j i).1 = true) ∧ (x ≤ b i ↔ (e j i).2 = true)) ↔ _
    refine ⟨fun h => funext fun i => Prod.ext ?_ ?_, ?_⟩
    · exact Bool.eq_iff_iff.mpr ((h i).1.symm.trans (by simp))
    · exact Bool.eq_iff_iff.mpr ((h i).2.symm.trans (by simp))
    · intro h i
      rw [congrFun h i]
      simp
  refine ⟨_, C, d, ?_, ?_⟩
  · intro x
    let p : U := fun i => (decide (x < b i), decide (x ≤ b i))
    refine ⟨e.symm p, (profile _ _).2 (e.apply_symm_apply _), fun j hj => e.injective ?_⟩
    exact ((profile _ _).1 hj).trans (e.apply_symm_apply _).symm
  intro j
  have hC : (T.carrier .vf).Definable₁ L (C j) := by
    change (T.carrier .vf).Definable L {v : Fin 1 → K |
      ∀ i, (v 0 < b i ↔ (e j i).1 = true) ∧ (v 0 ≤ b i ↔ (e j i).2 = true)}
    simp only [Set.ofPred_forall]
    apply definable_iInter_of_finite
    intro i
    have hbi : b i ∈ T.carrier .vf := hb₀ i
    have h := definableFun_const (L := L) (Fin 1) hbi
    exact (definable_test (definable_lt_of_definableFunctions F I.terms
      (DefinableFun.proj L) h) (e j i).1).inter
      (definable_test (definable_le_of_definableFunctions F I.terms
        (DefinableFun.proj L) h) (e j i).2)
  refine ⟨hC, ?_⟩
  by_cases hconst : ∀ x ∈ C j, ∀ y ∈ C j, g x = g y
  · have dz (x) : d j x = 0 := by
      exact congrFun (ite_eq_left hconst : d j = fun _ => 0) x
    refine ⟨.const hconst, Or.inr (fun x _ => dz x), ?_, ?_⟩
    · intro x hx y hy _
      exact ⟨x, left_mem_uIcc, by rw [dz, hconst x hx y hy, sub_self, zero_mul]⟩
    · intro x hx y hy w hw
      rw [← hconst x hx y hy, uIcc_self, mem_singleton_iff] at hw
      exact ⟨x, left_mem_uIcc, hw.symm⟩
  have hj : IsGoodCalculusPiece g (C j) := hb (e j)
  obtain ⟨hmono, hder, hmvt, hivt⟩ := hj.resolve_left hconst
  refine ⟨hmono, Or.inl (fun x hx => ?_), ?_, hivt⟩
  · simpa only [d, ite_eq_right hconst] using IntegrationTCVF.Section2.derivFun_spec (hder x hx)
  · intro x hx y hy hxy
    obtain ⟨z, hz, h, hz', he⟩ := hmvt x hx y hy hxy
    exact ⟨z, hz, by simpa only [d, ite_eq_right hconst, IntegrationTCVF.Section2.derivFun_eq hz'] using he⟩

end

/-! ## Charts over generated bases -/

noncomputable section

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section5
  IntegrationTCVF.Section2 IntegrationTCVF.Section3 IntegrationTCVF.Section4
  FirstOrder FirstOrder.Language Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {O : ValuationSubring K} [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}}
  [L.Structure K] [L.Structure (Residue O)] {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Z" => CanonicalSort O
attribute [local instance] Preorder.topology

private theorem exists_fieldTerm_of_sortedTerm {V : TCsort → Type u}
    {s : TCsort} (τ : SortedTerm L E V s) : ∀ h : s = .vf,
    ∃ t : L.Term (V .vf), ∀ a : (i : TCsort) → V i → Z i,
      (h ▸ τ : SortedTerm L E V .vf).realize M₀ a = t.realize (a .vf) := by
  induction τ with
  | @var s i =>
    rintro rfl
    exact ⟨.var i, fun _ => rfl⟩
  | @app ss s f args ih =>
    rintro rfl
    cases f with
    | @vf m f =>
      have hs (i : Fin (List.replicate m TCsort.vf).length) :
          (List.replicate m TCsort.vf).get i = .vf := by simp [List.get_eq_getElem]
      choose t ht using fun i => ih i (hs i)
      refine ⟨.func f (t ∘ Fin.cast List.length_replicate.symm), fun a => ?_⟩
      change Structure.funMap f (homogeneousArgs (fun i => (args i).realize M₀ a)) =
        Structure.funMap f (fun i => (t (Fin.cast List.length_replicate.symm i)).realize (a .vf))
      congr 1
      rw [show (fun i => (args i).realize M₀ a) =
        fun i => (hs i).symm ▸ (t i).realize (a .vf) by
        funext i
        have cancel {s s' : TCsort} (h : s = s') (τ : SortedTerm L E V s) :
            (h.symm ▸ (h ▸ τ : SortedTerm L E V s').realize M₀ a : Z s) =
              τ.realize M₀ a := by cases h; rfl
        rw [← cancel (hs i) (args i), ht i a] ]
      exact homogeneousArgs_of_cast hs _

omit hO in
private theorem exists_close_different_finset {eps : K} (he : eps ≠ 0)
    (hsmall : O.valuation eps < 1) (C : Finset K) {x : K} (hx : x ∉ C) :
    ∃ x' : K, x' ≠ x ∧ ∀ c ∈ C, rv O (x - c) = rv O (x' - c) := by
  classical
  obtain ⟨δ, hδ, hle⟩ := IntegrationTCVF.Section4.exists_common_radius
    (fun c : C => O.valuation (x - c.val)) (fun c =>
      (map_ne_zero O.valuation).mpr (sub_ne_zero.mpr fun h => hx (h ▸ c.property)))
  obtain ⟨d, hd⟩ := O.valuation_surjective δ
  have hd0 : d ≠ 0 := (map_ne_zero O.valuation).mp (hd.trans_ne hδ)
  refine ⟨x + d * eps, fun h => mul_ne_zero hd0 he (by linarith), fun c hc => ?_⟩
  have hxc : x - c ≠ 0 := sub_ne_zero.mpr fun h => hx (h ▸ hc)
  apply ((rv_eq_rv_iff_valuation O hxc).mpr ?_).symm
  have hsmall' := mul_lt_mul_of_pos_left hsmall (zero_lt_iff.mpr hδ)
  rw [mul_one] at hsmall'
  rw [show x + d * eps - c - (x - c) = d * eps by ring, map_mul, hd]
  exact hsmall'.trans_le (hle ⟨c, hc⟩)

/-- A mixed definable family of finite field sets is covered by finitely many
field terms. The terms use the VF tuple and the base. -/
theorem exists_fieldTerms_of_finiteMixedFamily
    (head : HeadPreparationHypotheses O hO.out P S) {eps : K}
    (he : eps ≠ 0) (hsmall : O.valuation eps < 1)
    {n : ℕ} {I : Type} [Finite I]
    {D : (Fin n → K) → (I → RV0 O) → Set K}
    (hf : MixedPred (O := O) (J := L) (P := P) S (I := Fin n ⊕ Unit) (R := I)
      (fun v t => v (.inr ()) ∈ D (v ∘ Sum.inl) t)) :
    ∃ (m : ℕ) (c : Fin m → L.Term ((S.carrier .vf : Type u) ⊕ Fin n)),
      ∀ b t, (D b t).Finite → ∀ x ∈ D b t, ∃ j, (c j).realize (Sum.elim Subtype.val b) = x := by
  classical
  let D' : Set (K × (Fin n → K) × (I → RV0 O)) :=
    {p | p.1 ∈ D p.2.1 p.2.2}
  let swap : Fin n ⊕ Unit → Unit ⊕ Fin n := Sum.elim Sum.inr Sum.inl
  have hD' : MixedPred (O := O) (J := L) (P := P) S (I := Unit ⊕ Fin n) (R := I)
      (fun v t => (v (.inl ()), v ∘ Sum.inr, t) ∈ D') :=
    (hf.comap swap id).congr fun _ _ => Iff.rfl
  obtain ⟨C, hC⟩ := finite_vertical_centers O hO.out P S head.minusOne head.minusOne_realizes
    head.fieldTerms head.fieldTerms_realize (head.saturated n I inferInstance) (head.immediate n)
    D' hD'
  choose term hterm using fun τ : C => exists_fieldTerm_of_sortedTerm (O := O) (P := P) τ.val rfl
  let e := (Fintype.equivFin C).symm
  refine ⟨_, term ∘ e, fun b t hft x hx => ?_⟩
  let c (τ : SortedTerm L E (WithBase S.carrier (MixedVariables n Empty)) .vf) :=
    τ.realize M₀ (centerAssignment O hO.out P S b)
  have hmem : x ∈ C.image c := by
    by_contra hn
    let U := C.image c ∪ (hft.toFinset.erase x)
    have hxU : x ∉ U := by simp [U, hn]
    obtain ⟨y, hy, hyc⟩ := exists_close_different_finset he hsmall U hxU
    have hyD : y ∈ D b t :=
      (hC b x y t (fun τ hτ => hyc (c τ) (Finset.mem_union_left _ (Finset.mem_image_of_mem c hτ)))).mp hx
    have hd : rv O (x - y) = rv O (y - y) :=
      hyc y (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hy, hft.mem_toFinset.mpr hyD⟩))
    rw [sub_self, map_zero, rv_eq_zero_iff, sub_eq_zero] at hd
    exact hy hd.symm
  obtain ⟨τ, hτ, hτ'⟩ := Finset.mem_image.mp hmem
  refine ⟨e.symm ⟨τ, hτ⟩, ?_⟩
  simpa only [Function.comp_apply, Equiv.apply_symm_apply, centerAssignment] using
    (hterm ⟨τ, hτ⟩ (centerAssignment O hO.out P S b)).symm.trans hτ'

private theorem mixedPred_firstComponent_family {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := K) F)
    {n : ℕ} {D : (Fin n → K) → Set K}
    (hD : MixedPred S (I := Fin n ⊕ Unit) (R := Empty)
      (fun v _ => v (.inr ()) ∈ D (v ∘ Sum.inl))) :
    MixedPred S (I := Fin n ⊕ Unit) (R := Empty)
      (fun v _ => v (.inr ()) ∈ firstComponent (D (v ∘ Sum.inl))) := by
  let A := Fin n ⊕ Unit
  let W := A ⊕ Bool
  let x : W := .inl (.inr ())
  let y : W := .inr false
  let z : W := .inr true
  let assign (a : W) : A → W := Sum.elim (Sum.inl ∘ Sum.inl) (fun _ => a)
  have hp := (hD.comap (assign y) id).and
    ((MixedPred.lt_vf hF z y).not.and (MixedPred.lt_vf hF x z).not)
  refine (hD.and (hp.imp (hD.comap (assign z) id)).forall_vf).congr fun v _ => ?_
  refine and_congr_right fun _ => ?_
  constructor
  · intro h a ha b hab hbx
    exact h (fun i => if i then b else a) ⟨ha, not_lt.mpr hab, not_lt.mpr hbx⟩
  · intro h w hw
    exact h (w false) hw.1 (w true) (not_lt.mp hw.2.1) (not_lt.mp hw.2.2)

private theorem mixedPred_extremalBounds {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := K) F)
    {n : ℕ} {D : (Fin n → K) → Set K}
    (hD : MixedPred S (I := Fin n ⊕ Unit) (R := Empty)
      (fun v _ => v (.inr ()) ∈ D (v ∘ Sum.inl))) :
    MixedPred S (I := Fin n ⊕ Unit) (R := Empty) (fun v _ =>
      IsLUB (D (v ∘ Sum.inl)) (v (.inr ())) ∨ IsGLB (D (v ∘ Sum.inl)) (v (.inr ()))) := by
  let A := Fin n ⊕ Unit
  let W := A ⊕ Unit
  let x : W := .inl (.inr ())
  let y : W := .inr ()
  have data := hD.comap (Sum.elim (Sum.inl ∘ Sum.inl ∘ Sum.inl) Sum.inr : A → W ⊕ Unit) id
  have hu (j : W) : MixedPred S (I := W) (R := Empty)
      (fun v _ => v j ∈ upperBounds (D (v ∘ Sum.inl ∘ Sum.inl))) :=
    (data.imp (MixedPred.lt_vf (S := S) (I := W ⊕ Unit) (R := Empty)
      hF (.inl j) (.inr ())).not).forall_vf.congr fun v _ =>
      ⟨fun h _ hw => not_lt.mp (h (fun _ => _) hw), fun h w hw => not_lt.mpr (h hw)⟩
  have hl (j : W) : MixedPred S (I := W) (R := Empty)
      (fun v _ => v j ∈ lowerBounds (D (v ∘ Sum.inl ∘ Sum.inl))) :=
    (data.imp (MixedPred.lt_vf (S := S) (I := W ⊕ Unit) (R := Empty)
      hF (.inr ()) (.inl j)).not).forall_vf.congr fun v _ =>
      ⟨fun h _ hw => not_lt.mp (h (fun _ => _) hw), fun h w hw => not_lt.mpr (h hw)⟩
  have up := ((hu x).comap (Sum.elim id fun _ => .inr ()) id).and
    (((hu y).imp (MixedPred.lt_vf hF y x).not).forall_vf (I := A) (Y := Unit))
  have lo := ((hl x).comap (Sum.elim id fun _ => .inr ()) id).and
    (((hl y).imp (MixedPred.lt_vf hF x y).not).forall_vf (I := A) (Y := Unit))
  refine (up.or lo).congr fun v _ => ?_
  refine or_congr (and_congr_right fun _ => ?_) (and_congr_right fun _ => ?_)
  · exact ⟨fun h _ q => not_lt.mp (h (fun _ => _) q), fun h w hw => not_lt.mpr (h hw)⟩
  · exact ⟨fun h _ q => not_lt.mp (h (fun _ => _) q), fun h w hw => not_lt.mpr (h hw)⟩

omit hO in
private theorem exists_mem_subfield_of_extremalBounds
    (H : Subfield K) {C : Set K} (hC : C.OrdConnected) (hne : C.Nonempty)
    (lub : BddAbove C → ∃ z ∈ H, IsLUB C z)
    (glb : BddBelow C → ∃ z ∈ H, IsGLB C z) :
    ∃ z ∈ H, z ∈ C := by
  classical
  have middle (z : K) (lo : ∃ a ∈ C, a ≤ z) (hi : ∃ b ∈ C, z ≤ b) : z ∈ C := by
    obtain ⟨a, ha, hza⟩ := lo
    obtain ⟨b, hb, hzb⟩ := hi
    exact hC.out ha hb ⟨hza, hzb⟩
  have leftUnbounded (h : ¬ BddBelow C) (z : K) : ∃ a ∈ C, a ≤ z := by
    by_contra! hn
    exact h ⟨z, fun _ ha => (hn _ ha).le⟩
  have rightUnbounded (h : ¬ BddAbove C) (z : K) : ∃ a ∈ C, z ≤ a := by
    by_contra! hn
    exact h ⟨z, fun _ ha => (hn _ ha).le⟩
  by_cases hd : BddBelow C
  · obtain ⟨a, ha, hca⟩ := glb hd
    by_cases hu : BddAbove C
    · obtain ⟨b, hb, hcb⟩ := lub hu
      obtain ⟨x, hx⟩ := hne
      have hab := (hca.1 hx).trans (hcb.1 hx)
      rcases hab.eq_or_lt with rfl | hab
      · exact ⟨a, ha, (le_antisymm (hcb.1 hx) (hca.1 hx)) ▸ hx⟩
      · have htwo : (2 : K) ∈ H := by simpa only [one_add_one_eq_two] using H.add_mem H.one_mem H.one_mem
        refine ⟨(a + b) / 2, H.div_mem (H.add_mem ha hb) htwo, ?_⟩
        obtain ⟨y, hy, _, hy'⟩ := hca.exists_between (show a < (a + b) / 2 by linarith)
        obtain ⟨z, hz, hz', _⟩ := hcb.exists_between (show (a + b) / 2 < b by linarith)
        exact middle _ ⟨y, hy, hy'.le⟩ ⟨z, hz, hz'.le⟩
    · refine ⟨a + 1, H.add_mem ha H.one_mem, middle _ ?_ (rightUnbounded hu _)⟩
      obtain ⟨y, hy, _, hy'⟩ := hca.exists_between (lt_add_one a)
      exact ⟨y, hy, hy'.le⟩
  · by_cases hu : BddAbove C
    · obtain ⟨b, hb, hcb⟩ := lub hu
      refine ⟨b - 1, H.sub_mem hb H.one_mem, middle _ (leftUnbounded hd _) ?_⟩
      obtain ⟨y, hy, hy', _⟩ := hcb.exists_between (sub_one_lt b)
      exact ⟨y, hy, hy'.le⟩
    · exact ⟨0, H.zero_mem, middle _ (leftUnbounded hd _) (rightUnbounded hu _)⟩

/-- Field terms witnessing finite mixed families give pure-field elementarity
for sorted substructures containing the preparation base. -/
theorem vfReduct_isElementary_of_preparation {F : OrderedFieldTerms L}
    (Icov : CovarianceInputs (L := L) O P F)
    (head : HeadPreparationHypotheses O hO.out P S)
    (T : SortedSubstructure M₀) (hST : ∀ s, S.carrier s ⊆ T.carrier s) :
    (vfReductOfSortedSubstructure O hO.out P T).IsElementary := by
  classical
  let : OrderTopology K := ⟨rfl⟩
  let hF := Icov.section2.terms
  obtain ⟨eps, he, hsmall⟩ := Icov.section2.nontrivial
  let T₀ := vfReductOfSortedSubstructure O hO.out P T
  let H := subfieldOfFieldSubstructure F hF T₀
  apply T₀.isElementary_of_exists
  intro n φ vals a ha
  let b : Fin n → K := Subtype.val ∘ vals
  let D (p : Fin n → K) : Set K := {x | φ.Realize default (Fin.snoc p x)}
  let args : Fin (n + 1) → Fin n ⊕ Unit := Fin.lastCases (.inr ()) Sum.inl
  let ren : Empty ⊕ Fin (n + 1) → Fin (n + 1) := Sum.elim Empty.elim id
  have dpure : (∅ : Set K).Definable L {w : Fin (n + 1) → K | φ.Realize default w} := by
    refine empty_definable_iff.mpr ⟨φ.toFormula.relabel ren, Set.ext fun w => ?_⟩
    change φ.Realize default w ↔ (φ.toFormula.relabel ren).Realize w
    rw [Formula.realize_relabel, BoundedFormula.realize_toFormula]
    rw [show (w ∘ ren) ∘ Sum.inl = default from Subsingleton.elim _ _]
    rfl
  let := convexStructure O L
  let incl : L →ᴸ convexLanguage L := LHom.sumInl
  let : incl.IsExpansionOn K := convexStructure_expansion O
  have hD : MixedPred S (I := Fin n ⊕ Unit) (R := Empty)
      (fun v _ => v (.inr ()) ∈ D (v ∘ Sum.inl)) := by
    refine (mixedPredS_of_convex (S := S) hF (empty_subset _) (dpure.map_expansion incl) args).congr
      fun v _ => ?_
    have hv : v ∘ args = Fin.snoc (v ∘ Sum.inl) (v (.inr ())) := by
      funext i
      exact Fin.lastCases (by simp [args]) (fun j => by simp [args]) i
    rw [hv]
    rfl
  have hD₀ : (univ : Set K).Definable₁ L (D b) := by
    let ren' : Fin (n + 1) → (univ : Set K) ⊕ Fin 1 :=
      Fin.lastCases (.inr 0) (fun i => .inl ⟨b i, mem_univ _⟩)
    obtain ⟨ψ, hψ⟩ := empty_definable_iff.mp dpure
    refine definable_iff_exists_formula_sum.mpr ⟨ψ.relabel ren', Set.ext fun v => ?_⟩
    change φ.Realize default (Fin.snoc b (v 0)) ↔ (ψ.relabel ren').Realize (Sum.elim Subtype.val v)
    rw [Formula.realize_relabel]
    have harg : Sum.elim Subtype.val v ∘ ren' = Fin.snoc b (v 0) := by
      funext i
      exact Fin.lastCases (by simp [ren']) (fun j => by simp [ren']) i
    rw [harg]
    exact Set.ext_iff.mp hψ _
  have hDsorted : SortedDefinableOver M₀ (fun _ => univ)
      {w : fieldAssignment 1 Z | w .vf 0 ∈ D b} :=
    sortedDefinable_of_convexDefinable (hO := hO.out) (power := P) F.minusOne
      hF.realize_minusOne (hD₀.map_expansion incl) (fun _ => univ) (subset_univ _)
  obtain ⟨C, hC⟩ := (existsUnique_hollyDecomposition O hO.out (Icov.holly _ hDsorted)).exists
  let D₀ := firstComponent (D b)
  have hne : D₀.Nonempty := holly_firstComponent_nonempty O hC ⟨a, ha⟩
  have hconn : D₀.OrdConnected := by
    obtain ⟨z, hz⟩ := hne
    rw [show D₀ = firstComponent (D b) from rfl, firstComponent_eq_component hz]
    infer_instance
  have defD₀ : (univ : Set K).Definable₁ L D₀ := definable_firstComponent F.le hF.le hD₀
  have hExt := mixedPred_extremalBounds (S := S) (D := fun b => firstComponent (D b)) hF
    (mixedPred_firstComponent_family hF hD)
  obtain ⟨m, c, hc⟩ := exists_fieldTerms_of_finiteMixedFamily head he hsmall
    (D := fun b (_ : Empty → RV0 O) => {z | IsLUB (firstComponent (D b)) z ∨
      IsGLB (firstComponent (D b)) z})
    (hExt.congr fun _ _ => Iff.rfl)
  have hend (z : K) (hz : IsLUB D₀ z ∨ IsGLB D₀ z) : z ∈ H := by
    have hfinite : {z : K | IsLUB D₀ z ∨ IsGLB D₀ z}.Finite := by
      rw [show {z : K | IsLUB D₀ z ∨ IsGLB D₀ z} =
        {z : K | IsLUB D₀ z} ∪ {z : K | IsGLB D₀ z} from rfl]
      exact (show {z : K | IsLUB D₀ z}.Subsingleton from fun _ hx _ hy => hx.unique hy).finite.union
        (show {z : K | IsGLB D₀ z}.Subsingleton from fun _ hx _ hy => hx.unique hy).finite
    obtain ⟨j, hj⟩ := hc b Empty.elim hfinite z hz
    apply (mem_subfieldOfFieldSubstructure F hF T₀ z).mpr
    rw [← hj]
    exact FirstOrder.Language.Term.realize_mem _ _ (fun i =>
      Sum.casesOn i (fun d => hST .vf d.property) (fun i => (vals i).property))
  obtain ⟨z, hH, hz⟩ := exists_mem_subfield_of_extremalBounds H hconn hne
    (fun hb => by
      obtain ⟨z, hz⟩ := exists_isLUB_of_isOMinimal Icov.section2.omin defD₀ hne hb
      exact ⟨z, hend z (.inl hz), hz⟩)
    (fun hb => by
      obtain ⟨z, hz⟩ := exists_isGLB_of_isOMinimal Icov.section2.omin defD₀ hne hb
      exact ⟨z, hend z (.inr hz), hz⟩)
  exact ⟨⟨z, (mem_subfieldOfFieldSubstructure F hF T₀ z).mp hH⟩, hz.1⟩

/-- Express one relation over named mixed parameters as a mixed predicate over the original base. -/
theorem mixedPredicate_scheme_at_generatedBase {V : TCsort → Type}
    (p : SortedAssignment Z V) {n m : ℕ} (num : V .vf ≃ Fin n)
    {J : Type} {D : (Fin m → K) → (J → RV0 O) → Prop}
    (hD : MixedPred ((M₀).termGenerated (namedTuple S p)) D) :
    ∃ Q : (Fin n ⊕ Fin m → K) → (V .rv ⊕ J → RV0 O) → Prop,
      MixedPred S Q ∧ ∀ v t, Q (Sum.elim (p .vf ∘ num.symm) v) (Sum.elim (p .rv) t) ↔ D v t := by
  let D₀ : Set (SortedAssignment Z (MixedVariables m J)) := {u | D (u .vf) (u .rv)}
  obtain ⟨C, hC, hc⟩ := definable_fiber_as_scheme (M := M₀) (S := S) p D₀ hD
  let convertVars : ∀ s, SumVariables V (MixedVariables m J) s → VRVars (Fin n ⊕ Fin m) (V .rv ⊕ J) s
    | .vf => Sum.map num id
    | .rv => id
  refine ⟨fun v t => (fun s => vrPoint v t s ∘ convertVars s) ∈ C, ?_, fun v t => ?_⟩
  · unfold MixedPred
    obtain ⟨φ, hφ⟩ := hC.pullback_relabel convertVars
    refine ⟨φ, fun z => ?_⟩
    have hz : (fun s => vrPoint (z .vf) (z .rv) s) = z := vrPoint_eta z
    change (fun s => vrPoint (z .vf) (z .rv) s ∘ convertVars s) ∈ C ↔ _
    rw [show (fun s => vrPoint (z .vf) (z .rv) s ∘ convertVars s) =
      (fun s => z s ∘ convertVars s) from congrArg (fun z => fun s => z s ∘ convertVars s) hz]
    exact hφ z
  · have harg : (fun s => vrPoint (Sum.elim (p .vf ∘ num.symm) v) (Sum.elim (p .rv) t) s ∘ convertVars s) =
        appendAssignments p (mixedAssignment v t) := by
      funext s i
      cases s
      · rcases i with j | j
        · change p .vf (num.symm (num j)) = p .vf j
          rw [Equiv.symm_apply_apply]
        · rfl
      · cases i <;> rfl
    change (fun s => vrPoint (Sum.elim (p .vf ∘ num.symm) v) (Sum.elim (p .rv) t) s ∘
      convertVars s) ∈ C ↔ D v t
    rw [harg, hc]
    rfl

/-- Finite vertical centres over the original base specialize to a finite family
of centres over an exact mixed tuple. -/
theorem exists_finite_centers_at_generatedBase
    (head : HeadPreparationHypotheses O hO.out P S)
    {V : TCsort → Type} [Finite (V .vf)] [Finite (V .rv)]
    (p : SortedAssignment Z V) {J : Type} [Finite J] {D : K → (J → RV0 O) → Prop}
    (hD : MixedPred ((M₀).termGenerated (namedTuple S p))
      (fun (v : Fin 1 → K) t => D (v 0) t)) :
    let T := (M₀).termGenerated (namedTuple S p)
    ∃ C : Finset (T.carrier .vf), ∀ x x' t, (∀ c ∈ C, rv O (x - c.val) = rv O (x' - c.val)) →
      (D x t ↔ D x' t) := by
  classical
  obtain ⟨n, ⟨num⟩⟩ := Finite.exists_equiv_fin (V .vf)
  obtain ⟨Q, hQ, hfix⟩ := mixedPredicate_scheme_at_generatedBase p num hD
  let Q' : Set (K × (Fin n → K) × (V .rv ⊕ J → RV0 O)) :=
    {q | Q (Sum.elim q.2.1 (fun _ : Fin 1 => q.1)) q.2.2}
  let ren : Fin n ⊕ Fin 1 → Unit ⊕ Fin n := Sum.elim Sum.inr (fun _ => .inl ())
  have hQ' : MixedPred S (I := Unit ⊕ Fin n) (R := V .rv ⊕ J)
      (fun v t => (v (.inl ()), v ∘ Sum.inr, t) ∈ Q') :=
    (hQ.comap ren id).congr fun v _ => by
      have he : v ∘ ren = Sum.elim (v ∘ Sum.inr) (fun _ : Fin 1 => v (.inl ())) := by
        funext i
        cases i <;> rfl
      rw [he]
      rfl
  obtain ⟨C, hc⟩ := finite_vertical_centers O hO.out P S head.minusOne head.minusOne_realizes
    head.fieldTerms head.fieldTerms_realize (head.saturated n (V .rv ⊕ J) inferInstance)
    (head.immediate n) Q' hQ'
  let T := (M₀).termGenerated (namedTuple S p)
  let b := p .vf ∘ num.symm
  let rename : ∀ s, WithBase S.carrier (MixedVariables n Empty) s → WithBase S.carrier V s
    | .vf => Sum.map id num.symm
    | .rv => Sum.map id Empty.elim
  have harg : (fun s => namedTuple S p s ∘ rename s) = centerAssignment O hO.out P S b := by
    funext s i
    cases s
    · cases i <;> rfl
    · rcases i with i | i
      · rfl
      · exact i.elim
  let val (t : SortedTerm L E (WithBase S.carrier (MixedVariables n Empty)) .vf) :
      T.carrier .vf := ⟨t.realize M₀ (centerAssignment O hO.out P S b),
        ⟨t.relabel rename, by
          change (t.relabel rename).realize M₀ (namedTuple S p) = _
          rw [SortedTerm.realize_relabel, harg]⟩⟩
  refine ⟨C.image val, fun x x' t he => ?_⟩
  have hh := hc b x x' (Sum.elim (p .rv) t)
    (fun c hm => he (val c) (Finset.mem_image_of_mem val hm))
  exact (hfix (fun _ => x) t).symm.trans (hh.trans (hfix (fun _ => x') t))

/-- A positioning graph over a generated mixed base has finitely many pure unary
branches definable over the field reduct of that base. -/
theorem exists_purePositioningBranches
    (head : HeadPreparationHypotheses O hO.out P S) {eps : K} (he : eps ≠ 0)
    (hsmall : O.valuation eps < 1)
    {V : TCsort → Type} [Finite (V .vf)] [Finite (V .rv)]
    (p : SortedAssignment Z V) (D : Set K) (f : K → K)
    (hD : DefinableRelation M₀ ((M₀).termGenerated (namedTuple S p)).carrier
      (fun a b : fieldAssignment 1 Z => a .vf 0 ∈ D ∧ f (a .vf 0) = b .vf 0)) :
    let T := (M₀).termGenerated (namedTuple S p)
    ∃ (m : ℕ) (g : Fin m → K → K),
      (∀ i, (T.carrier .vf).DefinableFun L (fun v : Unit → K => g i (v ()))) ∧
      ∀ x ∈ D, ∃ i, g i x = f x := by
  classical
  let T := (M₀).termGenerated (namedTuple S p)
  let ren : ∀ s, SumVariables (MixedVariables 1 Empty) (MixedVariables 1 Empty) s → MixedVariables 2 Empty s
    | .vf => Sum.elim (fun _ => 0) (fun _ => 1)
    | .rv => Sum.elim Empty.elim Empty.elim
  have hG : MixedPred T (I := Fin 2) (R := Empty) (fun v _ => v 0 ∈ D ∧ f (v 0) = v 1) :=
    hD.pullback_relabel ren
  obtain ⟨n, ⟨num⟩⟩ := Finite.exists_equiv_fin (V .vf)
  obtain ⟨Q, hQ, hfix⟩ := mixedPredicate_scheme_at_generatedBase p num hG
  let b := p .vf ∘ num.symm
  let W := Fin (n + 1) ⊕ Unit
  let ι : Fin n ⊕ Fin 2 → W :=
    Sum.elim (Sum.inl ∘ Fin.castSucc) (Fin.cases (.inl (Fin.last n)) (fun _ => .inr ()))
  let eval (v : Fin (n + 1) → K) (y : K) := Sum.elim v (fun _ : Unit => y) ∘ ι
  have hx (x y : K) : eval (Fin.snoc b x) y = Sum.elim b (![x, y] : Fin 2 → K) := by
    funext i
    rcases i with j | j
    · simp [eval, ι]
    · fin_cases j
      · simp [eval, ι]
      · rfl
  obtain ⟨m, c, hc⟩ := exists_fieldTerms_of_finiteMixedFamily head he hsmall
    (D := fun v t => {y | Q (eval v y) t})
    ((hQ.comap ι id).congr fun v t => by
      change Q (v ∘ ι) t ↔ Q ((Sum.elim (v ∘ Sum.inl) (fun _ : Unit => v (.inr ()))) ∘ ι) t
      rw [show Sum.elim (v ∘ Sum.inl) (fun _ : Unit => v (.inr ())) = v from
        funext fun i => Sum.casesOn i (fun _ => rfl) (fun ⟨⟩ => rfl)])
  let a (x : K) : (S.carrier .vf : Type u) ⊕ Fin (n + 1) → K :=
    Sum.elim Subtype.val (Fin.snoc b x)
  refine ⟨m, fun i x => (c i).realize (a x), fun i => ?_, fun x hxD => ?_⟩
  · have hp (j : Fin n) : b j ∈ T.carrier .vf :=
      ((M₀).termGeneratedAssignment (namedTuple S p) .vf (.inr (num.symm j))).property
    have ha (j : (S.carrier .vf : Type u) ⊕ Fin (n + 1)) :
        (T.carrier .vf).DefinableFun L (fun v : Unit → K => a (v ()) j) := by
      rcases j with j | j
      · exact L.definableFun_const Unit
          (((M₀).termGeneratedAssignment (namedTuple S p) .vf (.inl j)).property)
      · refine Fin.lastCases (motive := fun j => (T.carrier .vf).DefinableFun L
          (fun v : Unit → K => a (v ()) (.inr j))) ?_ (fun k => ?_) j
        · simpa only [a, Sum.elim_inr, Fin.snoc_last] using
            (Set.DefinableFun.proj L : (T.carrier .vf).DefinableFun L (fun v : Unit → K => v ()))
        · simpa only [a, Sum.elim_inr, Fin.snoc_castSucc] using L.definableFun_const Unit (hp k)
    let t := (c i).restrictVar (id : (c i).varFinset → (c i).varFinset)
    let v' (v : Unit → K) (j : (c i).varFinset) := a (v ()) j.val
    have hdef : (T.carrier .vf).DefinableFun L (fun v => t.realize (v' v)) :=
      (t.definableFun_realize.mono (empty_subset _)).comp (fun j => ha j.val)
    have hEq : (fun v => t.realize (v' v)) = fun v => (c i).realize (a (v ())) :=
      funext fun v => Term.realize_restrictVar (a (v ())) fun _ => rfl
    exact hEq ▸ hdef
  · let t : V .rv ⊕ Empty → RV0 O := Sum.elim (p .rv) Empty.elim
    have hy (y : K) : Q (eval (Fin.snoc b x) y) t ↔ f x = y := by
      rw [hx]
      exact (hfix ![x, y] Empty.elim).trans (and_iff_right hxD)
    have hfin : {y | Q (eval (Fin.snoc b x) y) t}.Finite :=
      (finite_singleton (f x)).subset fun y h => mem_singleton_iff.mpr ((hy y).mp h).symm
    exact hc (Fin.snoc b x) t hfin (f x) ((hy _).mpr rfl)

/-- A finite unary preparation over the exact mixed tuple suffices to construct
the local positioning leaf scheme. -/
theorem exists_positioningLeafScheme_at_generatedBase {F : OrderedFieldTerms L}
    (Icov : CovarianceInputs (L := L) O P F)
    (head : HeadPreparationHypotheses O hO.out P S)
    {V : TCsort → Type} [Finite (V .vf)] [Finite (V .rv)]
    (p : SortedAssignment Z V)
    (calculus : let T := (M₀).termGenerated (namedTuple S p)
      ∀ g : K → K, (T.carrier .vf).DefinableFun L (fun v : Unit → K => g (v ())) →
        PureSmoothPartition T g)
    {D : Set (SortedAssignment Z (SumVariables V (MixedVariables 1 Empty)))}
    {G : Set (SortedAssignment Z (SumVariables (SumVariables V (MixedVariables 1 Empty))
      (MixedVariables 1 Empty)))}
    (dD : SortedDefinableOver M₀ S.carrier D) (dG : SortedDefinableOver M₀ S.carrier G)
    (f : K → K)
    (hG : ∀ a b : fieldAssignment 1 Z, appendAssignments p a ∈ D →
      (appendAssignments (appendAssignments p a) b ∈ G ↔ f (a .vf 0) = b .vf 0)) :
    ∃ W : PositioningLeafScheme M₀ S V, W.valid O hO.out P S D G p := by
  classical
  let : OrderTopology K := ⟨rfl⟩
  have hF := Icov.section2.terms
  obtain ⟨eps, he, hsmall⟩ := Icov.section2.nontrivial
  let T := (M₀).termGenerated (namedTuple S p)
  let A : Set K := {x | appendAssignments p (fieldTupleAssignment (fun _ => x)) ∈ D}
  have dom (a : fieldAssignment 1 Z) : appendAssignments p a ∈ D ↔ a .vf 0 ∈ A := by
    change _ ↔ appendAssignments p (fieldTupleAssignment (fun _ => a .vf 0)) ∈ D
    rw [show fieldTupleAssignment (fun _ => a .vf 0) = a from
      fieldAssignment_ext (fun j => by rw [Fin.eq_zero j]; rfl)]
  have graph : DefinableRelation M₀ T.carrier (fun a b : fieldAssignment 1 Z =>
      a .vf 0 ∈ A ∧ f (a .vf 0) = b .vf 0) := by
    apply ((definable_relation_scheme_at_fiber p G dG).inter_left
      (definable_scheme_at_fiber p D dD)).congr
    intro a b
    exact ⟨fun ⟨hb, ha⟩ => ⟨(dom a).mp ha, (hG a b ha).mp hb⟩,
      fun ⟨ha, hb⟩ => ⟨(hG a b ((dom a).mpr ha)).mpr hb, (dom a).mpr ha⟩⟩
  obtain ⟨_, g, hg, cover⟩ := exists_purePositioningBranches head he hsmall p A f graph
  let B := vfReductOfSortedSubstructure O hO.out P T
  have numerals (j : ℕ) : (j : K) ∈ T.carrier .vf :=
    (mem_subfieldOfFieldSubstructure F hF B _).mp
      (natCast_mem (subfieldOfFieldSubstructure F hF B) j)
  obtain ⟨deriv, code, data, mvt, branches⟩ :=
    positioning_data_of_pure_branches T F hF A f graph numerals
      (fun U hU => Icov.holly U (hU.mono fun _ => subset_univ _)) g hg cover
      (fun i => calculus (g i) (hg i))
  obtain ⟨C, hc⟩ := exists_finite_centers_at_generatedBase head p
    (D := fun x (t : Empty ⊕ Bool → RV0 O) =>
      x ∈ A ∧ t ∘ Sum.inr = affineData O code deriv x) data
  let cs := C.toList
  let Q := (UnaryPreparation.regularize (O := O)).prepare Subtype.val cs
  refine positioning_leaf_scheme_of_prepared_charts O hO.out P S p dD A f dom
    (fun a b ha => hG a b ((dom a).mpr ha)) Q
    (preparationGraph_definable O hO.out P T head.fieldTerms head.minusOne
      head.minusOne_realizes head.fieldTerms_realize cs) ?_
  intro x hx
  let E := Q.label ⁻¹' {Q.label x}
  let t : Empty ⊕ Bool → RV0 O := Sum.elim Empty.elim (affineData O code deriv x)
  have ht (y : K) (hy : y ∈ E) : y ∈ A ∧ affineData O code deriv y = affineData O code deriv x := by
    have hl := ((UnaryPreparation.regularize (O := O)).prepare_decides Subtype.val cs
      (show Q.label y = Q.label x from hy)).2
    have hp := (hc y x t (fun u hu => hl u (Finset.mem_toList.mpr hu))).mpr ⟨hx, rfl⟩
    exact ⟨hp.1, hp.2.symm⟩
  have hEA : E ⊆ A := fun y hy => (ht y hy).1
  refine ⟨hEA, ?_⟩
  by_cases hz : Q.lead (Q.label x) = 0
  · exact .inl (Q.label_fiber_eq_singleton x hz)
  let diff := x - Q.offset (Q.label x)
  let r := O.valuation diff
  have hn : diff ≠ 0 := fun e => hz ((Q.leading x).symm.trans ((rv_eq_zero_iff O).mpr e))
  have hr : r ≠ 0 := (map_ne_zero O.valuation).mpr hn
  have eqE : E = openDisc O x r := Q.label_fiber_eq_openDisc x hz
  refine .inr ⟨r, hr, eqE, ?_⟩
  have hBranch : E ⊆ {y ∈ A | code y = code x} :=
    fun y hy => ⟨(ht y hy).1, congrFun (ht y hy).2 false⟩
  rcases branches (code x) with constant | ⟨inj, ivt⟩
  · exact .inl (fun y hy z hz => constant y (hBranch hy) z (hBranch hz))
  · let y := x + diff * eps
    have hyx : y - x = diff * eps := add_sub_cancel_left _ _
    have hy : y ∈ E := by
      rw [eqE]
      change O.valuation (y - x) < r
      rw [hyx, map_mul]
      exact mul_lt_of_lt_one_right ((pos_iff_ne_zero).mpr hr) hsmall
    have ene : E.Nontrivial := ⟨x, rfl, y, hy, fun e =>
      mul_ne_zero hn he (hyx.symm.trans (sub_eq_zero.mpr e.symm))⟩
    have ev : E.OrdConnected := eqE.symm ▸
      valuativeDisc_ordConnected O hO.out x _ (fun _ _ h₁ h₂ => h₁.trans_lt h₂)
    obtain ⟨u, _, hu⟩ := unary_affine_of_constant_data O A E f deriv code hEA ev ene
      (inj.mono hBranch) x (fun y hy => (ht y hy).2) mvt
    have hdisc : RVAffineOn O (openDisc O x r) f u := eqE ▸ hu
    have hv := ((Group.isUnit u).map (unsignedValueUnit O)).ne_zero
    exact .inr ⟨f x, _, u, mul_ne_zero hv hr, (congrArg (f '' ·) eqE).trans
      (hdisc.image_openDisc O hO.out hr (fun a ha b hb =>
        ivt a (hBranch (eqE.symm ▸ ha)) b (hBranch (eqE.symm ▸ hb)))), hu⟩

/-- Over each named mixed tuple the positioning leaves form a definable scheme. -/
theorem exists_positioningLeafScheme_proper {F : OrderedFieldTerms L}
    (Icov : CovarianceInputs (L := L) O P F)
    (head : HeadPreparationHypotheses O hO.out P S)
    {V : TCsort → Type} [Finite (V .vf)] [Finite (V .rv)] (p : SortedAssignment Z V)
    {D : Set (SortedAssignment Z (SumVariables V (MixedVariables 1 Empty)))}
    {G : Set (SortedAssignment Z (SumVariables (SumVariables V (MixedVariables 1 Empty))
      (MixedVariables 1 Empty)))}
    (dD : SortedDefinableOver M₀ S.carrier D) (dG : SortedDefinableOver M₀ S.carrier G)
    (f : K → K)
    (hG : ∀ a b : fieldAssignment 1 Z, appendAssignments p a ∈ D →
      (appendAssignments (appendAssignments p a) b ∈ G ↔ f (a .vf 0) = b .vf 0)) :
    ∃ W : PositioningLeafScheme M₀ S V, W.valid O hO.out P S D G p := by
  let T := (M₀).termGenerated (namedTuple S p)
  have hT : (vfReductOfSortedSubstructure O hO.out P T).IsElementary :=
    vfReduct_isElementary_of_preparation Icov head T (fun s x hx =>
      ((M₀).termGeneratedAssignment (namedTuple S p) s (.inl ⟨x, hx⟩)).property)
  exact exists_positioningLeafScheme_at_generatedBase Icov head p
    (pureSmoothPartition_of_elementary Icov.section2 T hT) dD dG f hG

end

/-! ## Uniform positioning schemes -/

noncomputable section

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section5 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {O : ValuationSubring K} {hO : IsOrderConvex O} {L : Language} [L.Structure K]
  [L.Structure (Residue O)] {E : Type*} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO P)} {V : TCsort → Type}

local notation "M₀" => canonicalStructure (L := L) O hO P
local notation "Z" => CanonicalSort O
local notation "U" => MixedVariables 1 Empty
local notation "D₀" => SumVariables V U

/-- The chart data needed to prepare a single unary positioning function. -/
structure PositioningLeafInputs (T : SortedSubstructure M₀) : Prop where
  saturated : RealizesFinitelySatisfiableTypes M₀ (CenterTestVariables T.carrier (Empty ⊕ Bool))
    (CenterTestAssignments T.carrier (Empty ⊕ Bool))
  immediate : ∀ x y : K, (∀ c : T.carrier .vf, rv O (x - c.val) = rv O (y - c.val)) →
    SameUnaryType M₀ (T.carrier .vf) x y
  branches : ∀ (D : Set K) (f : K → K), DefinableRelation M₀ T.carrier (fun a b : fieldAssignment 1 Z =>
    a .vf 0 ∈ D ∧ f (a .vf 0) = b .vf 0) → PositioningBranchData T D f

@[expose] def positioningFieldPoint (x : K) : fieldAssignment 1 Z :=
  fieldTupleAssignment (fun _ => x)

local notation "fieldPoint" => positioningFieldPoint

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem fieldPoint_eta (a : fieldAssignment 1 Z) : fieldPoint (a .vf 0) = a :=
  fieldAssignment_ext (fun j => by rw [Fin.eq_zero j]; rfl)

section Provider

variable (head : HeadPreparationHypotheses O hO P S)
  (inputsAt : ∀ p : SortedAssignment (CanonicalSort O) V,
    PositioningLeafInputs ((canonicalStructure (L := L) O hO P).termGenerated (namedTuple S p)))
  (sat : RealizesFinitelySatisfiableTypes (canonicalStructure (L := L) O hO P)
    (WithBase S.carrier V) (BaseAssignments S.carrier V))
  {eps : K} (he : eps ≠ 0) (small : O.valuation eps < 1)
  (D : Set (SortedAssignment (CanonicalSort O) (SumVariables V U)))
  (G : Set (SortedAssignment (CanonicalSort O) (SumVariables (SumVariables V U) U)))
  (d : SortedDefinableOver (canonicalStructure (L := L) O hO P) S.carrier D)
  (g : SortedDefinableOver (canonicalStructure (L := L) O hO P) S.carrier G)
  (f : SortedAssignment (CanonicalSort O) V → K → K)
  (hG : ∀ (p : SortedAssignment (CanonicalSort O) V) (a b : fieldAssignment 1 (CanonicalSort O)),
    appendAssignments p a ∈ D →
      (appendAssignments (appendAssignments p a) b ∈ G ↔ f p (a .vf 0) = b .vf 0))

include head inputsAt he small d g f hG

private theorem positioningLeafScheme_exists_of_inputs (p : SortedAssignment Z V) :
    ∃ W : PositioningLeafScheme M₀ S V, W.valid O hO P S D G p := by
  let T := (M₀).termGenerated (namedTuple S p)
  let X : Set K := {x | appendAssignments p (fieldPoint x) ∈ D}
  have dom (a : fieldAssignment 1 Z) : appendAssignments p a ∈ D ↔ a .vf 0 ∈ X := by
    change _ ↔ appendAssignments p (fieldPoint (a .vf 0)) ∈ D
    rw [fieldPoint_eta]
  have graph : DefinableRelation M₀ T.carrier (fun a b : fieldAssignment 1 Z =>
      a .vf 0 ∈ X ∧ f p (a .vf 0) = b .vf 0) := by
    have raw := (definable_relation_scheme_at_fiber p G g).inter_left (definable_scheme_at_fiber p D d)
    apply raw.congr
    intro a b
    change (appendAssignments (appendAssignments p a) b ∈ G ∧ appendAssignments p a ∈ D) ↔ _
    exact ⟨fun ⟨hb, ha⟩ => ⟨(dom a).mp ha, (hG p a b ha).mp hb⟩,
      fun ⟨ha, hb⟩ => ⟨(hG p a b ((dom a).mpr ha)).mpr hb, (dom a).mpr ha⟩⟩
  obtain ⟨deriv, code, data, mvt, branches⟩ :=
    (inputsAt p).branches X (f p) graph
  obtain ⟨cs, defPrep, leaves⟩ :=
    positioning_leaves_from_branch_data O hO P T head.minusOne head.minusOne_realizes head.fieldTerms
      head.fieldTerms_realize (inputsAt p).saturated
      (inputsAt p).immediate X (f p) deriv code data mvt branches he small
  refine positioning_leaf_scheme_of_prepared_charts O hO P S p d X (f p) dom
    (fun a b ha => hG p a b ((dom a).2 ha)) _ defPrep ?_
  intro x hx
  obtain ⟨sub, _, leaf⟩ := leaves x hx
  exact ⟨sub, leaf⟩

include sat

/-- One finite definable partition selects positioning leaf schemes over mixed parameters. -/
theorem uniformPositioningLeaves_of_inputs :
    ∃ (C : Finset (PositioningLeafScheme M₀ S V)) (parts : C → Set (SortedAssignment Z V)),
      (∀ i, SortedDefinableOver M₀ S.carrier (parts i)) ∧
      (∀ i p, p ∈ parts i → i.val.valid O hO P S D G p) ∧
      Pairwise (fun i j => Disjoint (parts i) (parts j)) ∧ (⋃ i, parts i) = Set.univ := by
  have top : SortedDefinableOver M₀ S.carrier (Set.univ : Set (SortedAssignment Z V)) :=
    ⟨.imp .falsum .falsum, fun _ => ⟨fun _ h => h, fun _ => trivial⟩⟩
  exact uniform_positioning_leaf_schemes O hO P S head.fieldTerms head.minusOne head.minusOne_realizes
    head.fieldTerms_realize sat Set.univ top D G d g
    (fun p _ => positioningLeafScheme_exists_of_inputs head inputsAt he small D G d g f hG p)

omit inputsAt he small in
/-- A definable RV label whose fibers are the point, constant-disc, and affine-disc
positioning leaves selected by the schemes. -/
theorem existsPositioningLeafLabel_of_schemes
    (schemes : ∀ p : SortedAssignment Z V, ∃ W : PositioningLeafScheme M₀ S V,
      W.valid O hO P S D G p) :
    ∃ (m : ℕ) (label : SortedAssignment Z D₀ → Fin m → RV0 O),
      DefinableRelation M₀ S.carrier (fun a (r : SortedAssignment Z (RVVariables (Fin m))) =>
        label a = r .rv) ∧
      ∀ (p : SortedAssignment Z V) (x : K), appendAssignments p (fieldPoint x) ∈ D →
        let X := {y | appendAssignments p (fieldPoint y) ∈ D ∧
          label (appendAssignments p (fieldPoint y)) = label (appendAssignments p (fieldPoint x))}
        (∃ a, X = {a}) ∨ ∃ (c : K) (r : O.ValueGroup), r ≠ 0 ∧ X = openDisc O c r ∧
          ((∀ a ∈ X, ∀ b ∈ X, f p a = f p b) ∨ ∃ (b : K) (s : O.ValueGroup) (u : RV O),
            s ≠ 0 ∧ f p '' X = openDisc O b s ∧ RVAffineOn O X (f p) u) := by
  classical
  have top : SortedDefinableOver M₀ S.carrier (Set.univ : Set (SortedAssignment Z V)) :=
    ⟨.imp .falsum .falsum, fun _ => ⟨fun _ h => h, fun _ => trivial⟩⟩
  obtain ⟨C, parts, defParts, valid, disj, cover⟩ :=
    uniform_positioning_leaf_schemes O hO P S head.fieldTerms head.minusOne head.minusOne_realizes
      head.fieldTerms_realize sat Set.univ top D G d g (fun p _ => schemes p)
  let m := ∑ i : C, i.val.arity
  have hm (i : C) : i.val.arity ≤ m := Finset.single_le_sum
    (f := fun j : C => j.val.arity) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  let R := RVVariables (Fin m)
  let W := SumVariables D₀ R
  let cut (i : C) (r : Fin m → RV0 O) : Fin i.val.arity → RV0 O := r ∘ Fin.castLE (hm i)
  let padded (i : C) (r : Fin m → RV0 O) : Prop := ∀ j : Fin m, i.val.arity ≤ j.val → r j = 0
  let leaf (i : C) (a : SortedAssignment Z D₀) (r : Fin m → RV0 O) : Prop :=
    appendAssignments (appendAssignments (fun s => a s ∘ Sum.inl) (rvAssignment (cut i r)))
      (fun s => a s ∘ Sum.inr) ∈ i.val.leaves
  let F (a : SortedAssignment Z D₀) (r : SortedAssignment Z R) : Prop :=
    ∃ i : C, (fun s => a s ∘ Sum.inl) ∈ parts i ∧ leaf i a (r .rv) ∧ padded i (r .rv)
  have defF : DefinableRelation M₀ S.carrier F := by
    let old (s : TCsort) : V s → W s := Sum.inl ∘ Sum.inl
    let ren (i : C) (s : TCsort) :
        SumVariables (SumVariables V (RVVariables (Fin i.val.arity))) U s → W s :=
      Sum.elim (Sum.elim (old s) (match s with
        | .vf => PEmpty.elim
        | .rv => Sum.inr ∘ Fin.castLE (hm i))) (Sum.inl ∘ Sum.inr)
    have piece (i : C) : SortedDefinableOver M₀ S.carrier {z : SortedAssignment Z W |
        (fun s => (z s ∘ Sum.inl) ∘ Sum.inl) ∈ parts i ∧
        leaf i (fun s => z s ∘ Sum.inl) (z .rv ∘ Sum.inr) ∧ padded i (z .rv ∘ Sum.inr)} := by
      have zero := SortedDefinableOver.iInter (fun j : {j : Fin m // i.val.arity ≤ j.val} =>
        SortedDefinableOver.coordinate_eq_term (M := M₀) (A := S.carrier) (Var := W) .rv
          (.inr j.val) rvZeroTerm)
      convert ((defParts i).pullback_relabel old).inter ((i.val.definable.pullback_relabel (ren i)).inter zero) using 1
      ext z
      have same : (fun s => z s ∘ ren i s) =
          appendAssignments (appendAssignments (fun s => (z s ∘ Sum.inl) ∘ Sum.inl)
            (rvAssignment (cut i (z .rv ∘ Sum.inr)))) (fun s => (z s ∘ Sum.inl) ∘ Sum.inr) := by
        funext s j
        rcases j with (j | j) | j
        · rfl
        · cases s
          · exact j.elim
          · rfl
        · rfl
      have ev : (rvZeroTerm : SortedTerm L E (WithBase S.carrier W) .rv).realize M₀
          (fun s => Sum.elim Subtype.val (z s)) = 0 := realize_rvZeroTerm O hO P _
      rw [mem_inter_iff, mem_inter_iff, mem_iInter]
      change _ ↔ (fun s => z s ∘ old s) ∈ parts i ∧ ((fun s => z s ∘ ren i s) ∈ i.val.leaves ∧
        ∀ j : {j : Fin m // i.val.arity ≤ j.val}, z .rv (.inr j.val) =
          (rvZeroTerm : SortedTerm L E (WithBase S.carrier W) .rv).realize M₀
            (fun s => Sum.elim Subtype.val (z s)))
      rw [same]
      rw [ev]
      refine and_congr_right fun _ => and_congr_right fun _ => ?_
      exact ⟨fun h j => h j.val j.property, fun h j hj => h ⟨j, hj⟩⟩
    unfold DefinableRelation
    convert SortedDefinableOver.iUnion piece using 1
    ext z
    simp only [mem_iUnion, mem_ofPred_eq]
    rfl
  have unique (a : SortedAssignment Z D₀) (r s : SortedAssignment Z R) (hr : F a r) (hs : F a s) : r = s := by
    obtain ⟨i, hp, hr, hpr⟩ := hr
    obtain ⟨j, hq, hs, hps⟩ := hs
    by_cases hij : i = j
    · subst j
      have same := (valid i _ hp).2.1 (fun s => a s ∘ Sum.inr)
        (rvAssignment (cut i (r .rv))) (rvAssignment (cut i (s .rv))) hr hs
      have eq := congrFun same TCsort.rv
      funext sort k
      cases sort with
      | vf => exact k.elim
      | rv =>
        by_cases hk : k.val < i.val.arity
        · exact congrFun eq ⟨k.val, hk⟩
        · exact (hpr k (not_lt.mp hk)).trans (hps k (not_lt.mp hk)).symm
    · exact (Set.disjoint_left.mp (disj hij) hp hq).elim
  obtain ⟨label, reads, graph⟩ := definable_total_rv_label O hO P S F defF unique
  have leaf_read (p : SortedAssignment Z V) (i : C) (hp : p ∈ parts i) (x : K)
      (hx : appendAssignments p (fieldPoint x) ∈ D) :
      leaf i (appendAssignments p (fieldPoint x)) (label (appendAssignments p (fieldPoint x))) ∧
        padded i (label (appendAssignments p (fieldPoint x))) := by
    obtain ⟨s, hs⟩ := ((valid i p hp).1 (fieldPoint x)).1 hx
    let r : Fin m → RV0 O := fun j => if hj : j.val < i.val.arity then s .rv ⟨j.val, hj⟩ else 0
    have hc : cut i r = s .rv := funext fun j => dite_eq_left j.isLt
    have hpad : padded i r := fun j hj => dite_eq_right (not_lt.mpr hj)
    have hl : leaf i (appendAssignments p (fieldPoint x)) r := by
      change appendAssignments (appendAssignments p (rvAssignment (cut i r))) (fieldPoint x) ∈ i.val.leaves
      rwa [hc, rvAssignment_eta]
    have hcode : label (appendAssignments p (fieldPoint x)) = r :=
      reads _ (rvAssignment r) ⟨i, hp, hl, hpad⟩
    rw [hcode]
    exact ⟨hl, hpad⟩
  refine ⟨m, label, graph, fun p x hx => ?_⟩
  have mem : p ∈ ⋃ i, parts i := by rw [cover]; trivial
  obtain ⟨i, hp⟩ := mem_iUnion.mp mem
  let a := appendAssignments p (fieldPoint x)
  let r := label a
  let X : Set K := {y | appendAssignments p (fieldPoint y) ∈ D ∧
    label (appendAssignments p (fieldPoint y)) = r}
  have shapeAt (b : fieldAssignment 1 Z) :
      appendAssignments (appendAssignments p (rvAssignment (cut i r))) b ∈ i.val.leaves ↔ b .vf 0 ∈ X := by
    have same : fieldPoint (b .vf 0) = b := fieldPoint_eta b
    change _ ↔ appendAssignments p (fieldPoint (b .vf 0)) ∈ D ∧
      label (appendAssignments p (fieldPoint (b .vf 0))) = r
    rw [same]
    constructor
    · intro hb
      exact ⟨((valid i p hp).1 b).2 ⟨rvAssignment (cut i r), hb⟩,
        reads _ (rvAssignment r) ⟨i, hp, hb, (leaf_read p i hp x hx).2⟩⟩
    · rintro ⟨hb, he⟩
      have e := (leaf_read p i hp (b .vf 0) (by rwa [same])).1
      rw [same, he] at e
      exact e
  have graphAt (b c : fieldAssignment 1 Z) (hb : b .vf 0 ∈ X) :
      (appendAssignments (appendAssignments (appendAssignments p (rvAssignment (cut i r))) b) c ∈
        i.val.graphLift O hO P S G ↔ f p (b .vf 0) = c .vf 0) := by
    have hb' : appendAssignments p (fieldPoint (b .vf 0)) ∈ D := hb.1
    have hh : appendAssignments p b ∈ D := by rwa [fieldPoint_eta] at hb'
    change (fun s => appendAssignments (appendAssignments (appendAssignments p (rvAssignment (cut i r))) b) c s ∘
      Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inr)) Sum.inr) ∈ G ↔ _
    have eq : (fun s => appendAssignments (appendAssignments (appendAssignments p (rvAssignment (cut i r))) b) c s ∘
        Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inr)) Sum.inr) =
        appendAssignments (appendAssignments p b) c := by
      funext s j
      rcases j with (j | j) | j <;> rfl
    rw [eq]
    exact hG p b c hh
  rcases positioningLeafValid.cellShape O ((valid i p hp).2.2 (rvAssignment (cut i r))) X (f p)
      shapeAt graphAt with hempty | hshape
  · have hX : X.Nonempty := ⟨x, hx, rfl⟩
    exact ((Set.nonempty_iff_ne_empty.mp hX) hempty).elim
  · exact hshape

/-- Construct the positioning label from the local chart data. -/
theorem existsPositioningLeafLabel_of_inputs :
    ∃ (m : ℕ) (label : SortedAssignment Z D₀ → Fin m → RV0 O),
      DefinableRelation M₀ S.carrier (fun a (r : SortedAssignment Z (RVVariables (Fin m))) =>
        label a = r .rv) ∧
      ∀ (p : SortedAssignment Z V) (x : K), appendAssignments p (fieldPoint x) ∈ D →
        let X := {y | appendAssignments p (fieldPoint y) ∈ D ∧
          label (appendAssignments p (fieldPoint y)) = label (appendAssignments p (fieldPoint x))}
        (∃ a, X = {a}) ∨ ∃ (c : K) (r : O.ValueGroup), r ≠ 0 ∧ X = openDisc O c r ∧
          ((∀ a ∈ X, ∀ b ∈ X, f p a = f p b) ∨ ∃ (b : K) (s : O.ValueGroup) (u : RV O),
            s ≠ 0 ∧ f p '' X = openDisc O b s ∧ RVAffineOn O X (f p) u) :=
  existsPositioningLeafLabel_of_schemes head sat D G d g f hG
    (positioningLeafScheme_exists_of_inputs head inputsAt he small D G d g f hG)

end Provider

section Charts

variable (head : HeadPreparationHypotheses O hO P S)
  (chartAt : ∀ p : SortedAssignment (CanonicalSort O) V,
    PositioningChartHypotheses ((canonicalStructure (L := L) O hO P).termGenerated (namedTuple S p)))
  (sat : RealizesFinitelySatisfiableTypes (canonicalStructure (L := L) O hO P)
    (WithBase S.carrier V) (BaseAssignments S.carrier V))
  {eps : K} (he : eps ≠ 0) (small : O.valuation eps < 1)
  (D : Set (SortedAssignment (CanonicalSort O) (SumVariables V U)))
  (G : Set (SortedAssignment (CanonicalSort O) (SumVariables (SumVariables V U) U)))
  (d : SortedDefinableOver (canonicalStructure (L := L) O hO P) S.carrier D)
  (g : SortedDefinableOver (canonicalStructure (L := L) O hO P) S.carrier G)
  (f : SortedAssignment (CanonicalSort O) V → K → K)
  (hG : ∀ (p : SortedAssignment (CanonicalSort O) V) (a b : fieldAssignment 1 (CanonicalSort O)),
    appendAssignments p a ∈ D →
      (appendAssignments (appendAssignments p a) b ∈ G ↔ f p (a .vf 0) = b .vf 0))

include head chartAt he small d g f hG

private theorem positioningLeafScheme_exists (p : SortedAssignment Z V) :
    ∃ W : PositioningLeafScheme M₀ S V, W.valid O hO P S D G p :=
  positioningLeafScheme_exists_of_inputs head (fun q => ⟨(chartAt q).saturatedCenters _ inferInstance,
    (chartAt q).immediate, PositioningChartHypotheses.fixed_branches _ (chartAt q)⟩)
    he small D G d g f hG p

include sat

/-- One finite definable partition selects positioning leaf schemes over mixed parameters. -/
theorem uniformPositioningLeaves :
    ∃ (C : Finset (PositioningLeafScheme M₀ S V)) (parts : C → Set (SortedAssignment Z V)),
      (∀ i, SortedDefinableOver M₀ S.carrier (parts i)) ∧
      (∀ i p, p ∈ parts i → i.val.valid O hO P S D G p) ∧
      Pairwise (fun i j => Disjoint (parts i) (parts j)) ∧ (⋃ i, parts i) = Set.univ := by
  have top : SortedDefinableOver M₀ S.carrier (Set.univ : Set (SortedAssignment Z V)) :=
    ⟨.imp .falsum .falsum, fun _ => ⟨fun _ h => h, fun _ => trivial⟩⟩
  exact uniform_positioning_leaf_schemes O hO P S head.fieldTerms head.minusOne head.minusOne_realizes
    head.fieldTerms_realize sat Set.univ top D G d g
    (fun p _ => positioningLeafScheme_exists head chartAt he small D G d g f hG p)

/-- A definable RV label for the positioning leaves over mixed parameters. -/
theorem existsPositioningLeafLabel :
    ∃ (m : ℕ) (label : SortedAssignment Z D₀ → Fin m → RV0 O),
      DefinableRelation M₀ S.carrier (fun a (r : SortedAssignment Z (RVVariables (Fin m))) =>
        label a = r .rv) ∧
      ∀ (p : SortedAssignment Z V) (x : K), appendAssignments p (fieldPoint x) ∈ D →
        let X := {y | appendAssignments p (fieldPoint y) ∈ D ∧
          label (appendAssignments p (fieldPoint y)) = label (appendAssignments p (fieldPoint x))}
        (∃ a, X = {a}) ∨ ∃ (c : K) (r : O.ValueGroup), r ≠ 0 ∧ X = openDisc O c r ∧
          ((∀ a ∈ X, ∀ b ∈ X, f p a = f p b) ∨ ∃ (b : K) (s : O.ValueGroup) (u : RV O),
            s ≠ 0 ∧ f p '' X = openDisc O b s ∧ RVAffineOn O X (f p) u) :=
  existsPositioningLeafLabel_of_inputs head (fun p => ⟨(chartAt p).saturatedCenters _ inferInstance,
    (chartAt p).immediate, PositioningChartHypotheses.fixed_branches _ (chartAt p)⟩)
    sat he small D G d g f hG

end Charts

/-- A definable RV label for the positioning leaves with only RV parameters. -/
theorem existsPositioningLeafLabel_rv {I : Type} (hI : Finite I)
    (head : HeadPreparationHypotheses O hO P S) (charts : PositioningChartHypotheses S)
    {eps : K} (he : eps ≠ 0) (small : O.valuation eps < 1)
    (D : Set (SortedAssignment Z (SumVariables (RVVariables I) U)))
    (G : Set (SortedAssignment Z (SumVariables (SumVariables (RVVariables I) U) U)))
    (d : SortedDefinableOver M₀ S.carrier D) (g : SortedDefinableOver M₀ S.carrier G)
    (f : SortedAssignment Z (RVVariables I) → K → K)
    (hG : ∀ (p : SortedAssignment Z (RVVariables I)) (a b : fieldAssignment 1 Z),
      appendAssignments p a ∈ D →
        (appendAssignments (appendAssignments p a) b ∈ G ↔ f p (a .vf 0) = b .vf 0)) :
    ∃ (m : ℕ) (label : SortedAssignment Z (SumVariables (RVVariables I) U) → Fin m → RV0 O),
      DefinableRelation M₀ S.carrier (fun a (r : SortedAssignment Z (RVVariables (Fin m))) =>
        label a = r .rv) ∧
      ∀ (p : SortedAssignment Z (RVVariables I)) (x : K), appendAssignments p (fieldPoint x) ∈ D →
        let X := {y | appendAssignments p (fieldPoint y) ∈ D ∧
          label (appendAssignments p (fieldPoint y)) = label (appendAssignments p (fieldPoint x))}
        (∃ a, X = {a}) ∨ ∃ (c : K) (r : O.ValueGroup), r ≠ 0 ∧ X = openDisc O c r ∧
          ((∀ a ∈ X, ∀ b ∈ X, f p a = f p b) ∨ ∃ (b : K) (s : O.ValueGroup) (u : RV O),
            s ≠ 0 ∧ f p '' X = openDisc O b s ∧ RVAffineOn O X (f p) u) :=
  existsPositioningLeafLabel_of_inputs head (fun p => ⟨charts.saturatedLocalCenters I hI p,
    charts.localImmediate I hI p, charts.branches I hI p⟩) (charts.saturatedRV I hI)
    he small D G d g f hG

end

end IntegrationTCVF.Section5
