module

public import TCVFSection5.Lemma522ProperReadout
public import TCVFSection5.Lemma522ProperHeads
public import TCVFSection5.Lemma522Exterior
public import TCVFSection5.Lemma522Positioning
public import TCVFSection5.Lemma522Preparations
public import TCVFSection5.Lemma522ProperApertures
import all TCVFSection4.CenterPreparation
import all TCVFSection4.FormGraph

/-!
# Lemma 5.22: the two orders of contraction of a 2-cell

Comparison of complete proper codes, normalization of projection foci,
and equality of the two contraction orders in the measured RV quotients.
-/

public section

noncomputable section

/-! ## Comparison of complete proper terminal codes -/

namespace IntegrationTCVF.Section5.ContractionPair.ProperTerminalReading

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)} {m : ℕ}
  {A : ContractionPair S 2 m 0} {G : TwoCellFamily A.nonproductFamily}
  {C : StandardContraction .proper A.graphFamily order21}
  {D : StandardContraction .proper A.graphFamily order12}

local notation "X" => A.graphFamily.carrier

private theorem code_ext {α : Type*} {x y : Fin 2 → α} :
    x = y ↔ x 0 = y 0 ∧ x 1 = y 1 := by
  refine ⟨fun h => ⟨congrFun h 0,congrFun h 1⟩,fun h => funext fun i => ?_⟩
  fin_cases i
  · exact h.1
  · exact h.2

/-- Comparing the markers as well as the leading terms gives a bijection on
the proper terminals. The volume identities use only the leading terms. -/
theorem measured_orders_of_codes_of_tags (R : ProperTerminalReading C) (T : ProperTerminalReading D)
    (B : TwoCellCenterData G) (I : RVAlgebraInputs S) (head : HeadPreparationHypotheses (L := L) O hO.out P S)
    (ε : S.carrier .vf) (hε : ε.val ≠ 0) (small : O.valuation ε.val < 1)
    (product : ∀ a q, (a,q) ∈ X → q ∈ A.graphFamily.productFibers →
      R.code (a,q) = T.code (a,q))
    (paradigmD : ∀ a q, (a,q) ∈ X → q ∉ A.graphFamily.productFibers →
      R.code (a,q) 1 = (G.paradigm q, rv O 1))
    (paradigmE : ∀ b q, (b,q) ∈ X → q ∉ A.graphFamily.productFibers →
      T.code (b,q) 0 = (B.opposite q, rv O 1))
    (inside : ∀ a b q, (a,q) ∈ X → (b,q) ∈ X →
      q ∈ BalancedTagGeometry.insideTags B → G.position (a 0) q = b 1 →
      ∀ H : A.BalancedTagGeometry B q,
        unsignedValue O (R.code (a,q) 0).1 < H.radius ∧
        T.code (b,q) 1 = ((H.slope : RV0 O) * (R.code (a,q) 0).1,(R.code (a,q) 0).2))
    (exteriorD : ∀ a q, (a,q) ∈ X → q ∈ BalancedTagGeometry.exteriorTags B →
      R.code (a,q) 0 = (rv O (a 0 - B.centerD q),rv O 1))
    (exteriorE : ∀ b q, (b,q) ∈ X → q ∈ BalancedTagGeometry.exteriorTags B →
      T.code (b,q) 1 = (rv O (b 1 - B.centerE q),rv O 1)) :
    A.HasEqualMeasuredOrdersDb := by
  have srcProj (a : Fin 2 → K) (q : A.graphFamily.tags → RV0 O) (ha : (a,q) ∈ X)
      (hq : q ∉ A.graphFamily.productFibers) :
      (a 0,q) ∈ A.nonproductFamily.factorProjection 0 :=
    (A.nonproduct_factorProjection q hq 0 _).mpr ⟨a,ha,rfl⟩
  have dstProj (b : Fin 2 → K) (q : A.graphFamily.tags → RV0 O) (hb : (b,q) ∈ X)
      (hq : q ∉ A.graphFamily.productFibers) :
      (b 1,q) ∈ A.nonproductFamily.factorProjection 1 :=
    (A.nonproduct_factorProjection q hq 1 _).mpr ⟨b,hb,rfl⟩
  obtain ⟨e,he,hm⟩ := R.exists_matching T B (fun a b a' b' q ha hb ha' hb' hab hab' => by
    by_cases hq : q ∈ A.graphFamily.productFibers
    · have h : a = b := hab.elim And.right (fun h => (h.1 hq).elim)
      have h' : a' = b' := hab'.elim And.right (fun h => (h.1 hq).elim)
      subst b b'
      rw [product a q ha hq, product a' q ha' hq]
    · have h : G.position (a 0) q = b 1 := hab.elim (fun h => (hq h.1).elim) And.right
      have h' : G.position (a' 0) q = b' 1 := hab'.elim (fun h => (hq h.1).elim) And.right
      rw [code_ext,code_ext,paradigmD _ _ ha hq, paradigmD _ _ ha' hq,
        paradigmE _ _ hb hq, paradigmE _ _ hb' hq]
      simp only [true_and, and_true]
      obtain ⟨H⟩ := exists_balancedTagGeometry B hq
      by_cases hi : q ∈ BalancedTagGeometry.insideTags B
      · rw [(inside a b q ha hb hi h H).2,(inside a' b' q ha' hb' hi h' H).2]
        constructor
        · intro h
          exact congrArg (fun p : RV0 O × RV0 O => ((H.slope : RV0 O) * p.1,p.2)) h
        · intro h
          have h₀ := congrArg (Prod.fst : RV0 O × RV0 O → RV0 O) h
          have h₁ := congrArg (Prod.snd : RV0 O × RV0 O → RV0 O) h
          exact Prod.ext (rv_mul_left_cancel O WithZero.coe_ne_zero h₀) h₁
      · have ho : q ∈ BalancedTagGeometry.exteriorTags B := ⟨hq,fun hin => hi ⟨hq,hin⟩⟩
        rw [exteriorD a q ha ho,exteriorD a' q ha' ho,exteriorE b q hb ho,exteriorE b' q hb' ho]
        simp only [Prod.mk.injEq, and_true]
        rw [← h,← h']
        exact (B.compatible q (A.nonproduct_not_product q hq) _ _ (srcProj a q ha hq)
          (srcProj a' q ha' hq)).symm)
  apply R.measured_orders_of_matching_of_tags T B I head ε hε small e he hm
  · exact fun a q ha hq i => congrArg Prod.fst (congrFun (product a q ha hq) i)
  · intro a b q ha hb hq h H
    rw [paradigmD _ _ ha hq.1, paradigmE _ _ hb hq.1, H.opposite_eq]
    exact ⟨(inside a b q ha hb hq h H).1,rfl,congrArg Prod.fst (inside a b q ha hb hq h H).2⟩
  · intro a b q ha hb hq _
    rw [paradigmD _ _ ha hq.1,paradigmE _ _ hb hq.1,exteriorD _ _ ha hq,exteriorE _ _ hb hq]
    exact ⟨rfl,rfl,rfl,rfl⟩

theorem measured_orders_of_codes (R : ProperTerminalReading C) (T : ProperTerminalReading D)
    (B : TwoCellCenterData G) (I : RVAlgebraInputs S) (head : HeadPreparationHypotheses (L := L) O hO.out P S)
    (ε : S.carrier .vf) (hε : ε.val ≠ 0) (small : O.valuation ε.val < 1)
    (product : ∀ a q, (a,q) ∈ X → q ∈ A.graphFamily.productFibers →
      R.code (a,q) = T.code (a,q))
    (paradigmD : ∀ a q, (a,q) ∈ X → q ∉ A.graphFamily.productFibers →
      R.code (a,q) 1 = (G.paradigm q, rv O 1))
    (paradigmE : ∀ b q, (b,q) ∈ X → q ∉ A.graphFamily.productFibers →
      T.code (b,q) 0 = (B.opposite q, rv O 1))
    (inside : ∀ a b q, (a,q) ∈ X → (b,q) ∈ X →
      q ∈ BalancedTagGeometry.insideTags B → G.position (a 0) q = b 1 →
      ∀ H : A.BalancedTagGeometry B q,
        unsignedValue O (R.code (a,q) 0).1 < H.radius ∧
        T.code (b,q) 1 = ((H.slope : RV0 O) * (R.code (a,q) 0).1,(R.code (a,q) 0).2))
    (exteriorD : ∀ a q, (a,q) ∈ X → q ∈ BalancedTagGeometry.exteriorTags B →
      R.code (a,q) 0 = (rv O (a 0 - B.centerD q),rv O 1))
    (exteriorE : ∀ b q, (b,q) ∈ X → q ∈ BalancedTagGeometry.exteriorTags B →
      T.code (b,q) 1 = (rv O (b 1 - B.centerE q),rv O 1)) :
    A.HasEqualMeasuredOrdersDb :=
  R.measured_orders_of_codes_of_tags T B I head ε hε small product paradigmD paradigmE inside exteriorD exteriorE

end IntegrationTCVF.Section5.ContractionPair.ProperTerminalReading

/-! ## Projection foci on the active locus -/

namespace IntegrationTCVF.Section5.ContractionPair

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)} {m : ℕ}
  {A : ContractionPair S 2 m 0} {G : TwoCellFamily A.nonproductFamily}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Tags" => A.graphFamily.tags
local notation "D" => A.nonproductFamily.factorProjection

private theorem exists_normalized_projection_focus {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := K) F) (cell : IsTwoCellFamily S A.planeFamily)
    (hzero : ∀ i q, (0,q) ∉ D i) (i : Fin 2) (c : (Tags → RV0 O) → K)
    (hc : A.ProjectionFocusGraph c) (stable : ∀ q, CentersFiber O (D i) q (c q)) :
    ∃ f : (Tags → RV0 O) → K, A.ProjectionFocusGraph f ∧
      (∀ q, CentersFiber O (D i) q (f q)) ∧
      (∀ x q, (x,q) ∈ D i → f q = 0 ∨ rv O (f q) = rv O x) ∧
      (∀ x y q, (x,q) ∈ D i → (y,q) ∈ D i →
        (rv O (x - f q) = rv O (y - f q) ↔ rv O (x - c q) = rv O (y - c q))) ∧
      (∀ x q, (x,q) ∈ D i → (rv O (x - f q) = 0 ↔ rv O (x - c q) = 0)) := by
  classical
  let X : Set (K × (Tags → RV0 O)) := {z | ∃ x, (x,z.2) ∈ D i ∧ rv O x = rv O z.1}
  let Q : Set (Tags → RV0 O) := {q | (c q,q) ∈ X}
  let f (q : Tags → RV0 O) := if q ∈ Q then c q else 0
  let W := Fin 1 ⊕ Fin 1
  let R := Tags ⊕ Unit
  have hD : MixedPred S (fun (a : Fin 1 → K) (q : Tags → RV0 O) => (a 0,q) ∈ D i) :=
    A.nonproductFamily.factorProjection_mixed_definable i
  have hX : MixedPred S (fun (a : Fin 1 → K) (t : Tags → RV0 O) => (a 0,t) ∈ X) := by
    have hl := mixedPred_rv_eq (S := S) (I := W) (R := R) (.inl 0) (.inr ())
    have hr := mixedPred_rv_eq (S := S) (I := W) (R := R) (.inr 0) (.inr ())
    refine (((hD.comap Sum.inr Sum.inl).and (hl.and hr)).exists_mixed).congr fun a t => ?_
    change (∃ (b : Fin 1 → K) (z : Unit → RV0 O), (b 0,t) ∈ D i ∧
      z () = rv O (a 0) ∧ z () = rv O (b 0)) ↔ _
    exact ⟨fun ⟨b,z,hb,e₁,e₂⟩ => ⟨b 0,hb,e₂.symm.trans e₁⟩,
      fun ⟨x,hx,e⟩ => ⟨fun _ => x,fun _ => rv O x,hx,e,rfl⟩⟩
  have hQ : isRVSet M₀ S Q := tag_center_mem_definable c hc X hX
  have h₀ : A.ProjectionFocusGraph (fun _ => 0) := by
    let ρ (s : TCsort) : VRVars (Fin 1) Empty s →
        SumVariables (RVVariables Tags) (MixedVariables 1 Empty) s :=
      match s with
      | .vf => Sum.inr
      | .rv => Empty.elim
    have hh := (MixedPred.eq_zero (S := S) (R := Empty) hF (0 : Fin 1)).pullback_relabel ρ
    exact (show DefinableRelation M₀ S.carrier (fun
      (_ : SortedAssignment (CanonicalSort O) (RVVariables Tags))
      (b : fieldAssignment 1 (CanonicalSort O)) => b .vf 0 = 0) from hh).congr
      (fun _ _ => eq_comm)
  have hpol {x y : K} {q : Tags → RV0 O} (hx : (x,q) ∈ D i) (hy : (y,q) ∈ D i) :
      rv O x = rv O y := by
    obtain ⟨v,hv,ev⟩ := hx
    obtain ⟨w,hw,ew⟩ := hy
    exact A.projection_rv_eq cell ⟨v,hv.1,ev⟩ ⟨w,hw.1,ew⟩
  have whole (x : K) (q : Tags → RV0 O) (hx : (x,q) ∈ D i) (hq : q ∉ Q) :
      ∀ y, (y,q) ∈ D i ↔ rv O y = rv O x := by
    intro y
    refine ⟨fun hy => hpol hy hx, ?_⟩
    intro he
    have hne : rv O x ≠ rv O (c q) := fun h => hq ⟨x,hx,h⟩
    exact (stable q y x (rv_sub_eq_of_same_rv he hne)).mpr hx
  refine ⟨f, DefinableRelation.cases_graph hQ (fun a => f (a .rv)) (fun a => c (a .rv))
    (fun _ => 0) hc h₀ (fun _ h => ite_eq_left h) (fun _ h => ite_eq_right h), ?_, ?_, ?_, ?_⟩
  · intro q x y h
    by_cases hq : q ∈ Q
    · rw [show f q = c q from ite_eq_left hq] at h
      exact stable q x y h
    · rw [show f q = 0 from ite_eq_right hq, sub_zero, sub_zero] at h
      have e : rv O x = rv O y := h
      exact ⟨fun hx => (whole x q hx hq y).mpr e.symm, fun hy => (whole y q hy hq x).mpr e⟩
  · intro x q hx
    by_cases hq : q ∈ Q
    · have hf : f q = c q := ite_eq_left hq
      obtain ⟨y,hy,e⟩ := hq
      exact Or.inr ((congrArg (rv O) hf).trans (e.symm.trans (hpol hy hx)))
    · exact Or.inl (ite_eq_right hq)
  · intro x y q hx hy
    by_cases hq : q ∈ Q
    · rw [show f q = c q from ite_eq_left hq]
    · have e := hpol hx hy
      have hne : rv O y ≠ rv O (c q) := fun h => hq ⟨y,hy,h⟩
      rw [show f q = 0 from ite_eq_right hq, sub_zero, sub_zero]
      exact iff_of_true e (rv_sub_eq_of_same_rv e hne)
  · intro x q hx
    by_cases hq : q ∈ Q
    · rw [show f q = c q from ite_eq_left hq]
    · rw [show f q = 0 from ite_eq_right hq, sub_zero, rv_eq_zero_iff, rv_eq_zero_iff, sub_eq_zero]
      exact iff_of_false (fun h => hzero i q (h ▸ hx)) (fun h => hq ⟨x,hx,congrArg (rv O) h⟩)

/-- Replace a projection focus by zero if its leading term misses the projection.
The positioning map and all of its comparison data are preserved. -/
theorem exists_proper_centerData {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := K) F) (cell : IsTwoCellFamily S A.planeFamily)
    (hdb : IsDoublyBoundedVF O (Prod.fst '' A.graphFamily.carrier)) (B : TwoCellCenterData G) :
    ∃ B' : TwoCellCenterData G,
      (∀ x q, (x,q) ∈ D 0 → B'.centerD q = 0 ∨ rv O (B'.centerD q) = rv O x) ∧
      ∀ x q, (x,q) ∈ D 1 → B'.centerE q = 0 ∨ rv O (B'.centerE q) = rv O x := by
  obtain ⟨δ,hδ,hb⟩ := (isDoublyBoundedVF_iff _).mp hdb
  have hzero (i : Fin 2) (q : Tags → RV0 O) : (0,q) ∉ D i := by
    rintro ⟨a,ha,hi⟩
    have hv := (hb a ⟨(a,q),ha.1,rfl⟩ i).1
    rw [hi,map_zero] at hv
    exact hδ (le_antisymm hv zero_le)
  obtain ⟨c,hc,hs,hcact,hceq,hc₀⟩ :=
    exists_normalized_projection_focus hF cell hzero 0 B.centerD B.centerDDef B.centersD
  obtain ⟨d,hd,ht,hdact,hdeq,hd₀⟩ :=
    exists_normalized_projection_focus hF cell hzero 1 B.centerE B.centerEDef B.centersE
  exact ⟨{ B with
    centerD := c
    centerE := d
    centerDDef := hc
    centerEDef := hd
    centersD := hs
    centersE := ht
    compatible := fun q hq x x' hx hx' =>
      (hdeq _ _ q (B.maps q hq x hx) (B.maps q hq x' hx')).trans
        ((B.compatible q hq x x' hx hx').trans (hceq x x' q hx hx').symm)
    compatibleZero := fun q hq x hx =>
      (hd₀ _ q (B.maps q hq x hx)).trans
        ((B.compatibleZero q hq x hx).trans (hc₀ x q hx).symm) },hcact,hdact⟩

end IntegrationTCVF.Section5.ContractionPair

/-! ## Equality of the contraction classes -/

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Fam" => RetainedFieldFamily M₀ S
local notation "Pt" => fun (n : ℕ) (I : Type) => PreparationPoint O (Fin n) I
attribute [local instance] Preorder.topology
open scoped IntegrationTCVF.Section3

variable {m n k : ℕ} {kind : SpecialKind}

namespace ContractionPair

/-- The two orders on a 2-cell agree in K₊ μRV[2] when the form depends only on its tags. -/
theorem lemma_5_22_tag_form (I : RVAlgebraInputs S)
    {F : OrderedFieldTerms L} (Icov : CovarianceInputs (L := L) O P F)
    (charts : PositioningChartHypotheses S) (head : HeadPreparationHypotheses (L := L) O hO.out P S)
    (pts : BaseVFPoints S) (A : ContractionPair S 2 m 0) (cell : IsTwoCellFamily S A.planeFamily)
    (tagForm : ∃ w : (Fin m → RV0 O) → RV0 O, ∀ p ∈ A.carrier, A.form p = w p.2) : A.HasEqualMeasuredOrders := by
  obtain ⟨w, hw⟩ := tagForm
  obtain ⟨ε, hεS, hε, hsmall⟩ := exists_small_base_point Icov pts
  obtain ⟨G, B, T, hform⟩ := exists_cell_pseudo_terminals_of_tag_form charts head A hw cell hε hsmall
  exact T.pseudo_order_classes_of_pieces_of_read_forms I head hform
    (T.inside_piece_iso_of_read_forms I head hform hε hsmall _ _ (fun _ h => h))
    (T.exterior_piece_classes_of_read_forms I head hform ⟨ε, hεS⟩ hε hsmall)

/-- Lemma 5.22 for a constant volume form. -/
theorem lemma_5_22 (I : RVAlgebraInputs S)
    {F : OrderedFieldTerms L} (Icov : CovarianceInputs (L := L) O P F)
    (charts : PositioningChartHypotheses S) (head : HeadPreparationHypotheses (L := L) O hO.out P S)
    (pts : BaseVFPoints S) (A : ContractionPair S 2 m 0) (cell : IsTwoCellFamily S A.planeFamily)
    (constant : ∃ w, ∀ p ∈ A.carrier, A.form p = w) : A.HasEqualMeasuredOrders := by
  obtain ⟨w, hw⟩ := constant
  exact lemma_5_22_tag_form I Icov charts head pts A cell ⟨fun _ => w, hw⟩

/-- Lemma 5.22 for a proper invariant 2-cell, in K₊ μRV^db[2]. -/
theorem lemma_5_22_proper_tag_form (I : RVAlgebraInputs S) (Pin : PreparationInputs S)
    {F : OrderedFieldTerms L} (Icov : CovarianceInputs (L := L) O P F)
    (charts : PositioningChartHypotheses S) (head : HeadPreparationHypotheses (L := L) O hO.out P S)
    (pts : BaseVFPoints S) (A : ContractionPair S 2 m 0)
    (hp : IsProperInvariantPair (L := L) (P := P) A.carrier A.form)
    (cell : IsTwoCellFamily S A.planeFamily)
    (tagForm : ∃ w : (Fin m → RV0 O) → RV0 O, ∀ p ∈ A.carrier, A.form p = w p.2) : A.HasEqualMeasuredOrdersDb := by
  classical
  have hA : IsProperInvariant O A.graphFamily.carrier := hp.isProperInvariant_formGraph Icov
  obtain ⟨ε, hε, hsmall⟩ := Icov.section2.nontrivial
  have hdb : IsDoublyBoundedVF O (Prod.fst '' A.graphFamily.carrier) := by
    have hdom : IsProperInvariant O A.carrier := And.left hp
    apply isDoublyBoundedVF_mono (A.cell_doublyBoundedVF hdom cell hε hsmall)
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact mem_image_of_mem Prod.fst hp
  by_cases full : ∀ p ∈ A.graphFamily.carrier, ∀ a, rv O ∘ a = rv O ∘ p.1 →
      (a,p.2) ∈ A.graphFamily.carrier
  · exact lemma_5_22_proper_rv_pullback_of_tags I A hA hdb full
  obtain ⟨w, hw⟩ := tagForm
  obtain ⟨τ, hτS, hτ, hτsmall⟩ := exists_small_base_point Icov pts
  have hbase : head.minusOne.realize (Empty.elim : Empty → K) ∈
      vfReductOfSortedSubstructure O hO.out P S :=
    FirstOrder.Language.Term.realize_mem _ _ (fun i => i.elim)
  let default : S.carrier .vf := ⟨_, hbase⟩
  obtain ⟨G⟩ := A.exists_uniform_nonproduct_positioning_of_tag_form hw cell charts head default
  obtain ⟨B₀⟩ := G.exists_centerData S head charts hτ hτsmall default
  obtain ⟨B, activeD, activeE⟩ := exists_proper_centerData Icov.section2.terms cell hdb B₀
  obtain ⟨focus⟩ := exists_positioned_focus_pair_of_tag_form charts head A hw cell B default hτ hτsmall
  let src : Fin (m + 1) ≃ A.graphFamily.tags := Equiv.refl _
  obtain ⟨d, hd, hd0, e, he, he0, he1, params⟩ :=
    exists_two_head_base_parameters Icov pts A.graphFamily src hA hdb
  have hee : e * e ∈ S.carrier .vf := by
    change e * e ∈ vfReductOfSortedSubstructure O hO.out P S
    rw [← Icov.section2.terms.mul (fun _ => e)]
    exact FirstOrder.Language.Term.realize_mem _ _ (fun _ => he)
  let ap : S.carrier .vf := ⟨e * e, hee⟩
  have hap0 : ap.val ≠ 0 := mul_ne_zero he0 he0
  have hap_le : O.valuation ap.val ≤ O.valuation e := by
    change O.valuation (e * e) ≤ O.valuation e
    rw [map_mul]
    exact mul_le_of_le_one_right' he1
  have hap1 := hap_le.trans he1
  have hshrink (σ : Equiv.Perm (Fin 2)) :
      ∀ p ∈ numberedFamily (A.graphFamily.permuteVF σ) src,
        O.valuation (p.1 0) * O.valuation ap.val < O.valuation d :=
    fun p hp => (mul_le_mul_of_nonneg_left hap_le zero_le).trans_lt ((params σ).2.2.2 p hp)
  obtain ⟨C⟩ := PreparedFirstHead.exists_of_focus Icov Pin pts focus.first12 src hd hd0
    hee hap0 hap1 ⟨(params order12).1,(params order12).2.1,(params order12).2.2.1,hshrink order12⟩
  obtain ⟨D⟩ := PreparedFirstHead.exists_of_focus Icov Pin pts focus.first21 src hd hd0
    hee hap0 hap1 ⟨(params order21).1,(params order21).2.1,(params order21).2.2.1,hshrink order21⟩
  have hbound {q : A.graphFamily.tags → RV0 O} {i : Fin 2} {x : K}
      (hx : (x,q) ∈ A.graphFamily.factorProjection i) :
      O.valuation d ≤ O.valuation x ∧ O.valuation x * O.valuation e < O.valuation d :=
    aperture_projection_bounds (src := src)
      (fun σ p hp => ⟨(params σ).2.2.1 p hp,(params σ).2.2.2 p hp⟩) hx
  have hadd {q : A.graphFamily.tags → RV0 O} {c z : K}
      (hc : (c,q) ∈ A.graphFamily.factorProjection 0) (hz : O.valuation z < O.valuation d) :
      (c + z,q) ∈ A.graphFamily.factorProjection 0 :=
    aperture_projection_add hd0 (params order12).2.1 hc hz
  have h21₀ : order21 0 = 1 := Equiv.swap_apply_left _ _
  have h21₁ : order21 1 = 0 := Equiv.swap_apply_right _ _
  let ea := matchedSecondAperture B ap.val
  let values := (matchedSecondAperture_finite B Icov.section2.terms head ap hτ hτsmall).toFinset
  have cover (q) : ea q ∈ values := (Set.Finite.mem_toFinset _).mpr (mem_range_self q)
  have hvalues : ∀ a ∈ values, a ∈ S.carrier .vf ∧ a ≠ 0 ∧ O.valuation a ≤ 1 := by
    intro a ha
    obtain ⟨q,rfl⟩ := (Set.Finite.mem_toFinset _).mp ha
    have hb := matchedSecondAperture_bounds B cell hd0 he0 he1 hadd hbound q
    exact ⟨matchedSecondAperture_mem_base B Icov.section2.terms pts head ap hτ hτsmall q,hb.1,hb.2.1⟩
  obtain ⟨U, Z12, f, ix, ⟨J⟩, hJ, _, hix, _⟩ := C.exists_variableSecond Icov Pin hd hd0 values hvalues
    focus.centerE focus.centerEGraph focus.centerEStable ea
    (fun a ha => matchedSecondAperture_fiber_definable B Icov.section2.terms ap ⟨a,(hvalues a ha).1⟩)
    cover (fun q x hx => ⟨(hbound hx).1,(matchedSecondAperture_bounds B cell hd0 he0 he1 hadd hbound q).2.2 x hx⟩)
    (C.replace_tail_of_positioned cell hτ hτsmall hd0 focus.centerD B.inverse B.opposite rfl focus.first12_focus
      (fun p hp hq => focus.first12_rv_eq cell hq (FirstPositionedFocus.numbered_vertical_mem src hp)))
  let constAp (_ : A.graphFamily.tags → RV0 O) : K := ap.val
  have constCover (q : A.graphFamily.tags → RV0 O) : constAp q ∈ ({ap.val} : Finset K) :=
    Finset.mem_singleton_self _
  obtain ⟨V, Z21, g, iy, ⟨J'⟩, hJ', _, hiy, _⟩ := D.exists_variableSecond Icov Pin hd hd0
    {ap.val} (fun a ha => (Finset.mem_singleton.mp ha).symm ▸ ⟨hee,hap0,hap1⟩)
    focus.centerD focus.centerDGraph (h21₁.symm ▸ focus.centerDStable) constAp
    (fun a ha => by
      have ha' := Finset.mem_singleton.mp ha
      change isRVSet M₀ S {q : A.graphFamily.tags → RV0 O | ap.val = a}
      simpa only [ha',eq_self,Set.ofPred_true] using
        (isRVSet_univ (S := S) (I := A.graphFamily.tags)))
    constCover
    (fun q x hx => ⟨(hbound hx).1,(mul_le_mul_of_nonneg_left hap_le zero_le).trans_lt (hbound hx).2⟩)
    (D.replace_tail_of_positioned cell hτ hτsmall hd0 focus.centerE G.position G.paradigm
      (congrArg (fun i => A.firstPositionedLabel i focus.centerE G.paradigm) h21₀).symm focus.first21_focus
      (fun p hp hq => focus.first21_rv_eq cell hq (FirstPositionedFocus.numbered_vertical_mem src hp)))
  let R₁ := focus.first21Reading D cell hd0 hap0 hτ hτsmall
  let T₁ := focus.first12Reading C cell hd0 hap0 hτ hτsmall
  let R₂ := ProperHeadReading.of_unary J' V iy hJ' hiy (fun t => constCover (PreparedFirstHead.initialTags (src := src) t))
  let T₂ := ProperHeadReading.of_unary J U ix hJ hix (fun t => cover (PreparedFirstHead.initialTags (src := src) t))
  let R := ProperTerminalReading.of_heads cell hA R₁ R₂ iy
  let T := ProperTerminalReading.of_heads cell hA T₁ T₂ ix
  have r₀ (a : Fin 2 → K) (q : A.graphFamily.tags → RV0 O) (ha : (a,q) ∈ A.graphFamily.carrier) :
      R.code (a,q) 0 =
        (properApertureLead O (focus.centerD q) ap.val (a 0),
          properApertureMarker O (focus.centerD q) ap.val (a 0)) := by
    have hr := ProperTerminalReading.code_second cell hA R₁ R₂ iy (a,q)
    rw [h21₁] at hr
    exact hr.trans (h21₁ ▸ D.unaryCode_contract J' (c := focus.centerD) (ap := constAp)
      V iy hJ' hiy constCover (a,q) ha)
  have t₁ (a : Fin 2 → K) (q : A.graphFamily.tags → RV0 O) (ha : (a,q) ∈ A.graphFamily.carrier) :
      T.code (a,q) 1 =
        (properApertureLead O (focus.centerE q) (ea q) (a 1),
          properApertureMarker O (focus.centerE q) (ea q) (a 1)) :=
    (ProperTerminalReading.code_second cell hA T₁ T₂ ix (a,q)).trans
      (C.unaryCode_contract J (c := focus.centerE) (ap := ea) U ix hJ hix cover (a,q) ha)
  have r₁ (a : Fin 2 → K) (q : A.graphFamily.tags → RV0 O) :
      R.code (a,q) 1 = if q ∈ A.graphFamily.productFibers then
        (properApertureLead O (focus.centerE q) ap.val (a 1),properApertureMarker O (focus.centerE q) ap.val (a 1))
      else (G.paradigm q,rv O 1) := by
    have hr := ProperTerminalReading.code_first cell hA R₁ R₂ iy (a,q)
    rw [h21₀] at hr
    exact hr
  have t₀ (a : Fin 2 → K) (q : A.graphFamily.tags → RV0 O) :
      T.code (a,q) 0 = if q ∈ A.graphFamily.productFibers then
        (properApertureLead O (focus.centerD q) ap.val (a 0),properApertureMarker O (focus.centerD q) ap.val (a 0))
      else (B.opposite q,rv O 1) :=
    ProperTerminalReading.code_first cell hA T₁ T₂ ix (a,q)
  apply R.measured_orders_of_codes_of_tags T B I head ⟨τ,hτS⟩ hτ hτsmall
  · intro a q ha hq
    have heq : ea q = ap.val := ite_eq_right (fun h => h.1 hq)
    funext i
    fin_cases i
    · exact (r₀ a q ha).trans ((t₀ a q).trans (ite_eq_left hq)).symm
    · exact ((r₁ a q).trans (ite_eq_left hq)).trans ((t₁ a q ha).trans
        (congrArg (fun v => (properApertureLead O (focus.centerE q) v (a 1),
          properApertureMarker O (focus.centerE q) v (a 1))) heq)).symm
  · exact fun a q _ hq => (r₁ a q).trans (ite_eq_right hq)
  · exact fun a q _ hq => (t₀ a q).trans (ite_eq_right hq)
  · intro a b q ha hb hq h H
    have hx : (a 0,q) ∈ A.nonproductFamily.factorProjection 0 :=
      (A.nonproduct_factorProjection q hq.1 0 _).mpr ⟨a,ha,rfl⟩
    rw [r₀ a q ha,t₁ b q hb,focus.centerDNonproduct q hq.1,focus.centerENonproduct q hq.1,← h]
    exact inside_matchedSecondAperture_code cell hd0 he0 he1 hadd hbound hq H hx
  · intro a q ha hq
    obtain ⟨H⟩ := exists_balancedTagGeometry B hq.1
    have hx : (a 0,q) ∈ A.graphFamily.factorProjection 0 := ⟨a,ha,rfl⟩
    have hx' := (A.nonproduct_factorProjection q hq.1 0 _).mpr hx
    rw [r₀ a q ha,focus.centerDNonproduct q hq.1]
    exact exterior_properAperture_code_source hq H hx' (activeD _ _ hx')
      (fun _ hz => hadd hx hz) he1 (hbound hx).2
  · intro b q hb hq
    obtain ⟨H⟩ := exists_balancedTagGeometry B hq.1
    have hx : (b 1,q) ∈ A.graphFamily.factorProjection 1 := ⟨b,hb,rfl⟩
    have hx' := (A.nonproduct_factorProjection q hq.1 1 _).mpr hx
    have hnear (z : K) (hz : O.valuation z < O.valuation d) :
        (b 1 + z,q) ∈ A.graphFamily.factorProjection 1 :=
      h21₀ ▸ aperture_projection_add_order hd0 (params order21).2.1 (h21₀.symm ▸ hx) hz
    rw [t₁ b q hb,focus.centerENonproduct q hq.1]
    exact exterior_properAperture_code_target hq H hx' (activeE _ _ hx') hnear he1 (hbound hx).2

/-- Lemma 5.22 for a proper invariant 2-cell with constant form. -/
theorem lemma_5_22_proper (I : RVAlgebraInputs S) (Pin : PreparationInputs S)
    {F : OrderedFieldTerms L} (Icov : CovarianceInputs (L := L) O P F)
    (charts : PositioningChartHypotheses S) (head : HeadPreparationHypotheses (L := L) O hO.out P S)
    (pts : BaseVFPoints S) (A : ContractionPair S 2 m 0)
    (hp : IsProperInvariantPair (L := L) (P := P) A.carrier A.form)
    (cell : IsTwoCellFamily S A.planeFamily)
    (constant : ∃ w, ∀ p ∈ A.carrier, A.form p = w) : A.HasEqualMeasuredOrdersDb := by
  obtain ⟨w, hw⟩ := constant
  exact lemma_5_22_proper_tag_form I Pin Icov charts head pts A hp cell ⟨fun _ => w, hw⟩

end ContractionPair

end IntegrationTCVF.Section5
