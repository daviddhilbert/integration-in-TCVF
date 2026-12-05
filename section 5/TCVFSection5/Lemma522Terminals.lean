module

public import TCVFSection5.Lemma522Preparations
public import Section5.TaggedTwoCellContractionOrders
public import Section5.TaggedCenterFiniteness

/-!
# Terminal labels and their matching

The terminal families of the two translation orders and the definable bijection between them.
-/

public section

noncomputable section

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

/-! ## Terminal families of the translation orders -/

/-- A terminal enumeration by the original VF coordinates and the retained tags. -/
structure TwoCellTerminal (A : ContractionPair S 2 m 0) {σ : Equiv.Perm (Fin 2)}
    (C : StandardContraction kind A.graphFamily σ) where
  index : Fin C.arity ≃ Fin 2 ⊕ A.graphFamily.tags
  index_label : ∀ i, index (C.labelIndex i) = .inl i

namespace TwoCellTerminal

variable {A : ContractionPair S 2 m 0} {σ : Equiv.Perm (Fin 2)}
  {C : StandardContraction kind A.graphFamily σ} (T : A.TwoCellTerminal C)

@[expose] def labels (t : Fin C.arity → RV0 O) : Fin 2 → RV0 O :=
  t ∘ T.index.symm ∘ Sum.inl

@[expose] def old (t : Fin C.arity → RV0 O) : A.graphFamily.tags → RV0 O :=
  t ∘ T.index.symm ∘ Sum.inr

@[expose] def pack (u : Fin 2 → RV0 O) (q : A.graphFamily.tags → RV0 O) :
    Fin C.arity → RV0 O := Sum.elim u q ∘ T.index

@[simp] theorem labels_pack (u q) : T.labels (T.pack u q) = u := by
  funext i
  change Sum.elim u q (T.index (T.index.symm (.inl i))) = u i
  rw [T.index.apply_symm_apply]
  rfl

@[simp] theorem old_pack (u q) : T.old (T.pack u q) = q := by
  funext i
  change Sum.elim u q (T.index (T.index.symm (.inr i))) = q i
  rw [T.index.apply_symm_apply]
  rfl

theorem pack_labels_old (t) : T.pack (T.labels t) (T.old t) = t := by
  funext i
  change Sum.elim (T.labels t) (T.old t) (T.index i) = t i
  rw [← T.index.symm_apply_apply i]
  generalize T.index i = j
  rw [T.index.apply_symm_apply]
  cases j <;> rfl

theorem ext_of_labels_of_old {t s} (h : T.labels t = T.labels s) (hq : T.old t = T.old s) :
    t = s := by
  rw [← T.pack_labels_old t, ← T.pack_labels_old s, h, hq]

theorem labels_eq_label (t : (A.measured C).carrier) : T.labels t.val = (A.measured C).label t := by
  rw [measured_label_eq]
  funext i
  exact congrArg t.val ((T.index.symm_apply_eq).mpr (T.index_label i).symm)

theorem mem_measured (t : Fin C.arity → RV0 O) :
    t ∈ (A.measured C).carrier ↔ t ∈ C.terminalObject.carrier ∧ ∀ i, T.labels t i ≠ 0 := by
  rw [mem_measured_iff]
  simp only [labels, Function.comp_apply, T.index.symm_apply_eq.mpr (T.index_label _).symm]

end TwoCellTerminal

private def translationOrderIndex (I : Type) (σ : Equiv.Perm (Fin 2)) :
    Unit ⊕ (Unit ⊕ I) ≃ Fin 2 ⊕ I where
  toFun
    | .inl _ => .inl (σ 1)
    | .inr (.inl _) => .inl (σ 0)
    | .inr (.inr i) => .inr i
  invFun
    | .inl i => Fin.cases (.inr (.inl ())) (fun _ => .inl ()) (σ.symm i)
    | .inr i => .inr (.inr i)
  left_inv := by
    rintro (⟨⟩ | (⟨⟩ | i))
    · dsimp
      rw [σ.symm_apply_apply]
      rfl
    · dsimp
      rw [σ.symm_apply_apply]
      rfl
    · rfl
  right_inv := by
    rintro (i | i)
    · obtain ⟨j, rfl⟩ := σ.surjective i
      dsimp
      rw [σ.symm_apply_apply]
      fin_cases j <;> rfl
    · rfl

theorem exists_pseudo_terminal_of_oldTags
    (head : HeadPreparationHypotheses (L := L) O hO.out P S) (A : ContractionPair S 2 m 0)
    (σ : Equiv.Perm (Fin 2)) (D : Set (K × (A.graphFamily.tags → RV0 O)))
    (L₁ : (A.graphFamily.tags → RV0 O) → RV0 O → Prop)
    (f : (Fin 1 → K) → (A.graphFamily.tags → RV0 O) → K)
    (c : (A.graphFamily.tags → RV0 O) → K)
    (hf : DefinableRelation M₀ S.carrier (fun
      (a : SortedAssignment (CanonicalSort O) (MixedVariables 1 A.graphFamily.tags))
      (b : fieldAssignment 1 (CanonicalSort O)) => f (a .vf) (a .rv) = b .vf 0))
    (hc : DefinableRelation M₀ S.carrier (fun
      (a : SortedAssignment (CanonicalSort O) (RVVariables A.graphFamily.tags))
      (b : fieldAssignment 1 (CanonicalSort O)) => c (a .rv) = b .vf 0))
    (hfin : ∀ b, (range (f b)).Finite) (hfin' : (range c).Finite)
    (hshape : ∀ x b q, (x,b,q) ∈ (A.graphFamily.permuteVF σ).verticalCarrier ↔
      (b 0,q) ∈ D ∧ L₁ q (rv O (x - f b q)))
    (hstable : ∀ q, CentersFiber O D q (c q)) :
    ∃ (C : StandardContraction .pseudo A.graphFamily σ) (T : A.TwoCellTerminal C),
      (∀ a, a ∈ C.terminalObject.carrier ↔
        (∃ x, (x,T.old a) ∈ D ∧ rv O (x - c (T.old a)) = T.labels a (σ 1)) ∧
          L₁ (T.old a) (T.labels a (σ 0))) ∧
      ∀ p, T.old (C.contract p) = p.2 := by
  obtain ⟨C, ix, hmem, h₀, h₁, hold⟩ :=
    pseudo_order_of_translation_of_oldTags head A σ D L₁ f c hf hc hfin hfin' hshape hstable
  let e := translationOrderIndex A.graphFamily.tags σ
  have hi (i : Fin 2) : (ix.trans e) (C.labelIndex i) = .inl i := by
    obtain ⟨j, rfl⟩ := σ.surjective i
    fin_cases j
    · change (ix.trans e) (C.labelIndex (σ 0)) = _
      rw [h₀]
      change e (ix (ix.symm _)) = _
      rw [ix.apply_symm_apply]
      rfl
    · change (ix.trans e) (C.labelIndex (σ 1)) = _
      rw [h₁]
      change e (ix (ix.symm _)) = _
      rw [ix.apply_symm_apply]
      rfl
  let T : A.TwoCellTerminal C := ⟨ix.trans e, hi⟩
  refine ⟨C, T, fun a => ?_, ?_⟩
  · have hold : T.old a = a ∘ ix.symm ∘ Sum.inr ∘ Sum.inr := rfl
    have hlabel (i : Fin 2) : T.labels a i = a (C.labelIndex i) :=
      congrArg a ((T.index.symm_apply_eq).mpr (hi i).symm)
    rw [hlabel, hlabel, h₀, h₁, hold]
    exact hmem a
  · exact hold

theorem exists_pseudo_terminal
    (head : HeadPreparationHypotheses (L := L) O hO.out P S) (A : ContractionPair S 2 m 0)
    (σ : Equiv.Perm (Fin 2)) (D : Set (K × (A.graphFamily.tags → RV0 O)))
    (L₁ : (A.graphFamily.tags → RV0 O) → RV0 O → Prop)
    (f : (Fin 1 → K) → (A.graphFamily.tags → RV0 O) → K)
    (c : (A.graphFamily.tags → RV0 O) → K)
    (hf : DefinableRelation M₀ S.carrier (fun
      (a : SortedAssignment (CanonicalSort O) (MixedVariables 1 A.graphFamily.tags))
      (b : fieldAssignment 1 (CanonicalSort O)) => f (a .vf) (a .rv) = b .vf 0))
    (hc : DefinableRelation M₀ S.carrier (fun
      (a : SortedAssignment (CanonicalSort O) (RVVariables A.graphFamily.tags))
      (b : fieldAssignment 1 (CanonicalSort O)) => c (a .rv) = b .vf 0))
    (hfin : ∀ b, (range (f b)).Finite) (hfin' : (range c).Finite)
    (hshape : ∀ x b q, (x,b,q) ∈ (A.graphFamily.permuteVF σ).verticalCarrier ↔
      (b 0,q) ∈ D ∧ L₁ q (rv O (x - f b q)))
    (hstable : ∀ q, CentersFiber O D q (c q)) :
    ∃ (C : StandardContraction .pseudo A.graphFamily σ) (T : A.TwoCellTerminal C),
      ∀ a, a ∈ C.terminalObject.carrier ↔
        (∃ x, (x,T.old a) ∈ D ∧ rv O (x - c (T.old a)) = T.labels a (σ 1)) ∧
          L₁ (T.old a) (T.labels a (σ 0)) := by
  obtain ⟨C, T, hm, _⟩ :=
    exists_pseudo_terminal_of_oldTags head A σ D L₁ f c hf hc hfin hfin' hshape hstable
  exact ⟨C, T, hm⟩

/-- Restrict the form graph to the tags whose plane fiber is not a product. -/
abbrev nonproductFamily (A : ContractionPair S 2 m 0) : Fam 2 0 :=
  A.graphFamily.restrictTags A.graphFamily.productFibersᶜ A.graphFamily.productFibers_definable.compl

theorem nonproduct_pairFiber (A : ContractionPair S 2 m 0) (q : A.graphFamily.tags → RV0 O)
    (hq : q ∉ A.graphFamily.productFibers) :
    A.nonproductFamily.pairFiber q = A.graphFamily.pairFiber q := by
  ext p
  change (_ ∧ q ∈ A.graphFamily.productFibersᶜ) ↔ _
  exact and_iff_left hq

theorem nonproduct_factorProjection (A : ContractionPair S 2 m 0)
    (q : A.graphFamily.tags → RV0 O) (hq : q ∉ A.graphFamily.productFibers) (i : Fin 2) (x : K) :
    (x,q) ∈ A.nonproductFamily.factorProjection i ↔ (x,q) ∈ A.graphFamily.factorProjection i := by
  change (∃ b, ((b,q) ∈ A.graphFamily.carrier ∧ q ∈ A.graphFamily.productFibersᶜ) ∧ b i = x) ↔ _
  exact exists_congr fun b => and_congr_left' (and_iff_left hq)

theorem nonproduct_not_product (A : ContractionPair S 2 m 0)
    (q : A.graphFamily.tags → RV0 O) (hq : q ∉ A.graphFamily.productFibers) :
    q ∉ A.nonproductFamily.productFibers := by
  intro h
  apply hq
  intro b h₀ h₁
  exact (h b ((A.nonproduct_factorProjection q hq 0 _).mpr h₀)
    ((A.nonproduct_factorProjection q hq 1 _).mpr h₁)).1

@[expose] def translatedProjection (A : ContractionPair S 2 m 0) (i : Fin 2)
    (c : (A.graphFamily.tags → RV0 O) → K) (q : A.graphFamily.tags → RV0 O) (v : RV0 O) : Prop :=
  ∃ x, (x,q) ∈ A.graphFamily.factorProjection i ∧ rv O (x - c q) = v

open Classical in
/-- The terminal membership descriptions for two orders using the same
projection centers, including the two opposite paradigms on nonproduct tags. -/
structure PositionedTerminals (A : ContractionPair S 2 m 0) {G : TwoCellFamily A.nonproductFamily}
    (B : TwoCellCenterData G) where
  first : StandardContraction kind A.graphFamily order21
  second : StandardContraction kind A.graphFamily order12
  src : A.TwoCellTerminal first
  dst : A.TwoCellTerminal second
  centerD : (A.graphFamily.tags → RV0 O) → K
  centerE : (A.graphFamily.tags → RV0 O) → K
  centerD_nonproduct : ∀ q ∉ A.graphFamily.productFibers, centerD q = B.centerD q
  centerE_nonproduct : ∀ q ∉ A.graphFamily.productFibers, centerE q = B.centerE q
  mem_src : ∀ t, t ∈ first.terminalObject.carrier ↔
    A.translatedProjection 0 centerD (src.old t) (src.labels t 0) ∧
      if src.old t ∈ A.graphFamily.productFibers then
        A.translatedProjection 1 centerE (src.old t) (src.labels t 1)
      else src.labels t 1 = G.paradigm (src.old t)
  mem_dst : ∀ t, t ∈ second.terminalObject.carrier ↔
    A.translatedProjection 1 centerE (dst.old t) (dst.labels t 1) ∧
      if dst.old t ∈ A.graphFamily.productFibers then
        A.translatedProjection 0 centerD (dst.old t) (dst.labels t 0)
      else dst.labels t 0 = B.opposite (dst.old t)

namespace PositionedTerminals

variable {A : ContractionPair S 2 m 0} {G : TwoCellFamily A.nonproductFamily}
    {B : TwoCellCenterData G} (T : A.PositionedTerminals (kind := kind) B)

/-- Both terminal forms can be read as the same function of the retained tags. -/
abbrev ReadsForms (w : (A.graphFamily.tags → RV0 O) → RV0 O) : Prop :=
  (∀ x : (A.measured T.first).carrier, (A.measured T.first).form x = w (T.src.old x.val)) ∧
  (∀ x : (A.measured T.second).carrier, (A.measured T.second).form x = w (T.dst.old x.val))

theorem readsForms_of_const {w : RV0 O} (hw : ∀ p ∈ A.carrier, A.form p = w) :
    T.ReadsForms (fun _ => w) :=
  ⟨measured_form_of_const A hw T.first, measured_form_of_const A hw T.second⟩

end PositionedTerminals

theorem exists_positioned_pseudo_terminals_of_oldTags
    (head : HeadPreparationHypotheses (L := L) O hO.out P S) (A : ContractionPair S 2 m 0)
    {G : TwoCellFamily A.nonproductFamily} (B : TwoCellCenterData G)
    {ε : K} (hε : ε ≠ 0) (small : O.valuation ε < 1)
    (c₀ c₁ : (A.graphFamily.tags → RV0 O) → K)
    (hc₀ : DefinableRelation M₀ S.carrier (fun
      (a : SortedAssignment (CanonicalSort O) (RVVariables A.graphFamily.tags))
      (b : fieldAssignment 1 (CanonicalSort O)) => c₀ (a .rv) = b .vf 0))
    (hc₁ : DefinableRelation M₀ S.carrier (fun
      (a : SortedAssignment (CanonicalSort O) (RVVariables A.graphFamily.tags))
      (b : fieldAssignment 1 (CanonicalSort O)) => c₁ (a .rv) = b .vf 0))
    (h₀ : ∀ q ∈ A.graphFamily.productFibers, CentersFiber O (A.graphFamily.factorProjection 0) q (c₀ q))
    (h₁ : ∀ q ∈ A.graphFamily.productFibers, CentersFiber O (A.graphFamily.factorProjection 1) q (c₁ q)) :
    ∃ T : A.PositionedTerminals (kind := .pseudo) B,
      T.ReadsForms (fun q => q (Fin.last m)) := by
  classical
  let X := A.graphFamily
  let prod := X.productFibers
  let d (q : X.tags → RV0 O) := if q ∈ prod then c₀ q else B.centerD q
  let e (q : X.tags → RV0 O) := if q ∈ prod then c₁ q else B.centerE q
  have hd : ∀ q ∉ prod, d q = B.centerD q := fun _ hq => ite_eq_right hq
  have he : ∀ q ∉ prod, e q = B.centerE q := fun _ hq => ite_eq_right hq
  have defd : DefinableRelation M₀ S.carrier (fun
      (a : SortedAssignment (CanonicalSort O) (RVVariables X.tags))
      (b : fieldAssignment 1 (CanonicalSort O)) => d (a .rv) = b .vf 0) :=
    DefinableRelation.cases_graph X.productFibers_definable (fun a => d (a .rv))
      (fun a => c₀ (a .rv)) (fun a => B.centerD (a .rv)) hc₀ B.centerDDef
      (fun _ h => ite_eq_left h) (fun _ h => ite_eq_right h)
  have defe : DefinableRelation M₀ S.carrier (fun
      (a : SortedAssignment (CanonicalSort O) (RVVariables X.tags))
      (b : fieldAssignment 1 (CanonicalSort O)) => e (a .rv) = b .vf 0) :=
    DefinableRelation.cases_graph X.productFibers_definable (fun a => e (a .rv))
      (fun a => c₁ (a .rv)) (fun a => B.centerE (a .rv)) hc₁ B.centerEDef
      (fun _ h => ite_eq_left h) (fun _ h => ite_eq_right h)
  have stableD (q) : CentersFiber O (X.factorProjection 0) q (d q) := by
    by_cases hq : q ∈ prod
    · rw [show d q = c₀ q from ite_eq_left hq]
      exact h₀ q hq
    · intro x y h
      rw [← A.nonproduct_factorProjection q hq 0 x, ← A.nonproduct_factorProjection q hq 0 y]
      exact B.centersD q x y ((hd q hq) ▸ h)
  have stableE (q) : CentersFiber O (X.factorProjection 1) q (e q) := by
    by_cases hq : q ∈ prod
    · rw [show e q = c₁ q from ite_eq_left hq]
      exact h₁ q hq
    · intro x y h
      rw [← A.nonproduct_factorProjection q hq 1 x, ← A.nonproduct_factorProjection q hq 1 y]
      exact B.centersE q x y ((he q hq) ▸ h)
  let f (b : Fin 1 → K) (q : X.tags → RV0 O) :=
    if q ∈ prod then e q else G.position (b 0) q
  let g (b : Fin 1 → K) (q : X.tags → RV0 O) :=
    if q ∈ prod then d q else B.inverse (b 0) q
  let V := MixedVariables 1 X.tags
  let take : (s : TCsort) → RVVariables X.tags s → V s
    | .vf => PEmpty.elim
    | .rv => id
  have prodMixed : SortedDefinableOver M₀ S.carrier
      {a : SortedAssignment (CanonicalSort O) V | a .rv ∈ prod} :=
    X.productFibers_definable.pullback_relabel take
  have deff : DefinableRelation M₀ S.carrier (fun (a : SortedAssignment (CanonicalSort O) V)
      (b : fieldAssignment 1 (CanonicalSort O)) => f (a .vf) (a .rv) = b .vf 0) :=
    DefinableRelation.cases_graph prodMixed (fun a => f (a .vf) (a .rv))
      (fun a => e (a .rv)) (fun a => G.position (a .vf 0) (a .rv))
      (tag_function_mixed_graph e id defe) G.positionDef (fun _ h => ite_eq_left h) (fun _ h => ite_eq_right h)
  have defg : DefinableRelation M₀ S.carrier (fun (a : SortedAssignment (CanonicalSort O) V)
      (b : fieldAssignment 1 (CanonicalSort O)) => g (a .vf) (a .rv) = b .vf 0) :=
    DefinableRelation.cases_graph prodMixed (fun a => g (a .vf) (a .rv))
      (fun a => d (a .rv)) (fun a => B.inverse (a .vf 0) (a .rv))
      (tag_function_mixed_graph d id defd) B.inverseDef (fun _ h => ite_eq_left h) (fun _ h => ite_eq_right h)
  let Ly (q : X.tags → RV0 O) (v : RV0 O) :=
    if q ∈ prod then A.translatedProjection 1 e q v else v = G.paradigm q
  let Lx (q : X.tags → RV0 O) (v : RV0 O) :=
    if q ∈ prod then A.translatedProjection 0 d q v else v = B.opposite q
  have projected (i : Fin 2) (c : (X.tags → RV0 O) → K)
      (stable : ∀ q, CentersFiber O (X.factorProjection i) q (c q)) (x : K) (q : X.tags → RV0 O) :
      A.translatedProjection i c q (rv O (x - c q)) ↔ (x,q) ∈ X.factorProjection i :=
    ⟨fun ⟨y, hy, h⟩ => (stable q y x h).mp hy, fun h => ⟨x, h, rfl⟩⟩
  have left (x : K) (b : Fin 1 → K) (q : X.tags → RV0 O) :
      (x,b,q) ∈ (X.permuteVF order21).verticalCarrier ↔
        (b 0,q) ∈ X.factorProjection 0 ∧ Ly q (rv O (x - f b q)) := by
    change (x,b,q) ∈ (X.permuteVF (Equiv.swap 0 1)).verticalCarrier ↔ _
    rw [X.swapped_verticalCarrier_pairFiber]
    by_cases hq : q ∈ prod
    · rw [X.pairFiber_iff_product hq]
      exact and_congr_right fun _ => (projected 1 e stableE x q).symm.trans
        (by simp only [Ly, f, ite_eq_left hq])
    · rw [← A.nonproduct_pairFiber q hq, G.shapes q]
      change ((b 0,q) ∈ A.nonproductFamily.factorProjection 0 ∧
        rv O (x - G.position (b 0) q) = G.paradigm q) ↔ _
      simp only [Ly, f, ite_eq_right hq]
      exact and_congr (A.nonproduct_factorProjection q hq 0 (b 0)) Iff.rfl
  have right (x : K) (b : Fin 1 → K) (q : X.tags → RV0 O) :
      (x,b,q) ∈ (X.permuteVF order12).verticalCarrier ↔
        (b 0,q) ∈ X.factorProjection 1 ∧ Lx q (rv O (x - g b q)) := by
    change (x,b,q) ∈ X.verticalCarrier ↔ _
    rw [X.verticalCarrier_pairFiber]
    by_cases hq : q ∈ prod
    · rw [X.pairFiber_iff_product hq, and_comm]
      exact and_congr_right fun _ => (projected 0 d stableD x q).symm.trans
        (by simp only [Lx, g, ite_eq_left hq])
    · rw [← A.nonproduct_pairFiber q hq, B.reverse q (A.nonproduct_not_product q hq)]
      simp only [Lx, g, ite_eq_right hq]
      exact and_congr (A.nonproduct_factorProjection q hq 1 (b 0)) Iff.rfl
  let : Finite X.tags := X.finiteTags
  have finite (c : (X.tags → RV0 O) → K)
      (hc : DefinableRelation M₀ S.carrier (fun
        (a : SortedAssignment (CanonicalSort O) (RVVariables X.tags))
        (b : fieldAssignment 1 (CanonicalSort O)) => c (a .rv) = b .vf 0)) :
      (range c).Finite :=
    finite_tagged_center_range O hO.out P S head hε small (n := 0) (fun _ => c)
      (tag_function_mixed_graph c id hc) Fin.elim0
  obtain ⟨C, U, hC, holdC⟩ := exists_pseudo_terminal_of_oldTags head A order21 (X.factorProjection 0) Ly f d
    deff defd (finite_tagged_center_range O hO.out P S head hε small f deff) (finite d defd) left stableD
  obtain ⟨D, V, hD, holdD⟩ := exists_pseudo_terminal_of_oldTags head A order12 (X.factorProjection 1) Lx g e
    defg defe (finite_tagged_center_range O hO.out P S head hε small g defg) (finite e defe) right stableE
  exact ⟨⟨C, D, U, V, d, e, hd, he, hC, hD⟩,
    measured_form_of_tags A C U.old (fun p _ => holdC p),
    measured_form_of_tags A D V.old (fun p _ => holdD p)⟩

theorem exists_positioned_pseudo_terminals
    (head : HeadPreparationHypotheses (L := L) O hO.out P S) (A : ContractionPair S 2 m 0)
    {G : TwoCellFamily A.nonproductFamily} (B : TwoCellCenterData G)
    {ε : K} (hε : ε ≠ 0) (small : O.valuation ε < 1)
    (c₀ c₁ : (A.graphFamily.tags → RV0 O) → K)
    (hc₀ : DefinableRelation M₀ S.carrier (fun
      (a : SortedAssignment (CanonicalSort O) (RVVariables A.graphFamily.tags))
      (b : fieldAssignment 1 (CanonicalSort O)) => c₀ (a .rv) = b .vf 0))
    (hc₁ : DefinableRelation M₀ S.carrier (fun
      (a : SortedAssignment (CanonicalSort O) (RVVariables A.graphFamily.tags))
      (b : fieldAssignment 1 (CanonicalSort O)) => c₁ (a .rv) = b .vf 0))
    (h₀ : ∀ q ∈ A.graphFamily.productFibers, CentersFiber O (A.graphFamily.factorProjection 0) q (c₀ q))
    (h₁ : ∀ q ∈ A.graphFamily.productFibers, CentersFiber O (A.graphFamily.factorProjection 1) q (c₁ q)) :
    Nonempty (A.PositionedTerminals (kind := .pseudo) B) := by
  obtain ⟨T, _⟩ := exists_positioned_pseudo_terminals_of_oldTags head A B hε small
    c₀ c₁ hc₀ hc₁ h₀ h₁
  exact ⟨T⟩

/-! ## Definable matching of terminal labels -/

namespace PositionedTerminals

variable {A : ContractionPair S 2 m 0} {G : TwoCellFamily A.nonproductFamily}
  {B : TwoCellCenterData G} (T : A.PositionedTerminals (kind := kind) B)

@[expose] def matchLabels (s : Fin T.first.arity → RV0 O) (t : Fin T.second.arity → RV0 O) : Prop :=
  let q := T.src.old s
  q = T.dst.old t ∧
    (q ∈ A.graphFamily.productFibers ∧ T.src.labels s = T.dst.labels t ∨
      q ∉ A.graphFamily.productFibers ∧ ∃ x, (x,q) ∈ A.nonproductFamily.factorProjection 0 ∧
        rv O (G.position x q - B.centerE q) = T.dst.labels t 1 ∧
        rv O (x - B.centerD q) = T.src.labels s 0)

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem labels_ext {u v : Fin 2 → RV0 O} (h₀ : u 0 = v 0) (h₁ : u 1 = v 1) : u = v :=
  funext fun i => Fin.cases h₀ (fun j => by rw [Fin.eq_zero j]; exact h₁) i

private theorem mem_src_product {s : Fin T.first.arity → RV0 O} (h : T.src.old s ∈ A.graphFamily.productFibers) :
    s ∈ T.first.terminalObject.carrier ↔
      A.translatedProjection 0 T.centerD (T.src.old s) (T.src.labels s 0) ∧
      A.translatedProjection 1 T.centerE (T.src.old s) (T.src.labels s 1) := by
  classical
  have hm := T.mem_src s
  simp only [ite_eq_left h] at hm
  exact hm

private theorem mem_dst_product {t : Fin T.second.arity → RV0 O} (h : T.dst.old t ∈ A.graphFamily.productFibers) :
    t ∈ T.second.terminalObject.carrier ↔
      A.translatedProjection 0 T.centerD (T.dst.old t) (T.dst.labels t 0) ∧
      A.translatedProjection 1 T.centerE (T.dst.old t) (T.dst.labels t 1) := by
  classical
  have hm := T.mem_dst t
  simp only [ite_eq_left h] at hm
  exact hm.trans and_comm

theorem mem_src_nonproduct {s : Fin T.first.arity → RV0 O} (h : T.src.old s ∉ A.graphFamily.productFibers) :
    s ∈ T.first.terminalObject.carrier ↔
      (∃ x, (x,T.src.old s) ∈ A.nonproductFamily.factorProjection 0 ∧
        rv O (x - B.centerD (T.src.old s)) = T.src.labels s 0) ∧
      T.src.labels s 1 = G.paradigm (T.src.old s) := by
  classical
  have hm := T.mem_src s
  simp only [ite_eq_right h, translatedProjection, T.centerD_nonproduct _ h] at hm
  exact hm.trans (and_congr_left' (exists_congr fun x =>
    and_congr_left' (A.nonproduct_factorProjection _ h 0 x).symm))

theorem mem_dst_nonproduct {t : Fin T.second.arity → RV0 O} (h : T.dst.old t ∉ A.graphFamily.productFibers) :
    t ∈ T.second.terminalObject.carrier ↔
      (∃ y, (y,T.dst.old t) ∈ A.nonproductFamily.factorProjection 1 ∧
        rv O (y - B.centerE (T.dst.old t)) = T.dst.labels t 1) ∧
      T.dst.labels t 0 = B.opposite (T.dst.old t) := by
  classical
  have hm := T.mem_dst t
  simp only [ite_eq_right h, translatedProjection, T.centerE_nonproduct _ h] at hm
  exact hm.trans (and_congr_left' (exists_congr fun x =>
    and_congr_left' (A.nonproduct_factorProjection _ h 1 x).symm))

private theorem matches_forward (s : (A.measured T.first).carrier) :
    ∃ t : (A.measured T.second).carrier, T.matchLabels s.val t.val := by
  let q := T.src.old s.val
  let u := T.src.labels s.val
  have hs := (T.src.mem_measured _).mp s.property
  by_cases hq : q ∈ A.graphFamily.productFibers
  · let t := T.dst.pack u q
    have ht : T.dst.old t = q := T.dst.old_pack _ _
    have ht' : T.dst.labels t = u := T.dst.labels_pack _ _
    refine ⟨⟨t, (T.dst.mem_measured _).mpr ⟨?_, ht' ▸ hs.2⟩⟩, ht.symm, Or.inl ⟨hq, ht'.symm⟩⟩
    apply (T.mem_dst_product (ht.symm ▸ hq)).mpr
    rw [ht, ht']
    exact (T.mem_src_product hq).mp hs.1
  · obtain ⟨⟨x, hx, he⟩, hp⟩ := (T.mem_src_nonproduct hq).mp hs.1
    have hn := A.nonproduct_not_product q hq
    let y := G.position x q
    let v : Fin 2 → RV0 O := ![B.opposite q, rv O (y - B.centerE q)]
    let t := T.dst.pack v q
    have ht : T.dst.old t = q := T.dst.old_pack _ _
    have ht' : T.dst.labels t = v := T.dst.labels_pack _ _
    have nz : ∀ i, v i ≠ 0 := by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact fun h => hs.2 1 (hp.trans ((B.opposite_zero q).mp h))
      · rw [Fin.eq_zero j]
        exact fun h => hs.2 0 (he.symm.trans ((B.compatibleZero q hn x hx).mp h))
    refine ⟨⟨t, (T.dst.mem_measured _).mpr ⟨?_, ht' ▸ nz⟩⟩, ht.symm, Or.inr ⟨hq, x, hx, ?_, he⟩⟩
    · apply (T.mem_dst_nonproduct (ht.symm ▸ hq)).mpr
      rw [ht, ht']
      exact ⟨⟨y, B.maps q hn x hx, rfl⟩, rfl⟩
    · rw [ht']
      rfl

private theorem matches_backward (t : (A.measured T.second).carrier) :
    ∃ s : (A.measured T.first).carrier, T.matchLabels s.val t.val := by
  let q := T.dst.old t.val
  let v := T.dst.labels t.val
  have ht := (T.dst.mem_measured _).mp t.property
  by_cases hq : q ∈ A.graphFamily.productFibers
  · let s := T.src.pack v q
    have hs : T.src.old s = q := T.src.old_pack _ _
    have hs' : T.src.labels s = v := T.src.labels_pack _ _
    refine ⟨⟨s, (T.src.mem_measured _).mpr ⟨?_, hs' ▸ ht.2⟩⟩, hs, Or.inl ⟨hs.symm ▸ hq, hs'⟩⟩
    apply (T.mem_src_product (hs.symm ▸ hq)).mpr
    rw [hs, hs']
    exact (T.mem_dst_product hq).mp ht.1
  · obtain ⟨⟨y, hy, he⟩, hp⟩ := (T.mem_dst_nonproduct hq).mp ht.1
    have hn := A.nonproduct_not_product q hq
    let x := B.inverse y q
    obtain ⟨hx, hf⟩ := B.onto q hn y hy
    let u : Fin 2 → RV0 O := ![rv O (x - B.centerD q), G.paradigm q]
    let s := T.src.pack u q
    have hs : T.src.old s = q := T.src.old_pack _ _
    have hs' : T.src.labels s = u := T.src.labels_pack _ _
    have nz : ∀ i, u i ≠ 0 := by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · intro h
        have hh := (B.compatibleZero q hn x hx).mpr h
        rw [show G.position x q = y from hf, he] at hh
        exact ht.2 1 hh
      · rw [Fin.eq_zero j]
        exact fun h => ht.2 0 (hp.trans ((B.opposite_zero q).mpr h))
    refine ⟨⟨s, (T.src.mem_measured _).mpr ⟨?_, hs' ▸ nz⟩⟩, hs, Or.inr ⟨hs.symm ▸ hq, x, ?_⟩⟩
    · apply (T.mem_src_nonproduct (hs.symm ▸ hq)).mpr
      rw [hs, hs']
      exact ⟨⟨x, hx, rfl⟩, rfl⟩
    · change (x,T.src.old s) ∈ A.nonproductFamily.factorProjection 0 ∧
        rv O (G.position x (T.src.old s) - B.centerE (T.src.old s)) = T.dst.labels t.val 1 ∧
        rv O (x - B.centerD (T.src.old s)) = T.src.labels s 0
      refine ⟨hs.symm ▸ hx, ?_, ?_⟩
      · rw [hs, show G.position x q = y from hf]
        exact he
      · rw [hs, hs']
        rfl

private theorem matches_forward_unique {s : (A.measured T.first).carrier}
    {t t' : (A.measured T.second).carrier} (h : T.matchLabels s.val t.val)
    (h' : T.matchLabels s.val t'.val) : t = t' := by
  obtain ⟨ho, h⟩ := h
  obtain ⟨ho', h'⟩ := h'
  apply Subtype.ext
  refine T.dst.ext_of_labels_of_old ?_ (ho.symm.trans ho')
  rcases h with ⟨hq, e⟩ | ⟨hq, x, hx, f, g⟩
  · rcases h' with ⟨_, e'⟩ | ⟨hn, _⟩
    · exact e.symm.trans e'
    · exact (hn hq).elim
  · rcases h' with ⟨hp, _⟩ | ⟨_, x', hx', f', g'⟩
    · exact (hq hp).elim
    · have ht := (T.mem_dst_nonproduct (ho ▸ hq)).mp ((T.dst.mem_measured _).mp t.property).1
      have ht' := (T.mem_dst_nonproduct (ho' ▸ hq)).mp ((T.dst.mem_measured _).mp t'.property).1
      refine labels_ext (ht.2.trans ((congrArg B.opposite (ho.symm.trans ho')).trans ht'.2.symm)) ?_
      exact f.symm.trans (((B.compatible _ (A.nonproduct_not_product _ hq) x x' hx hx').mpr
        (g.trans g'.symm)).trans f')

private theorem matches_backward_unique {t : (A.measured T.second).carrier}
    {s s' : (A.measured T.first).carrier} (h : T.matchLabels s.val t.val)
    (h' : T.matchLabels s'.val t.val) : s = s' := by
  obtain ⟨ho, h⟩ := h
  obtain ⟨ho', h'⟩ := h'
  have e := ho.trans ho'.symm
  apply Subtype.ext
  refine T.src.ext_of_labels_of_old ?_ e
  rcases h with ⟨hq, h⟩ | ⟨hq, x, hx, f, g⟩
  · rcases h' with ⟨_, h'⟩ | ⟨hn, _⟩
    · exact h.trans h'.symm
    · exact (hn (e ▸ hq)).elim
  · rcases h' with ⟨hp, _⟩ | ⟨hq', x', hx', f', g'⟩
    · exact (hq (e.symm ▸ hp)).elim
    · have hs := (T.mem_src_nonproduct hq).mp ((T.src.mem_measured _).mp s.property).1
      have hs' := (T.mem_src_nonproduct hq').mp ((T.src.mem_measured _).mp s'.property).1
      rw [← e] at hx' f' g'
      refine labels_ext ?_ (hs.2.trans ((congrArg G.paradigm e).trans hs'.2.symm))
      exact g.symm.trans (((B.compatible _ (A.nonproduct_not_product _ hq) x x' hx hx').mp
        (f.trans f'.symm)).trans g')

theorem exists_matching_equiv :
    ∃ e : (A.measured T.first).carrier ≃ (A.measured T.second).carrier,
      ∀ s, T.matchLabels s.val (e s).val := by
  classical
  choose f hf using T.matches_forward
  refine ⟨Equiv.ofBijective f ⟨fun x y h => ?_, fun y => ?_⟩, hf⟩
  · exact T.matches_backward_unique (hf x) (h ▸ hf y)
  · obtain ⟨x, hx⟩ := T.matches_backward y
    exact ⟨x, T.matches_forward_unique (hf x) hx⟩

theorem matchLabels_definable (head : HeadPreparationHypotheses (L := L) O hO.out P S) :
    SortedDefinableOver M₀ S.carrier {w : SortedAssignment (CanonicalSort O)
      (RVVariables (Fin T.first.arity ⊕ Fin T.second.arity)) |
      T.matchLabels (w .rv ∘ Sum.inl) (w .rv ∘ Sum.inr)} := by
  let W := RVVariables (Fin T.first.arity ⊕ Fin T.second.arity)
  let Z := CanonicalSort O
  let leftOld : A.graphFamily.tags → W .rv := Sum.inl ∘ T.src.index.symm ∘ Sum.inr
  let rightOld : A.graphFamily.tags → W .rv := Sum.inr ∘ T.dst.index.symm ∘ Sum.inr
  let leftLabel : Fin 2 → W .rv := Sum.inl ∘ T.src.index.symm ∘ Sum.inl
  let rightLabel : Fin 2 → W .rv := Sum.inr ∘ T.dst.index.symm ∘ Sum.inl
  have defs {J : Type} [Finite J] (f g : J → W .rv) :
      SortedDefinableOver M₀ S.carrier {a : SortedAssignment Z W | a .rv ∘ f = a .rv ∘ g} := by
    convert SortedDefinableOver.iInter (fun i : J => SortedDefinableOver.coordinate_eq
      (M := M₀) (A := S.carrier) (Var := W) .rv (f i) (g i)) using 1
    ext a
    exact ⟨fun h => Set.mem_iInter.mpr (congrFun h), fun h => funext (Set.mem_iInter.mp h)⟩
  let : Finite A.graphFamily.tags := A.graphFamily.finiteTags
  have hProd : SortedDefinableOver M₀ S.carrier {w : SortedAssignment Z W |
      w .rv ∘ leftOld ∈ A.graphFamily.productFibers} :=
    isRVSet_precomp leftOld A.graphFamily.productFibers_definable
  let ren : (s : TCsort) → RVVariables (A.nonproductFamily.tags ⊕ Fin 2) s → W s
    | .vf => id
    | .rv => Sum.elim leftOld (Fin.cases (rightLabel 1) (fun _ => leftLabel 0))
  have hCorr := (B.correspondence_definable S head.fieldTerms head.minusOne
    head.minusOne_realizes head.fieldTerms_realize).pullback_relabel ren
  exact (defs leftOld rightOld).inter
    ((hProd.inter (defs leftLabel rightLabel)).union (hProd.compl.inter hCorr))

/-- The matching equivalence preserves the retained tags, preserves both labels on
product tags, and follows the positioning function on the other tags. -/
theorem exists_definable_matching_equiv (head : HeadPreparationHypotheses (L := L) O hO.out P S) :
    ∃ e : (A.measured T.first).carrier ≃ (A.measured T.second).carrier,
      SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) (fun x => (e x).val)) ∧
      ∀ s, T.matchLabels s.val (e s).val := by
  obtain ⟨e, he⟩ := T.exists_matching_equiv
  refine ⟨e, ?_, he⟩
  let U := A.measured T.first
  let V := A.measured T.second
  have hU := isRVSet_precomp (Sum.inl : Fin U.arity → Fin U.arity ⊕ Fin V.arity) U.definable
  have hV := isRVSet_precomp (Sum.inr : Fin V.arity → Fin U.arity ⊕ Fin V.arity) V.definable
  convert (hU.inter hV).inter (T.matchLabels_definable head) using 1
  ext w
  symm
  change (w .rv ∘ Sum.inl ∈ U.carrier ∧ w .rv ∘ Sum.inr ∈ V.carrier) ∧
    T.matchLabels (w .rv ∘ Sum.inl) (w .rv ∘ Sum.inr) ↔
    ∃ x : U.carrier, x.val = w .rv ∘ Sum.inl ∧ (e x).val = w .rv ∘ Sum.inr
  constructor
  · rintro ⟨⟨hs, ht⟩, h⟩
    let x : U.carrier := ⟨w .rv ∘ Sum.inl, hs⟩
    let y : V.carrier := ⟨w .rv ∘ Sum.inr, ht⟩
    exact ⟨x, rfl, congrArg Subtype.val (T.matches_forward_unique (he x) (show T.matchLabels x.val y.val from h))⟩
  · rintro ⟨x, hx, hy⟩
    exact ⟨⟨hx ▸ x.property, hy ▸ (e x).property⟩, hx ▸ hy ▸ he x⟩

end PositionedTerminals
end ContractionPair
end IntegrationTCVF.Section5
