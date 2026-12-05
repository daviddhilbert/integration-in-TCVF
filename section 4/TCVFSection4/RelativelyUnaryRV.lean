module

public import TCVFSection3.DoublyBoundedRV
public import TCVFSection3.RVDimension
import Section4.ValuePullback
import Section3.PiecewiseOrderCalculus
import Section5.StandardHeadDegree
import Section4.RVParameterSlices
import all Section2.WeakOminimal

/-! Factoring bijections by changing one RV label coordinate at a time. -/

public section

noncomputable section

namespace IntegrationTCVF.Section4

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5
  IntegrationTCVF.Section3 FirstOrder FirstOrder.Language Set Filter Topology

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "RV" => RV0 O

open scoped IntegrationTCVF.Section3

/-- Definable bijections that factor through objects satisfying `Q` by changing one label
coordinate at each step. A step can also keep all coordinates fixed. -/
inductive RVLabelChain {S : SortedSubstructure M₀} {k : ℕ} (Q : RVObject M₀ S k → Prop) :
    {U V : RVObject M₀ S k} → (U.carrier ≃ V.carrier) → Prop
  | step {U V : RVObject M₀ S k} (hU : Q U) (hV : Q V) (e : U.carrier ≃ V.carrier)
      (he : SortedDefinableOver M₀ S.carrier
        (rvGraph (X := CanonicalSort O) fun x => (e x).val))
      (hu : (∃ i : Fin k, ∀ x j, j ≠ i → V.label (e x) j = U.label x j) ∨
        ∀ x, V.label (e x) = U.label x) : RVLabelChain Q (U := U) (V := V) e
  | comp {U V W : RVObject M₀ S k} {e : U.carrier ≃ V.carrier}
      {f : V.carrier ≃ W.carrier} :
      RVLabelChain Q (U := U) (V := V) e →
      RVLabelChain Q (U := V) (V := W) f → RVLabelChain Q (U := U) (V := W) (e.trans f)

/-- A finite-to-one definable label on a fixed carrier, with a bound when required. -/
private structure RVLabelData {S : SortedSubstructure M₀} {m : ℕ}
    (D : Set (Fin m → RV0 O)) (k : ℕ) (bounded : Prop) where
  label : D → Fin k → RV0 O
  graph : SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) label)
  nonzero : ∀ x j, label x j ≠ 0
  finiteFibers : ∀ y, (label ⁻¹' {y}).Finite
  bound : bounded → ∃ γ : Additive O.ValueGroupˣ, ∀ x j,
    |Additive.ofMul (signedLabel O hO.out (label x j)).2| ≤ γ

private def RVLabelData.toObject {S : SortedSubstructure M₀} {m k : ℕ}
    {D : Set (Fin m → RV0 O)} {bounded : Prop}
    (A : RVLabelData (S := S) D k bounded) (hD : isRVSet M₀ S D) : RVObject M₀ S k :=
  ⟨m, D, hD, A.label, A.graph, A.nonzero, A.finiteFibers⟩

private theorem RVLabelData.ext {S : SortedSubstructure M₀} {m k : ℕ}
    {D : Set (Fin m → RV0 O)} {bounded : Prop}
    {A B : RVLabelData (S := S) D k bounded} (h : A.label = B.label) : A = B := by
  cases A
  cases B
  cases h
  rfl

private theorem RVLabelData.graphSet {S : SortedSubstructure M₀} {m k : ℕ}
    {D : Set (Fin m → RV0 O)} {bounded : Prop}
    (A : RVLabelData (S := S) D k bounded) :
    isRVSet M₀ S {t : Fin m ⊕ Fin k → RV0 O |
      ∃ x : D, x.val = t ∘ Sum.inl ∧ A.label x = t ∘ Sum.inr} :=
  A.graph

private def RVLabelData.restrict {S : SortedSubstructure M₀} {m k : ℕ}
    {D C : Set (Fin m → RV0 O)} {bounded : Prop} (A : RVLabelData (S := S) D k bounded)
    (hCD : C ⊆ D) (hC : isRVSet M₀ S C) : RVLabelData (S := S) C k bounded where
  label x := A.label ⟨x.val, hCD x.property⟩
  graph := rvGraph_restrict hCD A.label A.graph hC
  nonzero x := A.nonzero ⟨x.val, hCD x.property⟩
  finiteFibers y := (A.finiteFibers y).preimage
    (f := fun x : C => (⟨x.val, hCD x.property⟩ : D))
    (fun _ _ _ _ e => Subtype.ext (congrArg (fun z : D => z.val) e))
  bound h := by
    obtain ⟨γ, hγ⟩ := A.bound h
    exact ⟨γ, fun x => hγ ⟨x.val, hCD x.property⟩⟩

/-- Relabelings on a fixed carrier, changing one coordinate at each step. -/
private inductive RVLabelPath {S : SortedSubstructure M₀} {m k : ℕ}
    {D : Set (Fin m → RV0 O)} {bounded : Prop} :
    RVLabelData (S := S) D k bounded → RVLabelData (S := S) D k bounded → Prop
  | step {A B} (i : Fin k) (same : ∀ x j, j ≠ i → B.label x j = A.label x j) :
      RVLabelPath A B
  | refl (A) : RVLabelPath A A
  | trans {A B C} : RVLabelPath A B → RVLabelPath B C → RVLabelPath A C

private theorem RVLabelPath.symm {S : SortedSubstructure M₀} {m k : ℕ}
    {D : Set (Fin m → RV0 O)} {bounded : Prop}
    {A B : RVLabelData (S := S) D k bounded} (h : RVLabelPath A B) : RVLabelPath B A := by
  induction h with
  | step i h => exact .step i fun x j hj => (h x j hj).symm
  | refl A => exact .refl A
  | trans _ _ h₁ h₂ => exact .trans h₂ h₁

private theorem RVLabelPath.toChain {S : SortedSubstructure M₀} {m k : ℕ}
    {D : Set (Fin m → RV0 O)} {bounded : Prop}
    {A B : RVLabelData (S := S) D k bounded} (h : RVLabelPath A B)
    (hD : isRVSet M₀ S D) (Q : RVObject M₀ S k → Prop)
    (hq : ∀ C : RVLabelData (S := S) D k bounded, Q (C.toObject hD)) :
    RVLabelChain Q (U := A.toObject hD) (V := B.toObject hD) (Equiv.refl D) := by
  induction h with
  | step i h => exact .step (hq _) (hq _) _ (definable_identity_label M₀ S hD) (.inl ⟨i, h⟩)
  | refl A => exact .step (hq _) (hq _) _ (definable_identity_label M₀ S hD) (.inr fun _ => rfl)
  | trans _ _ h₁ h₂ => exact .comp h₁ h₂

/-- Composing a label with a definable tuple map gives a definable graph. -/
private theorem RVLabelData.graph_comp {S : SortedSubstructure M₀} {m k : ℕ}
    {D : Set (Fin m → RV0 O)} {bounded : Prop}
    (A : RVLabelData (S := S) D k bounded) (g : (Fin k → RV0 O) → (Fin k → RV0 O))
    (hg : isRVSet M₀ S {w | g (w ∘ Sum.inl) = w ∘ Sum.inr}) :
    SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) (g ∘ A.label)) := by
  let T : Set (Fin k → RV0 O) := univ
  let f (x : D) : T := ⟨A.label x, mem_univ _⟩
  let g' (x : T) : T := ⟨g x.val, mem_univ _⟩
  have hgraph : SortedDefinableOver M₀ S.carrier (rvGraph fun x : T => (g' x).val) := by
    change isRVSet M₀ S {w | ∃ x : T, x.val = w ∘ Sum.inl ∧ g x.val = w ∘ Sum.inr}
    convert hg using 1
    ext w
    exact ⟨fun ⟨x, hx, he⟩ => (congrArg g hx).symm.trans he,
      fun he => ⟨⟨_, mem_univ _⟩, rfl, he⟩⟩
  exact GeneralizedEuler.Section2.definable_rvGraph_comp (M := M₀) f g' A.graph hgraph

/-- Changing label coordinates by a permutation preserves the label data. -/
private def RVLabelData.perm {S : SortedSubstructure M₀} {m k : ℕ}
    {D : Set (Fin m → RV0 O)} {bounded : Prop}
    (A : RVLabelData (S := S) D k bounded) (σ : Equiv.Perm (Fin k)) :
    RVLabelData (S := S) D k bounded where
  label x := A.label x ∘ σ
  graph := by
    apply A.graph_comp (fun z => z ∘ σ)
    have h := isRVSet_iInter (fun j : Fin k =>
      isRVSet_eq (S := S) (Sum.inl (σ j)) (Sum.inr j : Fin k ⊕ Fin k))
    convert h using 1
    ext w
    simp only [mem_iInter, mem_ofPred_eq]
    exact ⟨fun e j => congrFun e j, fun e => funext e⟩
  nonzero x j := A.nonzero x (σ j)
  finiteFibers y := (A.finiteFibers (y ∘ σ.symm)).subset fun x hx => by
    change A.label x = y ∘ σ.symm
    funext j
    have he := congrFun (show A.label x ∘ σ = y from hx) (σ.symm j)
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using he
  bound hb := by
    obtain ⟨r, hr⟩ := A.bound hb
    exact ⟨r, fun x j => hr x (σ j)⟩

/-- Multiply one label coordinate by another coordinate. -/
private def RVLabelData.shear {S : SortedSubstructure M₀} {m k : ℕ}
    {D : Set (Fin m → RV0 O)} {bounded : Prop}
    (A : RVLabelData (S := S) D k bounded) (i j : Fin k) (hij : i ≠ j) :
    RVLabelData (S := S) D k bounded where
  label x := Function.update (A.label x) i (A.label x i * A.label x j)
  graph := by
    apply A.graph_comp (fun z => Function.update z i (z i * z j))
    have hm := isRVSet_mul (S := S) (Sum.inl i) (Sum.inl j) (Sum.inr i : Fin k ⊕ Fin k)
    have he := isRVSet_iInter (fun l : {l : Fin k // l ≠ i} =>
      isRVSet_eq (S := S) (Sum.inl l.val) (Sum.inr l.val : Fin k ⊕ Fin k))
    convert isRVSet_inter hm he using 1
    ext w
    simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]
    constructor
    · intro eq
      refine ⟨?_, fun l => ?_⟩
      · simpa only [Function.update_self, Function.comp_apply] using (congrFun eq i).symm
      · simpa only [Function.update_of_ne l.property, Function.comp_apply] using congrFun eq l.val
    · rintro ⟨hm, he⟩
      funext l
      by_cases h : l = i
      · subst l
        simpa only [Function.update_self, Function.comp_apply] using hm.symm
      · simpa only [Function.update_of_ne h, Function.comp_apply] using he ⟨l, h⟩
  nonzero x l := by
    by_cases h : l = i
    · subst l
      rw [Function.update_self]
      exact mul_ne_zero (A.nonzero x _) (A.nonzero x _)
    · rw [Function.update_of_ne h]
      exact A.nonzero x l
  finiteFibers y := (A.finiteFibers (Function.update y i (y i / y j))).subset fun x hx => by
    change Function.update (A.label x) i (A.label x i * A.label x j) = y at hx
    change A.label x = Function.update y i (y i / y j)
    have hj := congrFun hx j
    rw [Function.update_of_ne hij.symm] at hj
    funext l
    by_cases hl : l = i
    · subst l
      have hi := congrFun hx i
      rw [Function.update_self] at hi ⊢
      rw [← hi, ← hj, mul_comm (A.label x i) (A.label x j),
        rv_mul_div_cancel_left O (A.nonzero x j)]
    · rw [Function.update_of_ne hl]
      simpa only [Function.update_of_ne hl] using congrFun hx l
  bound hb := by
    obtain ⟨r, hr⟩ := A.bound hb
    refine ⟨max r 0 + max r 0, fun x l => ?_⟩
    change |labelValue O (Function.update (A.label x) i (A.label x i * A.label x j) l)| ≤ _
    by_cases h : l = i
    · subst l
      rw [Function.update_self, labelValue_mul (A.nonzero x i) (A.nonzero x j)]
      exact (abs_add_le _ _).trans
        (add_le_add ((hr x i).trans (le_max_left _ _)) ((hr x j).trans (le_max_left _ _)))
    · rw [Function.update_of_ne h]
      exact (hr x l).trans ((le_max_left _ _).trans (le_add_of_nonneg_right (le_max_right _ _)))

/-- A transposition is three changes in single coordinates with valid intermediate labels. -/
private theorem RVLabelData.swap_steps {S : SortedSubstructure M₀} {m k : ℕ}
    {D : Set (Fin m → RV0 O)} {bounded : Prop}
    (A : RVLabelData (S := S) D k bounded) (i j : Fin k) (hij : i ≠ j) :
    ∃ B C : RVLabelData (S := S) D k bounded,
      (∀ x l, l ≠ i → B.label x l = A.label x l) ∧
      (∀ x l, l ≠ j → C.label x l = B.label x l) ∧
      ∀ x l, l ≠ i → (A.perm (Equiv.swap i j)).label x l = C.label x l := by
  let B := A.shear i j hij
  let C := (A.perm (Equiv.swap i j)).shear i j hij
  refine ⟨B, C, fun x l h => Function.update_of_ne h _ _, ?_, fun x l h => ?_⟩
  · intro x l h
    change Function.update (A.label x ∘ Equiv.swap i j) i
      (A.label x (Equiv.swap i j i) * A.label x (Equiv.swap i j j)) l =
      Function.update (A.label x) i (A.label x i * A.label x j) l
    by_cases hl : l = i
    · subst l
      rw [Function.update_self, Function.update_self, Equiv.swap_apply_left,
        Equiv.swap_apply_right]
      exact mul_comm (G := RV0 O) _ _
    · rw [Function.update_of_ne hl, Function.update_of_ne hl, Function.comp_apply,
        Equiv.swap_apply_of_ne_of_ne hl h]
  · exact (Function.update_of_ne h _ _).symm

private def RVLabelData.replaceOn {S : SortedSubstructure M₀} {m k : ℕ}
    {D C : Set (Fin m → RV0 O)} {bounded : Prop}
    (A : RVLabelData (S := S) D k bounded) (B : RVLabelData (S := S) C k bounded)
    (hC : isRVSet M₀ S C) (hCD : C ⊆ D) : RVLabelData (S := S) D k bounded := by
  classical
  exact {
  label x := if h : x.val ∈ C then B.label ⟨x.val, h⟩ else A.label x
  graph := by
    classical
    have g : isRVSet M₀ S (({t | ∃ x : D,
        x.val = t ∘ Sum.inl ∧ A.label x = t ∘ Sum.inr} ∩ {t | t ∘ Sum.inl ∈ C}ᶜ) ∪
      {t | ∃ x : C, x.val = t ∘ Sum.inl ∧ B.label x = t ∘ Sum.inr}) :=
      (isRVSet_inter A.graphSet (isRVSet_compl (isRVSet_precomp Sum.inl hC))).union B.graphSet
    change isRVSet M₀ S {w | ∃ x : D, x.val = w ∘ Sum.inl ∧
      (if h : x.val ∈ C then B.label ⟨x.val, h⟩ else A.label x) = w ∘ Sum.inr}
    convert g using 1
    ext w
    simp only [mem_union, mem_inter_iff, mem_compl_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨x, hx, e⟩
      by_cases h : x.val ∈ C
      · exact .inr ⟨⟨x.val, h⟩, hx, by simpa only [dite_eq_left h] using e⟩
      · exact .inl ⟨⟨x, hx, by simpa only [dite_eq_right h] using e⟩, hx ▸ h⟩
    · rintro (⟨⟨x, hx, e⟩, h⟩ | ⟨x, hx, e⟩)
      · exact ⟨x, hx, by simpa only [dite_eq_right (fun hxC => h (hx ▸ hxC))] using e⟩
      · exact ⟨⟨x.val, hCD x.property⟩, hx,
          by simpa only [dite_eq_left x.property] using e⟩
  nonzero x j := by split <;> solve | exact B.nonzero _ _ | exact A.nonzero _ _
  finiteFibers y := by
    let extend : C → D := fun x => ⟨x.val, hCD x.property⟩
    refine ((A.finiteFibers y).union ((B.finiteFibers y).image extend)).subset ?_
    intro x hx
    change (if h : x.val ∈ C then B.label ⟨x.val, h⟩ else A.label x) = y at hx
    by_cases h : x.val ∈ C
    · exact .inr ⟨⟨x.val, h⟩,
        by simpa only [mem_preimage, mem_singleton_iff, dite_eq_left h] using hx, rfl⟩
    · exact .inl (by simpa only [mem_preimage, mem_singleton_iff, dite_eq_right h] using hx)
  bound hb := by
    obtain ⟨α, hα⟩ := A.bound hb
    obtain ⟨β, hβ⟩ := B.bound hb
    refine ⟨max α β, fun x j => ?_⟩
    split
    · exact (hβ _ _).trans (le_max_right _ _)
    · exact (hα _ _).trans (le_max_left _ _) }

private theorem RVLabelPath.replaceOn {S : SortedSubstructure M₀} {m k : ℕ}
    {D C : Set (Fin m → RV0 O)} {bounded : Prop}
    (A : RVLabelData (S := S) D k bounded) {B B' : RVLabelData (S := S) C k bounded}
    (h : RVLabelPath B B') (hC : isRVSet M₀ S C) (hCD : C ⊆ D) :
    RVLabelPath (A.replaceOn B hC hCD) (A.replaceOn B' hC hCD) := by
  induction h with
  | step i h =>
    refine .step i fun x j hj => ?_
    classical
    by_cases hx : x.val ∈ C
    · simpa only [RVLabelData.replaceOn, dite_eq_left hx] using h ⟨x.val, hx⟩ j hj
    · simp only [RVLabelData.replaceOn, dite_eq_right hx]
  | refl B => exact .refl _
  | trans _ _ h₁ h₂ => exact .trans h₁ h₂

private theorem RVLabelPath.of_partition {S : SortedSubstructure M₀} {m k : ℕ}
    {D : Set (Fin m → RV0 O)} {bounded : Prop}
    (A B : RVLabelData (S := S) D k bounded)
    {I : Type} [DecidableEq I] (C : I → Set (Fin m → RV0 O)) (T : Finset I)
    (hC : ∀ i, isRVSet M₀ S (C i)) (hCD : ∀ i, C i ⊆ D)
    (disj : Pairwise fun i j => Disjoint (C i) (C j))
    (h : ∀ i ∈ T, RVLabelPath (A.restrict (hCD i) (hC i)) (B.restrict (hCD i) (hC i)))
    (cover : ∀ x : D, ∃ i ∈ T, x.val ∈ C i) : RVLabelPath A B := by
  classical
  let process (W : Finset I) (x : D) : Prop := ∃ i ∈ W, x.val ∈ C i
  suffices main : ∀ W ⊆ T, ∃ G : RVLabelData (S := S) D k bounded,
      RVLabelPath A G ∧ ∀ x, G.label x = if process W x then B.label x else A.label x by
    obtain ⟨G, hG, e⟩ := main T Subset.rfl
    have eq : G = B := RVLabelData.ext (funext fun x => by simpa [process, cover x] using e x)
    exact eq ▸ hG
  intro W
  induction W using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨A, .refl _, fun x => by simp [process]⟩
  | @insert i W hi ih =>
    intro sub
    obtain ⟨G, hG, e⟩ := ih ((Finset.subset_insert _ _).trans sub)
    have outside (x : D) (hx : x.val ∈ C i) : ¬ process W x := by
      rintro ⟨j, hj, hxj⟩
      exact Set.disjoint_left.mp (disj (fun eq : i = j => hi (eq.symm ▸ hj))) hx hxj
    have step := RVLabelPath.replaceOn G (h i (sub (Finset.mem_insert_self _ _))) (hC i) (hCD i)
    have same : G.replaceOn (A.restrict (hCD i) (hC i)) (hC i) (hCD i) = G := by
      apply RVLabelData.ext
      funext x
      by_cases hx : x.val ∈ C i
      · simpa only [RVLabelData.replaceOn, dite_eq_left hx, RVLabelData.restrict,
          ite_eq_right (outside x hx)] using (e x).symm
      · simp only [RVLabelData.replaceOn, dite_eq_right hx]
    rw [same] at step
    refine ⟨_, hG.trans step, fun x => ?_⟩
    change (if h : x.val ∈ C i then B.label x else G.label x) = _
    by_cases hx : x.val ∈ C i
    · have hmem : process (insert i W) x := ⟨i, Finset.mem_insert_self _ _, hx⟩
      rw [dite_eq_left hx, ite_eq_left hmem]
    · have he : process (insert i W) x ↔ process W x := by
        simp [process, Finset.mem_insert, or_and_right, exists_or, hx]
      rw [dite_eq_right hx, e, if_congr he rfl rfl]

/-- Quantification over a point and its two labels is definable. -/
private theorem RVLabelData.definable_exists {S : SortedSubstructure M₀} {m k : ℕ}
    {D : Set (Fin m → RV0 O)} {bounded : Prop}
    (A B : RVLabelData (S := S) D k bounded) {R : Type}
    (F : (R → RV0 O) → (Fin m → RV0 O) → (Fin k → RV0 O) → (Fin k → RV0 O) → Prop)
    (h : isRVSet M₀ S {w : R ⊕ (Fin m ⊕ (Fin k ⊕ Fin k)) → RV0 O |
      F (w ∘ Sum.inl) (w ∘ Sum.inr ∘ Sum.inl)
        (w ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl) (w ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr)}) :
    isRVSet M₀ S {w : R → RV0 O | ∃ x : D, F w x.val (A.label x) (B.label x)} := by
  let renA : Fin m ⊕ Fin k → R ⊕ (Fin m ⊕ (Fin k ⊕ Fin k)) :=
    Sum.elim (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inr ∘ Sum.inl)
  let renB : Fin m ⊕ Fin k → R ⊕ (Fin m ⊕ (Fin k ⊕ Fin k)) :=
    Sum.elim (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inr ∘ Sum.inr)
  have p := isRVSet_project (isRVSet_inter h
    (isRVSet_inter (isRVSet_precomp renA A.graphSet) (isRVSet_precomp renB B.graphSet)))
  convert p using 1
  ext w
  change (∃ x : D, F w x.val (A.label x) (B.label x)) ↔
    ∃ c : Fin m ⊕ (Fin k ⊕ Fin k) → RV0 O, F w (c ∘ Sum.inl) (c ∘ Sum.inr ∘ Sum.inl)
          (c ∘ Sum.inr ∘ Sum.inr) ∧
      (∃ x : D, x.val = c ∘ Sum.inl ∧ A.label x = c ∘ Sum.inr ∘ Sum.inl) ∧
      ∃ x : D, x.val = c ∘ Sum.inl ∧ B.label x = c ∘ Sum.inr ∘ Sum.inr
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨Sum.elim x.val (Sum.elim (A.label x) (B.label x)), hx,
      ⟨x, rfl, rfl⟩, ⟨x, rfl, rfl⟩⟩
  · rintro ⟨c, hc, ⟨x, hx, ha⟩, y, hy, hb⟩
    have e : y = x := Subtype.ext (hy.trans hx.symm)
    subst y
    exact ⟨x, by rw [← hx, ← ha, ← hb] at hc; exact hc⟩

private def RVLabelData.hybrid {S : SortedSubstructure M₀} {m k : ℕ}
    {D : Set (Fin m → RV0 O)} {bounded : Prop}
    (A B : RVLabelData (S := S) D k bounded) (i j : Fin k)
    (fin : ∀ y, {x : D | Function.update (A.label x) i (B.label x j) = y}.Finite) :
    RVLabelData (S := S) D k bounded where
  label x := Function.update (A.label x) i (B.label x j)
  graph := by
    change isRVSet M₀ S {w : Fin m ⊕ Fin k → RV0 O |
      ∃ x : D, x.val = w ∘ Sum.inl ∧
        Function.update (A.label x) i (B.label x j) = w ∘ Sum.inr}
    refine A.definable_exists B (fun w p a b => p = w ∘ Sum.inl ∧
      Function.update a i (b j) = w ∘ Sum.inr) ?_
    let R := Fin m ⊕ Fin k
    let W := R ⊕ (Fin m ⊕ (Fin k ⊕ Fin k))
    have hp := isRVSet_iInter fun l : Fin m =>
      isRVSet_eq (S := S) (.inr (.inl l)) (.inl (.inl l) : W)
    have hi := isRVSet_eq (S := S) (.inr (.inr (.inr j))) (.inl (.inr i) : W)
    have hl := isRVSet_iInter fun l : {l : Fin k // l ≠ i} =>
      isRVSet_eq (S := S) (.inr (.inr (.inl l.val))) (.inl (.inr l.val) : W)
    convert isRVSet_inter hp (isRVSet_inter hi hl) using 1
    ext w
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, Function.comp_apply]
    refine and_congr ⟨fun e l => congrFun e l, fun e => funext e⟩ ⟨?_, ?_⟩
    · intro e
      refine ⟨?_, fun l => ?_⟩
      · have eq := congrFun e i
        rw [Function.update_self] at eq
        exact eq
      · have eq := congrFun e l.val
        rw [Function.update_of_ne l.property] at eq
        exact eq
    · rintro ⟨hi, hl⟩
      funext l
      by_cases h : l = i
      · subst l
        rw [Function.update_self]
        exact hi
      · rw [Function.update_of_ne h]
        exact hl ⟨l, h⟩
  nonzero x l := by
    by_cases h : l = i
    · subst l
      rw [Function.update_self]
      exact B.nonzero x j
    · rw [Function.update_of_ne h]
      exact A.nonzero x l
  finiteFibers := fin
  bound hb := by
    obtain ⟨α, hα⟩ := A.bound hb
    obtain ⟨β, hβ⟩ := B.bound hb
    refine ⟨max α β, fun x l => ?_⟩
    by_cases h : l = i
    · subst l
      rw [Function.update_self]
      exact (hβ x j).trans (le_max_right _ _)
    · rw [Function.update_of_ne h]
      exact (hα x l).trans (le_max_left _ _)

private def unaryLabelSlice {S : SortedSubstructure M₀} {m k : ℕ}
    {D : Set (Fin m → RV0 O)} {bounded : Prop}
    (A B : RVLabelData (S := S) D k bounded) (i j : Fin k) :
    Set (((Fin k ⊕ Unit) ⊕ Unit) → RV0 O) :=
  {w | ∃ x : D, (∀ l, l ≠ i → A.label x l = w (.inl (.inl l))) ∧
    B.label x j = w (.inl (.inr ())) ∧ A.label x i = w (.inr ())}

private theorem isRVSet_unaryLabelSlice {S : SortedSubstructure M₀} {m k : ℕ}
    {D : Set (Fin m → RV0 O)} {bounded : Prop}
    (A B : RVLabelData (S := S) D k bounded) (i j : Fin k) :
    isRVSet M₀ S (unaryLabelSlice A B i j) := by
  refine A.definable_exists B (fun (w : (Fin k ⊕ Unit) ⊕ Unit → RV0 O) _ a b =>
    (∀ l, l ≠ i → a l = w (.inl (.inl l))) ∧
    b j = w (.inl (.inr ())) ∧ a i = w (.inr ())) ?_
  let R := (Fin k ⊕ Unit) ⊕ Unit
  let W := R ⊕ (Fin m ⊕ (Fin k ⊕ Fin k))
  have h₁ := isRVSet_iInter fun l : {l : Fin k // l ≠ i} => isRVSet_eq (S := S)
    (.inr (.inr (.inl l.val))) (.inl (.inl (.inl l.val)) : W)
  have h₂ := isRVSet_eq (S := S) (.inr (.inr (.inr j))) (.inl (.inl (.inr ())) : W)
  have h₃ := isRVSet_eq (S := S) (.inr (.inr (.inl i))) (.inl (.inr ()) : W)
  convert isRVSet_inter h₁ (isRVSet_inter h₂ h₃) using 1
  ext w
  simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, Function.comp_apply]
  exact and_congr_left fun _ => ⟨fun h l => h l.val l.property, fun h l hl => h ⟨l, hl⟩⟩

private def labelNoninterior {S : SortedSubstructure M₀} {m k : ℕ}
    {D : Set (Fin m → RV0 O)} {bounded : Prop}
    (A B : RVLabelData (S := S) D k bounded) (i j : Fin k) (x : D) : Prop :=
  letI := rvOrderTopology O hO.out
  A.label x i ∉ interior {t | ∃ y : D, (∀ l, l ≠ i → A.label y l = A.label x l) ∧
    B.label y j = B.label x j ∧ A.label y i = t}

/-- Points in the interiors of the unary fibres form a definable set. -/
private theorem isRVSet_fiberInterior {S : SortedSubstructure M₀}
    {I : Type} {D : Set ((I ⊕ Unit) → RV)} (hD : isRVSet M₀ S D) :
    isRVSet M₀ S {w | w (.inr ()) ∈ interior
      {t : RV | Sum.elim (w ∘ Sum.inl) (fun _ => t) ∈ D}} := by
  let := rvLinearOrder O hO.out
  let : OrderTopology RV := ⟨rfl⟩
  let := (rv_noEndpoints O hO.out).1
  let := (rv_noEndpoints O hO.out).2
  let J := (I ⊕ Unit) ⊕ Bool
  let a : J := .inr false
  let b : J := .inr true
  let x : J := .inl (.inr ())
  let ρ : I ⊕ Unit → J ⊕ Unit := Sum.elim (Sum.inl ∘ Sum.inl ∘ Sum.inl) Sum.inr
  let H : Set (J ⊕ Unit → RV) := {w |
    w (.inl a) < w (.inr ()) ∧ w (.inr ()) < w (.inl b) → w ∘ ρ ∈ D}
  have hH : isRVSet M₀ S H := by
    have hlt := isRVSet_inter (isRVSet_lt (S := S) (.inl a : J ⊕ Unit) (.inr ()))
      (isRVSet_lt (.inr ()) (.inl b))
    have hd := isRVSet_precomp ρ hD
    have hh : isRVSet M₀ S (({w | w (.inl a) < w (.inr ())} ∩
        {w | w (.inr ()) < w (.inl b)})ᶜ ∪ {w | w ∘ ρ ∈ D}) :=
      (isRVSet_compl hlt).union hd
    convert hh using 1
    ext w
    simp only [H, mem_ofPred_eq, mem_union, mem_compl_iff, mem_inter_iff]
    exact imp_iff_not_or
  have h := isRVSet_project
    (isRVSet_inter (isRVSet_inter (isRVSet_lt (S := S) a x) (isRVSet_lt x b)) (isRVSet_forall hH))
  convert h using 1
  ext w
  rw [mem_ofPred_eq, mem_interior_iff_mem_nhds, mem_nhds_iff_exists_Ioo_subset]
  change (∃ l r : RV, (l < w (.inr ()) ∧ w (.inr ()) < r) ∧
    Ioo l r ⊆ {t : RV | Sum.elim (w ∘ Sum.inl) (fun _ => t) ∈ D}) ↔
    ∃ c : Bool → RV, (c false < w (.inr ()) ∧ w (.inr ()) < c true) ∧
      ∀ y : Unit → RV, Sum.elim (Sum.elim w c) y ∈ H
  have eq (c : Bool → RV) (y : Unit → RV) :
      Sum.elim (Sum.elim w c) y ∘ ρ = Sum.elim (w ∘ Sum.inl) (fun _ => y ()) := by
    funext t
    rcases t with i | ⟨⟩
    · rfl
    · rfl
  constructor
  · rintro ⟨l, r, hlr, hsub⟩
    refine ⟨fun t => if t then r else l, hlr, fun y hy => ?_⟩
    rw [eq]
    exact hsub hy
  · rintro ⟨c, hcut, hcond⟩
    refine ⟨c false, c true, hcut, fun t ht => ?_⟩
    have hy := hcond (fun _ => t)
    change (c false < t ∧ t < c true) → _ at hy
    simpa only [eq, mem_ofPred_eq] using hy ht

/-- A finite union of convex sets has only finitely many points outside its interior. -/
private theorem finite_sdiff_interior_of_finiteConvexUnion {Y : Type*}
    [LinearOrder Y] [TopologicalSpace Y] [OrderTopology Y]
    {U : Set Y} (hU : FiniteConvexUnion U) : (U \ interior U).Finite := by
  obtain ⟨n, C, hC, he⟩ := hU
  refine (Set.finite_iUnion fun i =>
    GeneralizedEuler.Section3.finite_noninterior_of_ordConnected (hC i)).subset ?_
  rintro x ⟨hx, hn⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp (he ▸ hx)
  exact mem_iUnion.mpr ⟨i, hi, fun h =>
    hn (interior_mono (he.symm ▸ subset_iUnion C i) h)⟩

/-- A weakly o-minimal unary fibre has finitely many points outside its interior. -/
private theorem finite_fiber_sdiff_interior {S : SortedSubstructure M₀}
    (weakRV : letI := rvLinearOrder O hO.out; UnaryRVWeakOMinimal M₀)
    {I : Type} [Finite I] {D : Set ((I ⊕ Unit) → RV)} (hD : isRVSet M₀ S D) (a : I → RV) :
    ({t : RV | Sum.elim a (fun _ => t) ∈ D} \
      interior {t : RV | Sum.elim a (fun _ => t) ∈ D}).Finite := by
  let := rvLinearOrder O hO.out
  let : OrderTopology RV := ⟨rfl⟩
  let A : SortedSubstructure M₀ := ⟨fun _ => univ, fun _ _ _ => mem_univ _⟩
  have hswap := isRVSet_precomp (M := M₀) (S := A) Sum.swap
    (hD.mono fun _ => subset_univ _)
  have h := rv_slice_at_base hswap a (fun _ => mem_univ _)
  have hDef : SortedDefinableOver M₀ (fun _ => univ)
      {b : labelAssignment 1 (CanonicalSort O) | Sum.elim a (fun _ => b .rv 0) ∈ D} := by
    let r : ∀ s, RVVariables Unit s → RVVariables (Fin 1) s
      | .vf => PEmpty.elim
      | .rv => fun _ => 0
    convert h.pullback_relabel r using 1
    ext b
    change Sum.elim a (fun _ => b .rv 0) ∈ D ↔
      Sum.elim (b .rv ∘ r .rv) a ∘ Sum.swap ∈ D
    have eq : Sum.elim a (fun _ => b .rv 0) =
        Sum.elim (b .rv ∘ r .rv) a ∘ Sum.swap := by
      funext i
      cases i <;> rfl
    rw [eq]
  exact finite_sdiff_interior_of_finiteConvexUnion (weakRV _ hDef)

private theorem isRVSet_labelNoninterior {S : SortedSubstructure M₀} {m k : ℕ}
    {D : Set (Fin m → RV0 O)} {bounded : Prop}
    (A B : RVLabelData (S := S) D k bounded) (i j : Fin k) :
    isRVSet M₀ S {t | ∃ x : D, x.val = t ∧ labelNoninterior A B i j x} := by
  let F (t x : Fin m → RV) (a b : Fin k → RV) : Prop :=
    x = t ∧ Sum.elim (Sum.elim a (fun _ : Unit => b j)) (fun _ : Unit => a i) ∉
      {w | w (.inr ()) ∈ interior
        {s : RV | Sum.elim (w ∘ Sum.inl) (fun _ => s) ∈ unaryLabelSlice A B i j}}
  have hd : isRVSet M₀ S {w : Fin m ⊕ (Fin m ⊕ (Fin k ⊕ Fin k)) → RV |
      F (w ∘ Sum.inl) (w ∘ Sum.inr ∘ Sum.inl)
        (w ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl) (w ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr)} := by
    let W := Fin m ⊕ (Fin m ⊕ (Fin k ⊕ Fin k))
    let ρ : (Fin k ⊕ Unit) ⊕ Unit → W := Sum.elim
      (Sum.elim (Sum.inr ∘ Sum.inr ∘ Sum.inl) (fun _ => .inr (.inr (.inr j))))
      (fun _ => .inr (.inr (.inl i)))
    have eq := isRVSet_iInter fun l : Fin m => isRVSet_eq (S := S) (.inr (.inl l)) (.inl l : W)
    have h := isRVSet_compl
      (isRVSet_precomp ρ (isRVSet_fiberInterior (isRVSet_unaryLabelSlice A B i j)))
    convert isRVSet_inter eq h using 1
    ext w
    simp only [F, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_compl_iff]
    have e : Sum.elim (Sum.elim (w ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl)
        (fun _ : Unit => w (Sum.inr (Sum.inr (Sum.inr j)))))
        (fun _ : Unit => w (Sum.inr (Sum.inr (Sum.inl i)))) = w ∘ ρ := by
      funext t
      rcases t with (l | l) | l <;> rfl
    refine and_congr ⟨fun e l => congrFun e l, fun e => funext e⟩ ?_
    exact Iff.of_eq (congrArg (fun z => z ∉ {w | w (.inr ()) ∈ interior
      {t : RV | Sum.elim (w ∘ Sum.inl) (fun _ => t) ∈ unaryLabelSlice A B i j}}) e)
  convert A.definable_exists B F hd using 1
  ext t
  rfl

/-- Some moving target coordinate has a noninterior unary fibre through the source point. -/
private theorem exists_labelNoninterior {S : SortedSubstructure M₀} {m k : ℕ}
    {D : Set (Fin m → RV0 O)} {bounded : Prop}
    (A B : RVLabelData (S := S) D k bounded) (hinj : Function.Injective A.label)
    (T : Finset (Fin k)) {i : Fin k} (hi : i ∈ T)
    (same : ∀ x l, l ∉ T → B.label x l = A.label x l) (x : D) :
    ∃ j ∈ T, labelNoninterior A B i j x := by
  classical
  let := rvLinearOrder O hO.out
  let : OrderTopology RV := ⟨rfl⟩
  let := (rv_noEndpoints O hO.out).1
  let := (rv_noEndpoints O hO.out).2
  let := rv_denselyOrdered O hO.out
  by_contra no
  let C (j : T) : Set RV := {t | ∃ y : D,
    (∀ l, l ≠ i → A.label y l = A.label x l) ∧
      B.label y j = B.label x j ∧ A.label y i = t}
  have hC (j : T) : C j ∈ 𝓝 (A.label x i) := by
    apply mem_interior_iff_mem_nhds.mp
    by_contra bad
    exact no ⟨j.val, j.property, bad⟩
  let F : Set RV := (fun y : D => A.label y i) '' (B.label ⁻¹' {B.label x})
  have hF : F.Finite := (B.finiteFibers _).image _
  have hsub : (⋂ j, C j) ⊆ F := by
    intro t ht
    have ht' := mem_iInter.mp ht
    obtain ⟨y, hy, _, hyt⟩ := ht' ⟨i, hi⟩
    refine ⟨y, ?_, hyt⟩
    change B.label y = B.label x
    funext j
    by_cases hj : j ∈ T
    · obtain ⟨z, hz, hB, hzt⟩ := ht' ⟨j, hj⟩
      have e : z = y := hinj (funext fun l => by
        by_cases hl : l = i
        · subst l
          exact hzt.trans hyt.symm
        · exact (hz l hl).trans (hy l hl).symm)
      exact e ▸ hB
    · exact (same y j hj).trans ((hy j (fun e => hj (e.symm ▸ hi))).trans (same x j hj).symm)
  have hN : F ∈ 𝓝 (A.label x i) := mem_of_superset (iInter_mem.mpr hC) hsub
  obtain ⟨a, b, hab, hI⟩ := mem_nhds_iff_exists_Ioo_subset.mp hN
  exact Ioo_infinite (hab.1.trans hab.2) (hF.subset hI)

/-- On the noninterior branch, the replacement label has finite fibres. -/
private theorem finite_hybrid_on_slice {S : SortedSubstructure M₀} {m k : ℕ}
    (weakRV : letI := rvLinearOrder O hO.out; UnaryRVWeakOMinimal M₀)
    {D C : Set (Fin m → RV0 O)} {bounded : Prop}
    (A B : RVLabelData (S := S) D k bounded) (hinj : Function.Injective A.label) (i j : Fin k)
    (hC : isRVSet M₀ S C) (hCD : C ⊆ D)
    (hbranch : ∀ x : C, labelNoninterior A B i j ⟨x.val, hCD x.property⟩)
    (y : Fin k → RV) :
    {x : C | Function.update ((A.restrict hCD hC).label x) i ((B.restrict hCD hC).label x j) =
      y}.Finite := by
  classical
  let := rvOrderTopology O hO.out
  let a : Fin k ⊕ Unit → RV := Sum.elim y (fun _ => y i)
  let F : Set RV := {t | Sum.elim a (fun _ => t) ∈ unaryLabelSlice A B i j}
  have hF : (F \ interior F).Finite :=
    finite_fiber_sdiff_interior weakRV (isRVSet_unaryLabelSlice A B i j) a
  let g (x : C) : RV := (A.restrict hCD hC).label x i
  let G : Set C := {x | Function.update ((A.restrict hCD hC).label x) i
    ((B.restrict hCD hC).label x j) = y}
  have eqs (x : C) (hx : x ∈ G) :
      (∀ l, l ≠ i → (A.restrict hCD hC).label x l = y l) ∧
        (B.restrict hCD hC).label x j = y i := by
    refine ⟨fun l hl => ?_, ?_⟩
    · simpa only [G, Function.update_of_ne hl] using congrFun hx l
    · simpa only [G, Function.update_self] using congrFun hx i
  have inj : Set.InjOn g G := by
    intro x hx z hz e
    apply Subtype.ext
    refine congrArg (fun u : D => u.val) (hinj (a₁ := ⟨x.val, hCD x.property⟩)
      (a₂ := ⟨z.val, hCD z.property⟩) ?_)
    funext l
    by_cases hl : l = i
    · subst l
      exact e
    · exact ((eqs x hx).1 l hl).trans (((eqs z hz).1 l hl).symm)
  apply Set.Finite.of_finite_image _ inj
  apply hF.subset
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨⟨⟨x.val, hCD x.property⟩, (eqs x hx).1, (eqs x hx).2, rfl⟩, ?_⟩
  have e : F = {t | ∃ z : D, (∀ l, l ≠ i → A.label z l = (A.restrict hCD hC).label x l) ∧
      B.label z j = (B.restrict hCD hC).label x j ∧ A.label z i = t} := by
    ext t
    change (∃ z : D, (∀ l, l ≠ i → A.label z l = y l) ∧
      B.label z j = y i ∧ A.label z i = t) ↔ _
    exact exists_congr fun z => by
      rw [(eqs x hx).2]
      exact and_congr_left fun _ => forall_congr' fun l => imp_congr_right fun hl => by
        rw [(eqs x hx).1 l hl]
  rw [e]
  exact hbranch x

private theorem RVLabelPath.swap {S : SortedSubstructure M₀} {m k : ℕ}
    {D : Set (Fin m → RV)} {bounded : Prop} (A : RVLabelData (S := S) D k bounded)
    (i j : Fin k) : RVLabelPath A (A.perm (Equiv.swap i j)) := by
  by_cases hij : i = j
  · subst j
    have e : A.perm (Equiv.swap i i) = A := RVLabelData.ext (funext fun x => by
      simp [RVLabelData.perm])
    rw [e]
    exact .refl A
  · obtain ⟨B, C, h₁, h₂, h₃⟩ := A.swap_steps i j hij
    exact .trans (.trans (.step i h₁) (.step j h₂)) (.step i h₃)

private theorem RVLabelPath.from_hybrid {S : SortedSubstructure M₀} {m k : ℕ}
    {D : Set (Fin m → RV)} {bounded : Prop} (A B : RVLabelData (S := S) D k bounded)
    (T : Finset (Fin k)) (i j : Fin k) (hj : j ∈ T)
    (same : ∀ x l, l ∉ T → B.label x l = A.label x l)
    (fin : ∀ y, {x : D | Function.update (A.label x) i (B.label x j) = y}.Finite)
    (smaller : ∀ C E : RVLabelData (S := S) D k bounded,
      (∀ x l, l ∉ T.erase i → E.label x l = C.label x l) → RVLabelPath C E) :
    RVLabelPath A B := by
  let H := A.hybrid B i j fin
  let E := B.perm (Equiv.swap i j)
  have h₁ : RVLabelPath A H := .step i fun _ _ hl => Function.update_of_ne hl _ _
  have h₂ : RVLabelPath H E := by
    apply smaller
    intro x l hl
    change B.label x (Equiv.swap i j l) = Function.update (A.label x) i (B.label x j) l
    by_cases eq : l = i
    · subst l
      rw [Equiv.swap_apply_left, Function.update_self]
    · have hT : l ∉ T := fun h => hl (Finset.mem_erase.mpr ⟨eq, h⟩)
      have hj' : l ≠ j := fun e => hT (e.symm ▸ hj)
      rw [Equiv.swap_apply_of_ne_of_ne eq hj', Function.update_of_ne eq, same x l hT]
  exact .trans (.trans h₁ h₂) (RVLabelPath.swap B i j).symm

/-- A label map on a fixed definable carrier factors into one-coordinate updates. -/
private theorem RVLabelPath.factor {S : SortedSubstructure M₀} {k : ℕ}
    (sat : RVCountableSaturation S)
    (weakRV : letI := rvLinearOrder O hO.out; UnaryRVWeakOMinimal M₀)
    (T : Finset (Fin k)) {m : ℕ} {D : Set (Fin m → RV)}
    {bounded : Prop} (hD : isRVSet M₀ S D) (A B : RVLabelData (S := S) D k bounded)
    (same : ∀ x l, l ∉ T → B.label x l = A.label x l) : RVLabelPath A B := by
  classical
  let := rvLinearOrder O hO.out
  induction T using Finset.strongInductionOn generalizing m with
  | _ T ih =>
    by_cases hT : T.Nonempty
    · obtain ⟨i, hi⟩ := hT
      let J := {j : Fin k // j ∈ T}
      let U := A.toObject hD
      let lt (x y : Fin m → RV) := toLex x < toLex y
      have hlt := canonical_lex_definable (J := L) O hO.out P S (n := m)
      obtain ⟨N, disj, cover⟩ := U.tag_partition lt fun D hD hanti hne => sat D hD hanti hne
      let R (r : Fin N) := U.tagPiece lt r.val
      have hR (r : Fin N) := U.tagPiece_definable lt hlt r.val
      have subR (r : Fin N) : R r ⊆ D := fun _ h => h.1
      apply RVLabelPath.of_partition A B R Finset.univ hR subR disj
      · intro r _
        let Ar := A.restrict (subR r) (hR r)
        let Br := B.restrict (subR r) (hR r)
        have inj : Function.Injective Ar.label := U.tagPiece_injective lt
          (fun h h' => lt_trans h h') (fun _ => lt_irrefl _)
          (fun _ _ ne => lt_or_gt_of_ne (fun e => ne (toLex.injective e))) r.val
        have sameR (x : R r) (l : Fin k) (hl : l ∉ T) :
            Br.label x l = Ar.label x l := same ⟨x.val, subR r x.property⟩ l hl
        let N (j : J) : Set (Fin m → RV) :=
          {t | ∃ x : R r, x.val = t ∧ labelNoninterior Ar Br i j x}
        have hN (j : J) := isRVSet_labelNoninterior Ar Br i j.val
        let C (j : J) : Set (Fin m → RV) := N j ∩ ⋂ l : {l : J // l.val < j}, (N l.val)ᶜ
        have hC (j : J) : isRVSet M₀ S (C j) :=
          isRVSet_inter (hN j) (isRVSet_iInter fun l => isRVSet_compl (hN l.val))
        have subC (j : J) : C j ⊆ R r := by
          rintro _ ⟨⟨x, rfl, _⟩, _⟩
          exact x.property
        have hdisj : Pairwise fun a b => Disjoint (C a) (C b) := by
          intro a b ne
          apply Set.disjoint_left.mpr
          rintro t ⟨ha, hta⟩ ⟨hb, htb⟩
          rcases lt_or_gt_of_ne ne with h | h
          · exact (mem_iInter.mp htb ⟨a, h⟩) ha
          · exact (mem_iInter.mp hta ⟨b, h⟩) hb
        apply RVLabelPath.of_partition Ar Br C Finset.univ hC subC hdisj
        · intro j _
          apply RVLabelPath.from_hybrid _ _ T i j.val j.property
            (fun x l hl => sameR ⟨x.val, subC j x.property⟩ l hl)
          · refine finite_hybrid_on_slice weakRV Ar Br inj i j.val (hC j) (subC j) ?_
            rintro ⟨t, ⟨⟨x, rfl, hx⟩, _⟩⟩
            exact hx
          · exact ih (T.erase i) (Finset.erase_ssubset hi) (hC j)
        · intro x
          obtain ⟨j, hj, h⟩ := exists_labelNoninterior Ar Br inj T hi sameR x
          let W : Finset J := Finset.univ.filter fun l => x.val ∈ N l
          have hW : W.Nonempty :=
            ⟨⟨j, hj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, rfl, h⟩⟩
          let q := W.min' hW
          have hq := W.min'_mem hW
          refine ⟨q, Finset.mem_univ _, (Finset.mem_filter.mp hq).2, mem_iInter.mpr ?_⟩
          rintro ⟨l, hl⟩ hx
          exact (not_le_of_gt hl) (W.min'_le l (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩))
      · intro x
        have hx : x.val ∈ U.carrier := x.property
        obtain ⟨r, hr⟩ := mem_iUnion.mp (cover.symm ▸ hx)
        exact ⟨r, Finset.mem_univ _, hr⟩
    · have e := Finset.not_nonempty_iff_eq_empty.mp hT
      subst T
      have he : B = A := RVLabelData.ext (funext fun x => funext fun l =>
        same x l (Finset.notMem_empty l))
      exact he.symm ▸ .refl A

private theorem rvLabelChain_of_bounded {S : SortedSubstructure M₀}
    (sat : RVCountableSaturation S)
    (weakRV : letI := rvLinearOrder O hO.out; UnaryRVWeakOMinimal M₀)
    {k : ℕ} {U V : RVObject M₀ S k} (e : U.carrier ≃ V.carrier)
    (he : SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) fun x => (e x).val))
    (Q : RVObject M₀ S k → Prop) (bounded : Prop)
    (hU : bounded → RVObject.IsDoublyBounded U) (hV : bounded → RVObject.IsDoublyBounded V)
    (qv : Q V)
    (hq : ∀ C : RVObject M₀ S k, (bounded → RVObject.IsDoublyBounded C) → Q C) :
    RVLabelChain Q (U := U) (V := V) e := by
  let A : RVLabelData (S := S) U.carrier k bounded :=
    ⟨U.label, U.graph, U.nonzero, U.finiteFibers, hU⟩
  let B : RVLabelData (S := S) U.carrier k bounded := {
    label x := V.label (e x)
    graph := by
      let C : Set (Fin k → RV) := Set.range V.label
      let g (y : V.carrier) : C := ⟨V.label y, y, rfl⟩
      exact definable_rvGraph_comp e g he V.graph
    nonzero x := V.nonzero (e x)
    finiteFibers y := (V.finiteFibers y).preimage (f := e) e.injective.injOn
    bound hb := by
      obtain ⟨γ, hγ⟩ := hV hb
      exact ⟨γ, fun x => hγ (e x)⟩ }
  have p := (RVLabelPath.factor sat weakRV Finset.univ U.definable A B
    (fun _ l h => (h (Finset.mem_univ l)).elim)).toChain U.definable Q
      (fun C => hq _ C.bound)
  have last : RVLabelChain Q (U := B.toObject U.definable) (V := V) e :=
    .step (hq (B.toObject U.definable) B.bound) qv e he (.inr fun _ => rfl)
  exact .comp p last

/-- An RV isomorphism is a chain of relatively unary definable bijections. -/
theorem rvLabelChain {S : SortedSubstructure M₀} (sat : RVCountableSaturation S)
    (weakRV : letI := rvLinearOrder O hO.out; UnaryRVWeakOMinimal M₀)
    {k : ℕ} {U V : RVObject M₀ S k} (e : U.carrier ≃ V.carrier)
    (he : SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) fun x => (e x).val)) :
    RVLabelChain (fun _ => True) (U := U) (V := V) e :=
  rvLabelChain_of_bounded sat weakRV e he _ False (fun h => h.elim) (fun h => h.elim)
    trivial (fun _ _ => trivial)

/-- For doubly bounded endpoints, the entire relatively unary chain can be doubly bounded. -/
theorem rvLabelChain_db {S : SortedSubstructure M₀} (sat : RVCountableSaturation S)
    (weakRV : letI := rvLinearOrder O hO.out; UnaryRVWeakOMinimal M₀)
    {k : ℕ} {U V : RVObject M₀ S k}
    (hU : RVObject.IsDoublyBounded U) (hV : RVObject.IsDoublyBounded V)
    (e : U.carrier ≃ V.carrier)
    (he : SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) fun x => (e x).val)) :
    RVLabelChain RVObject.IsDoublyBounded (U := U) (V := V) e :=
  rvLabelChain_of_bounded sat weakRV e he _ True (fun _ => hU) (fun _ => hV)
    hV (fun _ h => h trivial)

/-- The composite of a relatively unary label chain has a definable graph. -/
theorem RVLabelChain.definable {S : SortedSubstructure M₀} {k : ℕ}
    {Q : RVObject M₀ S k → Prop} {U V : RVObject M₀ S k}
    {e : U.carrier ≃ V.carrier} (h : RVLabelChain Q (U := U) (V := V) e) :
    SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) fun x => (e x).val) := by
  induction h with
  | step _ _ _ he _ => exact he
  | @comp U W V e d _ _ h₁ h₂ => exact definable_rvGraph_comp e d h₁ h₂

private structure RVVolume {S : SortedSubstructure M₀} {k : ℕ} (U : RVObject M₀ S k) where
  form : U.carrier → RV0 O
  nonzero : ∀ x, form x ≠ 0
  graph : SortedDefinableOver M₀ S.carrier
    (rvGraph (X := CanonicalSort O) fun x (_ : Fin 1) => form x)

private def RVVolume.toObject {S : SortedSubstructure M₀} {k : ℕ} {U : RVObject M₀ S k}
    (α : RVVolume U) : MuRVObject M₀ S k := ⟨U, α.form, α.nonzero, α.graph⟩

/-- A relation generated by relatively unary formed morphisms and closed under composition
contains any morphism whose label chain splits into formed morphisms. -/
theorem RVLabelChain.inductionOnForms {S : SortedSubstructure M₀} {k : ℕ}
    {Q : RVObject M₀ S k → Prop}
    (R : (U V : MuRVObject M₀ S k) → (U.carrier → V.carrier) → Prop)
    (step : ∀ {U V : MuRVObject M₀ S k}, Q U.toRVObject → Q V.toRVObject → (f : U.Hom V) →
      ((∃ i : Fin k, ∀ x j, j ≠ i → V.label (f.toEquiv x) j = U.label x j) ∨
        ∀ x, V.label (f.toEquiv x) = U.label x) → R U V f.toEquiv)
    (comp : ∀ {U W V : MuRVObject M₀ S k} {e : U.carrier → W.carrier}
      {d : W.carrier → V.carrier}, R U W e → R W V d → R U V (d ∘ e))
    (split : ∀ {U V : MuRVObject M₀ S k} (f : U.Hom V) (W : RVObject M₀ S k)
      (e : U.carrier ≃ W.carrier) (d : W.carrier ≃ V.carrier),
      SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) fun x => (e x).val) →
      SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) fun x => (d x).val) →
      e.trans d = f.toEquiv →
      ∃ ω : W.carrier → RV0 O, ∃ (hnz : ∀ x, ω x ≠ 0)
        (hdω : SortedDefinableOver M₀ S.carrier
          (rvGraph (X := CanonicalSort O) fun x (_ : Fin 1) => ω x)),
        let W' : MuRVObject M₀ S k := ⟨W, ω, hnz, hdω⟩
        ∃ (p : U.Hom W') (q : W'.Hom V), p.toEquiv = e ∧ q.toEquiv = d)
    {U V : MuRVObject M₀ S k} (f : U.Hom V)
    (c : RVLabelChain Q (U := U.toRVObject) (V := V.toRVObject) f.toEquiv) :
    R U V f.toEquiv := by
  have aux {A B : RVObject M₀ S k} {e : A.carrier ≃ B.carrier}
      (h : RVLabelChain Q (U := A) (V := B) e) :
      ∀ (α : RVVolume A) (β : RVVolume B) (g : α.toObject.Hom β.toObject),
        g.toEquiv = e → R α.toObject β.toObject g.toEquiv := by
    induction h with
    | @step A B hA hB e he hu =>
      intro α β g hg
      exact step hA hB g (hg.symm ▸ hu)
    | @comp A W B e d h₁ h₂ ih₁ ih₂ =>
      intro α β g hg
      obtain ⟨ω, hnz, hω, p, q, hp, hq⟩ := split g W e d h₁.definable h₂.definable hg.symm
      let η : RVVolume W := ⟨ω, hnz, hω⟩
      have h := comp (ih₁ α η p hp) (ih₂ η β q hq)
      rw [hp, hq] at h
      rw [hg]
      exact h
  let α : RVVolume U.toRVObject := ⟨U.form, U.form_ne_zero, U.form_graph⟩
  let β : RVVolume V.toRVObject := ⟨V.form, V.form_ne_zero, V.form_graph⟩
  exact aux c α β f rfl

end IntegrationTCVF.Section4
