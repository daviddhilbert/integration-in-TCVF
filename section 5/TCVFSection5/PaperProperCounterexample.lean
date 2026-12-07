module

public import TCVFSection5.PaperProperHeads
public import TCVFSection5.PaperSetting
import TCVFSection4.PaperSpecialPrepared
import TCVFSection4.PaperCovarianceUniform

/-! Two tagged origin discs separate fiberwise proper heads from single-radius proper heads. -/

public section

noncomputable section

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder FirstOrder.Language Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Fam" => RetainedFieldFamily M₀ S
local notation "Pt" => fun (n : ℕ) (I : Type) => PreparationPoint O (Fin n) I
attribute [local instance] Preorder.topology

private def discTags (a : K) : Fin 2 → RV0 O := ![rv O a, 1]

private def endTags (a : K) : Fin 3 → RV0 O := Fin.snoc (discTags a) (rv O a)

private theorem mixedPred_tagTuple {I R J : Type} [Finite J] (e : J → R) (t : J → RV0 O)
    (ht : ∀ j, t j ∈ S.carrier .rv) :
    MixedPred (J := L) S (fun (_ : I → K) (v : R → RV0 O) => v ∘ e = t) :=
  (MixedPred.iInter fun j => mixedPred_rv_eq_param (e j) _ (ht j)).congr fun _ _ =>
    ⟨fun h => funext h, fun h j => congrFun h j⟩

private theorem discRV_mem {a : K} (ha : a ∈ S.carrier .vf) : rv O a ∈ S.carrier .rv := by
  rw [← canonicalStructure_rvMap (L := L) O hO.out P]
  exact S.rvMap_mem ha

private theorem discTags_mem {a : K} (ha : a ∈ S.carrier .vf) (j : Fin 2) :
    discTags (O := O) a j ∈ S.carrier .rv := by
  fin_cases j
  · exact discRV_mem ha
  · exact one_mem_base

private theorem endTags_mem {a : K} (ha : a ∈ S.carrier .vf) (j : Fin 3) :
    endTags (O := O) a j ∈ S.carrier .rv := by
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simpa only [endTags, Fin.snoc_last] using discRV_mem ha
  · simpa only [endTags, Fin.snoc_castSucc] using discTags_mem ha i

private theorem mixedPred_disc {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := K) F) {a : K}
    (ha : a ∈ S.carrier .vf) {I R : Type} (i : I) :
    MixedPred (J := L) S (fun (v : I → K) (_ : R → RV0 O) => O.valuation (v i) < O.valuation a) := by
  let Q : Set K := {a}
  let hQ : Q ⊆ S.carrier .vf := singleton_subset_iff.mpr ha
  let x : (convexLanguage L).Term (Q ⊕ Fin 1) := .var (.inl ⟨a, rfl⟩)
  let y : (convexLanguage L).Term (Q ⊕ Fin 1) := .var (.inr 0)
  exact (mixedPredS_val_le hF hQ x y (fun _ => i) |>.not).congr fun _ _ =>
    not_le

private theorem mixedPred_translation {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := K) F) {a : K}
    (ha : a ∈ S.carrier .vf) {I R : Type} (i j : I) :
    MixedPred (J := L) S (fun (v : I → K) (_ : R → RV0 O) => v i + a = v j) := by
  let Q : Set K := {a}
  let hQ : Q ⊆ S.carrier .vf := singleton_subset_iff.mpr ha
  let x : (convexLanguage L).Term (Q ⊕ Fin 2) := .var (.inr 0)
  let y : (convexLanguage L).Term (Q ⊕ Fin 2) := .var (.inr 1)
  let c : (convexLanguage L).Term (Q ⊕ Fin 2) := .var (.inl ⟨a, rfl⟩)
  exact (mixedPredS_eq_term hF hQ (cSub F.toFieldTerms y c) x ![i, j]).congr fun _ _ => by
    simp only [realize_cSub hF.toInterpretsFieldTerms, x, y, c, Term.realize_var,
      Sum.elim_inl, Sum.elim_inr, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact sub_eq_iff_eq_add.trans eq_comm

private def twoDiscSet (a₀ a₁ : K) : Set (Pt 1 (Fin 1)) :=
  {p | (p.2 0 = rv O a₀ ∧ O.valuation (p.1 0) < O.valuation a₀) ∨
    (p.2 0 = rv O a₁ ∧ O.valuation (p.1 0) < O.valuation a₁)}

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem formGraph_twoDiscSet (a₀ a₁ : K) (p : Pt 1 (Fin 2)) :
    p ∈ IntegrationTCVF.Section4.formGraph (fun _ => 1) '' twoDiscSet (O := O) a₀ a₁ ↔
      (p.2 = discTags a₀ ∧ O.valuation (p.1 0) < O.valuation a₀) ∨
      (p.2 = discTags a₁ ∧ O.valuation (p.1 0) < O.valuation a₁) := by
  have tags (a : K) (t : Fin 1 → RV0 O) (ht : t 0 = rv O a) :
      Fin.snoc (α := fun _ => RV0 O) t 1 = discTags a := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change Fin.snoc (α := fun _ => RV0 O) t 1 (Fin.last 1) = 1
      exact Fin.snoc_last _ _
    · rw [Fin.snoc_castSucc, Fin.eq_zero j]
      exact ht
  constructor
  · rintro ⟨q, hq, rfl⟩
    rcases hq with ⟨htag, hval⟩ | ⟨htag, hval⟩
    · exact Or.inl ⟨tags _ _ htag, hval⟩
    · exact Or.inr ⟨tags _ _ htag, hval⟩
  · rintro (⟨htag, hval⟩ | ⟨htag, hval⟩)
    · exact ⟨(p.1, fun _ => rv O a₀), Or.inl ⟨rfl, hval⟩,
        Prod.ext rfl ((tags _ _ rfl).trans htag.symm)⟩
    · exact ⟨(p.1, fun _ => rv O a₁), Or.inr ⟨rfl, hval⟩,
        Prod.ext rfl ((tags _ _ rfl).trans htag.symm)⟩

private def twoDiscPair {F : OrderedFieldTerms L} (hF : InterpretsOrderedFieldTerms (A := K) F)
    {a₀ a₁ : K} (ha₀ : a₀ ∈ S.carrier .vf) (ha₁ : a₁ ∈ S.carrier .vf) :
    ContractionPair S 1 1 0 where
  carrier := twoDiscSet a₀ a₁
  definable := ((mixedPred_rv_eq_param (0 : Fin 1) _ (discRV_mem ha₀)).and
    (mixedPred_disc hF ha₀ (0 : Fin 1))).or
      ((mixedPred_rv_eq_param 0 _ (discRV_mem ha₁)).and (mixedPred_disc hF ha₁ 0)) |>.to_set
  head := ⟨Nat.zero_le _, fun _ _ i => i.elim0, fun a v => by
    refine ((finite_singleton (fun _ : Fin 1 => rv O a₀)).union
      (finite_singleton (fun _ : Fin 1 => rv O a₁))).subset ?_
    intro t ht
    rcases ht.1 with ⟨ht, _⟩ | ⟨ht, _⟩
    · exact Or.inl (funext fun i => Fin.eq_zero i ▸ ht)
    · exact Or.inr (funext fun i => Fin.eq_zero i ▸ ht)⟩
  form := fun _ => 1
  nonzero := fun _ _ => rv_one_ne_zero
  graph := (((mixedPred_tagTuple id _ (discTags_mem ha₀)).and
    (mixedPred_disc hF ha₀ (0 : Fin 1))).or
      ((mixedPred_tagTuple id _ (discTags_mem ha₁)).and
        (mixedPred_disc hF ha₁ 0))).congr (fun v t =>
          (formGraph_twoDiscSet a₀ a₁ (v, t)).symm) |>.to_set

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem val_dist_lt {x y c : K} {γ δ : O.ValueGroup}
    (hxy : O.valuation (y - x) < γ) (hγ : γ ≤ δ) (hx : O.valuation (x - c) < δ) :
    O.valuation (y - c) < δ := by
  rw [show y - c = (y - x) + (x - c) by ring]
  exact (O.valuation.map_add _ _).trans_lt (max_lt (hxy.trans_le hγ) hx)

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem invariant_disc {r : Type} (t : r → RV0 O) (a c : K)
    {γ : O.ValueGroup} (hγ : γ ≠ 0) (hle : γ ≤ O.valuation a) (s : r → RV0 O) :
    IsInvariant O (fun _ : Fin 1 => γ)
      (vfFiber {p : Pt 1 r | p.2 = t ∧ O.valuation (p.1 0 - c) < O.valuation a} s) := by
  apply (isInvariant_const_iff hγ).mpr
  intro x hx y hy
  change s = t ∧ O.valuation (x 0 - c) < O.valuation a at hx
  exact ⟨hx.1, val_dist_lt (hy 0) hle hx.2⟩

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem invariant_union {α : Fin 1 → O.ValueGroup} {X Y : Set (Fin 1 → K)}
    (hX : IsInvariant O α X) (hY : IsInvariant O α Y) : IsInvariant O α (X ∪ Y) :=
  isInvariant_iff.mpr fun x y hxy =>
    or_congr (isInvariant_iff.mp hX x y hxy) (isInvariant_iff.mp hY x y hxy)

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem doublyBoundedRV_of_finite_nonzero {r : Type} [Finite r]
    {T : Set (r → RV0 O)} (hT : T.Finite) (hnz : ∀ t ∈ T, ∀ i, t i ≠ 0) :
    IsDoublyBoundedRV O T := by
  let discTupleFintype := hT.fintype
  let discIndexFintype := Fintype.ofFinite r
  classical
  let d (x : T × r) := unsignedValue O (x.1.val x.2)
  have hd (x : T × r) : 0 < d x := by
    rw [zero_lt_iff]
    exact unsignedValue_ne_zero O (hnz _ x.1.property _)
  let δ := Finset.inf' (Finset.univ : Finset (Option (T × r))) ⟨none, Finset.mem_univ _⟩
    (fun x => x.elim 1 (fun y => min (d y) (d y)⁻¹))
  have hp : 0 < δ := by
    apply (Finset.lt_inf'_iff _).2
    intro x _
    cases x with
    | none => exact zero_lt_one
    | some y => exact lt_min (hd y) (inv_pos.mpr (hd y))
  refine (isDoublyBoundedRV_iff _).mpr ⟨δ, hp.ne', fun t ht i => ?_⟩
  have hδ : δ ≤ min (d (⟨t, ht⟩, i)) (d (⟨t, ht⟩, i))⁻¹ :=
    Finset.inf'_le _ (Finset.mem_univ (some ((⟨t, ht⟩, i) : T × r)))
  exact ⟨hδ.trans (min_le_left _ _), by
    simpa only [inv_inv] using inv_anti₀ hp (hδ.trans (min_le_right _ _))⟩

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem proper_tagged_discs {r : Type} [Finite r] {A : Set (Pt 1 r)}
    {a₀ a₁ c₀ c₁ : K} {t₀ t₁ : r → RV0 O} (h₀ : a₀ ≠ 0)
    (hlt : O.valuation a₀ < O.valuation a₁)
    (hc₀ : O.valuation c₀ ≤ O.valuation a₀) (hc₁ : O.valuation c₁ ≤ O.valuation a₁)
    (ht₀ : ∀ i, t₀ i ≠ 0) (ht₁ : ∀ i, t₁ i ≠ 0)
    (hA : ∀ p, p ∈ A ↔ (p.2 = t₀ ∧ O.valuation (p.1 0 - c₀) < O.valuation a₀) ∨
      (p.2 = t₁ ∧ O.valuation (p.1 0 - c₁) < O.valuation a₁)) :
    IsProperInvariant O A := by
  have hγ : O.valuation a₀ ≠ 0 := (map_ne_zero _).mpr h₀
  have hβ : O.valuation a₁ ≠ 0 := (zero_le.trans_lt hlt).ne'
  refine ⟨(isBoundedVF_iff _).mpr ⟨_, hβ, ?_⟩, ?_, _, hγ, fun t => ?_⟩
  · rintro x ⟨p, hp, rfl⟩ i
    rw [Fin.eq_zero i]
    have bound {c : K} (h₁ : O.valuation (p.1 0 - c) ≤ O.valuation a₁)
        (h₂ : O.valuation c ≤ O.valuation a₁) : O.valuation (p.1 0) ≤ O.valuation a₁ := by
      calc
        O.valuation (p.1 0) = O.valuation ((p.1 0 - c) + c) := by rw [sub_add_cancel]
        _ ≤ O.valuation a₁ := (O.valuation.map_add _ _).trans (max_le h₁ h₂)
    rcases (hA p).mp hp with h | h
    · exact bound (h.2.le.trans hlt.le) (hc₀.trans hlt.le)
    · exact bound h.2.le hc₁
  · refine doublyBoundedRV_of_finite_nonzero
      (((finite_singleton t₀).union (finite_singleton t₁)).subset ?_) ?_
    · rintro _ ⟨p, hp, rfl⟩
      exact ((hA p).mp hp).imp And.left And.left
    · rintro _ ⟨p, hp, rfl⟩ i
      rcases (hA p).mp hp with h | h
      · rw [h.1]
        exact ht₀ i
      · rw [h.1]
        exact ht₁ i
  · have he : vfFiber A t =
        vfFiber {p : Pt 1 r | p.2 = t₀ ∧ O.valuation (p.1 0 - c₀) < O.valuation a₀} t ∪
        vfFiber {p : Pt 1 r | p.2 = t₁ ∧ O.valuation (p.1 0 - c₁) < O.valuation a₁} t :=
      Set.ext fun v => hA (v, t)
    rw [he]
    exact invariant_union (invariant_disc t₀ a₀ c₀ hγ le_rfl t)
      (invariant_disc t₁ a₁ c₁ hγ hlt.le t)

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem discTags_ne_zero {a : K} (ha : a ≠ 0) (j : Fin 2) :
    discTags (O := O) a j ≠ 0 := by
  fin_cases j
  · exact (rv_eq_zero_iff O).not.mpr ha
  · exact rv_one_ne_zero

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem endTags_ne_zero {a : K} (ha : a ≠ 0) (j : Fin 3) :
    endTags (O := O) a j ≠ 0 := by
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simpa only [endTags, Fin.snoc_last] using (rv_eq_zero_iff O).not.mpr ha
  · simpa only [endTags, Fin.snoc_castSucc] using discTags_ne_zero ha i

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem discTags_lt {a₀ a₁ : K} (hlt : O.valuation a₀ < O.valuation a₁) :
    rv O a₀ ≠ rv O a₁ := by
  intro h
  apply hlt.ne
  simpa only [unsignedValue_rv] using congrArg (unsignedValue O) h

private def discCenter (a₀ a₁ : K) (t : Fin 2 → RV0 O) : K := by
  classical
  exact if t 0 = rv O a₀ then a₀ else a₁

private def discLift (a₀ a₁ : K) (p : Pt 1 (Fin 2)) : Pt 1 (Fin 3) :=
  (fun i => p.1 i + discCenter a₀ a₁ p.2, Fin.snoc p.2 (rv O (discCenter a₀ a₁ p.2)))

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem discCenter_first (a₀ a₁ : K) : discCenter a₀ a₁ (discTags (O := O) a₀) = a₀ := by
  simp [discCenter, discTags]

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem discCenter_second {a₀ a₁ : K} (hlt : O.valuation a₀ < O.valuation a₁) :
    discCenter a₀ a₁ (discTags (O := O) a₁) = a₁ := by
  simp [discCenter, discTags, (discTags_lt hlt).symm]

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem discLift_image {a₀ a₁ : K} (hlt : O.valuation a₀ < O.valuation a₁)
    {A : Set (Pt 1 (Fin 2))}
    (hA : ∀ p, p ∈ A ↔ (p.2 = discTags a₀ ∧ O.valuation (p.1 0) < O.valuation a₀) ∨
      (p.2 = discTags a₁ ∧ O.valuation (p.1 0) < O.valuation a₁)) (q : Pt 1 (Fin 3)) :
    q ∈ discLift a₀ a₁ '' A ↔
      (q.2 = endTags a₀ ∧ O.valuation (q.1 0 - a₀) < O.valuation a₀) ∨
      (q.2 = endTags a₁ ∧ O.valuation (q.1 0 - a₁) < O.valuation a₁) := by
  have hint {a : K} (ha : discCenter a₀ a₁ (discTags (O := O) a) = a)
      {p : Pt 1 (Fin 2)} (ht : p.2 = discTags a) :
      discLift a₀ a₁ p = (fun i => p.1 i + a, endTags a) := by
    simp only [discLift, ht, ha, endTags]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rcases (hA p).mp hp with h | h
    · left
      rw [hint (discCenter_first a₀ a₁) h.1]
      exact ⟨rfl, by simpa only [add_sub_cancel_right] using h.2⟩
    · right
      rw [hint (discCenter_second hlt) h.1]
      exact ⟨rfl, by simpa only [add_sub_cancel_right] using h.2⟩
  · intro h
    have hin {a : K} (ha : discCenter a₀ a₁ (discTags (O := O) a) = a)
        (h : q.2 = endTags a)
        (hp : (fun i => q.1 i - a, discTags a) ∈ A) :
        q ∈ discLift a₀ a₁ '' A := by
      refine ⟨_, hp, ?_⟩
      rw [hint ha rfl]
      exact Prod.ext (funext fun i => sub_add_cancel _ _) h.symm
    rcases h with h | h
    · exact hin (discCenter_first a₀ a₁) h.1 ((hA _).mpr (Or.inl ⟨rfl, h.2⟩))
    · exact hin (discCenter_second hlt) h.1 ((hA _).mpr (Or.inr ⟨rfl, h.2⟩))

private theorem mixedPred_discLift {F : OrderedFieldTerms L} (hF : InterpretsOrderedFieldTerms (A := K) F)
    {a₀ a₁ : K} (ha₀ : a₀ ∈ S.carrier .vf) (ha₁ : a₁ ∈ S.carrier .vf)
    (hlt : O.valuation a₀ < O.valuation a₁) {A : Set (Pt 1 (Fin 2))}
    (hA : ∀ p, p ∈ A ↔ (p.2 = discTags a₀ ∧ O.valuation (p.1 0) < O.valuation a₀) ∨
      (p.2 = discTags a₁ ∧ O.valuation (p.1 0) < O.valuation a₁)) :
    MixedPred S (GraphOn A (discLift a₀ a₁)) := by
  have branch {a : K} (ha : a ∈ S.carrier .vf) :
      MixedPred S (I := Fin 1 ⊕ Fin 1) (R := Fin 2 ⊕ Fin 3) (fun v t =>
        (t ∘ Sum.inl = discTags a ∧ O.valuation (v (.inl 0)) < O.valuation a) ∧
        v (.inl 0) + a = v (.inr 0) ∧ t ∘ Sum.inr = endTags a) :=
    ((mixedPred_tagTuple Sum.inl _ (discTags_mem ha)).and (mixedPred_disc hF ha (Sum.inl (0 : Fin 1) : Fin 1 ⊕ Fin 1))).and
      ((mixedPred_translation hF ha (Sum.inl (0 : Fin 1)) (Sum.inr (0 : Fin 1))).and
        (mixedPred_tagTuple Sum.inr _ (endTags_mem ha)))
  refine ((branch ha₀).or (branch ha₁)).congr fun v t => ?_
  unfold GraphOn
  rw [hA]
  have hb {a : K} (h : t ∘ Sum.inl = discTags a)
      (ha : discCenter a₀ a₁ (discTags (O := O) a) = a) :
      (discLift a₀ a₁ (v ∘ Sum.inl, t ∘ Sum.inl) = (v ∘ Sum.inr, t ∘ Sum.inr) ↔
        v (.inl 0) + a = v (.inr 0) ∧ t ∘ Sum.inr = endTags a) := by
    simp only [discLift, h, ha, endTags, Prod.mk.injEq]
    exact and_congr (⟨fun e => congrFun e 0,
      fun e => funext fun i => Fin.eq_zero i ▸ e⟩) eq_comm
  constructor
  · rintro (⟨h, hout⟩ | ⟨h, hout⟩)
    · exact ⟨Or.inl h, (hb h.1 (discCenter_first a₀ a₁)).mpr hout⟩
    · exact ⟨Or.inr h, (hb h.1 (discCenter_second hlt)).mpr hout⟩
  · rintro ⟨(h | h), hout⟩
    · exact Or.inl ⟨h, (hb h.1 (discCenter_first a₀ a₁)).mp hout⟩
    · exact Or.inr ⟨h, (hb h.1 (discCenter_second hlt)).mp hout⟩

omit hO in
private theorem continuous_discLift (a₀ a₁ : K) (A : Set (Pt 1 (Fin 2))) (s t) :
    ContinuousOn (fiberMap (discLift a₀ a₁) s) (fiberDom A (discLift a₀ a₁) s t) := by
  have htop : OrderTopology K := ⟨rfl⟩
  exact Continuous.continuousOn (show Continuous (fun (x : Fin 1 → K) (i : Fin 1) =>
    x i + discCenter (O := O) a₀ a₁ s) from
      continuous_pi fun i => (continuous_apply i).add continuous_const)

private def twoDiscTerminal {a₀ a₁ : K} (ha₀ : a₀ ∈ S.carrier .vf) (ha₁ : a₁ ∈ S.carrier .vf) : Fam 0 1 where
  tags := Fin 3
  finiteTags := inferInstance
  select := fun _ => Fin.last 2
  carrier := {p | p.2 = endTags a₀ ∨ p.2 = endTags a₁}
  definable := ((mixedPred_tagTuple (I := Fin 0) id _ (endTags_mem ha₀)).or
    (mixedPred_tagTuple id _ (endTags_mem ha₁))).to_set
  finiteFibers := fun _ _ => ((finite_singleton (endTags a₀)).union (finite_singleton (endTags a₁))).subset
    fun _ h => h.1

/-- The chained operations retain enough RV tags to recover their input RV tuple. -/
private theorem twoDisc_chain_tags {B : SortedSubstructure M₀} {r s ℓ : ℕ}
    {D : Set (Pt 1 (Fin r))} {f : Pt 1 (Fin r) → Pt 1 (Fin s)}
    (h : IsSpecialCovariantOfLength B .proper ℓ D f) :
    ∀ p ∈ D, ∀ q ∈ D, (f p).2 = (f q).2 → p.2 = q.2 := by
  induction h with
  | id _ _ => exact fun _ _ _ _ he => he
  | regularize _ _ =>
    intro p _ q _ he
    funext j
    simpa only [IntegrationTCVF.Section4.regularize, Fin.append_right] using
      congrFun he (Fin.natAdd 1 j)
  | centripetal _ T _ _ _ =>
    intro p _ q _ he
    funext j
    simpa only [Centripetal.lift, Fin.snoc_castSucc] using congrFun he j.castSucc
  | comp _ _ ihf ihg =>
    intro p hp q hq he
    exact ihf p hp q hq (ihg _ (mem_image_of_mem _ hp) _ (mem_image_of_mem _ hq) he)
  | congr _ he ih =>
    intro p hp q hq ht
    rw [← he hp, ← he hq] at ht
    exact ih p hp q hq ht

/-- A common preparation radius leaves distinct markers at zero and at the smaller radius. -/
private theorem twoDisc_head_tags {X : Fam 1 0} {Y : Fam 0 1} {f}
    (H : ProperContractionHead X Y f) {a₀ a₁ : K} {t₀ t₁ : X.tags → RV0 O}
    (h₀ : 0 < O.valuation a₀) (hlt : O.valuation a₀ < O.valuation a₁)
    (hne : t₀ ≠ t₁)
    (hsource : ∀ p : Pt 1 X.tags, p ∈ X.carrier ↔
      (p.2 = t₀ ∧ O.valuation (p.1 0) < O.valuation a₀) ∨
      (p.2 = t₁ ∧ O.valuation (p.1 0) < O.valuation a₁)) :
    (f ((fun _ => 0), t₁)).2 ≠ (f ((fun _ => a₀), t₁)).2 := by
  let z₀ : Pt 1 (Fin H.srcArity) := (fun _ => 0, t₀ ∘ H.src)
  let z₁ : Pt 1 (Fin H.srcArity) := (fun _ => 0, t₁ ∘ H.src)
  let w : Pt 1 (Fin H.srcArity) := (fun _ => a₀, t₁ ∘ H.src)
  let T := headFiber (numberedFamily X H.src) (Fin.elim0 : Fin 0 → K)
  let g := fun p : Pt 1 (Fin H.srcArity) =>
    let q := numberedMap H.src H.dst f (Fin.cons (p.1 0) Fin.elim0, p.2)
    ((fun _ : Fin 1 => q.1 0), q.2)
  have reconstruct (x : K) (t : X.tags → RV0 O) :
      (Fin.cons x Fin.elim0, (t ∘ H.src) ∘ H.src.symm) = ((fun _ : Fin 1 => x), t) :=
    Prod.ext (funext fun i => by
      change (Fin.cons x Fin.elim0 : Fin 1 → K) i = x
      rw [Fin.eq_zero i, Fin.cons_zero])
      (funext fun i => congrArg t (H.src.apply_symm_apply i))
  have lift_mem (x : K) (t : X.tags → RV0 O) :
      ((fun _ => x), t ∘ H.src) ∈ T ↔ ((fun _ => x), t) ∈ X.carrier := by
    change (Fin.cons x Fin.elim0, (t ∘ H.src) ∘ H.src.symm) ∈ X.carrier ↔ _
    rw [reconstruct]
  have hz₀ : z₀ ∈ T := (lift_mem _ _).2 ((hsource _).2 (.inl ⟨rfl, by simpa using h₀⟩))
  have hz₁ : z₁ ∈ T :=
    (lift_mem _ _).2 ((hsource _).2 (.inr ⟨rfl, by simpa using h₀.trans hlt⟩))
  have hw : w ∈ T := (lift_mem _ _).2 ((hsource _).2 (.inr ⟨rfl, hlt⟩))
  have hspecial : IsProperSpecialCovariant _ T g := H.special Fin.elim0
  have htags (x : K) (t : X.tags → RV0 O) :
      (g ((fun _ => x), t ∘ H.src)).2 = (f ((fun _ => x), t)).2 ∘ H.dst := by
    change (f (Fin.cons x Fin.elim0, (t ∘ H.src) ∘ H.src.symm)).2 ∘ H.dst = _
    rw [reconstruct]
  intro he
  have he' : (g z₁).2 = (g w).2 := by
    rw [htags, htags, he]
  clear htags
  generalize g = G at hspecial he'
  cases hspecial with
  | special hg =>
    obtain ⟨δ, hδ, hbound⟩ := (isDoublyBoundedVF_iff _).mp hg.domain.2.1
    have hl := (hbound z₀.1 ⟨z₀, hz₀, rfl⟩ 0).1
    simp only [z₀, map_zero] at hl
    exact hδ (le_antisymm hl zero_le)
  | prepared b _ hb _ hinv hg =>
    have hbv : O.valuation b ≠ 0 := (map_ne_zero O.valuation).mpr hb
    have hba : O.valuation b ≤ O.valuation a₀ := by
      by_contra! hbgt
      have ha : (fun _ : Fin 1 => a₀) ∈ vfFiber T z₀.2 :=
        (isInvariant_const_iff hbv).mp (hinv z₀.2) z₀.1 hz₀ (by
          intro i
          simpa [z₀] using hbgt)
      have hm := (hsource _).mp ((lift_mem a₀ t₀).mp ha)
      exact hm.elim (fun h => (lt_irrefl _ h.2)) (fun h => hne h.1)
    obtain ⟨_, hg⟩ := hg
    have ht := twoDisc_chain_tags hg _ (mem_image_of_mem _ hz₁) _
      (mem_image_of_mem _ hw) he'
    have hm := congrFun ht (Fin.natAdd H.srcArity (0 : Fin 1))
    have hzv : O.valuation (z₁.1 0) < O.valuation b := by
      simpa [z₁] using (zero_lt_iff.mpr hbv : 0 < O.valuation b)
    have hwv : ¬ O.valuation (w.1 0) < O.valuation b := not_lt.mpr hba
    exact rv_two_ne_rv_one O (by
      simpa only [boundedPreparation, Fin.append_right, hzv, hwv, ite_true, ite_false] using hm)

/-- A single-radius proper contraction retains at least three points in degree one. -/
private theorem twoDisc_existing_carrier {A : ContractionPair S 1 1 0}
    {σ : Equiv.Perm (Fin 1)} (D : StandardContraction .proper A.graphFamily σ)
    {a₀ a₁ : K} (h₀ : 0 < O.valuation a₀) (hlt : O.valuation a₀ < O.valuation a₁)
    (hsource : ∀ p : Pt 1 (Fin 2), p ∈ A.graphFamily.carrier ↔
      (p.2 = ![rv O a₀, 1] ∧ O.valuation (p.1 0) < O.valuation a₀) ∨
      (p.2 = ![rv O a₁, 1] ∧ O.valuation (p.1 0) < O.valuation a₁)) :
    ∃ x y z : (A.measured D).carrier, x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  rcases D with ⟨hstart, hproper, B, f, run, arity, tags⟩
  cases run with
  | next head tail =>
    cases tail with
    | done _ =>
      cases head with
      | proper H =>
        rename_i f
        let D : StandardContraction .proper A.graphFamily σ :=
          ⟨hstart, hproper, B, consLift f id, .next (.proper H) (.done B), arity, tags⟩
        change ∃ x y z : (A.measured D).carrier, x ≠ y ∧ x ≠ z ∧ y ≠ z
        let t₀ : Fin 2 → RV0 O := ![rv O a₀, 1]
        let t₁ : Fin 2 → RV0 O := ![rv O a₁, 1]
        have hne : t₀ ≠ t₁ := by
          intro h
          have hv : rv O a₀ = rv O a₁ := congrFun h 0
          exact hlt.ne (by simpa only [unsignedValue_rv] using congrArg (unsignedValue O) hv)
        have hperm (p : Pt 1 (Fin 2)) : p ∈ (A.graphFamily.permuteVF σ).carrier ↔
            (p.2 = t₀ ∧ O.valuation (p.1 0) < O.valuation a₀) ∨
            (p.2 = t₁ ∧ O.valuation (p.1 0) < O.valuation a₁) := by
          change (p.1 ∘ σ.symm, p.2) ∈ A.graphFamily.carrier ↔ _
          rw [hsource]
          simp only [Function.comp_apply, Fin.eq_zero (σ.symm 0), t₀, t₁]
        have hsep := twoDisc_head_tags H h₀ hlt hne hperm
        have htop : D.terminalObject.degreeSet (1 + 0) = D.terminalObject.carrier :=
          D.terminalObject.degreeSet_self_of_ne_zero fun x i =>
            A.proper_terminal_label_ne_zero D x.property (D.labelIndex i)
        let point (p : Pt 1 (Fin 2)) (hp : p ∈ A.graphFamily.carrier) : (A.measured D).carrier :=
          ⟨D.contract p, by
            change D.contract p ∈ D.terminalObject.degreeSet (1 + 0)
            rw [htop, ← D.contract_image]
            exact mem_image_of_mem _ hp⟩
        let p₀ : Pt 1 (Fin 2) := (fun _ => 0, t₀)
        let p₁ : Pt 1 (Fin 2) := (fun _ => 0, t₁)
        let q : Pt 1 (Fin 2) := (fun _ => a₀, t₁)
        have hp₀ : p₀ ∈ A.graphFamily.carrier := (hsource _).2 (.inl ⟨rfl, by simpa [p₀] using h₀⟩)
        have hp₁ : p₁ ∈ A.graphFamily.carrier :=
          (hsource _).2 (.inr ⟨rfl, by simpa [p₁] using h₀.trans hlt⟩)
        have hq : q ∈ A.graphFamily.carrier := (hsource _).2 (.inr ⟨rfl, hlt⟩)
        obtain ⟨old, hold⟩ := D.exists_oldTags
        have old_ne {p p' : Pt 1 (Fin 2)} (hp : p ∈ A.graphFamily.carrier)
            (hp' : p' ∈ A.graphFamily.carrier) (hne : p.2 ≠ p'.2) :
            point p hp ≠ point p' hp' := by
          intro he
          apply hne
          have hl := congrArg (fun x : (A.measured D).carrier => x.val ∘ old) he
          exact (hold p hp).symm.trans (hl.trans (hold p' hp'))
        refine ⟨point p₀ hp₀, point p₁ hp₁, point q hq, old_ne hp₀ hp₁ hne,
          old_ne hp₀ hq hne, ?_⟩
        intro he
        apply hsep
        apply tags.surjective.injective_comp_right
        exact congrArg Subtype.val he


private theorem discLift_covariant {a₀ a₁ : K} (ha₀ : a₀ ∈ S.carrier .vf)
    (h₀ : a₀ ≠ 0) (hlt : O.valuation a₀ < O.valuation a₁)
    {A : Set (Pt 1 (Fin 2))}
    (hA : ∀ p, p ∈ A ↔ (p.2 = discTags a₀ ∧ O.valuation (p.1 0) < O.valuation a₀) ∨
      (p.2 = discTags a₁ ∧ O.valuation (p.1 0) < O.valuation a₁))
    (hgraph : MixedPred S (GraphOn A (discLift a₀ a₁)))
    (hProper : IsProperInvariant O A)
    (hRange : IsProperInvariant O (discLift a₀ a₁ '' A)) :
    IsProperCovariantOver S A (discLift a₀ a₁) := by
  refine ⟨hgraph, hProper.bounded, hRange.bounded, hProper.doublyBounded, hRange.doublyBounded, ?_⟩
  intro w _
  let γ := O.valuation a₀
  have hγ : γ ≠ 0 := (map_ne_zero _).mpr h₀
  have hvalue : ValueDefinableOver (rvTupleBase S w) γ :=
    ValueDefinableOver.mono (valueDefinableOver_valuation ha₀) (carrier_subset_rvTupleBase w)
  let u := leftPart w
  let v := rightPart w
  let c := discCenter (O := O) a₀ a₁ u
  have htranslate (x : Fin 1 → K) : fiberMap (discLift a₀ a₁) u x = fun i => x i + c := rfl
  have hdom : IsInvariant O (fun _ : Fin 1 => γ) (fiberDom A (discLift a₀ a₁) u v) := by
    apply (isInvariant_const_iff hγ).mpr
    intro x hx y hy
    refine ⟨(hA _).mpr ?_, hx.2⟩
    rcases (hA _).mp hx.1 with ⟨ht, hval⟩ | ⟨ht, hval⟩
    · have hval' : O.valuation (x 0 - 0) < O.valuation a₀ := by simpa only [sub_zero] using hval
      have hy' := val_dist_lt (c := 0) (hy 0) le_rfl hval'
      exact Or.inl ⟨ht, by simpa only [sub_zero] using hy'⟩
    · have hval' : O.valuation (x 0 - 0) < O.valuation a₁ := by simpa only [sub_zero] using hval
      have hy' := val_dist_lt (c := 0) (hy 0) hlt.le hval'
      exact Or.inr ⟨ht, by simpa only [sub_zero] using hy'⟩
  refine ⟨fun _ => γ, fun _ => γ, fun _ => hvalue, fun _ => hvalue,
    fun _ => hγ, fun _ => hγ, ?_, hdom, ?_⟩
  · intro x _ y _ hxy i
    rw [htranslate, htranslate, sameClass_iff hγ, add_sub_add_right_eq_sub]
    exact (sameClass_iff hγ).mp (hxy i)
  · change IsInvariant O (fun _ : Fin 1 => γ) (fiberRan A (discLift a₀ a₁) u v)
    apply (isInvariant_const_iff hγ).mpr
    rintro _ ⟨x, hx, rfl⟩ y hy
    let z : Fin 1 → K := fun i => y i - c
    have hz : z ∈ openPolydisc O x γ := by
      rw [mem_openPolydisc] at hy ⊢
      intro i
      simpa only [htranslate, z, sub_sub, add_comm c] using hy i
    exact ⟨z, (isInvariant_const_iff hγ).mp hdom x hx hz, funext fun i => by
      simp only [htranslate, z, sub_add_cancel]⟩

/-- Preparation translates a pinned origin disc to a disc with nonzero leading term.
The descending chain on the prepared domain has length zero. Its regularized form adds
only the constant leading term of the translated disc. -/
private theorem pinnedDiscPrepared {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := K) F)
    {B : SortedSubstructure M₀} {a : K} (ha : a ∈ B.carrier .vf) (ha0 : a ≠ 0)
    {D : Set (Pt 1 (Fin 2))}
    (hD : ∀ p, p ∈ D ↔ p.2 = discTags a ∧ O.valuation (p.1 0) < O.valuation a) :
    ∃ (G : Pt 1 (Fin 2) → Pt 1 (Fin 4)) (w : Unit ⊕ Fin 4 → RV0 O),
      IsPaperProperSpecialCovariant B (fun _ _ => True) D G ∧
        (∀ j, w j ∈ B.carrier .rv) ∧
        ∀ p ∈ D, (G p).1 0 = p.1 0 + a ∧ paperRawLabels (G p) = w := by
  have hva : O.valuation a ≠ 0 := (map_ne_zero _).mpr ha0
  have hInv (t : Fin 2 → RV0 O) :
      IsInvariant O (fun _ : Fin 1 => O.valuation a) (vfFiber D t) := by
    refine (isInvariant_const_iff hva).mpr fun x hx y hy => (hD (y, t)).mpr ?_
    obtain ⟨ht, hx⟩ := (hD (x, t)).mp hx
    have hh := O.valuation.map_add_lt (mem_openPolydisc.mp hy 0) hx
    exact ⟨ht, by simpa only [sub_add_cancel] using hh⟩
  have hProper : IsProperInvariant O D := by
    refine ⟨(isBoundedVF_iff _).mpr ⟨_, hva, ?_⟩, ?_, _, hva, hInv⟩
    · rintro _ ⟨p, hp, rfl⟩ i
      simpa only [Fin.eq_zero i] using ((hD p).mp hp).2.le
    · let d (i : Fin 2) := unsignedValue O (discTags a i)
      have hd (i : Fin 2) : d i ≠ 0 := by
        fin_cases i
        · simpa [d, discTags, unsignedValue_rv] using hva
        · simp [d, discTags]
      obtain ⟨δ, hδ, hlow⟩ := exists_common_radius
        (fun i => min (d i) (d i)⁻¹)
        (fun i => (lt_min (zero_lt_iff.mpr (hd i)) (inv_pos.mpr (zero_lt_iff.mpr (hd i)))).ne')
      refine (isDoublyBoundedRV_iff _).mpr ⟨δ, hδ, ?_⟩
      rintro _ ⟨p, hp, rfl⟩ i
      rw [((hD p).mp hp).1]
      refine ⟨(hlow i).trans (min_le_left _ _), ?_⟩
      simpa only [d, inv_inv] using inv_anti₀ (zero_lt_iff.mpr hδ)
        ((hlow i).trans (min_le_right _ _))
  let Q : ProperPreparationPartition (S := B) D 1 := {
    piece := fun _ => D
    point := fun _ => a
    definable := fun _ =>
      ((mixedPred_tagTuple id _ (discTags_mem ha)).and
        (mixedPred_disc hF ha (0 : Fin 1))).congr fun x t => (hD (x, t)).symm
    disjoint := fun i j hij => (hij (Subsingleton.elim i j)).elim
    cover := Set.iUnion_const D
    proper := fun _ => hProper
    point_mem := fun _ => ha
    point_ne_zero := fun _ => ha0
    invariant := fun _ => hInv }
  obtain ⟨hQ, hQvf⟩ := partitionPreparation_image_bounds Q
  let mask := partitionPreparationMask Q
  have hChain : IsDescendingSpecialOfLength B .proper (fun _ _ => True) 0
      (partitionPreparation Q '' D) mask id mask :=
    .id _ ⟨hQ, hQvf, hQ.doublyBounded⟩ (fun _ _ => rfl)
  let z : Fin 4 → RV0 O := Fin.snoc (Fin.append (discTags a) (fun _ : Fin 1 => rv O 2))
    (natRVEmbedding O hO.out 1)
  let w : Unit ⊕ Fin 4 → RV0 O := Sum.elim (fun _ => rv O a) z
  let BVF := subfieldOfFieldSubstructure F hF (vfReductOfSortedSubstructure O hO.out P B)
  have hnat (n : ℕ) : (n : K) ∈ B.carrier .vf :=
    (mem_subfieldOfFieldSubstructure F hF _ _).mp (natCast_mem BVF n)
  refine ⟨partitionPreparation Q, w, .prepared Q hChain (fun _ _ => rfl), ?_, ?_⟩
  · intro j
    refine Sum.casesOn j (fun _ => discRV_mem ha) fun i => ?_
    change z i ∈ B.carrier .rv
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [z, Fin.snoc_last]
      exact natRVEmbedding_mem_base O hO.out P B hnat 1
    · simp only [z, Fin.snoc_castSucc]
      refine Fin.addCases (m := 2) (n := 1) (fun j => ?_) (fun j => ?_) i
      · rw [Fin.append_left]
        exact discTags_mem ha j
      · rw [Fin.append_right]
        exact discRV_mem (hnat 2)
  · intro p hp
    have hp₀ := (hD p).mp hp
    have hv (i : Fin 1) : O.valuation (p.1 i) < O.valuation a := Fin.eq_zero i ▸ hp₀.2
    have hep : partitionPreparation Q p = (fun i => p.1 i + a, z) := by
      rw [partitionPreparation_piece_eq Q (i := 0) hp]
      simp [Q, boundedPreparation, hv, hp₀.1, z]
    have he := (rv_eq_rv_iff_valuation O ha0).mpr
      (by simpa only [add_sub_cancel_right] using hp₀.2 :
        O.valuation (p.1 0 + a - a) < O.valuation a)
    simp only [hep, paperRawLabels, he, w, and_self]

private theorem constant_fiber_presentation {n k r s : ℕ} {A : Fam (n + 1) k}
    {e : Fin r ≃ A.tags} {J : Type} [Finite J] {b : Fin n → K} {t : A.tags → RV0 O}
    {lift : Pt (n + 1) A.tags → Pt (n + 1) J} {G : Pt 1 (Fin r) → Pt 1 (Fin s)}
    {raw : Unit ⊕ Fin s → RV0 O} {out : J → RV0 O} (hne : (paperFiberSource A e b t).Nonempty)
    (hraw : ∀ i, raw i ∈ (paperMixedBase S b t).carrier .rv)
    (hout : ∀ j, out j ∈ (paperMixedBase S b t).carrier .rv)
    (hlabels : ∀ p ∈ paperFiberSource A e b t, paperRawLabels (G p) = raw)
    (hlift : ∀ p ∈ paperFiberSource A e b t,
      lift (Fin.cons (p.1 0) b, t) = (Fin.cons ((G p).1 0) b, out)) :
    PaperFiberPresentation A e b t lift G := by
  have hW : paperRawLabels '' (G '' paperFiberSource A e b t) = {raw} := by
    ext label
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact hlabels p hp
    · rintro rfl
      obtain ⟨p, hp⟩ := hne
      exact ⟨G p, ⟨p, hp, rfl⟩, hlabels p hp⟩
  refine ⟨fun _ => out, ?_, ?_, hlift⟩
  · rw [hW]
    exact fun x hx y hy _ => (mem_singleton_iff.mp hx).trans (mem_singleton_iff.mp hy).symm
  · rw [hW]
    have hr := isRVSet_iInter (S := paperMixedBase S b t) fun i =>
      isRVSet_eq_param (Sum.inl i : (Unit ⊕ Fin s) ⊕ J) (raw i) (hraw i)
    have ho := isRVSet_iInter (S := paperMixedBase S b t) fun j =>
      isRVSet_eq_param (Sum.inr j : (Unit ⊕ Fin s) ⊕ J) (out j) (hout j)
    convert isRVSet_inter hr ho using 1
    ext labels
    simp only [mem_ofPred_eq, mem_singleton_iff, mem_inter_iff, mem_iInter]
    exact and_congr
      ⟨fun h i => congrFun h i, fun h => funext h⟩
      ⟨fun h j => (congrFun h j).symm, fun h => funext fun j => (h j).symm⟩

private def twoDiscHead {F : OrderedFieldTerms L} (hF : InterpretsOrderedFieldTerms (A := K) F)
    {a₀ a₁ : K} (ha₀ : a₀ ∈ S.carrier .vf) (ha₁ : a₁ ∈ S.carrier .vf)
    (h₀ : a₀ ≠ 0) (hlt : O.valuation a₀ < O.valuation a₁) :
    PaperProperHead (twoDiscPair hF ha₀ ha₁).graphFamily := by
  let A := (twoDiscPair hF ha₀ ha₁).graphFamily
  have hA (p : Pt 1 (Fin 2)) :
      p ∈ A.carrier ↔ (p.2 = discTags a₀ ∧ O.valuation (p.1 0) < O.valuation a₀) ∨
        (p.2 = discTags a₁ ∧ O.valuation (p.1 0) < O.valuation a₁) :=
    formGraph_twoDiscSet a₀ a₁ p
  have h₁ : a₁ ≠ 0 := (map_ne_zero O.valuation).mp (zero_le.trans_lt hlt).ne'
  have hProper : IsProperInvariant O A.carrier :=
    proper_tagged_discs (r := Fin 2) (A := A.carrier) (c₀ := 0) (c₁ := 0) h₀ hlt (by simp) (by simp)
      (discTags_ne_zero h₀) (discTags_ne_zero h₁) (fun p => by
        rw [sub_zero]
        exact hA p)
  have hRange : IsProperInvariant O (discLift a₀ a₁ '' A.carrier) :=
    proper_tagged_discs (r := Fin 3) h₀ hlt le_rfl le_rfl (endTags_ne_zero h₀) (endTags_ne_zero h₁)
      (discLift_image hlt hA)
  let T := twoDiscTerminal ha₀ ha₁
  refine {
    target := T
    lift := discLift a₀ a₁
    old := ⟨Fin.castSucc, Fin.castSucc_injective _⟩
    lead := Fin.last 2
    fresh := ?_
    oldSel := fun j => j.elim0
    newSel := rfl
    keepTail := fun _ _ => Subsingleton.elim _ _
    keepOld := fun p _ => funext fun i => by
      change Fin.snoc (α := fun _ => RV0 O) p.2 (rv O (discCenter a₀ a₁ p.2)) i.castSucc = p.2 i
      exact Fin.snoc_castSucc _ _ i
    srcArity := 2
    dstArity := 3
    src := Equiv.refl _
    dst := Equiv.refl _
    sourceProper := hProper
    covariant := ?_
    continuous := ?_
    image := ?_
    special := ?_ }
  · rintro ⟨i, hi⟩
    have hi' := congrArg Fin.val hi
    change i.val = 2 at hi'
    exact i.isLt.ne hi'
  · exact discLift_covariant ha₀ h₀ hlt hA (mixedPred_discLift hF ha₀ ha₁ hlt hA)
      hProper hRange
  · exact continuous_discLift a₀ a₁ A.carrier
  · change discLift a₀ a₁ '' A.carrier =
      {q : Pt 1 (Fin 3) | (q.2 = endTags a₀ ∨ q.2 = endTags a₁) ∧
        rv O (q.1 0) = q.2 (Fin.last 2)}
    ext q
    rw [discLift_image hlt hA q]
    constructor
    · rintro (⟨ht, hq⟩ | ⟨ht, hq⟩)
      · exact ⟨Or.inl ht, by rw [ht, endTags, Fin.snoc_last]; exact (rv_eq_rv_iff_valuation O h₀).mpr hq⟩
      · exact ⟨Or.inr ht, by rw [ht, endTags, Fin.snoc_last]; exact (rv_eq_rv_iff_valuation O h₁).mpr hq⟩
    · rintro ⟨(ht | ht), hr⟩
      · rw [ht, endTags, Fin.snoc_last] at hr
        exact Or.inl ⟨ht, (rv_eq_rv_iff_valuation O h₀).mp hr⟩
      · rw [ht, endTags, Fin.snoc_last] at hr
        exact Or.inr ⟨ht, (rv_eq_rv_iff_valuation O h₁).mp hr⟩
  · intro b t hne
    change Fin 2 → RV0 O at t
    let B := paperMixedBase S b t
    let D := paperFiberSource A (Equiv.refl (Fin 2)) b t
    change D.Nonempty at hne
    have hvf {a : K} (ha : a ∈ S.carrier .vf) : a ∈ B.carrier .vf :=
      ((M₀).termGeneratedAssignment (namedTuple S (mixedAssignment b t)) .vf (.inl ⟨a, ha⟩)).property
    have hneq : discTags (O := O) a₀ ≠ discTags a₁ :=
      fun h => discTags_lt hlt (congrFun h 0)
    have make {a : K} (ha : a ∈ S.carrier .vf) (ha_nz : a ≠ 0)
        (hc : discCenter a₀ a₁ t = a)
        (hd : ∀ p, p ∈ D ↔ p.2 = discTags a ∧ O.valuation (p.1 0) < O.valuation a)
        (ht : t = discTags a) :
        ∃ (s : ℕ) (G : Pt 1 (Fin 2) → Pt 1 (Fin s)) (kind : SpecialKind),
          PaperUnarySpecial B kind D G ∧ PaperFiberPresentation A (Equiv.refl (Fin 2)) b t (discLift a₀ a₁) G := by
      obtain ⟨G, w, hG, hw, hwG⟩ := pinnedDiscPrepared hF (hvf ha) ha_nz hd
      refine ⟨4, G, .proper, hG, constant_fiber_presentation hne hw (endTags_mem (hvf ha))
        (fun p hp => (hwG p hp).2) ?_⟩
      intro p hp
      refine Prod.ext (funext fun i => ?_) ?_
      · change ((Fin.cons (p.1 0) b : Fin 1 → K) i + discCenter a₀ a₁ t) = (Fin.cons ((G p).1 0) b : Fin 1 → K) i
        rw [Fin.eq_zero i, Fin.cons_zero, Fin.cons_zero, hc, (hwG p hp).1]
      · change Fin.snoc t (rv O (discCenter a₀ a₁ t)) = endTags a
        rw [hc, ht, endTags]
    obtain ⟨p, hp⟩ := hne
    have source (p : Pt 1 (Fin 2)) : p ∈ D ↔ p.2 = t ∧
        ((t = discTags a₀ ∧ O.valuation (p.1 0) < O.valuation a₀) ∨
          (t = discTags a₁ ∧ O.valuation (p.1 0) < O.valuation a₁)) := by
      change p.2 = t ∧ (Fin.cons (p.1 0) b, t) ∈ A.carrier ↔ _
      refine and_congr_right fun _ => ?_
      simpa only [Fin.cons_zero] using (hA ((Fin.cons (p.1 0) b : Fin 1 → K), t))
    rcases ((source p).mp hp).2 with ⟨ht, _⟩ | ⟨ht, _⟩
    · refine make ha₀ h₀ (by rw [ht, discCenter_first]) (fun q => ?_) ht
      rw [source, ht]
      simp [hneq]
    · refine make ha₁ h₁ (by rw [ht, discCenter_second hlt]) (fun q => ?_) ht
      rw [source, ht]
      simp [Ne.symm hneq]

private def twoDiscContraction {F : OrderedFieldTerms L} (hF : InterpretsOrderedFieldTerms (A := K) F)
    {a₀ a₁ : K} (ha₀ : a₀ ∈ S.carrier .vf) (ha₁ : a₁ ∈ S.carrier .vf)
    (h₀ : a₀ ≠ 0) (hlt : O.valuation a₀ < O.valuation a₁) :
    PaperProperStandardContraction (twoDiscPair hF ha₀ ha₁).graphFamily (Equiv.refl (Fin 1)) where
  headStart := (twoDiscPair hF ha₀ ha₁).graphFamily_headStart
  properDomain := (twoDiscHead hF ha₀ ha₁ h₀ hlt).sourceProper
  terminal := (twoDiscHead hF ha₀ ha₁ h₀ hlt).target
  lift := consLift (twoDiscHead hF ha₀ ha₁ h₀ hlt).lift id
  run := .next (twoDiscHead hF ha₀ ha₁ h₀ hlt) (.done _)
  arity := 3
  tags := Equiv.refl _

/-- Two origin discs at distinct nonzero base radii give a fiberwise proper contraction whose
measured endpoint is nonisomorphic to every endpoint of a single-radius proper contraction. -/
theorem paperProper_twoDisc_counterexample {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := K) F)
    {a₀ a₁ : K} (ha₀ : a₀ ∈ S.carrier .vf) (ha₁ : a₁ ∈ S.carrier .vf)
    (h₀ : a₀ ≠ 0) (hlt : O.valuation a₀ < O.valuation a₁) :
    ∃ (A : ContractionPair S 1 1 0)
      (C : PaperProperStandardContraction A.graphFamily (Equiv.refl (Fin 1))),
      ∀ D : StandardContraction .proper A.graphFamily (Equiv.refl (Fin 1)),
        ¬ (A.measured D).Isomorphic (A.measuredPaperProper C) := by
  let A := twoDiscPair hF ha₀ ha₁
  let C := twoDiscContraction hF ha₀ ha₁ h₀ hlt
  have hcarrier : (A.measuredPaperProper C).carrier = {endTags a₀} ∪ {endTags a₁} := by
    rw [A.measuredPaperProper_carrier]
    rfl
  have hcard : (A.measuredPaperProper C).carrier.ncard = 2 := by
    rw [hcarrier]
    change ({endTags a₀} ∪ {endTags a₁} : Set (Fin 3 → RV0 O)).ncard = 2
    rw [singleton_union]
    refine ncard_pair fun h => discTags_lt hlt ?_
    simpa only [endTags, Fin.snoc_last] using congrFun h (Fin.last 2)
  obtain ⟨u, v, _, huv⟩ := ncard_eq_two.mp hcard
  refine ⟨A, C, fun D => ?_⟩
  rintro ⟨e⟩
  obtain ⟨x, y, z, hxy, hxz, hyz⟩ :=
    twoDisc_existing_carrier D ((map_ne_zero O.valuation).mpr h₀ |> zero_lt_iff.mpr) hlt
      (formGraph_twoDiscSet a₀ a₁)
  have hpaper (x : (A.measuredPaperProper C).carrier) : x.val = u ∨ x.val = v := by
    exact Eq.mp (congrArg (fun T => x.val ∈ T) huv) x.property
  rcases hpaper (e.toEquiv x) with hx | hx <;> rcases hpaper (e.toEquiv y) with hy | hy <;>
    rcases hpaper (e.toEquiv z) with hz | hz
  all_goals first
    | exact hxy (e.toEquiv.injective (Subtype.ext (hx.trans hy.symm)))
    | exact hxz (e.toEquiv.injective (Subtype.ext (hx.trans hz.symm)))
    | exact hyz (e.toEquiv.injective (Subtype.ext (hy.trans hz.symm)))

end IntegrationTCVF.Section5

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section5
  IntegrationTCVF.Section2 IntegrationTCVF.Section3 IntegrationTCVF.Section4 FirstOrder Set

universe u

attribute [local instance] Preorder.topology

variable {K : Type u} {L : Language.{u, u}} {E : Type u}
  [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {T : L.Theory} [T.IsUniversal] {Tv : (convexLanguage L).Theory}
  {F : OrderedFieldTerms L} {powerGraph : E → L.Formula (Fin 2)}

/-- Over any admissible base, two tagged origin discs witness the failure of measured
isomorphism between fiberwise proper heads and single-radius proper contractions. -/
theorem TCVFModel.paperProper_twoDisc_counterexample (M : TCVFModel T Tv F powerGraph K) :
    letI _fieldInst := M.d.field
    letI _orderInst := M.d.order
    letI _orderedRingInst := M.d.orderedRing
    letI _languageInst := M.d.languageStructure
    letI _residueInst := M.d.residueStructure
    letI _convexInst : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    ∀ (S : SortedSubstructure (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow)),
      M.IsPaperBase S → ∀ order : Equiv.Perm (Fin 1),
      ∃ (A : ContractionPair S 1 1 0) (C : PaperProperStandardContraction A.graphFamily order),
        ∀ D : StandardContraction .proper A.graphFamily order,
          ¬ (A.measured D).Isomorphic (A.measuredPaperProper C) := by
  let fieldInst := M.d.field
  let orderInst := M.d.order
  let orderedRingInst := M.d.orderedRing
  let languageInst := M.d.languageStructure
  let residueInst := M.d.residueStructure
  let convexInst : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
  intro S hS order
  have horder : order = Equiv.refl (Fin 1) := Equiv.ext fun _ => Subsingleton.elim _ _
  subst order
  have I := M.toPaperModel.covarianceInputs
  have pts : BaseVFPoints S := M.toPaperModel.baseVFPoints hS.1
  obtain ⟨t, ht₀, ht₁⟩ := IntegrationTCVF.Section4.IsStandingBase.nontrivial hS.1
  obtain ⟨c, hc⟩ := IntegrationTCVF.Section4.IsStandingBase.vfGenerated hS.1 t
  have hmap := S.inclusion.map_rv c
  rw [SortedSubstructure.inclusion_apply, SortedSubstructure.inclusion_apply,
    canonicalStructure_rvMap] at hmap
  have hrv : rv M.d.ring c.val = t.val := hmap.symm.trans (congrArg Subtype.val hc)
  have hc₀ : c.val ≠ 0 := by
    intro h
    exact ht₀ (by rw [← hrv, h, map_zero])
  have hc₁ : M.d.ring.valuation c.val ≠ 1 := by
    simpa only [← hrv, unsignedValue_rv] using ht₁
  have hone : MixedPred S (fun (v : Fin 1 → K) (_ : Empty → RV0 M.d.ring) => v 0 = 1) := by
    have h := SortedDefinableOver.coordinate_eq_term
      (M := canonicalStructure M.d.ring M.d.convex M.d.rvPowers.pow) (A := S.carrier)
      (Var := VRVars (Fin 1) Empty) .vf (0 : Fin 1) (vfOneTerm F)
    unfold MixedPred
    convert h using 1
    ext a
    simp only [mem_ofPred_eq,
      realize_vfOneTerm M.d.ring M.d.convex M.d.rvPowers.pow I.section2.terms]
  obtain ⟨v, hv, he⟩ := exists_base_point pts hone ⟨fun _ => 1, rfl⟩
  have hOne : (1 : K) ∈ S.carrier .vf := he ▸ hv 0
  rcases lt_or_gt_of_ne hc₁ with hlt | hgt
  · exact IntegrationTCVF.Section5.paperProper_twoDisc_counterexample I.section2.terms
      c.property hOne hc₀ (by simpa only [map_one] using hlt)
  · exact IntegrationTCVF.Section5.paperProper_twoDisc_counterexample I.section2.terms
      hOne c.property one_ne_zero (by simpa only [map_one] using hgt)

end IntegrationTCVF.Section5
