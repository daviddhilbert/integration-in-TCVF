module

public import TCVFSection5.PseudoHeadObstruction
public import TCVFSection5.PaperSetting
public import TCVFSection5.TwoCellComparison
import TCVFSection4.Definability

/-! A planar two-cell whose pinned fibers need initial regularization for lifted pseudo chains. -/

public section

noncomputable section

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder FirstOrder.Language Set

universe u

section Singleton

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {O : ValuationSubring K} [hO : Fact (IsOrderConvex O)]
  {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Pt" => fun (r : ℕ) => PreparationPoint O (Fin 2) (Fin r)
local notation "vfCons" => Fin.cons (α := fun _ => K)

private theorem singletonPlane_definable {r : ℕ} (a : S.carrier .vf) :
    MixedPred S (fun (v : Fin 2 → K) (_ : Fin r → RV0 O) => ∀ i, v i = a.val) :=
  MixedPred.iInter fun i =>
    SortedDefinableOver.coordinate_eq_parameter (M := M₀) (A := S.carrier)
      (Var := VRVars (Fin 2) (Fin r)) .vf i a

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem mem_singletonPlaneFormGraph (a : K) (p : Pt 1) :
    p ∈ IntegrationTCVF.Section4.formGraph (fun _ : Pt 0 => 1) ''
      {q : Pt 0 | ∀ i, q.1 i = a} ↔ (∀ i, p.1 i = a) ∧ p.2 0 = 1 := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨hq, rfl⟩
  · rintro ⟨hp, ht⟩
    refine ⟨(p.1, Fin.elim0), hp, Prod.ext rfl (funext fun i => ?_)⟩
    rw [Fin.eq_zero i]
    exact ht.symm

private def singletonPlanePair (a : S.carrier .vf) : ContractionPair S 2 0 0 where
  carrier := {p | ∀ i, p.1 i = a.val}
  definable := (singletonPlane_definable (O := O) a).to_set
  head := ⟨Nat.zero_le _, fun _ _ i => i.elim0, fun _ _ => Set.toFinite _⟩
  form := fun _ => 1
  nonzero := fun _ _ => rv_one_ne_zero
  graph := ((singletonPlane_definable (O := O) a).and
    (mixedPred_rv_eq_param (S := S) (0 : Fin 1) 1 one_mem_base)).congr
      (fun v t => (mem_singletonPlaneFormGraph (O := O) a.val (v, t)).symm) |>.to_set

private theorem singletonPlanePair_twoCell (a : S.carrier .vf) :
    IsTwoCellFamily S (singletonPlanePair a).planeFamily := by
  intro t _
  have hplane : {p | (p, t) ∈ (singletonPlanePair a).planeFamily} = {((a.val, a.val) : K × K)} := by
    ext p
    change (∀ i : Fin 2, ![p.1, p.2] i = a.val) ↔ p = (a.val, a.val)
    refine ⟨fun h => Prod.ext (h 0) (h 1), ?_⟩
    rintro rfl i
    fin_cases i <;> rfl
  rw [hplane]
  refine ⟨fun _ => a.val, 0, ?_⟩
  refine ⟨⟨rv O a.val, rv O a.val, ?_⟩, ?_, ?_, Or.inl fun _ _ _ _ => rfl⟩
  · rintro _ rfl
    exact ⟨rfl, rfl⟩
  · exact Or.inl ⟨a.val, by rw [Set.image_singleton]⟩
  · intro x hx
    have hxa : x = a.val := by simpa only [Set.image_singleton, Set.mem_singleton_iff] using hx
    subst x
    ext y
    change (a.val, y) ∈ ({(a.val, a.val)} : Set (K × K)) ↔ rv O (y - a.val) = 0
    constructor
    · intro hy
      have he : y = a.val := congrArg Prod.snd (Set.mem_singleton_iff.mp hy)
      rw [he, sub_self, map_zero]
    · intro hy
      exact Set.mem_singleton_iff.mpr (Prod.ext rfl (sub_eq_zero.mp ((rv_eq_zero_iff O).mp hy)))

private theorem singletonPlanePair_noHead (a : S.carrier .vf) {z : K}
    (ha : rv O a.val ≠ 1) (hz : z ≠ a.val) (hrv : rv O z = rv O a.val)
    (σ : Equiv.Perm (Fin 2))
    (H : PaperPseudoHead ((singletonPlanePair a).graphFamily.permuteVF σ)) :
    ¬ H.HasLiftedFibers := by
  let b : Fin 1 → K := fun _ => a.val
  let t : Fin 1 → RV0 O := fun _ => 1
  have hmem (x : K) :
      (vfCons x b, t) ∈ ((singletonPlanePair a).graphFamily.permuteVF σ).carrier ↔ x = a.val := by
    change ((vfCons x b) ∘ σ.symm, t) ∈ IntegrationTCVF.Section4.formGraph
      (fun _ : Pt 0 => 1) '' {q : Pt 0 | ∀ i, q.1 i = a.val} ↔ x = a.val
    rw [mem_singletonPlaneFormGraph]
    refine ⟨fun h => ?_, ?_⟩
    · simpa only [Function.comp_apply, σ.symm_apply_apply, Fin.cons_zero] using h.1 (σ 0)
    · rintro rfl
      refine ⟨fun i => ?_, rfl⟩
      exact Fin.cases (motive := fun j => vfCons a.val b j = a.val) rfl (fun _ => rfl) (σ.symm i)
  exact H.not_hasLiftedFibers_of_missing_lead (b := b) (t := t) ((hmem a.val).mpr rfl)
    (fun _ => ⟨a.val, (hmem a.val).mpr rfl, Ne.symm ha⟩) hrv (fun h => hz ((hmem z).mp h))

end Singleton

variable {L : Language.{u, u}} {E : Type u} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {K : Type u} {F : OrderedFieldTerms L} {powerGraph : E → L.Formula (Fin 2)}
  {T : L.Theory} [T.IsUniversal] {Tv : (convexLanguage L).Theory}

/-- A planar two-cell with constant form can have no first pseudo head with lifts directly on
all pinned fibers, in either coordinate order. The constant form supplies the only original
tag, so the moved coordinate's leading term must be adjoined by initial regularization. -/
theorem TCVFModel.exists_twoCell_without_liftedPseudoHead (M : TCVFModel T Tv F powerGraph K) :
    letI _instField := M.d.field
    letI _instOrder := M.d.order
    letI _instRing := M.d.orderedRing
    letI _instStructure := M.d.languageStructure
    letI _instResidueStructure := M.d.residueStructure
    letI _instConvex : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow)},
      M.IsPaperBase S → ∃ A : ContractionPair S 2 0 0,
        IsTwoCellFamily S A.planeFamily ∧ (∀ p ∈ A.carrier, A.form p = 1) ∧
        ∀ (σ : Equiv.Perm (Fin 2)) (H : PaperPseudoHead (A.graphFamily.permuteVF σ)),
          ¬ H.HasLiftedFibers := by
  let instField := M.d.field
  let instOrder := M.d.order
  let instRing := M.d.orderedRing
  let instStructure := M.d.languageStructure
  let instResidueStructure := M.d.residueStructure
  let instConvex : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
  intro S hS
  obtain ⟨t, ht₀, ht₁⟩ := IntegrationTCVF.Section4.IsStandingBase.nontrivial hS.1
  obtain ⟨a, ha⟩ := IntegrationTCVF.Section4.IsStandingBase.vfGenerated hS.1 t
  have hmap := S.inclusion.map_rv a
  rw [SortedSubstructure.inclusion_apply, SortedSubstructure.inclusion_apply,
    canonicalStructure_rvMap] at hmap
  have hrv : rv M.d.ring a.val = t.val := hmap.symm.trans (congrArg Subtype.val ha)
  have ha₀ : a.val ≠ 0 := by
    intro he
    exact ht₀ (by rw [← hrv, he, map_zero])
  have ha₁ : rv M.d.ring a.val ≠ 1 := by
    intro he
    exact ht₁ (by rw [← hrv, he, ← map_one (rv M.d.ring), unsignedValue_rv, map_one])
  obtain ⟨ε, he, hsmall⟩ :=
    (Valuation.isNontrivial_iff_exists_lt_one M.d.ring.valuation).mp M.nontrivial
  let z := a.val + a.val * ε
  have hz : z ≠ a.val := by
    intro heq
    exact mul_ne_zero ha₀ he (add_left_cancel (heq.trans (add_zero a.val).symm))
  have hzrv : rv M.d.ring z = rv M.d.ring a.val := by
    apply (rv_eq_rv_iff_valuation M.d.ring ha₀).mpr
    change M.d.ring.valuation (a.val + a.val * ε - a.val) < M.d.ring.valuation a.val
    rw [add_sub_cancel_left, map_mul]
    simpa only [mul_one] using
      mul_lt_mul_of_pos_left hsmall (zero_lt_iff.mpr ((map_ne_zero M.d.ring.valuation).mpr ha₀))
  exact ⟨singletonPlanePair a, singletonPlanePair_twoCell a, fun _ _ => rfl,
    singletonPlanePair_noHead a ha₁ hz hzrv⟩

end IntegrationTCVF.Section5
