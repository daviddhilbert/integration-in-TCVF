module

public import TCVFSection4.Proposition413Core

import all TCVFSection4.Proposition413Core

/-!
# Centres on the prepared branches in Proposition 4.13

The initial preparation labels determine which field inputs have been forgotten. In computing a
head centre these inputs can be set to the preparation point, because the target fibers are full
in their discs. The head decision uses the truncated leading terms about these centres.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section4

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3 FirstOrder
  FirstOrder.Language Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O} {F : OrderedFieldTerms L}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Pt[" n ", " r "]" => ((Fin (n + 1) → K) × (Fin r → RV0 O))
local notation "Live[" tag ", " t "]" => Finset.univ.filter (fun i => t (tag i) = rv O 1)

attribute [local instance] Preorder.topology

open Classical in
/-- **Proposition 4.13.** There are continuous, definable centres deciding the head fibers
by truncated displacement labels. The centres read only the live tail coordinates and the RV
labels, and vanish when the head coordinate was forgotten by the initial preparation. -/
theorem exists_paper_frozen_centers (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀} (Pin : PreparationInputs (L := L) (P := P) S)
    {n r : ℕ} {k : Fin (n + 1)} {ρ b : K} (hρ : ρ ∈ S.carrier .vf) (hρ0 : ρ ≠ 0)
    (hb : b ∈ S.carrier .vf) (tag : Fin (n + 1) → Fin r) {H : Set Pt[n, r]}
    (hH : MixedPred (J := L) S (fun v t => (v, t) ∈ H)) (hHpb : rvHull O H = H)
    (hHinv : ∀ t, Section4.IsInvariant O (fun _ : Fin (n + 1) => O.valuation ρ)
      (Section4.vfFiber H t))
    (hval : ∀ y ∈ H, ∀ i, O.valuation ρ ≤ O.valuation (y.1 i))
    (hdead : ∀ y ∈ H, ∀ i ∉ Live[tag, y.2], rv O (y.1 i) = rv O b)
    {ι : Type} [Finite ι] {p : ι → ℕ}
    (𝒜 : ∀ l, (Fin (p l) → RV0 O) → Set Pt[n, r])
    (h𝒜 : ∀ l, MixedPred (J := L) S (I := Fin (n + 1)) (R := Fin r ⊕ Fin (p l))
      (fun v t => (v, t ∘ Sum.inl) ∈ 𝒜 l (t ∘ Sum.inr)))
    (h𝒜inv : ∀ l w, 𝒜 l w ∈ Section4.invClass O (O.valuation ρ) H)
    (h𝒜sat : ∀ l w, ∀ y ∈ 𝒜 l w, ∀ z, polydiscRVMap O z = polydiscRVMap O y →
      (∀ i ∈ Live[tag, y.2], k.val ≤ i.val → z.1 i = y.1 i) → z ∈ 𝒜 l w) :
    ∃ (M : ℕ) (c : Fin M → Pt[n, r] → K),
      (∀ j, MixedPred (J := L) S (I := Fin (n + 1) ⊕ Unit) (R := Fin r)
        (fun v t => v (.inr ()) = c j (v ∘ Sum.inl, t))) ∧
      (∀ j t, ContinuousOn (fun a => c j (a, t)) (Section4.vfFiber H t)) ∧
      (∀ j (y z : Pt[n, r]),
        (∀ i ∈ Live[tag, y.2], k.val < i.val → y.1 i = z.1 i) → y.2 = z.2 → c j y = c j z) ∧
      (∀ j y, k ∉ Live[tag, y.2] → c j y = 0) ∧
      ∀ l w y, y ∈ H → ∀ x x',
        (∀ j, Section4.truncRV O ρ (x - c j y) = Section4.truncRV O ρ (x' - c j y)) →
        ((Function.update y.1 k x, y.2) ∈ 𝒜 l w ↔
          (Function.update y.1 k x', y.2) ∈ 𝒜 l w) := by
  classical
  have h𝒜cyl l w : Section4.CylindricalBelow k.val (𝒜 l w) := by
    intro y hy z hlo hhi ht
    refine h𝒜sat l w y hy z (Prod.ext (funext fun i => ?_) ht) fun i _ hi => hhi i hi
    exact if h : i.val < k.val then hlo i h else congrArg (rv O) (hhi i (not_lt.mp h))
  obtain ⟨M, raw, hraw, hrawcont, hrawtail, hrawdecide⟩ :=
    Section4.exists_frozen_centers I Pin hρ hρ0 hH hHinv 𝒜 h𝒜 h𝒜inv h𝒜cyl
  let norm (y : Pt[n, r]) (i : Fin (n + 1)) := if i ∈ Live[tag, y.2] then y.1 i else b
  have hnorm_rv (y : Pt[n, r]) (hy : y ∈ H) (i : Fin (n + 1)) :
      rv O (norm y i) = rv O (y.1 i) := by
    by_cases hi : i ∈ Live[tag, y.2]
    · simp only [norm, ite_eq_left hi]
    · simpa only [norm, ite_eq_right hi] using (hdead y hy i hi).symm
  have hnorm_mem (y : Pt[n, r]) (hy : y ∈ H) : (norm y, y.2) ∈ H :=
    hHpb.le ⟨y, hy, Prod.ext (funext fun i => (hnorm_rv y hy i).symm) rfl⟩
  have hnorm_cont (t : Fin r → RV0 O) : Continuous (fun a => norm (a, t)) := by
    refine continuous_pi fun i => ?_
    by_cases hi : i ∈ Live[tag, t]
    · simpa only [norm, ite_eq_left hi] using continuous_apply i
    · simpa only [norm, ite_eq_right hi] using (continuous_const (y := b))
  have hOne : rv O (1 : K) ∈ S.carrier .rv := by
    simpa only [(rv O).map_one] using IntegrationTCVF.Section3.one_mem_base (S := S)
  have hnorm_graph : MixedPred (J := L) S (I := Fin (n + 1) ⊕ Fin (n + 1)) (R := Fin r)
      (fun v t => norm (v ∘ Sum.inl, t) = v ∘ Sum.inr) := by
    let V := Fin (n + 1) ⊕ Fin (n + 1)
    have hrow (i : Fin (n + 1)) : MixedPred (J := L) S (I := V) (R := Fin r)
        (fun v t => (t (tag i) = rv O 1 ∧ v (Sum.inr i) = v (Sum.inl i)) ∨
          (t (tag i) ≠ rv O 1 ∧ v (Sum.inr i) = b)) := by
      have ht := Section4.mixedPred_rv_eq_param (S := S) (I := V) (tag i) (rv O 1) hOne
      have he : MixedPred (J := L) S (I := V) (R := Fin r)
          (fun v _ => v (Sum.inr i) = b) :=
        SortedDefinableOver.coordinate_eq_parameter (M := M₀) (A := S.carrier)
          (Var := VRVars V (Fin r)) .vf (Sum.inr i) ⟨b, hb⟩
      exact (ht.and (MixedPred.eq_vf (Sum.inr i) (Sum.inl i))).or (ht.not.and he)
    refine (MixedPred.iInter hrow).congr fun v t => ?_
    simp only [norm, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      funext i
      rcases h i with ⟨hi, he⟩ | ⟨hi, he⟩
      · exact (ite_eq_left hi).trans he.symm
      · exact (ite_eq_right hi).trans he.symm
    · intro h i
      have he := congrFun h i
      by_cases hi : t (tag i) = rv O 1
      · exact Or.inl ⟨hi, he.symm.trans (ite_eq_left hi)⟩
      · exact Or.inr ⟨hi, he.symm.trans (ite_eq_right hi)⟩
  let c (j : Fin (M + 1)) (y : Pt[n, r]) : K :=
    Fin.cases 0 (fun i => if k ∈ Live[tag, y.2] then raw i (norm y) else 0) j
  have hc_zero (y : Pt[n, r]) : c 0 y = 0 := rfl
  have hc_succ (i : Fin M) (y : Pt[n, r]) :
      c i.succ y = if k ∈ Live[tag, y.2] then raw i (norm y) else 0 := rfl
  refine ⟨M + 1, c, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · exact (MixedPred.eq_zero I.section2.terms (Sum.inr ())).congr fun v t => by rw [hc_zero]
    · have hg := Section4.mixedPred_center_comp (hraw i) hnorm_graph
      have ht := Section4.mixedPred_rv_eq_param (S := S) (I := Fin (n + 1) ⊕ Unit)
        (tag k) (rv O 1) hOne
      refine ((ht.and hg).or (ht.not.and (MixedPred.eq_zero I.section2.terms (Sum.inr ())))).congr
        fun v t => ?_
      by_cases hi : t (tag k) = (1 : RV0 O) <;> simp [hc_succ, Finset.mem_filter, hi]
  · intro j t
    refine Fin.cases (by simpa only [hc_zero] using continuousOn_const) (fun i => ?_) j
    by_cases h : k ∈ Live[tag, t]
    · have hm : MapsTo (fun a => norm (a, t)) (Section4.vfFiber H t) (Prod.fst '' H) := by
        intro a ha
        exact ⟨(norm (a, t), t), hnorm_mem (a, t) ha, rfl⟩
      have hc := (hrawcont i).comp (hnorm_cont t).continuousOn hm
      simpa only [hc_succ, ite_eq_left h, Function.comp_def] using hc
    · simpa only [hc_succ, ite_eq_right h] using continuousOn_const
  · intro j y z hv ht
    refine Fin.cases (by rw [hc_zero, hc_zero]) (fun i => ?_) j
    have he : k ∈ Live[tag, y.2] ↔ k ∈ Live[tag, z.2] := ht ▸ Iff.rfl
    simp only [hc_succ, ← he]
    split_ifs
    · apply hrawtail i
      intro l hl
      have ht' : l ∈ Live[tag, y.2] ↔ l ∈ Live[tag, z.2] := ht ▸ Iff.rfl
      by_cases h : l ∈ Live[tag, y.2]
      · simpa only [norm, ite_eq_left h, ite_eq_left (ht'.mp h)] using hv l h hl
      · simp only [norm, ite_eq_right h, ite_eq_right (ht'.not.mp h)]
    · rfl
  · intro j y hj
    exact Fin.cases (hc_zero _) (fun i => by rw [hc_succ, ite_eq_right hj]) j
  · intro l w y hy x x' hlabel
    let input (a : K) : Pt[n, r] := (Function.update y.1 k a, y.2)
    change input x ∈ 𝒜 l w ↔ input x' ∈ 𝒜 l w
    by_cases hk : k ∈ Live[tag, y.2]
    · let normalized (a : K) : Pt[n, r] := (Function.update (norm y) k a, y.2)
      have hmem (a : K) : input a ∈ 𝒜 l w ↔ normalized a ∈ 𝒜 l w := by
        have hp : polydiscRVMap O (normalized a) = polydiscRVMap O (input a) := by
          refine Prod.ext (funext fun i => ?_) rfl
          by_cases hi : i = k
          · subst i
            simp only [polydiscRVMap, Function.comp_apply, normalized, input, Function.update_self]
          · simpa only [polydiscRVMap, Function.comp_apply, normalized, input,
              Function.update_of_ne hi] using hnorm_rv y hy i
        have hv (i : Fin (n + 1)) (hi : i ∈ Live[tag, y.2]) :
            (normalized a).1 i = (input a).1 i := by
          by_cases he : i = k
          · subst i
            simp only [normalized, input, Function.update_self]
          · simp only [normalized, input, Function.update_of_ne he, norm, ite_eq_left hi]
        exact ⟨fun h => h𝒜sat l w _ h _ hp fun i hi _ => hv i hi,
          fun h => h𝒜sat l w _ h _ hp.symm fun i hi _ => (hv i hi).symm⟩
      exact (hmem x).trans <| (hrawdecide l w (norm y, y.2) x x' (by
        intro i
        simpa only [hc_succ, ite_eq_left hk] using hlabel i.succ)).trans (hmem x').symm
    · have h (a a' : K) (he : Section4.truncRV O ρ a = Section4.truncRV O ρ a')
          (ha : input a ∈ 𝒜 l w) : input a' ∈ 𝒜 l w := by
        have hge : O.valuation ρ ≤ O.valuation a := by
          simpa only [input, Function.update_self] using hval _ ((h𝒜inv l w).1 ha) k
        have hrv := ((Section4.truncRV_eq_truncRV_iff.mp he).resolve_left
          fun hlt => (not_lt.mpr hge) hlt.1).2
        refine h𝒜sat l w _ ha _ (Prod.ext (funext fun i => ?_) rfl) fun i hi _ => ?_
        · by_cases hi : i = k
          · subst i
            simpa only [polydiscRVMap, Function.comp_apply, input, Function.update_self]
              using hrv.symm
          · simp only [polydiscRVMap, Function.comp_apply, input, Function.update_of_ne hi]
        · have hi' : i ≠ k := fun he => hk (he ▸ hi)
          simp only [input, Function.update_of_ne hi']
      have he : Section4.truncRV O ρ x = Section4.truncRV O ρ x' := by
        simpa only [hc_zero, sub_zero] using hlabel 0
      exact ⟨h x x' he, h x' x he.symm⟩

end IntegrationTCVF.Section4
