module

public import TCVFSection4.ContinuousSpecial

/-!
# Remark 4.23 · Bijections between `RV`-discs with a prescribed derivative

`remark_4_23`: for nonzero `t, s ∈ RV` in the base and `c ∈ VF` in the base with
`|c| = |s / t|`, there is a bijection `f : t^♯ → s^♯` with a graph definable over the base and
derivative `c` at every point (the discs contain points of the base, `BaseVFPoints`; `f` is affine).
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
  {E : Type u} {P : E → RV0 O → RV0 O}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

/-- **Remark 4.23.** For nonzero `t, s ∈ RV` in the base and `c ∈ VF` in the base with
`|c| · |t| = |s|`, there is a bijection `f : t^♯ → s^♯` whose graph is definable over the base
and whose derivative is `c` at every point. -/
theorem remark_4_23 {F : OrderedFieldTerms L} (hF : InterpretsOrderedFieldTerms (A := K) F)
    {S : SortedSubstructure M₀} (pts : BaseVFPoints S) {t s : RV0 O} (ht : t ∈ S.carrier .rv)
    (hs : s ∈ S.carrier .rv) (ht0 : t ≠ 0) (hs0 : s ≠ 0) {c : K} (hc : c ∈ S.carrier .vf)
    (hcv : O.valuation c * unsignedValue O t = unsignedValue O s) :
    ∃ f : K → K,
      MixedPred (O := O) (J := L) (P := P) S
        (fun (v : Fin 2 → K) (_ : Fin 0 → RV0 O) => f (v 0) = v 1) ∧
      BijOn f {x | rv O x = t} {x | rv O x = s} ∧ ∀ x, HasOrderDerivativeAt f x c := by
  have baseRepresentative (r : RV0 O) (hr : r ∈ S.carrier .rv) :
      ∃ a ∈ S.carrier .vf, rv O a = r := by
    have hdef : MixedPred (O := O) (J := L) (P := P) S (I := Fin 1) (R := Empty)
        (fun v _ => rv O (v 0) = r) := by
      unfold MixedPred
      exact ⟨.equal (rvOfVF (.var (.inr 0))) (.var (.inl ⟨r, hr⟩)), fun _ => Iff.rfl⟩
    obtain ⟨x, hx⟩ := rv_surjective O r
    obtain ⟨v, hv, hrv⟩ := exists_base_point pts hdef ⟨fun _ => x, hx⟩
    exact ⟨v 0, hv 0, hrv⟩
  obtain ⟨a, ha, hat⟩ := baseRepresentative t ht
  obtain ⟨b, hb, hbs⟩ := baseRepresentative s hs
  have ha0 : a ≠ 0 := (map_ne_zero (rv O)).mp (hat.symm ▸ ht0)
  have hb0 : b ≠ 0 := (map_ne_zero (rv O)).mp (hbs.symm ▸ hs0)
  have hval : O.valuation c * O.valuation a = O.valuation b := by
    simpa only [← hat, ← hbs, unsignedValue_rv] using hcv
  have hc0 : c ≠ 0 := by
    intro h
    exact (map_ne_zero O.valuation).mpr hb0 (by simpa [h] using hval.symm)
  have hcpos : 0 < O.valuation c := pos_iff_ne_zero.mpr ((map_ne_zero O.valuation).mpr hc0)
  let f (x : K) := b + c * (x - a)
  have hrv (x : K) : rv O (f x) = s ↔ rv O x = t := by
    rw [← hbs, ← hat, rv_eq_rv_iff_valuation O hb0, rv_eq_rv_iff_valuation O ha0]
    change O.valuation (b + c * (x - a) - b) < O.valuation b ↔ _
    rw [add_sub_cancel_left, map_mul, ← hval, mul_lt_mul_iff_right₀ hcpos]
  refine ⟨f, ?_, ⟨fun x hx => (hrv x).mpr hx, ?_, ?_⟩, ?_⟩
  · let τ : SortedTerm L E (fun s => (S.carrier s : Type u) ⊕ VRVars (Fin 2) (Fin 0) s)
        .vf := vfAddTerm F (.var (.inl ⟨b, hb⟩))
          (vfMulTerm F (.var (.inl ⟨c, hc⟩))
            (vfSubTerm F (.var (.inr 0)) (.var (.inl ⟨a, ha⟩))))
    unfold MixedPred
    refine ⟨.equal τ (.var (.inr 1)), fun v => ?_⟩
    change f (v .vf 0) = v .vf 1 ↔ τ.realize M₀ (fun s => Sum.elim Subtype.val (v s)) = v .vf 1
    rw [realize_vfAddTerm O hO.out P hF, realize_vfMulTerm O hO.out P hF,
      realize_vfSubTerm O hO.out P hF]
    rfl
  · intro x _ y _ hxy
    exact sub_left_injective (mul_right_injective₀ hc0 (add_right_injective b hxy))
  · intro y hy
    let x := a + (y - b) / c
    have hxy : f x = y := by simp [f, x, mul_comm c, hc0]
    exact ⟨x, (hrv x).mp (hxy.symm ▸ hy), hxy⟩
  · intro x
    simpa [f] using (hasOrderDerivativeAt_id (x - a)).affine_change 1 c a b one_ne_zero hc0

end IntegrationTCVF.Section4
