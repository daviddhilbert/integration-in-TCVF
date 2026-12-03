module

public import TCVFSection2.OPartition
public import Section3.DiscMaps
public import Mathlib.Topology.Order.Basic

/-!
# Lemma 2.41 · Disc-to-disc on the discs of an `𝔬`-partition

Lemma 2.41: let `f : A → B` be a continuous definable bijection between two open subsets of `VF`
such that every `a ∈ A` lies in an open interval `B_a ⊆ A` on which `val ∘ f'` is constant away
from `a`. Then `A` admits an `𝔬`-partition such that `f` has dtdp on each of its discs.

The proof in the paper first shrinks `B_a` so that `f` is a monotone `L_T`-definable function on
it (monotonicity, Corollary 2.18), and finds `b, b' ∈ α^♯♯` with `b < f' < b'` on `B_a ∖ a`,
where `α` is the signed value of `f'`. By the mean value theorem on each side of `a`, every
difference quotient of `f` on `B_a` then lies in `(b, b')`, hence has signed value `α`
(`valuation_eq_of_mem_Icc`). The "simple estimate argument" is then
`image_openDisc_eq_of_quotients`: if all difference quotients on `B_a` have value `|α|`, `f` is
strictly monotone on `B_a` and has the intermediate value property there, then
`f(𝔞) = 𝔬(f(c), rad(𝔞) + |α|)` for every open disc `𝔞 = 𝔬(c, rad(𝔞)) ⊆ B_a`, and `f` has dtdp
on `𝔞` (`discToDiscOn_of_quotients`). Finally `exists_isOPartition₁_discToDisc` gives the
`𝔬`-partition of Lemma 2.41.

Lean takes as hypotheses on each `B_a` the conclusions of the first, o-minimal, steps: strict
monotonicity, the intermediate value property, and the value of the difference quotients.
The value group is assumed densely ordered, as it is in `TCVF` (it is a vector space over the
field of exponents). The `𝔬`-partition is obtained by a choice of the set theory; its
definability is not addressed.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section2

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 Set Topology

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}

/-- A strictly smaller value means a strictly smaller absolute value, for an order-convex
valuation ring. -/
theorem abs_lt_abs_of_valuation_lt (hO : IsOrderConvex O) {x y : K}
    (h : O.valuation x < O.valuation y) : |x| < |y| := by
  by_contra! hle
  exact (valuation_le_of_abs_le_abs O hO hle).not_gt h

/-- The positive part of a signed value fiber is order-convex: a quotient between two positive
elements of the same value has that value. -/
theorem valuation_eq_of_mem_Icc (hO : IsOrderConvex O) {b b' q : K} (hb : 0 < b)
    (hq : q ∈ Icc b b') (hbb' : O.valuation b = O.valuation b') :
    O.valuation q = O.valuation b := by
  apply le_antisymm
  · have h := valuation_le_of_abs_le_abs O hO (x := q) (y := b')
      (by rw [abs_of_pos (hb.trans_le hq.1), abs_of_pos (hb.trans_le (hq.1.trans hq.2))]
          exact hq.2)
    rwa [← hbb'] at h
  · exact valuation_le_of_abs_le_abs O hO
      (by rw [abs_of_pos hb, abs_of_pos (hb.trans_le hq.1)]; exact hq.1)

/-- If all difference quotients of `f` on `B` lie in a positive interval `[b, b']` whose
endpoints have the same value `α`, then `val(f(y) - f(x)) = val(y - x) · α` on `B`. -/
theorem valuation_sub_eq_of_quotients (hO : IsOrderConvex O) {B : Set K} {f : K → K} {b b' : K}
    (hb : 0 < b) (hbb' : O.valuation b = O.valuation b')
    (hq : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → (f y - f x) / (y - x) ∈ Icc b b') :
    ∀ x ∈ B, ∀ y ∈ B, O.valuation (f y - f x) = O.valuation (y - x) * O.valuation b := by
  intro x hx y hy
  by_cases hxy : x = y
  · subst hxy
    simp
  have hne : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
  have h := valuation_eq_of_mem_Icc hO hb (hq x hx y hy hxy) hbb'
  rw [map_div₀, div_eq_iff ((map_ne_zero O.valuation).mpr hne)] at h
  rw [h, mul_comm]

variable [DenselyOrdered O.ValueGroup]

/-- The estimate in the proof of Lemma 2.41: if all difference quotients of `f` on `B` have
value `α`, `f` is strictly monotone on `B` and has the intermediate value property on `B`, then
`f` maps every open disc `𝔬(c, ρ) ⊆ B` onto the open disc `𝔬(f(c), ρ · α)`. -/
theorem image_openDisc_eq_of_quotients (hO : IsOrderConvex O) {B : Set K} {f : K → K}
    {α : O.ValueGroup} (hα : α ≠ 0)
    (hq : ∀ x ∈ B, ∀ y ∈ B, O.valuation (f y - f x) = O.valuation (y - x) * α)
    (hmono : StrictMonoOn f B ∨ StrictAntiOn f B)
    (hivt : ∀ x ∈ B, ∀ y ∈ B, x ≤ y → Icc x y ⊆ B →
      ∀ z ∈ uIcc (f x) (f y), ∃ w ∈ Icc x y, f w = z)
    {c : K} {ρ : O.ValueGroup} (hρ : ρ ≠ 0) (hsub : openDisc O c ρ ⊆ B) :
    f '' openDisc O c ρ = openDisc O (f c) (ρ * α) := by
  have hα0 : 0 < α := zero_lt_iff.mpr hα
  have hcB : c ∈ B := hsub (mem_openDisc_center O hρ c)
  have hconv : (openDisc O c ρ).OrdConnected :=
    valuativeDisc_ordConnected O hO c (Iio ρ) (fun _ _ hab hb => lt_of_le_of_lt hab hb)
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    change O.valuation (f x - f c) < ρ * α
    rw [hq c hcB x (hsub hx)]
    exact mul_lt_mul_of_pos_right hx hα0
  · intro y hy
    change O.valuation (y - f c) < ρ * α at hy
    by_cases hyc : y = f c
    · exact ⟨c, mem_openDisc_center O hρ c, hyc.symm⟩
    have hd0 : O.valuation (y - f c) ≠ 0 :=
      (map_ne_zero O.valuation).mpr (sub_ne_zero.mpr hyc)
    -- a radius strictly between the value of `y - f c` (moved back by `α`) and `ρ`
    have hlt : O.valuation (y - f c) * α⁻¹ < ρ := by
      rw [mul_inv_lt_iff₀ hα0]
      exact hy
    obtain ⟨δ, hδl, hδρ⟩ := exists_between hlt
    obtain ⟨s₀, hs₀⟩ := O.valuation_surjective δ
    have hδ0 : δ ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hδl)
    have hs₀0 : s₀ ≠ 0 := by
      rintro rfl
      exact hδ0 (by rw [← hs₀, map_zero])
    set s := |s₀| with hs
    have hs0 : 0 < s := abs_pos.mpr hs₀0
    have hvs : O.valuation s = δ := by rw [hs, valuation_abs, hs₀]
    -- the two points `c ± s` lie in the disc and their images lie beyond `y`
    have hvw (w : K) (hw : w - c = s ∨ w - c = -s) : O.valuation (w - c) = δ := by
      rcases hw with hw | hw
      · rw [hw, hvs]
      · rw [hw, Valuation.map_neg, hvs]
    have hmem (w : K) (hw : w - c = s ∨ w - c = -s) : w ∈ openDisc O c ρ := by
      change O.valuation (w - c) < ρ
      rw [hvw w hw]
      exact hδρ
    have hbig (w : K) (hw : w - c = s ∨ w - c = -s) : |y - f c| < |f w - f c| := by
      apply abs_lt_abs_of_valuation_lt hO
      rw [hq c hcB w (hsub (hmem w hw))]
      rw [hvw w hw]
      calc O.valuation (y - f c) = O.valuation (y - f c) * α⁻¹ * α := by
            rw [mul_assoc, inv_mul_cancel₀ hα, mul_one]
        _ < δ * α := mul_lt_mul_of_pos_right hδl hα0
    have hpt : c + s ∈ openDisc O c ρ := hmem _ (Or.inl (by ring))
    have hmt : c - s ∈ openDisc O c ρ := hmem _ (Or.inr (by ring))
    have hbp := hbig (c + s) (Or.inl (by ring))
    have hbm := hbig (c - s) (Or.inr (by ring))
    -- the intermediate value property on `[c, c + s]` or `[c - s, c]`
    have hIcc_p : Icc c (c + s) ⊆ B := fun z hz =>
      hsub (hconv.out (mem_openDisc_center O hρ c) hpt hz)
    have hIcc_m : Icc (c - s) c ⊆ B := fun z hz =>
      hsub (hconv.out hmt (mem_openDisc_center O hρ c) hz)
    have hcs_p : c < c + s := lt_add_of_pos_right c hs0
    have hcs_m : c - s < c := sub_lt_self c hs0
    have finish_p (hyI : y ∈ uIcc (f c) (f (c + s))) : y ∈ f '' openDisc O c ρ := by
      obtain ⟨w, hw, rfl⟩ := hivt c hcB (c + s) (hsub hpt) hcs_p.le hIcc_p y hyI
      exact ⟨w, hconv.out (mem_openDisc_center O hρ c) hpt hw, rfl⟩
    have finish_m (hyI : y ∈ uIcc (f (c - s)) (f c)) : y ∈ f '' openDisc O c ρ := by
      obtain ⟨w, hw, rfl⟩ := hivt (c - s) (hsub hmt) c hcB hcs_m.le hIcc_m y hyI
      exact ⟨w, hconv.out hmt (mem_openDisc_center O hρ c) hw, rfl⟩
    rcases lt_or_gt_of_ne hyc with hyl | hyg
    · rcases hmono with hm | hm
      · -- increasing, `y < f c`: go left
        have h1 : f (c - s) < f c := hm (hsub hmt) hcB hcs_m
        apply finish_m
        rw [uIcc_of_le h1.le]
        refine ⟨?_, hyl.le⟩
        rw [abs_of_neg (sub_neg.mpr hyl), abs_of_neg (sub_neg.mpr h1)] at hbm
        linarith
      · -- decreasing, `y < f c`: go right
        have h1 : f (c + s) < f c := hm hcB (hsub hpt) hcs_p
        apply finish_p
        rw [uIcc_comm, uIcc_of_le h1.le]
        refine ⟨?_, hyl.le⟩
        rw [abs_of_neg (sub_neg.mpr hyl), abs_of_neg (sub_neg.mpr h1)] at hbp
        linarith
    · rcases hmono with hm | hm
      · -- increasing, `f c < y`: go right
        have h1 : f c < f (c + s) := hm hcB (hsub hpt) hcs_p
        apply finish_p
        rw [uIcc_of_le h1.le]
        refine ⟨hyg.le, ?_⟩
        rw [abs_of_pos (sub_pos.mpr hyg), abs_of_pos (sub_pos.mpr h1)] at hbp
        linarith
      · -- decreasing, `f c < y`: go left
        have h1 : f c < f (c - s) := hm (hsub hmt) hcB hcs_m
        apply finish_m
        rw [uIcc_comm, uIcc_of_le h1.le]
        refine ⟨hyg.le, ?_⟩
        rw [abs_of_pos (sub_pos.mpr hyg), abs_of_pos (sub_pos.mpr h1)] at hbm
        linarith

/-- The conclusion of the estimate in the proof of Lemma 2.41: under the hypotheses of
`image_openDisc_eq_of_quotients`, `f` has dtdp on every open disc `𝔞 ⊆ B`, with the inverse
of `f` on `𝔞`. -/
theorem discToDiscOn_of_quotients (hO : IsOrderConvex O) {B : Set K} {f : K → K}
    {α : O.ValueGroup} (hα : α ≠ 0)
    (hq : ∀ x ∈ B, ∀ y ∈ B, O.valuation (f y - f x) = O.valuation (y - x) * α)
    (hmono : StrictMonoOn f B ∨ StrictAntiOn f B)
    (hivt : ∀ x ∈ B, ∀ y ∈ B, x ≤ y → Icc x y ⊆ B →
      ∀ z ∈ uIcc (f x) (f y), ∃ w ∈ Icc x y, f w = z)
    {c : K} {ρ : O.ValueGroup} (hρ : ρ ≠ 0) (hsub : openDisc O c ρ ⊆ B) :
    DiscToDiscOn O (openDisc O c ρ) (f '' openDisc O c ρ) f
      (Function.invFunOn f (openDisc O c ρ)) := by
  have hα0 : 0 < α := zero_lt_iff.mpr hα
  have hinjB : InjOn f B := by
    rcases hmono with hm | hm
    · exact hm.injOn
    · exact hm.injOn
  have hinj : InjOn f (openDisc O c ρ) := hinjB.mono hsub
  have himg := image_openDisc_eq_of_quotients hO hα hq hmono hivt hρ hsub
  refine ⟨hinj.bijOn_image, ⟨hinj.leftInvOn_invFunOn, ?_⟩, ?_, ?_⟩
  · exact (hinj.bijOn_image).surjOn.rightInvOn_invFunOn
  · -- `f` is concentric on the disc
    intro c' r hr hsub'
    exact ⟨f c', r * α, mul_ne_zero hr hα,
      image_openDisc_eq_of_quotients hO hα hq hmono hivt hr (hsub'.trans hsub)⟩
  · -- the inverse is concentric on the image disc
    intro y σ hσ hsubσ
    rw [himg] at hsubσ
    have hy : y ∈ openDisc O (f c) (ρ * α) := hsubσ (mem_openDisc_center O hσ y)
    rw [← himg] at hy
    obtain ⟨x', hx', rfl⟩ := hy
    -- the radius `σ` is at most `ρ · α`
    have hσle : σ ≤ ρ * α := by
      by_contra! hgt
      have hfx' : f x' ∈ openDisc O (f c) (ρ * α) := himg ▸ mem_image_of_mem f hx'
      have hsame := openDisc_change_center O hfx'
      apply (openDisc_ssubset_closedDisc O (c := f x') (r := ρ * α)).2
      intro z hz
      have hzσ : z ∈ openDisc O (f x') σ := lt_of_le_of_lt hz hgt
      have := hsubσ hzσ
      rw [← hsame] at this
      exact this
    have hrad : σ * α⁻¹ ≤ ρ := by
      rw [mul_inv_le_iff₀ hα0]
      exact hσle
    have hsub'' : openDisc O x' (σ * α⁻¹) ⊆ openDisc O c ρ :=
      openDisc_subset_of_mem hx' hrad
    have himg' := image_openDisc_eq_of_quotients hO hα hq hmono hivt
      (mul_ne_zero hσ (inv_ne_zero hα)) (hsub''.trans hsub)
    rw [mul_assoc, inv_mul_cancel₀ hα, mul_one] at himg'
    refine ⟨x', σ * α⁻¹, mul_ne_zero hσ (inv_ne_zero hα), ?_⟩
    rw [← himg', hinj.invFunOn_image hsub'']

omit [DenselyOrdered O.ValueGroup] in
/-- An open interval around a point contains an open disc around it. -/
theorem exists_openDisc_subset_of_isOpen [TopologicalSpace K] [OrderTopology K]
    (hO : IsOrderConvex O) {U : Set K} (hU : IsOpen U) {a : K} (ha : a ∈ U) :
    ∃ γ : O.ValueGroup, γ ≠ 0 ∧ openDisc O a γ ⊆ U := by
  obtain ⟨l, u, ⟨hl, hu⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hU.mem_nhds ha)
  set ε := min (a - l) (u - a) with hε
  have hε0 : 0 < ε := lt_min (sub_pos.mpr hl) (sub_pos.mpr hu)
  refine ⟨O.valuation ε, (map_ne_zero O.valuation).mpr hε0.ne', fun x hx => hsub ?_⟩
  have h := abs_lt_abs_of_valuation_lt hO hx
  rw [abs_of_pos hε0, abs_lt] at h
  constructor
  · linarith [min_le_left (a - l) (u - a)]
  · linarith [min_le_right (a - l) (u - a)]

/-- **Lemma 2.41**, from the conclusions of its first steps. Let `A ⊆ VF` and suppose every
`a ∈ A` lies in an open set `B_a ⊆ A` (an open interval in the paper) on which `f` is strictly
monotone, has the intermediate value property, and all of whose difference quotients have one
nonzero value `α_a`. Then `A` has an `𝔬`-partition `p` such that `f` has dtdp on every disc
`𝔬(a, p(a))`. -/
theorem exists_isOPartition₁_discToDisc [TopologicalSpace K] [OrderTopology K]
    (hO : IsOrderConvex O) {A : Set K} {f : K → K}
    (hloc : ∀ a ∈ A, ∃ Ba : Set K, a ∈ Ba ∧ Ba ⊆ A ∧ IsOpen Ba ∧
      ∃ α : O.ValueGroup, α ≠ 0 ∧
        (∀ x ∈ Ba, ∀ y ∈ Ba, O.valuation (f y - f x) = O.valuation (y - x) * α) ∧
        (StrictMonoOn f Ba ∨ StrictAntiOn f Ba) ∧
        (∀ x ∈ Ba, ∀ y ∈ Ba, x ≤ y → Icc x y ⊆ Ba →
          ∀ z ∈ uIcc (f x) (f y), ∃ w ∈ Icc x y, f w = z)) :
    ∃ p : K → O.ValueGroup, IsOPartition₁ O A p ∧ ∀ a ∈ A, openDisc O a (p a) ⊆ A ∧
      DiscToDiscOn O (openDisc O a (p a)) (f '' openDisc O a (p a)) f
        (Function.invFunOn f (openDisc O a (p a))) := by
  classical
  -- the property: lying inside one of the good open sets
  let P : Set K → Prop := fun D => ∃ a ∈ A, ∃ Ba : Set K, D ⊆ Ba ∧ Ba ⊆ A ∧
    ∃ α : O.ValueGroup, α ≠ 0 ∧
      (∀ x ∈ Ba, ∀ y ∈ Ba, O.valuation (f y - f x) = O.valuation (y - x) * α) ∧
      (StrictMonoOn f Ba ∨ StrictAntiOn f Ba) ∧
      (∀ x ∈ Ba, ∀ y ∈ Ba, x ≤ y → Icc x y ⊆ Ba →
        ∀ z ∈ uIcc (f x) (f y), ∃ w ∈ Icc x y, f w = z)
  have hP : ∀ (a b : K) (γ δ : O.ValueGroup), P (openDisc O a γ) →
      openDisc O b δ ⊆ openDisc O a γ → P (openDisc O b δ) := by
    rintro a b γ δ ⟨a₀, ha₀, Ba, hD, hBa⟩ hsub
    exact ⟨a₀, ha₀, Ba, hsub.trans hD, hBa⟩
  have hloc' : ∀ a ∈ A, ∃ γ : O.ValueGroup, γ ≠ 0 ∧ openDisc O a γ ⊆ A ∧ P (openDisc O a γ) := by
    intro a ha
    obtain ⟨Ba, haB, hBA, hBo, rest⟩ := hloc a ha
    obtain ⟨γ, hγ, hγB⟩ := exists_openDisc_subset_of_isOpen hO hBo haB
    exact ⟨γ, hγ, hγB.trans hBA, a, ha, Ba, hγB, hBA, rest⟩
  obtain ⟨p, hp, hpP⟩ := exists_isOPartition₁_of_local A P hP hloc'
  refine ⟨p, hp, fun a ha => ⟨(hpP a ha).1, ?_⟩⟩
  obtain ⟨-, -, Ba, hD, -, α, hα, hq, hmono, hivt⟩ := (hpP a ha).2
  exact discToDiscOn_of_quotients hO hα hq hmono hivt (hp.1 a ha) hD

end IntegrationTCVF.Section2
