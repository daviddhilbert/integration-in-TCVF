module

public import TCVFSection2.OMinimalFacts

/-!
# Lemma 2.41 from the hypotheses of the paper

`DiscToDisc` proves Lemma 2.41 from the conclusions of the o-minimal first steps of its proof on
each interval `B_a`: strict monotonicity, the intermediate value property, and the common value of
the difference quotients. This module derives those steps, so that Lemma 2.41 assumes only what
the paper's statement assumes, together with `Section2Inputs` (derived in canonical models from the
first paper's hypotheses by `CanonicalQEModel.section2Inputs`).

On each side of `a`, monotonicity (first paper, Corollary 3.4) makes `f` equal to a function `g`
definable in the language of `T` on a one-sided interval at `a`, and the first paper's o-minimal
calculus input gives, on a cell next to `a`, the mean value theorem and the intermediate value
property for `g`, with the derivative of `g` equal to that of `f` (`side_data_right`,
`side_data_left`). Hence the difference quotients on each side have the value `α` of `f'`.
Continuity at `a` extends the intermediate value property and the value of the quotients across
`a` (`glue_at_point`); there the paper's bounds `b < f' < b'` are not needed: since `f` is
monotone, `f(y) - f(a)` and `f(a) - f(x)` have the same sign for `x < a < y`, and the value of
such a sum is the larger of the two values.

The paper's hypothesis "`val ∘ f'` is constant on `B_a ∖ a`" is used in the form "every derivative
of `f` at a point of `B_a ∖ a` has value `α`", with the first paper's derivative
`HasOrderDerivativeAt`; this is weaker, since existence of `f'` is not assumed.
-/

public section

noncomputable section

set_option linter.style.haveILetI false

namespace IntegrationTCVF.Section2

open FirstOrder FirstOrder.Language GeneralizedEuler.Section2 GeneralizedEuler.Section3
  GeneralizedEuler.Section5 Set Filter Topology

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}

section Side

/-- On an open interval where `f` agrees with a function having the mean value property and
derivatives on a larger set, the difference quotients of `f` have the value of `f'`. -/
theorem side_quotients {f g d : K → K} {C : Set K} {p q : K}
    (hJ : Ioo p q ⊆ C) (hfg : ∀ x ∈ Ioo p q, f x = g x)
    (hmvt : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → ∃ c ∈ uIcc x y, g x - g y = d c * (x - y))
    (hder : (∀ x ∈ C, HasOrderDerivativeAt g x (d x)) ∨ (∀ x ∈ C, d x = 0))
    (hinj : InjOn f (Ioo p q)) {α : O.ValueGroup}
    (hα : ∀ x ∈ Ioo p q, ∀ e, HasOrderDerivativeAt f x e → O.valuation e = α) :
    ∀ x ∈ Ioo p q, ∀ y ∈ Ioo p q, O.valuation (f y - f x) = O.valuation (y - x) * α := by
  intro x hx y hy
  by_cases hxy : x = y
  · subst hxy
    simp
  obtain ⟨c, hc, hgc⟩ := hmvt y (hJ hy) x (hJ hx) (Ne.symm hxy)
  have hcJ : c ∈ Ioo p q := ordConnected_Ioo.uIcc_subset hy hx hc
  have hfeq : f y - f x = d c * (y - x) := by
    rw [hfg y hy, hfg x hx]
    exact hgc
  rcases hder with hd | hd
  · have hdc : HasOrderDerivativeAt f c (d c) := by
      refine HasOrderDerivativeAt.congr_of_eqOn (r := min (c - p) (q - c))
        (lt_min (sub_pos.mpr hcJ.1) (sub_pos.mpr hcJ.2)) (hd c (hJ hcJ)) fun z hz => hfg z ⟨?_, ?_⟩
      · linarith [hz.1, min_le_left (c - p) (q - c)]
      · linarith [hz.2, min_le_right (c - p) (q - c)]
    rw [hfeq, map_mul, hα c hcJ _ hdc, mul_comm]
  · exfalso
    rw [hd c (hJ hcJ), zero_mul, sub_eq_zero] at hfeq
    exact hxy (hinj hx hy hfeq.symm)

omit [Field K] [IsStrictOrderedRing K] in
/-- The intermediate value property passes to a function agreeing on an open interval. -/
theorem side_ivt {f g : K → K} {C : Set K} {p q : K} (hJ : Ioo p q ⊆ C)
    (hfg : ∀ x ∈ Ioo p q, f x = g x)
    (hivt : ∀ a ∈ C, ∀ b ∈ C, ∀ w ∈ uIcc (g a) (g b), ∃ c ∈ uIcc a b, g c = w) :
    HasIVTOn f (Ioo p q) := by
  intro x hx y hy hxy hsub w hw
  rw [hfg x hx, hfg y hy] at hw
  obtain ⟨c, hc, hgc⟩ := hivt x (hJ hx) y (hJ hy) w hw
  rw [uIcc_of_le hxy] at hc
  exact ⟨c, hc, (hfg c (hsub hc)).trans hgc⟩

omit [Field K] [IsStrictOrderedRing K] in
theorem HasIVTOn.mono {f : K → K} {J J' : Set K} (h : HasIVTOn f J) (hJ : J' ⊆ J) :
    HasIVTOn f J' :=
  fun x hx y hy hxy hsub w hw => h x (hJ hx) y (hJ hy) hxy (hsub.trans hJ) w hw

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem max_mul_right' (r s α : O.ValueGroup) : max (r * α) (s * α) = max r s * α := by
  rcases le_total r s with h | h
  · rw [max_eq_right h, max_eq_right (mul_le_mul_left h α)]
  · rw [max_eq_left h, max_eq_left (mul_le_mul_left h α)]

end Side

section Glue

variable [TopologicalSpace K] [OrderTopology K]

/-- The intermediate value property on `[x, a]` from the property on `(p, a)` and continuity at
`a`. -/
private theorem ivt_to_right_end {f : K → K} {p a : K} (hcont : ContinuousAt f a)
    (hivt : HasIVTOn f (Ioo p a)) {x : K} (hx : x ∈ Ioo p a) {w : K} (hw : w ∈ uIcc (f x) (f a)) :
    ∃ c ∈ Icc x a, f c = w := by
  by_cases hwa : w = f a
  · exact ⟨a, right_mem_Icc.mpr hx.2.le, hwa.symm⟩
  have hT : Tendsto f (𝓝[<] a) (𝓝 (f a)) := hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ z in 𝓝[<] a, z ∈ Ioo x a := Ioo_mem_nhdsLT hx.2
  rcases lt_or_gt_of_ne hwa with hlt | hgt
  · obtain ⟨z, hz, hzI⟩ := ((hT.eventually (lt_mem_nhds hlt)).and hev).exists
    have hxw : f x ≤ w := by
      rcases mem_uIcc.mp hw with h | h
      · exact h.1
      · exact absurd h.1 (not_le.mpr hlt)
    have hzJ : z ∈ Ioo p a := ⟨hx.1.trans hzI.1, hzI.2⟩
    obtain ⟨c, hc, hfc⟩ := hivt x hx z hzJ hzI.1.le (ordConnected_Ioo.out hx hzJ) w
      (mem_uIcc.mpr (Or.inl ⟨hxw, hz.le⟩))
    exact ⟨c, ⟨hc.1, hc.2.trans hzI.2.le⟩, hfc⟩
  · obtain ⟨z, hz, hzI⟩ := ((hT.eventually (gt_mem_nhds hgt)).and hev).exists
    have hxw : w ≤ f x := by
      rcases mem_uIcc.mp hw with h | h
      · exact absurd h.2 (not_le.mpr hgt)
      · exact h.2
    have hzJ : z ∈ Ioo p a := ⟨hx.1.trans hzI.1, hzI.2⟩
    obtain ⟨c, hc, hfc⟩ := hivt x hx z hzJ hzI.1.le (ordConnected_Ioo.out hx hzJ) w
      (mem_uIcc.mpr (Or.inr ⟨hz.le, hxw⟩))
    exact ⟨c, ⟨hc.1, hc.2.trans hzI.2.le⟩, hfc⟩

/-- The intermediate value property on `[a, y]` from the property on `(a, q)` and continuity at
`a`. -/
private theorem ivt_from_left_end {f : K → K} {a q : K} (hcont : ContinuousAt f a)
    (hivt : HasIVTOn f (Ioo a q)) {y : K} (hy : y ∈ Ioo a q) {w : K} (hw : w ∈ uIcc (f a) (f y)) :
    ∃ c ∈ Icc a y, f c = w := by
  by_cases hwa : w = f a
  · exact ⟨a, left_mem_Icc.mpr hy.1.le, hwa.symm⟩
  have hT : Tendsto f (𝓝[>] a) (𝓝 (f a)) := hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ z in 𝓝[>] a, z ∈ Ioo a y := Ioo_mem_nhdsGT hy.1
  rcases lt_or_gt_of_ne hwa with hlt | hgt
  · obtain ⟨z, hz, hzI⟩ := ((hT.eventually (lt_mem_nhds hlt)).and hev).exists
    have hyw : f y ≤ w := by
      rcases mem_uIcc.mp hw with h | h
      · exact absurd h.1 (not_le.mpr hlt)
      · exact h.1
    have hzJ : z ∈ Ioo a q := ⟨hzI.1, hzI.2.trans hy.2⟩
    obtain ⟨c, hc, hfc⟩ := hivt z hzJ y hy hzI.2.le (ordConnected_Ioo.out hzJ hy) w
      (mem_uIcc.mpr (Or.inr ⟨hyw, hz.le⟩))
    exact ⟨c, ⟨hzI.1.le.trans hc.1, hc.2⟩, hfc⟩
  · obtain ⟨z, hz, hzI⟩ := ((hT.eventually (gt_mem_nhds hgt)).and hev).exists
    have hyw : w ≤ f y := by
      rcases mem_uIcc.mp hw with h | h
      · exact h.2
      · exact absurd h.2 (not_le.mpr hgt)
    have hzJ : z ∈ Ioo a q := ⟨hzI.1, hzI.2.trans hy.2⟩
    obtain ⟨c, hc, hfc⟩ := hivt z hzJ y hy hzI.2.le (ordConnected_Ioo.out hzJ hy) w
      (mem_uIcc.mpr (Or.inl ⟨hz.le, hyw⟩))
    exact ⟨c, ⟨hzI.1.le.trans hc.1, hc.2⟩, hfc⟩

/-- The intermediate value property across `a`. -/
theorem hasIVTOn_glue {f : K → K} {a ε : K} (hcont : ContinuousAt f a)
    (hl : HasIVTOn f (Ioo (a - ε) a)) (hr : HasIVTOn f (Ioo a (a + ε))) :
    HasIVTOn f (Ioo (a - ε) (a + ε)) := by
  intro x hx y hy hxy hsub w hw
  rcases lt_or_ge y a with hya | hay
  · exact hl x ⟨hx.1, hxy.trans_lt hya⟩ y ⟨hy.1, hya⟩ hxy
      (ordConnected_Ioo.out ⟨hx.1, hxy.trans_lt hya⟩ ⟨hy.1, hya⟩) w hw
  rcases lt_or_ge a x with hax | hxa
  · exact hr x ⟨hax, hx.2⟩ y ⟨hax.trans_le hxy, hy.2⟩ hxy
      (ordConnected_Ioo.out ⟨hax, hx.2⟩ ⟨hax.trans_le hxy, hy.2⟩) w hw
  rcases uIcc_subset_uIcc_union_uIcc (b := f a) hw with h | h
  · rcases hxa.lt_or_eq with hlt | heq
    · obtain ⟨c, hc, hfc⟩ := ivt_to_right_end hcont hl ⟨hx.1, hlt⟩ h
      exact ⟨c, ⟨hc.1, hc.2.trans hay⟩, hfc⟩
    · subst heq
      rw [uIcc_self] at h
      exact ⟨x, left_mem_Icc.mpr hxy, h.symm⟩
  · rcases hay.lt_or_eq with hlt | heq
    · obtain ⟨c, hc, hfc⟩ := ivt_from_left_end hcont hr ⟨hlt, hy.2⟩ h
      exact ⟨c, ⟨hxa.trans hc.1, hc.2⟩, hfc⟩
    · subst heq
      rw [uIcc_self] at h
      exact ⟨_, right_mem_Icc.mpr hxy, h.symm⟩

variable (hO : IsOrderConvex O) {c : K} (hc0 : c ≠ 0) (hc : O.valuation c < 1)
include hO hc0 hc

/-- The value of the quotient between `a` and a point on its right, by continuity at `a`. -/
private theorem quotient_right_end {f : K → K} {a q : K} (hcont : ContinuousAt f a)
    {α : O.ValueGroup}
    (hQ : ∀ x ∈ Ioo a q, ∀ y ∈ Ioo a q, O.valuation (f y - f x) = O.valuation (y - x) * α)
    {y : K} (hy : y ∈ Ioo a q) (hne : f y ≠ f a) :
    O.valuation (f y - f a) = O.valuation (y - a) * α := by
  have h1 : Tendsto (fun z => f y - f z) (𝓝[>] a) (𝓝 (f y - f a)) :=
    tendsto_const_nhds.sub (hcont.tendsto.mono_left nhdsWithin_le_nhds)
  have h2 : Tendsto (fun z => y - z) (𝓝[>] a) (𝓝 (y - a)) :=
    tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds)
  have e1 := h1.eventually (eventually_valuation_eq hO hc0 hc (sub_ne_zero.mpr hne))
  have e2 := h2.eventually (eventually_valuation_eq hO hc0 hc (sub_ne_zero.mpr hy.1.ne'))
  obtain ⟨z, hz1, hz2, hz⟩ := (e1.and (e2.and (Ioo_mem_nhdsGT hy.1))).exists
  rw [← hz1, ← hz2]
  exact hQ z ⟨hz.1, hz.2.trans hy.2⟩ y hy

/-- The value of the quotient between a point on the left of `a` and `a`. -/
private theorem quotient_left_end {f : K → K} {p a : K} (hcont : ContinuousAt f a)
    {α : O.ValueGroup}
    (hQ : ∀ x ∈ Ioo p a, ∀ y ∈ Ioo p a, O.valuation (f y - f x) = O.valuation (y - x) * α)
    {x : K} (hx : x ∈ Ioo p a) (hne : f a ≠ f x) :
    O.valuation (f a - f x) = O.valuation (a - x) * α := by
  have h1 : Tendsto (fun z => f z - f x) (𝓝[<] a) (𝓝 (f a - f x)) :=
    (hcont.tendsto.mono_left nhdsWithin_le_nhds).sub tendsto_const_nhds
  have h2 : Tendsto (fun z => z - x) (𝓝[<] a) (𝓝 (a - x)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).sub tendsto_const_nhds
  have e1 := h1.eventually (eventually_valuation_eq hO hc0 hc (sub_ne_zero.mpr hne))
  have e2 := h2.eventually (eventually_valuation_eq hO hc0 hc (sub_ne_zero.mpr hx.2.ne'))
  obtain ⟨z, hz1, hz2, hz⟩ := (e1.and (e2.and (Ioo_mem_nhdsLT hx.2))).exists
  rw [← hz1, ← hz2]
  exact hQ x hx z ⟨hx.1.trans hz.1, hz.2⟩

/-- **Gluing at `a`.** If `f` is continuous at `a`, injective near `a`, and on each side of `a`
has the intermediate value property and difference quotients of value `α`, then on the whole
interval it is strictly monotone, has the intermediate value property, and all its difference
quotients have value `α`. -/
theorem glue_at_point {f : K → K} {a ε : K} (hcont : ContinuousAt f a)
    (hinj : InjOn f (Ioo (a - ε) (a + ε))) {α : O.ValueGroup}
    (hQl : ∀ x ∈ Ioo (a - ε) a, ∀ y ∈ Ioo (a - ε) a,
      O.valuation (f y - f x) = O.valuation (y - x) * α)
    (hQr : ∀ x ∈ Ioo a (a + ε), ∀ y ∈ Ioo a (a + ε),
      O.valuation (f y - f x) = O.valuation (y - x) * α)
    (hIl : HasIVTOn f (Ioo (a - ε) a)) (hIr : HasIVTOn f (Ioo a (a + ε))) :
    HasIVTOn f (Ioo (a - ε) (a + ε)) ∧
      (StrictMonoOn f (Ioo (a - ε) (a + ε)) ∨ StrictAntiOn f (Ioo (a - ε) (a + ε))) ∧
      ∀ x ∈ Ioo (a - ε) (a + ε), ∀ y ∈ Ioo (a - ε) (a + ε),
        O.valuation (f y - f x) = O.valuation (y - x) * α := by
  set J := Ioo (a - ε) (a + ε) with hJ
  have hivt := hasIVTOn_glue hcont hIl hIr
  have hmono := strictMonoOn_or_strictAntiOn_of_injOn ordConnected_Ioo hinj hivt
  refine ⟨hivt, hmono, ?_⟩
  -- the statement for `x < y`
  have ordered : ∀ x ∈ J, ∀ y ∈ J, x < y →
      O.valuation (f y - f x) = O.valuation (y - x) * α := by
    intro x hx y hy hxy
    have hne : f y ≠ f x := fun h => hxy.ne' (hinj hy hx h)
    rcases lt_or_ge y a with hya | hay
    · exact hQl x ⟨hx.1, hxy.trans hya⟩ y ⟨hy.1, hya⟩
    rcases lt_or_ge a x with hax | hxa
    · exact hQr x ⟨hax, hx.2⟩ y ⟨hax.trans hxy, hy.2⟩
    have haJ : a ∈ J := ⟨by linarith [hx.1], by linarith [hy.2]⟩
    rcases hxa.lt_or_eq with hxa' | hxa'
    · rcases hay.lt_or_eq with hay' | hay'
      · -- `x < a < y`: two summands of the same sign
        have hl := quotient_left_end hO hc0 hc hcont hQl ⟨hx.1, hxa'⟩
          (fun h => hxa'.ne (hinj hx haJ h.symm))
        have hr := quotient_right_end hO hc0 hc hcont hQr ⟨hay', hy.2⟩
          (fun h => hay'.ne' (hinj hy haJ h))
        have hyx : O.valuation (y - x) = max (O.valuation (y - a)) (O.valuation (a - x)) := by
          rw [← valuation_add_of_nonneg hO (sub_nonneg.mpr hay) (sub_nonneg.mpr hxa)]
          ring_nf
        rcases hmono with hm | hm
        · have h1 : f a ≤ f y := (hm haJ hy hay').le
          have h2 : f x ≤ f a := (hm hx haJ hxa').le
          rw [show f y - f x = (f y - f a) + (f a - f x) by ring,
            valuation_add_of_nonneg hO (sub_nonneg.mpr h1) (sub_nonneg.mpr h2), hl, hr, hyx,
            max_mul_right']
        · have h1 : f y ≤ f a := (hm haJ hy hay').le
          have h2 : f a ≤ f x := (hm hx haJ hxa').le
          rw [← Valuation.map_neg, show -(f y - f x) = (f x - f a) + (f a - f y) by ring,
            valuation_add_of_nonneg hO (sub_nonneg.mpr h2) (sub_nonneg.mpr h1),
            ← Valuation.map_neg, ← Valuation.map_neg (x := f a - f y),
            show -(f x - f a) = f a - f x by ring, show -(f a - f y) = f y - f a by ring, hl, hr,
            hyx, max_comm, max_mul_right']
      · subst hay'
        exact quotient_left_end hO hc0 hc hcont hQl ⟨hx.1, hxa'⟩ hne
    · subst hxa'
      exact quotient_right_end hO hc0 hc hcont hQr ⟨hxy, hy.2⟩ hne
  intro x hx y hy
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · exact ordered x hx y hy hxy
  · simp
  · rw [← Valuation.map_neg, neg_sub, ordered y hy x hx hyx, ← Valuation.map_neg (x := x - y),
      neg_sub]

end Glue

section Assembly

universe w

variable {K : Type w} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [TopologicalSpace K]
  [OrderTopology K] {L : Language.{w, w}} [L.Structure K] {E : Type w} {O : ValuationSubring K}
  [L.Structure (Residue O)] {hO : IsOrderConvex O} {power : E → RV0 O → RV0 O}
  {F : OrderedFieldTerms L}

omit [Field K] [IsStrictOrderedRing K] [TopologicalSpace K] [OrderTopology K] in
theorem IsUnaryCell.ordConnected {c : Set K} (h : IsUnaryCell c) : c.OrdConnected := by
  rcases h with rfl | ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
  · exact ordConnected_univ
  · exact ordConnected_singleton
  · exact ordConnected_Iio
  · exact ordConnected_Ioi
  · exact ordConnected_Ioo

omit [OrderTopology K] in
/-- The calculus data of a function definable in the language of `T` on a one-sided interval at a
point: a piece of the first paper's calculus partition contains `(a, a + ε)`, or `(a - ε, a)`. -/
private theorem pure_piece (h : Section2Inputs K L O hO power F) {g : K → K}
    (hg : (Set.univ : Set K).DefinableFun L (fun v : Unit → K => g (v ()))) (right : Bool)
    {a b : K} (hab : if right then a < b else b < a) :
    ∃ ε, 0 < ε ∧ ∃ (C : Set K) (d : K → K),
      (if right then Ioo a (a + ε) else Ioo (a - ε) a) ⊆ C ∧
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → ∃ c ∈ uIcc x y, g x - g y = d c * (x - y)) ∧
      ((∀ x ∈ C, HasOrderDerivativeAt g x (d x)) ∨ (∀ x ∈ C, d x = 0)) ∧
      (∀ x ∈ C, ∀ y ∈ C, ∀ w ∈ uIcc (g x) (g y), ∃ c ∈ uIcc x y, g c = w) := by
  classical
  obtain ⟨m, C, d, hcov, hC⟩ := h.calculus g hg
  have hcells (j : Fin m) := h.omin (C j) (hC j).1
  choose cells hcellsC hcellsEq using hcells
  let ι := Σ j : Fin m, (cells j : Set (Set K))
  let D : ι → Set K := fun i => i.2.val
  have hD (i : ι) : (D i).OrdConnected := IsUnaryCell.ordConnected (hcellsC i.1 i.2.val i.2.property)
  have hDC (i : ι) : D i ⊆ C i.1 := by
    intro x hx
    rw [hcellsEq i.1]
    exact mem_biUnion i.2.property hx
  have hcovD (S : Set K) : S ⊆ ⋃ i, D i := by
    intro x _
    obtain ⟨j, hj, -⟩ := hcov x
    rw [hcellsEq j] at hj
    obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.mp hj
    exact mem_iUnion.mpr ⟨⟨j, c, hc⟩, hxc⟩
  cases right with
  | true =>
    obtain ⟨i, ε, hε, hsub⟩ := exists_Ioo_right_subset_of_cover hD (u := b) (by simpa using hab)
      (hcovD _)
    exact ⟨ε, hε, C i.1, d i.1, by simpa using hsub.trans (hDC i), (hC i.1).2.2.2.1,
      (hC i.1).2.2.1, (hC i.1).2.2.2.2⟩
  | false =>
    obtain ⟨i, ε, hε, hsub⟩ := exists_Ioo_left_subset_of_cover hD (l := b) (by simpa using hab)
      (hcovD _)
    exact ⟨ε, hε, C i.1, d i.1, by simpa using hsub.trans (hDC i), (hC i.1).2.2.2.1,
      (hC i.1).2.2.1, (hC i.1).2.2.2.2⟩

omit [OrderTopology K] in
/-- The graph of a definable function on an open interval inside its domain. -/
private theorem graph_on_interval (h : Section2Inputs K L O hO power F) {A : Set K} {f : K → K}
    (hf : letI := convexStructure O L
      Def (convexLanguage L) {w : Fin 1 ⊕ Fin 1 → K | w (Sum.inl 0) ∈ A ∧ f (w (Sum.inl 0)) = w (Sum.inr 0)})
    {p q : K} (hsub : Ioo p q ⊆ A) :
    DefinableRelation (canonicalStructure (L := L) O hO power)
      (topSubstructure (L := L) (O := O) (hO := hO) (power := power)).carrier
      (fun a b : fieldAssignment 1 (CanonicalSort O) => a .vf 0 ∈ Ioo p q ∧ f (a .vf 0) = b .vf 0) := by
  letI := convexStructure O L
  have H := h.curve
  have hI : Def (convexLanguage L)
      {w : Fin 1 ⊕ Fin 1 → K | p < w (Sum.inl 0) ∧ w (Sum.inl 0) < q} :=
    (H.def_lt (isDefTerm_const p) (isDefTerm_coord _)).inter
      (H.def_lt (isDefTerm_coord _) (isDefTerm_const q))
  have hD := definableRelation_of_convexDefinable (hO := hO) (power := power) F.minusOne
    h.terms.realize_minusOne (Q := Set.univ) (hI.inter hf)
    (topSubstructure (L := L) (O := O) (hO := hO) (power := power)).carrier (fun x _ => trivial)
  refine hD.congr fun x y => ?_
  simp only [mem_inter_iff, mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr, mem_Ioo]
  constructor
  · rintro ⟨hxI, -, hfx⟩
    exact ⟨hxI, hfx⟩
  · rintro ⟨hxI, hfx⟩
    exact ⟨hxI, hsub hxI, hfx⟩

omit [OrderTopology K] in
/-- The steps of the proof of Lemma 2.41 on one side of `a`: on a one-sided interval at `a` the
difference quotients of `f` have the value `α` of `f'`, and `f` has the intermediate value
property. -/
theorem side_data (h : Section2Inputs K L O hO power F) {A : Set K} {f : K → K}
    (hf : letI := convexStructure O L
      Def (convexLanguage L) {w : Fin 1 ⊕ Fin 1 → K | w (Sum.inl 0) ∈ A ∧ f (w (Sum.inl 0)) = w (Sum.inr 0)})
    (hinj : InjOn f A) (right : Bool) {a b : K} (hab : if right then a < b else b < a)
    (hsub : (if right then Ioo a b else Ioo b a) ⊆ A) {α : O.ValueGroup}
    (hα : ∀ x ∈ (if right then Ioo a b else Ioo b a), ∀ e, HasOrderDerivativeAt f x e →
      O.valuation e = α) :
    ∃ ε, 0 < ε ∧ (if right then Ioo a (a + ε) else Ioo (a - ε) a) ⊆
        (if right then Ioo a b else Ioo b a) ∧
      (∀ x ∈ (if right then Ioo a (a + ε) else Ioo (a - ε) a),
        ∀ y ∈ (if right then Ioo a (a + ε) else Ioo (a - ε) a),
          O.valuation (f y - f x) = O.valuation (y - x) * α) ∧
      HasIVTOn f (if right then Ioo a (a + ε) else Ioo (a - ε) a) := by
  classical
  set I := (if right then Ioo a b else Ioo b a) with hI
  have hIdef : DefinableRelation (canonicalStructure (L := L) O hO power)
      (topSubstructure (L := L) (O := O) (hO := hO) (power := power)).carrier
      (fun x y : fieldAssignment 1 (CanonicalSort O) => x .vf 0 ∈ I ∧ f (x .vf 0) = y .vf 0) := by
    cases right
    · exact graph_on_interval h hf hsub
    · exact graph_on_interval h hf hsub
  obtain ⟨m, D, hcov, hD⟩ := h.mono I f hIdef
  have hDconv (i : Fin m) : (D i).OrdConnected := by
    obtain ⟨-, lo, hi, -, -, hlohi⟩ := (hD i).2.1
    rw [hlohi]
    exact valuativeInterval_ordConnected lo hi
  have hcovI : I ⊆ ⋃ i, D i := fun x hx => mem_iUnion.mpr (hcov x hx).exists
  -- a monotone piece next to `a`, with its pure branch
  obtain ⟨i, ε₁, hε₁, hsub₁⟩ : ∃ i, ∃ ε, 0 < ε ∧
      (if right then Ioo a (a + ε) else Ioo (a - ε) a) ⊆ D i := by
    cases right
    · simpa using exists_Ioo_left_subset_of_cover hDconv (by simpa using hab) (by simpa [hI] using hcovI)
    · simpa using exists_Ioo_right_subset_of_cover hDconv (by simpa using hab) (by simpa [hI] using hcovI)
  obtain ⟨hDI, -, ⟨g, hg, hgf⟩, -⟩ := hD i
  obtain ⟨ε₂, hε₂, C, d, hsub₂, hmvt, hder, hivt⟩ := pure_piece h hg right
    (a := a) (b := if right then a + ε₁ else a - ε₁) (by cases right <;> simp [hε₁])
  set ε := min ε₁ ε₂ with hε
  have hε0 : 0 < ε := lt_min hε₁ hε₂
  set J := (if right then Ioo a (a + ε) else Ioo (a - ε) a) with hJ
  have hJ₁ : J ⊆ D i := by
    refine Subset.trans ?_ hsub₁
    cases right
    · exact Ioo_subset_Ioo_left (by linarith [min_le_left ε₁ ε₂])
    · exact Ioo_subset_Ioo_right (by linarith [min_le_left ε₁ ε₂])
  have hJ₂ : J ⊆ C := by
    refine Subset.trans ?_ hsub₂
    cases right
    · exact Ioo_subset_Ioo_left (by linarith [min_le_right ε₁ ε₂])
    · exact Ioo_subset_Ioo_right (by linarith [min_le_right ε₁ ε₂])
  have hJI : J ⊆ I := hJ₁.trans hDI
  have hfg : ∀ x ∈ J, f x = g x := fun x hx => (hgf (hJ₁ hx)).symm
  refine ⟨ε, hε0, hJI, ?_, ?_⟩
  · cases right
    · exact side_quotients hJ₂ hfg hmvt hder (hinj.mono (hJI.trans hsub))
        fun x hx => hα x (hJI hx)
    · exact side_quotients hJ₂ hfg hmvt hder (hinj.mono (hJI.trans hsub))
        fun x hx => hα x (hJI hx)
  · cases right
    · exact side_ivt hJ₂ hfg hivt
    · exact side_ivt hJ₂ hfg hivt

/-- The data of the proof of Lemma 2.41 at one point `a`: an interval around `a` inside `A` on
which `f` is strictly monotone, has the intermediate value property and difference quotients of
one nonzero value `α`, which is also the value of every derivative of `f` away from `a`. -/
theorem local_quotient_data (h : Section2Inputs K L O hO power F)
    {A : Set K} (hA : IsOpen A) {f : K → K}
    (hf : letI := convexStructure O L
      Def (convexLanguage L) {w : Fin 1 ⊕ Fin 1 → K | w (Sum.inl 0) ∈ A ∧ f (w (Sum.inl 0)) = w (Sum.inr 0)})
    (hcont : ContinuousOn f A) (hinj : InjOn f A) {a : K} (ha : a ∈ A) {l u : K}
    (hlu₀ : a ∈ Ioo l u) (hlu : Ioo l u ⊆ A) {α : O.ValueGroup}
    (hα : ∀ x ∈ Ioo l u, x ≠ a → ∀ e, HasOrderDerivativeAt f x e → O.valuation e = α) :
    ∃ ε, 0 < ε ∧ Ioo (a - ε) (a + ε) ⊆ Ioo l u ∧ α ≠ 0 ∧
      HasIVTOn f (Ioo (a - ε) (a + ε)) ∧
      (StrictMonoOn f (Ioo (a - ε) (a + ε)) ∨ StrictAntiOn f (Ioo (a - ε) (a + ε))) ∧
      ∀ x ∈ Ioo (a - ε) (a + ε), ∀ y ∈ Ioo (a - ε) (a + ε),
        O.valuation (f y - f x) = O.valuation (y - x) * α := by
  obtain ⟨c, hc0, hc⟩ := h.nontrivial
  obtain ⟨hla, hau⟩ := hlu₀
  obtain ⟨εr, hεr, hsubr, hQr, hIr⟩ := side_data h hf hinj true (a := a) (b := u) (by simpa using hau)
    (by simpa using (Ioo_subset_Ioo_left hla.le).trans hlu)
    (α := α) (by
      simp only [ite_true]
      exact fun x hx => hα x ⟨hla.trans hx.1, hx.2⟩ hx.1.ne')
  obtain ⟨εl, hεl, hsubl, hQl, hIl⟩ := side_data h hf hinj false (a := a) (b := l) (by simpa using hla)
    (by simpa using (Ioo_subset_Ioo_right hau.le).trans hlu)
    (α := α) (by
      simp only [Bool.false_eq_true, ite_false]
      exact fun x hx => hα x ⟨hx.1, hx.2.trans hau⟩ hx.2.ne)
  simp only [ite_true, Bool.false_eq_true, ite_false] at hsubr hQr hIr hsubl hQl hIl
  set ε := min εr εl with hε
  have hε0 : 0 < ε := lt_min hεr hεl
  have hJlu : Ioo (a - ε) (a + ε) ⊆ Ioo l u := by
    intro x hx
    rcases lt_trichotomy x a with hxa | rfl | hax
    · have := hsubl (show x ∈ Ioo (a - εl) a from
        ⟨by linarith [hx.1, min_le_right εr εl], hxa⟩)
      exact ⟨this.1, hxa.trans hau⟩
    · exact ⟨hla, hau⟩
    · have := hsubr (show x ∈ Ioo a (a + εr) from
        ⟨hax, by linarith [hx.2, min_le_left εr εl]⟩)
      exact ⟨hla.trans hax, this.2⟩
  have hJA := hJlu.trans hlu
  have hcontA : ContinuousAt f a := hcont.continuousAt (hA.mem_nhds ha)
  have hQl' : ∀ x ∈ Ioo (a - ε) a, ∀ y ∈ Ioo (a - ε) a,
      O.valuation (f y - f x) = O.valuation (y - x) * α := fun x hx y hy =>
    hQl x ⟨by linarith [hx.1, min_le_right εr εl], hx.2⟩ y
      ⟨by linarith [hy.1, min_le_right εr εl], hy.2⟩
  have hQr' : ∀ x ∈ Ioo a (a + ε), ∀ y ∈ Ioo a (a + ε),
      O.valuation (f y - f x) = O.valuation (y - x) * α := fun x hx y hy =>
    hQr x ⟨hx.1, by linarith [hx.2, min_le_left εr εl]⟩ y
      ⟨hy.1, by linarith [hy.2, min_le_left εr εl]⟩
  have hIl' : HasIVTOn f (Ioo (a - ε) a) :=
    hIl.mono (Ioo_subset_Ioo_left (by linarith [hε, min_le_right εr εl]))
  have hIr' : HasIVTOn f (Ioo a (a + ε)) :=
    hIr.mono (Ioo_subset_Ioo_right (by linarith [hε, min_le_left εr εl]))
  obtain ⟨hivt, hmono, hQ⟩ := glue_at_point hO hc0 hc hcontA (hinj.mono hJA) hQl' hQr' hIl' hIr'
  -- the value `α` is not `0`, since `f` is injective
  have hα0 : α ≠ 0 := by
    intro hα0
    have hy : a + ε / 2 ∈ Ioo (a - ε) (a + ε) := ⟨by linarith, by linarith⟩
    have ha' : a ∈ Ioo (a - ε) (a + ε) := ⟨by linarith, by linarith⟩
    have := hQ a ha' (a + ε / 2) hy
    rw [hα0, mul_zero, map_eq_zero, sub_eq_zero] at this
    exact (show a < a + ε / 2 by linarith).ne' (hinj (hJA hy) (hJA ha') this)
  exact ⟨ε, hε0, hJlu, hα0, hivt, hmono, hQ⟩

/-- **Lemma 2.41.** Let `f` be a continuous definable injection on an open set `A ⊆ VF` such that
every `a ∈ A` lies in an open interval `B_a ⊆ A` on which every derivative of `f` away from `a` has
one value `α`. Then `A` has an `𝔬`-partition such that `f` has dtdp on each of its discs. The
inputs are `Section2Inputs`, derived in canonical models by `CanonicalQEModel.section2Inputs`. -/
theorem exists_isOPartition₁_discToDisc_of_derivative (h : Section2Inputs K L O hO power F)
    {A : Set K} (hA : IsOpen A) {f : K → K}
    (hf : letI := convexStructure O L
      Def (convexLanguage L) {w : Fin 1 ⊕ Fin 1 → K | w (Sum.inl 0) ∈ A ∧ f (w (Sum.inl 0)) = w (Sum.inr 0)})
    (hcont : ContinuousOn f A) (hinj : InjOn f A)
    (hloc : ∀ a ∈ A, ∃ l u, a ∈ Ioo l u ∧ Ioo l u ⊆ A ∧ ∃ α : O.ValueGroup,
      ∀ x ∈ Ioo l u, x ≠ a → ∀ e, HasOrderDerivativeAt f x e → O.valuation e = α) :
    ∃ p : K → O.ValueGroup, IsOPartition₁ O A p ∧ ∀ a ∈ A, openDisc O a (p a) ⊆ A ∧
      GeneralizedEuler.Section3.DiscToDiscOn O (openDisc O a (p a)) (f '' openDisc O a (p a)) f
        (Function.invFunOn f (openDisc O a (p a))) := by
  obtain ⟨c, hc0, hc⟩ := h.nontrivial
  have : DenselyOrdered O.ValueGroup := denselyOrdered_valueGroup
    (fun x hx => exists_mul_self_eq_of_isOMinimal F h.terms h.omin hx) hc0 hc
  apply exists_isOPartition₁_discToDisc hO
  intro a ha
  obtain ⟨l, u, hlu₀, hlu, α, hα⟩ := hloc a ha
  obtain ⟨ε, hε0, hJlu, hα0, hivt, hmono, hQ⟩ :=
    local_quotient_data h hA hf hcont hinj ha hlu₀ hlu hα
  exact ⟨Ioo (a - ε) (a + ε), ⟨by linarith, by linarith⟩, hJlu.trans hlu, isOpen_Ioo, α, hα0, hQ,
    hmono, hivt⟩

end Assembly

end IntegrationTCVF.Section2
