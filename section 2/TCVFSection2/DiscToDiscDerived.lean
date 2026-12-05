module

public import TCVFSection2.OMinimalFacts

/-!
# Lemma 2.41 · A definable disc-to-disc partition

`exists_definable_isOPartition₁_discToDisc_of_derivative` gives an `𝔬`-partition on whose discs
a continuous definable injection has the disc-to-disc property. The graph of the partition
`p` is definable with parameters (`Def`, with all field elements allowed). Definition 2.34 asks
for an `𝔬`-partition definable over the base `S`, which the Lean statement does not track.
`exists_isOPartition₁_discToDisc_of_derivative` gives the geometric conclusion alone.
Both theorems use `Section2Inputs`, derived for canonical models by
`CanonicalQEModel.section2Inputs`.

Lean assumes less about the derivative than the paper does. On the punctured interval
`B_a ∖ {a}`, every derivative that exists in the sense of `HasOrderDerivativeAt` must have
one unsigned value `α`. Constancy of the signed value of `f'` on that punctured interval,
as assumed in the paper, implies this condition.

On each side of `a`, monotonicity (first paper, Corollary 3.4) makes `f` equal to a function `g`
definable in the language of `T` on a one-sided interval at `a`, and the first paper's o-minimal
calculus input gives, on a cell next to `a`, the mean value theorem and the intermediate value
property for `g`, with the derivative of `g` equal to that of `f` (`side_data`). Hence the
difference quotients on each side have the value `α` of `f'`.
Continuity at `a` extends the intermediate value property and the value of the quotients across
`a` (`glue_at_point`). Monotonicity gives `f(y) - f(a)` and `f(a) - f(x)` the same sign for
`x < a < y`, so the value of their sum is the larger of their two values.

The strict monotonicity, intermediate value property and common value of the difference
quotients give the disc-to-disc estimate in `DiscToDisc`.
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

/-- The intermediate value and difference-quotient conditions on the discs of Lemma 2.41. -/
private def goodQuotientDisc (O : ValuationSubring K) (f : K → K) (J : Set K) : Prop :=
  HasIVTOn f J ∧ ∃ α : O.ValueGroup, α ≠ 0 ∧
    ∀ x ∈ J, ∀ y ∈ J, O.valuation (f y - f x) = O.valuation (y - x) * α

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
/-- Universal quantification over finitely many field coordinates. -/
private theorem def_forall_coords {L' : Language} [L'.Structure K]
    {β γ : Type*} [Finite γ] {S : Set (β ⊕ γ → K)} (hS : Def L' S) :
    Def L' {v : β → K | ∀ z : γ → K, Sum.elim v z ∈ S} := by
  convert (Def.exists_coords hS.compl).compl using 1
  ext v
  simp only [mem_ofPred_eq, mem_compl_iff, not_exists, not_not]

/-- A nonempty set of nonzero values whose field ray has an upper end disc has a least upper
bound in the value group. -/
private theorem isLUB_of_allowedBelow {S : Set O.ValueGroup} (hO : IsOrderConvex O)
    [DenselyOrdered O.ValueGroup] (hne : S.Nonempty) (hS0 : 0 ∉ S)
    (e : ValuativeIntervalEnd (K := K)) (he : IsEndDisc O e.disc)
    (hS : ∀ x : K, (x ≤ 0 ∨ O.valuation x ∈ S) ↔ allowedBelow (some e) x) :
    ∃ s, IsLUB S s := by
  have representative {s : O.ValueGroup} (hs : s ≠ 0) :
      ∃ x : K, 0 < x ∧ O.valuation x = s := by
    obtain ⟨x, hx⟩ := O.valuation_surjective s
    exact ⟨|x|, abs_pos.mpr ((map_ne_zero _).mp (hx.symm ▸ hs)),
      (valuation_abs O x).trans hx⟩
  obtain ⟨s₀, hs₀⟩ := hne
  obtain ⟨x₀, hx₀, hv₀⟩ := representative (fun h => hS0 (h ▸ hs₀))
  have hx₀S := (hS x₀).mp (Or.inr (hv₀.symm ▸ hs₀))
  have hpositive : ∃ d ∈ e.disc, 0 < d := by
    obtain ⟨D, b⟩ := e
    cases b
    · obtain ⟨d, hd⟩ : D.Nonempty := by
        rcases he with ⟨c, rfl⟩ | ⟨c, r, hr, rfl | rfl⟩
        · exact ⟨c, mem_singleton c⟩
        · exact ⟨c, mem_openDisc_center O hr c⟩
        · exact ⟨c, mem_closedDisc_center O r c⟩
      exact ⟨d, hd, hx₀.trans (hx₀S d hd)⟩
    · obtain ⟨d, hd, hxd⟩ := hx₀S
      exact ⟨d, hd, hx₀.trans_le hxd⟩
  have lub (s : O.ValueGroup)
      (hub : ∀ x : K, 0 < x → allowedBelow (some e) x → O.valuation x ≤ s)
      (hlb : ∀ x : K, 0 < x → O.valuation x < s → allowedBelow (some e) x) :
      IsLUB S s := by
    refine ⟨?_, ?_⟩
    · intro r hr
      obtain ⟨x, hx, hval⟩ := representative (fun h => hS0 (h ▸ hr))
      rw [← hval]
      exact hub x hx ((hS x).mp (Or.inr (hval.symm ▸ hr)))
    · intro b hb
      by_contra! hbs
      obtain ⟨r, hbr, hrs⟩ := exists_between hbs
      obtain ⟨x, hx, hval⟩ := representative (zero_lt_iff.mp (zero_le.trans_lt hbr))
      have hmem := ((hS x).mpr (hlb x hx (hval ▸ hrs))).resolve_left hx.not_ge
      exact hbr.not_ge (hb (hval ▸ hmem))
  have constant (s : O.ValueGroup) (hs : ∀ d ∈ e.disc, O.valuation d = s) : IsLUB S s := by
    obtain ⟨d₀, hd₀, hpos₀⟩ := hpositive
    refine lub s (fun x hx h => ?_) (fun x hx h => ?_)
    · obtain ⟨D, b⟩ := e
      have hle : ∃ d ∈ D, x ≤ d := by
        cases b
        · exact ⟨d₀, hd₀, (h d₀ hd₀).le⟩
        · exact h
      obtain ⟨d, hd, hxd⟩ := hle
      rw [← hs d hd]
      exact valuation_le_of_abs_le_abs O hO (by
        simpa [abs_of_pos hx, abs_of_pos (hx.trans_le hxd)] using hxd)
    · have hlt (d : K) (hd : d ∈ e.disc) (hpos : 0 < d) : x < d := by
        rw [← hs d hd] at h
        simpa [abs_of_pos hx, abs_of_pos hpos] using abs_lt_abs_of_valuation_lt hO h
      obtain ⟨D, b⟩ := e
      cases b
      · intro d hd
        exact hlt d hd (hx₀.trans (hx₀S d hd))
      · exact ⟨d₀, hd₀, (hlt d₀ hd₀ hpos₀).le⟩
  have centered (r : O.ValueGroup) (hzero : 0 ∈ e.disc)
      (hsub : openDisc O 0 r ⊆ e.disc) (hsup : e.disc ⊆ closedDisc O 0 r) :
      IsLUB S r := by
    obtain ⟨D, b⟩ := e
    cases b
    · exact False.elim (hx₀.not_gt (hx₀S 0 hzero))
    · refine lub r (fun x hx h => ?_) (fun x hx h => ?_)
      · obtain ⟨d, hd, hxd⟩ := h
        apply le_trans (valuation_le_of_abs_le_abs O hO ?_) (show O.valuation d ≤ r by
          simpa [closedDisc] using hsup hd)
        simpa [abs_of_pos hx, abs_of_pos (hx.trans_le hxd)] using hxd
      · obtain ⟨s, hxs, hsr⟩ := exists_between h
        obtain ⟨d, hd, hv⟩ := representative (zero_lt_iff.mp (zero_le.trans_lt hxs))
        refine ⟨d, hsub (by simpa [openDisc, hv] using hsr), ?_⟩
        exact (show x < d by
          simpa [abs_of_pos hx, abs_of_pos hd, hv] using
            (abs_lt_abs_of_valuation_lt hO (show O.valuation x < O.valuation d by rwa [hv]))).le
  rcases he with ⟨c, hc⟩ | ⟨c, r, -, hc | hc⟩
  · exact ⟨O.valuation c, constant _ (fun d hd => by rw [hc, mem_singleton_iff] at hd; rw [hd])⟩
  · by_cases hzero : 0 ∈ e.disc
    · have hD : e.disc = openDisc O 0 r := hc.trans
        (openDisc_change_center O (hc ▸ hzero)).symm
      exact ⟨r, centered r hzero hD.symm.subset (hD.subset.trans (openDisc_subset_closedDisc O))⟩
    · have hrc : r ≤ O.valuation c := by
        rw [hc] at hzero
        simpa [openDisc, Valuation.map_neg, not_lt] using hzero
      refine ⟨O.valuation c, constant _ fun d hd => O.valuation.map_eq_of_sub_lt ?_⟩
      rw [hc] at hd
      exact (show O.valuation (d - c) < r from hd).trans_le hrc
  · by_cases hzero : 0 ∈ e.disc
    · have hD : e.disc = closedDisc O 0 r := hc.trans
        (closedDisc_change_center O (hc ▸ hzero)).symm
      exact ⟨r, centered r hzero ((openDisc_subset_closedDisc O).trans hD.symm.subset) hD.subset⟩
    · have hrc : r < O.valuation c := by
        rw [hc] at hzero
        simpa [closedDisc, Valuation.map_neg, not_le] using hzero
      refine ⟨O.valuation c, constant _ fun d hd => O.valuation.map_eq_of_sub_lt ?_⟩
      rw [hc] at hd
      exact (show O.valuation (d - c) ≤ r from hd).trans_lt hrc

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

/-- The geometric conclusion of **Lemma 2.41**. Let `f` be a continuous definable injection
on an open set `A`. Around each `a ∈ A`, assume all derivatives that exist on a punctured
open interval in `A` have one unsigned value. The discs of the resulting `IsOPartition₁`
lie in `A` and `f` has the disc-to-disc property on each disc. For definability of the
partition graph, see `exists_definable_isOPartition₁_discToDisc_of_derivative`. -/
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

omit [OrderTopology K] in
/-- The good radii used in Lemma 2.41 form a definable relation on centers and field
representatives of radii. -/
private theorem def_goodQuotientDisc (h : Section2Inputs K L O hO power F)
    {A : Set K} {f : K → K}
    (hf : letI := convexStructure O L
      Def (convexLanguage L) {w : Fin 1 ⊕ Fin 1 → K |
        w (Sum.inl 0) ∈ A ∧ f (w (Sum.inl 0)) = w (Sum.inr 0)}) :
    letI := convexStructure O L
    Def (convexLanguage L) {w : Fin 1 ⊕ Fin 1 → K |
      O.valuation (w (Sum.inr 0)) ∈ goodRadii₁ (O := O) A (goodQuotientDisc O f) (w (Sum.inl 0))} := by
  letI := convexStructure O L
  let H := h.curve
  let β := Fin 1 ⊕ Fin 1
  let a : β := Sum.inl 0
  let r : β := Sum.inr 0
  have hval := def_valuation_lt F.toFieldTerms h.terms.toInterpretsFieldTerms O
  have hmul : Def (convexLanguage L) {v : Fin 3 → K | v 2 = v 0 * v 1} :=
    (def_mul_of_terms F h.terms).toConvex
  have hdisc {γ : Type} [Finite γ] (i j k : γ) :
      Def (convexLanguage L) {v : γ → K | v k ∈ openDisc O (v i) (O.valuation (v j))} :=
    def_rel₂ (R := fun x y => O.valuation x < O.valuation y) hval
      (H.isDefTerm_sub (isDefTerm_coord k) (isDefTerm_coord i)) (isDefTerm_coord j)
  have hg {γ : Type} (i j : γ) :
      Def (convexLanguage L) {v : γ → K | v i ∈ A ∧ f (v i) = v j} :=
    hf.preimage (Sum.elim (fun _ => i) (fun _ => j))
  have hA {γ : Type} (i : γ) : Def (convexLanguage L) {v : γ → K | v i ∈ A} := by
    convert (hg (Sum.inl i) (Sum.inr ())).exists_coords using 1
    ext v
    simp only [mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr]
    exact ⟨fun hv => ⟨fun _ => f (v i), hv, rfl⟩, fun ⟨_, hv, _⟩ => hv⟩
  have hne {γ : Type} [Finite γ] (i : γ) :
      Def (convexLanguage L) {v : γ → K | v i ≠ 0} :=
    (def_rel₂ (R := (· = ·)) def_eq_diagonal (isDefTerm_coord i) (isDefTerm_const 0)).compl
  have hle {γ : Type} [Finite γ] (i j : γ) :
      Def (convexLanguage L) {v : γ → K | v i ≤ v j} :=
    H.def_le (isDefTerm_coord i) (isDefTerm_coord j)
  have huIcc {γ : Type} [Finite γ] (i j k : γ) :
      Def (convexLanguage L) {v : γ → K | v k ∈ uIcc (v i) (v j)} := by
    simpa only [mem_uIcc, mem_ofPred_eq] using ((hle i k).inter' (hle k j)).union'
      ((hle j k).inter' (hle k i))
  have hsub : Def (convexLanguage L) {v : β → K |
      openDisc O (v a) (O.valuation (v r)) ⊆ A} := by
    have hd := def_forall_coords ((hdisc (Sum.inl a) (Sum.inl r) (Sum.inr ())).himp
      (hA (Sum.inr ())))
    convert hd using 1
    ext v
    simp only [mem_ofPred_eq]
    exact ⟨fun h z hz => h hz, fun h x hx => h (fun _ => x) hx⟩
  -- Use graph coordinates for the endpoint values and the intermediate value.
  have hivt : Def (convexLanguage L) {v : β → K |
      ∀ z : Fin 5 → K, z 0 ∈ openDisc O (v a) (O.valuation (v r)) →
        z 1 ∈ openDisc O (v a) (O.valuation (v r)) →
        (z 0 ∈ A ∧ f (z 0) = z 2) → (z 1 ∈ A ∧ f (z 1) = z 3) →
        z 0 ≤ z 1 → z 4 ∈ uIcc (z 2) (z 3) →
        ∃ c, (c ∈ A ∧ f c = z 4) ∧ z 0 ≤ c ∧ c ≤ z 1} := by
    let x : β ⊕ Fin 5 := Sum.inr 0
    let y : β ⊕ Fin 5 := Sum.inr 1
    let u : β ⊕ Fin 5 := Sum.inr 2
    let v : β ⊕ Fin 5 := Sum.inr 3
    let t : β ⊕ Fin 5 := Sum.inr 4
    have hex : Def (convexLanguage L) {s : β ⊕ Fin 5 → K |
        ∃ c, (c ∈ A ∧ f c = s t) ∧ s x ≤ c ∧ c ≤ s y} := by
      have hd := ((hg (Sum.inr ()) (Sum.inl t)).inter'
        ((hle (Sum.inl x) (Sum.inr ())).inter' (hle (Sum.inr ()) (Sum.inl y)))).exists_coords
      convert hd using 1
      ext s
      simp only [mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr]
      exact ⟨fun ⟨c, hc⟩ => ⟨fun _ => c, hc⟩, fun ⟨c, hc⟩ => ⟨c (), hc⟩⟩
    exact def_forall_coords ((hdisc (Sum.inl a) (Sum.inl r) x).himp
      ((hdisc (Sum.inl a) (Sum.inl r) y).himp
        ((hg x u).himp ((hg y v).himp ((hle x y).himp ((huIcc u v t).himp hex))))))
  -- A nonzero field representative supplies the common valuation of the quotients.
  have hquot : Def (convexLanguage L) {v : β → K |
      ∃ d, d ≠ 0 ∧ ∀ z : Fin 4 → K, z 0 ∈ openDisc O (v a) (O.valuation (v r)) →
        z 1 ∈ openDisc O (v a) (O.valuation (v r)) →
        (z 0 ∈ A ∧ f (z 0) = z 2) → (z 1 ∈ A ∧ f (z 1) = z 3) →
        O.valuation (z 3 - z 2) = O.valuation ((z 1 - z 0) * d)} := by
    let x : (β ⊕ Unit) ⊕ Fin 4 := Sum.inr 0
    let y : (β ⊕ Unit) ⊕ Fin 4 := Sum.inr 1
    let u : (β ⊕ Unit) ⊕ Fin 4 := Sum.inr 2
    let v : (β ⊕ Unit) ⊕ Fin 4 := Sum.inr 3
    let d : (β ⊕ Unit) ⊕ Fin 4 := Sum.inl (Sum.inr ())
    have hs := H.isDefTerm_sub (isDefTerm_coord v) (isDefTerm_coord u)
    have ht := IsDefTerm.comp₂ (F := (· * ·)) hmul
      (H.isDefTerm_sub (isDefTerm_coord y) (isDefTerm_coord x)) (isDefTerm_coord d)
    have heq : Def (convexLanguage L) {s : (β ⊕ Unit) ⊕ Fin 4 → K |
        O.valuation (s v - s u) = O.valuation ((s y - s x) * s d)} := by
      have h₁ := def_rel₂ (R := fun x y => O.valuation x < O.valuation y) hval hs ht
      have h₂ := def_rel₂ (R := fun x y => O.valuation x < O.valuation y) hval ht hs
      convert h₂.compl.inter h₁.compl using 1
      ext s
      simp only [mem_ofPred_eq, mem_inter_iff, mem_compl_iff, not_lt, le_antisymm_iff]
    have hd := ((hne (Sum.inr () : β ⊕ Unit)).inter'
      (def_forall_coords ((hdisc (Sum.inl (Sum.inl a)) (Sum.inl (Sum.inl r)) x).himp
        ((hdisc (Sum.inl (Sum.inl a)) (Sum.inl (Sum.inl r)) y).himp
          ((hg x u).himp ((hg y v).himp heq)))))).exists_coords
    convert hd using 1
    ext s
    simp only [mem_ofPred_eq, Sum.elim_inr, x, y, u, v, d]
    exact ⟨fun ⟨d, hd⟩ => ⟨fun _ => d, hd⟩, fun ⟨d, hd⟩ => ⟨d (), hd⟩⟩
  convert (hne r).inter' (hsub.inter' (hivt.inter' hquot)) using 1
  ext v
  simp only [mem_ofPred_eq, goodRadii₁, goodQuotientDisc]
  let B := openDisc O (v a) (O.valuation (v r))
  have hB : B.OrdConnected :=
    valuativeDisc_ordConnected O hO (v a) (Iio (O.valuation (v r)))
      (fun _ _ hxy hy => hxy.trans_lt hy)
  constructor
  · rintro ⟨hr, hsub, hivt, α, hα, hquot⟩
    obtain ⟨d, hd⟩ := O.valuation_surjective α
    refine ⟨fun hr' => hr (by rw [hr', map_zero]), hsub, ?_, d, ?_, ?_⟩
    · intro z hx hy hxG hyG hxy hw
      obtain ⟨c, hc, hfc⟩ := hivt (z 0) hx (z 1) hy hxy (hB.out hx hy) (z 4)
        (by simpa only [hxG.2, hyG.2] using hw)
      exact ⟨c, ⟨hsub (hB.out hx hy hc), hfc⟩, hc.1, hc.2⟩
    · intro hd0
      exact hα (by rw [← hd, hd0, map_zero])
    · intro z hx hy hxG hyG
      rw [map_mul, hd, ← hxG.2, ← hyG.2]
      exact hquot _ hx _ hy
  · rintro ⟨hr, hsub, hivt, d, hd, hquot⟩
    refine ⟨(map_ne_zero O.valuation).mpr hr, hsub, ?_, O.valuation d,
      (map_ne_zero O.valuation).mpr hd, ?_⟩
    · intro x hx y hy hxy _ t ht
      obtain ⟨c, hcG, hxc, hcy⟩ :=
        hivt ![x, y, f x, f y, t] hx hy ⟨hsub hx, rfl⟩ ⟨hsub hy, rfl⟩ hxy ht
      exact ⟨c, ⟨hxc, hcy⟩, hcG.2⟩
    · intro x hx y hy
      rw [← map_mul]
      exact hquot ![x, y, f x, f y] hx hy ⟨hsub hx, rfl⟩ ⟨hsub hy, rfl⟩

omit [OrderTopology K] in
/-- A nonempty definable initial segment of the field is the lower closure of a valuative
interval. The upper end disc of that interval determines the cut. -/
private theorem exists_allowedBelow_of_isLowerSet (h : Section2Inputs K L O hO power F)
    {R : Set K} (hR : IsLowerSet R) (hne : R.Nonempty)
    (hdef : letI := convexStructure O L
      Def (convexLanguage L) {v : Fin 1 → K | v 0 ∈ R}) :
    ∃ hi : Option (ValuativeIntervalEnd (K := K)),
      (∀ e ∈ hi, IsEndDisc O e.disc) ∧ ∀ x : K, x ∈ R ↔ allowedBelow hi x := by
  classical
  letI := convexStructure O L
  have hG : Def (convexLanguage L) {v : Fin 1 ⊕ Fin 1 → K |
      v (Sum.inl 0) ∈ R ∧ v (Sum.inl 0) = v (Sum.inr 0)} :=
    (hdef.preimage Sum.inl).inter (def_rel₂ (R := (· = ·)) def_eq_diagonal
      (isDefTerm_coord _) (isDefTerm_coord _))
  have hm := definableRelation_of_convexDefinable (hO := hO) (power := power)
    F.minusOne h.terms.realize_minusOne hG
    (topSubstructure (L := L) (O := O) (hO := hO) (power := power)).carrier (subset_univ _)
  obtain ⟨m, D, hcov, hD⟩ := h.mono R id (hm.congr fun _ _ => Iff.rfl)
  have hi : (Finset.univ : Finset (Fin m)).Nonempty := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨i, _⟩ := (hcov x hx).exists
    exact ⟨i, Finset.mem_univ _⟩
  obtain ⟨i, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun j => lowerClosure (D j)) hi
  have hRD : R = (lowerClosure (D i) : Set K) := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨j, hj⟩ := (hcov x hx).exists
      exact hmax j (Finset.mem_univ _) (subset_lowerClosure hj)
    · exact lowerClosure_min (hD i).1 hR
  obtain ⟨hiD, lo, hi, -, hhi, hDi⟩ := (hD i).2.1
  refine ⟨hi, hhi, fun x => ?_⟩
  rw [hRD, hDi]
  change (x ∈ {x | ∃ y ∈ valuativeInterval lo hi, x ≤ y}) ↔ _
  rw [lowerClosure_valuativeInterval (hDi ▸ hiD)]
  rfl

omit [OrderTopology K] in
/-- A nonempty, bounded family of positive radii has a least upper bound if its field
representatives form a definable lower cut after including nonpositive field elements. -/
private theorem exists_isLUB_of_definable_lowerCut
    (h : Section2Inputs K L O hO power F) [DenselyOrdered O.ValueGroup]
    {S : Set O.ValueGroup} (hne : S.Nonempty) (hS0 : 0 ∉ S)
    (hdown : ∀ {r s : O.ValueGroup}, r ≠ 0 → r ≤ s → s ∈ S → r ∈ S)
    (hb : BddAbove S)
    (hdef : letI := convexStructure O L
      Def (convexLanguage L) {v : Fin 1 → K | O.valuation (v 0) ∈ S}) :
    ∃ s, IsLUB S s := by
  letI := convexStructure O L
  let R : Set K := {x | x ≤ 0 ∨ O.valuation x ∈ S}
  have hR : IsLowerSet R := by
    intro x y hyx hx
    rcases le_or_gt y 0 with hy | hy
    · exact Or.inl hy
    have hx0 := hy.trans_le hyx
    exact Or.inr (hdown ((map_ne_zero O.valuation).mpr hy.ne')
      (valuation_le_of_nonneg_le O hO hy.le hyx) (hx.resolve_left hx0.not_ge))
  have hRdef : Def (convexLanguage L) {v : Fin 1 → K | v 0 ∈ R} :=
    (h.curve.def_le (isDefTerm_coord 0) (isDefTerm_const 0)).union hdef
  obtain ⟨hi, hhi, hRh⟩ :=
    exists_allowedBelow_of_isLowerSet h hR ⟨0, Or.inl le_rfl⟩ hRdef
  cases hi with
  | none =>
    obtain ⟨ub, hub⟩ := hb
    obtain ⟨t, ht⟩ := hne
    have hub0 : 0 < ub := (zero_lt_iff.mpr (fun h => hS0 (h ▸ ht))).trans_le (hub ht)
    obtain ⟨c, hc0, hc⟩ := h.nontrivial
    let r := ub / O.valuation c
    have hlt : ub < r := (lt_div_iff₀ (zero_lt_iff.mpr ((map_ne_zero O.valuation).mpr hc0))).mpr
      (mul_lt_of_lt_one_right hub0 hc)
    obtain ⟨y, hy⟩ := O.valuation_surjective r
    have hyv : O.valuation |y| = r := by rwa [valuation_abs]
    have hypos : 0 < |y| := abs_pos.mpr ((map_ne_zero O.valuation).mp
      (hy.symm ▸ (hub0.trans hlt).ne' : O.valuation y ≠ 0))
    have hyR := (hRh |y|).mpr trivial
    have hyS : O.valuation |y| ∈ S := hyR.resolve_left hypos.not_ge
    exact (hlt.not_ge (hyv ▸ hub hyS)).elim
  | some e =>
    exact isLUB_of_allowedBelow hO hne hS0 e (hhi e (by simp)) hRh

omit [OrderTopology K] in
/-- A definable family of good radii yields an 𝔬-partition with definable graph. The selector
takes the greatest good radius when it exists, a fixed multiple below the supremum for a
bounded cut without a greatest radius, and `1` for an unbounded cut. -/
private theorem exists_definable_isOPartition₁_of_local
    (h : Section2Inputs K L O hO power F)
    {A : Set K} {P : Set K → Prop}
    (hP : ∀ (a b : K) (γ δ : O.ValueGroup), P (openDisc O a γ) →
      openDisc O b δ ⊆ openDisc O a γ → P (openDisc O b δ))
    (hloc : ∀ a ∈ A, (goodRadii₁ (O := O) A P a).Nonempty)
    (hgood : letI := convexStructure O L; Def (convexLanguage L) {w : Fin 1 ⊕ Fin 1 → K |
      O.valuation (w (Sum.inr 0)) ∈ goodRadii₁ (O := O) A P (w (Sum.inl 0))}) :
    ∃ p : K → O.ValueGroup, IsOPartition₁ O A p ∧
      (letI := convexStructure O L; Def (convexLanguage L) {w : Fin 1 ⊕ Fin 1 → K |
        w (Sum.inl 0) ∈ A ∧ O.valuation (w (Sum.inr 0)) = p (w (Sum.inl 0))}) ∧
      ∀ a ∈ A, openDisc O a (p a) ⊆ A ∧ P (openDisc O a (p a)) := by
  classical
  letI := convexStructure O L
  obtain ⟨c, hc0, hc⟩ := h.nontrivial
  haveI : DenselyOrdered O.ValueGroup := denselyOrdered_valueGroup
    (fun x hx => exists_mul_self_eq_of_isOMinimal F h.terms h.omin hx) hc0 hc
  let S := goodRadii₁ (O := O) A P
  let select (R : Set O.ValueGroup) (r : O.ValueGroup) : Prop :=
    (¬ BddAbove R ∧ r = 1) ∨ ∃ s, IsLUB R s ∧
      ((s ∈ R ∧ r = s) ∨ (s ∉ R ∧ r = s * O.valuation c))
  let p (a : K) := Classical.epsilon (select (S a))
  have hdown {a : K} {r s : O.ValueGroup} (hr : r ≠ 0) (hrs : r ≤ s) (hs : s ∈ S a) :
      r ∈ S a := by
    have hsub := openDisc_mono' a hrs
    exact ⟨hr, hsub.trans hs.2.1, hP a a s r hs.2.2 hsub⟩
  have huni {R : Set O.ValueGroup} {r t : O.ValueGroup} (hr : select R r) (ht : select R t) :
      r = t := by
    rcases hr with ⟨hr, rfl⟩ | ⟨s, hs, hr⟩
    · rcases ht with ⟨-, rfl⟩ | ⟨t, ht, -⟩
      · rfl
      · exact (hr ⟨t, ht.1⟩).elim
    · rcases ht with ⟨ht, -⟩ | ⟨s', hs', ht⟩
      · exact (ht ⟨s, hs.1⟩).elim
      · rw [← hs.unique hs'] at ht
        rcases hr with ⟨hr, rfl⟩ | ⟨hr, rfl⟩ <;>
          rcases ht with ⟨ht, rfl⟩ | ⟨ht, rfl⟩ <;> first | rfl | contradiction
  have hsel (a : K) (ha : a ∈ A) : select (S a) (p a) := by
    apply Classical.epsilon_spec
    by_cases hb : BddAbove (S a)
    · have hcut : Def (convexLanguage L) {w : Fin 1 → K |
          O.valuation (w 0) ∈ S a} := by
        have hG := hgood
        have hpull : Def (convexLanguage L) {w : Fin 1 → K |
            ∃ u : Unit → K, u () = a ∧ O.valuation (w 0) ∈ S (u ())} := by
          have hG' := hG.preimage (Sum.elim (fun _ => Sum.inr ()) Sum.inl :
            Fin 1 ⊕ Fin 1 → Fin 1 ⊕ Unit)
          have heq : Def (convexLanguage L) {v : Fin 1 ⊕ Unit → K | v (Sum.inr ()) = a} :=
            def_rel₂ (R := (· = ·)) def_eq_diagonal (isDefTerm_coord _) (isDefTerm_const _)
          exact Def.exists_coords (heq.inter hG')
        convert hpull using 1
        ext w
        constructor
        · exact fun hw => ⟨fun _ => a, rfl, hw⟩
        · rintro ⟨u, hu, hw⟩
          simpa only [mem_ofPred_eq, hu] using hw
      obtain ⟨s, hs⟩ := exists_isLUB_of_definable_lowerCut h (hloc a ha)
        (fun h0 => h0.1 rfl) hdown hb hcut
      by_cases hsR : s ∈ S a
      · exact ⟨s, Or.inr ⟨s, hs, Or.inl ⟨hsR, rfl⟩⟩⟩
      · exact ⟨_, Or.inr ⟨s, hs, Or.inr ⟨hsR, rfl⟩⟩⟩
    · exact ⟨1, Or.inl ⟨hb, rfl⟩⟩
  have hp (a : K) (ha : a ∈ A) : p a ∈ S a := by
    rcases hsel a ha with ⟨hunb, hr⟩ | ⟨s, hs, hmax | ⟨-, hr⟩⟩
    · have hex : ∃ r ∈ S a, 1 < r := by
        by_contra! hn
        exact hunb ⟨1, hn⟩
      obtain ⟨r, hrS, hlt⟩ := hex
      rw [hr]
      exact hdown one_ne_zero hlt.le hrS
    · rw [hmax.2]
      exact hmax.1
    · obtain ⟨t, ht⟩ := hloc a ha
      have hs0 := ne_of_gt ((zero_lt_iff.mpr ht.1).trans_le (hs.1 ht))
      have hlt : s * O.valuation c < s := mul_lt_of_lt_one_right
        (zero_lt_iff.mpr hs0) hc
      obtain ⟨r, hrS, hsr⟩ := (lt_isLUB_iff hs).mp hlt
      rw [hr]
      exact hdown (mul_ne_zero hs0 ((map_ne_zero O.valuation).mpr hc0)) hsr.le hrS
  refine ⟨p, ⟨fun a ha => (hp a ha).1, fun a ha b _ hab => ?_⟩, ?_,
    fun a ha => (hp a ha).2⟩
  · have heq := goodRadii₁_eq hP (hp a ha) hab
    change Classical.epsilon (select (S b)) = Classical.epsilon (select (S a))
    exact congrArg (fun R => Classical.epsilon (select R)) heq
  · have hval := def_valuation_lt F.toFieldTerms h.terms.toInterpretsFieldTerms O
    have defLe {β : Type} [Finite β] {r t : (β → K) → K}
        (hr : IsDefTerm (convexLanguage L) r) (ht : IsDefTerm (convexLanguage L) t) :
        Def (convexLanguage L) {v | O.valuation (r v) ≤ O.valuation (t v)} := by
      convert (def_rel₂ (R := fun x y => O.valuation x < O.valuation y) hval ht hr).compl using 1
      ext v
      exact (not_lt (a := O.valuation (t v)) (b := O.valuation (r v))).symm
    have defEq {β : Type} [Finite β] {r t : (β → K) → K}
        (hr : IsDefTerm (convexLanguage L) r) (ht : IsDefTerm (convexLanguage L) t) :
        Def (convexLanguage L) {v | O.valuation (r v) = O.valuation (t v)} := by
      convert (defLe hr ht).inter (defLe ht hr) using 1
      ext v
      exact le_antisymm_iff
    have defGood {β : Type} (a r : β) :
        Def (convexLanguage L) {v : β → K | O.valuation (v r) ∈ S (v a)} :=
      hgood.preimage (Sum.elim (fun _ => a) (fun _ => r))
    have defUpper {β : Type} [Finite β] (a s : β) :
        Def (convexLanguage L) {v : β → K | O.valuation (v s) ∈ upperBounds (S (v a))} := by
      have hG := defGood (Sum.inl a : β ⊕ Unit) (Sum.inr ())
      have hL := defLe (isDefTerm_coord (Sum.inr () : β ⊕ Unit)) (isDefTerm_coord (Sum.inl s))
      convert def_forall_coords (hG.himp hL) using 1
      ext v
      change (∀ r ∈ S (v a), r ≤ O.valuation (v s)) ↔
        ∀ u : Unit → K, O.valuation (u ()) ∈ S (v a) → O.valuation (u ()) ≤ O.valuation (v s)
      constructor
      · exact fun h u => h (O.valuation (u ()))
      · intro h r hr
        obtain ⟨t, rfl⟩ := O.valuation_surjective r
        exact h (fun _ => t) hr
    have defBdd {β : Type} [Finite β] (a : β) :
        Def (convexLanguage L) {v : β → K | BddAbove (S (v a))} := by
      convert Def.exists_coords (defUpper (Sum.inl a : β ⊕ Unit) (Sum.inr ())) using 1
      ext v
      constructor
      · rintro ⟨s, hs⟩
        obtain ⟨t, rfl⟩ := O.valuation_surjective s
        exact ⟨fun _ => t, hs⟩
      · rintro ⟨u, hu⟩
        exact ⟨O.valuation (u ()), hu⟩
    have defLUB {β : Type} [Finite β] (a s : β) :
        Def (convexLanguage L) {v : β → K | IsLUB (S (v a)) (O.valuation (v s))} := by
      refine (defUpper a s).inter ?_
      change Def (convexLanguage L) {v : β → K |
        ∀ r ∈ upperBounds (S (v a)), O.valuation (v s) ≤ r}
      have hU := defUpper (Sum.inl a : β ⊕ Unit) (Sum.inr ())
      have hL := defLe (isDefTerm_coord (Sum.inl s : β ⊕ Unit)) (isDefTerm_coord (Sum.inr ()))
      convert def_forall_coords (hU.himp hL) using 1
      ext v
      change (∀ r ∈ upperBounds (S (v a)), O.valuation (v s) ≤ r) ↔
        ∀ u : Unit → K, O.valuation (u ()) ∈ upperBounds (S (v a)) →
          O.valuation (v s) ≤ O.valuation (u ())
      constructor
      · exact fun h u => h (O.valuation (u ()))
      · intro h r hr
        obtain ⟨t, rfl⟩ := O.valuation_surjective r
        exact h (fun _ => t) hr
    let β := Fin 1 ⊕ Fin 1
    let a : β := Sum.inl 0
    let r : β := Sum.inr 0
    have hseldef : Def (convexLanguage L) {v : β → K | select (S (v a)) (O.valuation (v r))} := by
      refine ((defBdd a).compl.inter ?_).union ?_
      · change Def (convexLanguage L) {v : β → K | O.valuation (v r) = 1}
        simpa only [map_one] using defEq (isDefTerm_coord r) (isDefTerm_const (1 : K))
      change Def (convexLanguage L) {v : β → K |
        ∃ s, IsLUB (S (v a)) s ∧ ((s ∈ S (v a) ∧ O.valuation (v r) = s) ∨
          (s ∉ S (v a) ∧ O.valuation (v r) = s * O.valuation c))}

      let s : β ⊕ Unit := Sum.inr ()
      have hmul : IsDefTerm (convexLanguage L) (fun v : β ⊕ Unit → K => v s * c) :=
        IsDefTerm.comp₂ (F := (· * ·)) ((def_mul_of_terms F h.terms).toConvex)
          (isDefTerm_coord s) (isDefTerm_const c)
      have hright := (defGood (Sum.inl a) s).compl.inter (defEq (isDefTerm_coord (Sum.inl r)) hmul)
      have hleft := (defGood (Sum.inl a) s).inter
        (defEq (isDefTerm_coord (Sum.inl r)) (isDefTerm_coord s))
      have hbody := (defLUB (Sum.inl a) s).inter (hleft.union hright)
      convert Def.exists_coords hbody using 1
      ext v
      change (∃ s, IsLUB (S (v a)) s ∧ ((s ∈ S (v a) ∧ O.valuation (v r) = s) ∨
          (s ∉ S (v a) ∧ O.valuation (v r) = s * O.valuation c))) ↔
        ∃ u : Unit → K, IsLUB (S (v a)) (O.valuation (u ())) ∧
          ((O.valuation (u ()) ∈ S (v a) ∧ O.valuation (v r) = O.valuation (u ())) ∨
            (O.valuation (u ()) ∉ S (v a) ∧ O.valuation (v r) = O.valuation (u () * c)))
      simp only [map_mul]
      constructor
      · rintro ⟨s, hs⟩
        obtain ⟨t, rfl⟩ := O.valuation_surjective s
        exact ⟨fun _ => t, hs⟩
      · rintro ⟨u, hu⟩
        exact ⟨_, hu⟩
    have hAdef : Def (convexLanguage L) {v : β → K | v a ∈ A} := by
      convert Def.exists_coords (defGood (Sum.inl a : β ⊕ Unit) (Sum.inr ())) using 1
      ext v
      constructor
      · intro ha
        obtain ⟨t, ht⟩ := hloc _ ha
        obtain ⟨x, rfl⟩ := O.valuation_surjective t
        exact ⟨fun _ => x, ht⟩
      · rintro ⟨u, hu⟩
        exact hu.2.1 (mem_openDisc_center O hu.1 (v a))
    convert hAdef.inter hseldef using 1
    ext v
    change (_ ∧ O.valuation (v r) = p (v a)) ↔ _ ∧ select (S (v a)) (O.valuation (v r))
    exact and_congr_right fun ha => ⟨fun he => he.symm ▸ hsel _ ha, fun hs => huni hs (hsel _ ha)⟩

/-- **Lemma 2.41 with the definable partition.** Under the local derivative-value hypothesis, a
continuous definable injection on an open set has dtdp on every disc of an `𝔬`-partition whose
radius graph on `A`, encoded by field representatives, is definable with parameters (`Def`, with
all field elements allowed). Definition 2.34 asks for an `𝔬`-partition definable over the base
`S`, which the Lean statement does not track. -/
theorem exists_definable_isOPartition₁_discToDisc_of_derivative (h : Section2Inputs K L O hO power F)
    {A : Set K} (hA : IsOpen A) {f : K → K}
    (hf : letI := convexStructure O L
      Def (convexLanguage L) {w : Fin 1 ⊕ Fin 1 → K | w (Sum.inl 0) ∈ A ∧ f (w (Sum.inl 0)) = w (Sum.inr 0)})
    (hcont : ContinuousOn f A) (hinj : InjOn f A)
    (hloc : ∀ a ∈ A, ∃ l u, a ∈ Ioo l u ∧ Ioo l u ⊆ A ∧ ∃ α : O.ValueGroup,
      ∀ x ∈ Ioo l u, x ≠ a → ∀ e, HasOrderDerivativeAt f x e → O.valuation e = α) :
    ∃ p : K → O.ValueGroup, IsOPartition₁ O A p ∧
      (letI := convexStructure O L; Def (convexLanguage L)
        {w : Fin 1 ⊕ Fin 1 → K | w (Sum.inl 0) ∈ A ∧
          O.valuation (w (Sum.inr 0)) = p (w (Sum.inl 0))}) ∧
      ∀ a ∈ A, openDisc O a (p a) ⊆ A ∧
        DiscToDiscOn O (openDisc O a (p a)) (f '' openDisc O a (p a)) f
          (Function.invFunOn f (openDisc O a (p a))) := by
  obtain ⟨c, hc0, hc⟩ := h.nontrivial
  have : DenselyOrdered O.ValueGroup := denselyOrdered_valueGroup
    (fun x hx => exists_mul_self_eq_of_isOMinimal F h.terms h.omin hx) hc0 hc
  have hP {B C : Set K} (hB : goodQuotientDisc O f B) (hCB : C ⊆ B) :
      goodQuotientDisc O f C := by
    obtain ⟨hivt, α, hα, hQ⟩ := hB
    exact ⟨hivt.mono hCB, α, hα, fun x hx y hy => hQ x (hCB hx) y (hCB hy)⟩
  have hgood (a : K) (ha : a ∈ A) :
      (goodRadii₁ (O := O) A (goodQuotientDisc O f) a).Nonempty := by
    obtain ⟨l, u, hlu₀, hlu, α, hα⟩ := hloc a ha
    obtain ⟨ε, hε, hJlu, hα0, hivt, -, hQ⟩ :=
      local_quotient_data h hA hf hcont hinj ha hlu₀ hlu hα
    obtain ⟨r, hr, hsub⟩ := exists_openDisc_subset_of_isOpen hO isOpen_Ioo
      (a := a) (show a ∈ Ioo (a - ε) (a + ε) from ⟨by linarith, by linarith⟩)
    exact ⟨r, hr, hsub.trans (hJlu.trans hlu), hP ⟨hivt, α, hα0, hQ⟩ hsub⟩
  obtain ⟨p, hp, hdef, hd⟩ := exists_definable_isOPartition₁_of_local h
    (fun _ _ _ _ => hP) hgood (def_goodQuotientDisc h hf)
  refine ⟨p, hp, hdef, fun a ha => ?_⟩
  obtain ⟨hsub, hivt, α, hα, hQ⟩ := hd a ha
  have hconv : (openDisc O a (p a)).OrdConnected :=
    valuativeDisc_ordConnected O hO a (Iio (p a)) (fun _ _ hxy hy => hxy.trans_lt hy)
  have hmono := strictMonoOn_or_strictAntiOn_of_injOn hconv (hinj.mono hsub) hivt
  exact ⟨hsub, discToDiscOn_of_quotients hO hα hQ hmono hivt (hp.1 a ha) Subset.rfl⟩

end Assembly

end IntegrationTCVF.Section2
