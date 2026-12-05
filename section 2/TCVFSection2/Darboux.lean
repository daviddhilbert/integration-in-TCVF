module

public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Order.LeftRight
public import Mathlib.Topology.Order.DenselyOrdered
public import Section2.TorsorDerivative
import TCVFSection2.Unfoldings

/-!
# Lemma 2.43 · Definable Darboux functions are continuous

Lemma 2.43 asserts continuity of definable Darboux functions and derivatives over an o-minimal
field. Here `continuousOn_of_darboux` proves continuity on an open subset of an ordered field
with the order topology, assuming both one-sided limits exist in `R ∪ {±∞}`
(`HasLimitInExtended`). The Darboux property concerns closed intervals contained in the domain.

`isDarbouxOn_orderDerivative` proves Darboux's theorem for the order derivative under
`HasExtremeValuesOnIntervals`. This hypothesis supplies a minimum and a maximum for each
function `x ↦ f x - y * x` on each closed interval in the domain. Together with the one-sided
limits of the derivative, it gives `continuousOn_deriv_of_darboux`.

In the paper these inputs come from the o-minimal field, the reduct to the language of `T`.
O-minimal monotonicity gives the one-sided limits (van den Dries, *Tame topology*, Chapter 3).
The extreme value property gives minima and maxima for continuous definable functions on
closed bounded intervals. The argument requires these inputs as hypotheses when working
over an arbitrary ordered field.

These inputs cannot in general be assumed together for functions definable in the valued
field language. For example, in a field with a proper convex valuation ring `O`, the function
equal to `x` on `O` and `0` elsewhere is definable and differentiable in the order topology.
The ring and its complement are open, so the derivative is `1` on the ring and `0` off it.
The derivative skips intermediate values, and the function has no maximum on `[0, b]` for
positive `b ∉ O`.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section2

open Set Filter Topology GeneralizedEuler.Section2

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The Darboux (intermediate value) property on the closed intervals contained in `A`. -/
@[expose]
def IsDarbouxOn (f : R → R) (A : Set R) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, a ≤ b → Icc a b ⊆ A → ∀ y ∈ uIcc (f a) (f b), ∃ c ∈ Icc a b, f c = y

/-- Every `x ↦ f x - y * x` attains a minimum and a maximum on each nonempty closed interval
contained in `A`. This is the extreme value hypothesis used for Darboux's theorem in Lemma 2.43. -/
@[expose]
def HasExtremeValuesOnIntervals (f : R → R) (A : Set R) : Prop :=
  ∀ a b : R, a ≤ b → Icc a b ⊆ A → ∀ y : R,
    (∃ c ∈ Icc a b, IsMinOn (fun x => f x - y * x) (Icc a b) c) ∧
    (∃ c ∈ Icc a b, IsMaxOn (fun x => f x - y * x) (Icc a b) c)

/-- Subtracting a linear function subtracts its slope from the order derivative. -/
private theorem orderDerivative_sub_linear {f : R → R} {x d : R}
    (hd : HasOrderDerivativeAt f x d) (y : R) :
    HasOrderDerivativeAt (fun z => f z - y * z) x (d - y) := by
  rw [hasOrderDerivativeAt_iff] at hd ⊢
  intro ε hε
  obtain ⟨δ, hδ, hquot⟩ := hd ε hε
  refine ⟨δ, hδ, fun h hh hsmall => ?_⟩
  have heq : (f (x + h) - y * (x + h) - (f x - y * x)) / h - (d - y) =
      (f (x + h) - f x) / h - d := by
    field_simp
    ring
  rw [heq]
  exact hquot h hh hsmall

/-- A minimum on a closed interval has derivative zero when the derivative is negative at the
left endpoint and positive at the right endpoint. -/
private theorem orderDerivative_eq_zero_of_isMinOn {g d : R → R} {a b c : R}
    (hd : ∀ x ∈ Icc a b, HasOrderDerivativeAt g x (d x))
    (hab : a ≤ b) (ha : d a < 0) (hb : 0 < d b) (hc : c ∈ Icc a b)
    (hmin : IsMinOn g (Icc a b) c) : d c = 0 := by
  have nonneg_of_right {x : R} (hx : x ∈ Icc a b) (hxb : x < b)
      (hm : IsMinOn g (Icc a b) x) : 0 ≤ d x := by
    by_contra! hneg
    obtain ⟨δ, hδ, hquot⟩ := hasOrderDerivativeAt_iff.mp (hd x hx) (-d x) (neg_pos.mpr hneg)
    obtain ⟨h, hh, hsmall⟩ := exists_between (lt_min hδ (sub_pos.mpr hxb))
    have hhb : h < b - x := hsmall.trans_le (min_le_right _ _)
    have hx' : x + h ∈ Icc a b := ⟨hx.1.trans (le_add_of_nonneg_right hh.le), by linarith⟩
    have hnonneg : 0 ≤ (g (x + h) - g x) / h := div_nonneg (sub_nonneg.mpr (hm hx')) hh.le
    have hclose := hquot h hh.ne' (by rw [abs_of_pos hh]; exact hsmall.trans_le (min_le_left _ _))
    linarith [(abs_lt.mp hclose).2]
  have nonpos_of_left {x : R} (hx : x ∈ Icc a b) (hax : a < x)
      (hm : IsMinOn g (Icc a b) x) : d x ≤ 0 := by
    by_contra! hpos
    obtain ⟨δ, hδ, hquot⟩ := hasOrderDerivativeAt_iff.mp (hd x hx) (d x) hpos
    obtain ⟨h, hh, hsmall⟩ := exists_between (lt_min hδ (sub_pos.mpr hax))
    have hha : h < x - a := hsmall.trans_le (min_le_right _ _)
    have hx' : x + -h ∈ Icc a b :=
      ⟨by linarith, (add_le_of_nonpos_right (neg_nonpos.mpr hh.le)).trans hx.2⟩
    have hnonpos : (g (x + -h) - g x) / -h ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hm hx')) (neg_nonpos.mpr hh.le)
    have hclose := hquot (-h) (neg_ne_zero.mpr hh.ne') (by
      rw [abs_neg, abs_of_pos hh]
      exact hsmall.trans_le (min_le_left _ _))
    linarith [(abs_lt.mp hclose).1]
  have hab' : a < b := hab.lt_of_ne (fun h => (ha.trans hb).ne (congrArg d h))
  have hac : a < c := hc.1.lt_of_ne fun h =>
    ha.not_ge (nonneg_of_right (left_mem_Icc.mpr hab) hab' (h.symm ▸ hmin))
  have hcb : c < b := hc.2.lt_of_ne fun h =>
    hb.not_ge (nonpos_of_left (right_mem_Icc.mpr hab) hab' (h ▸ hmin))
  exact le_antisymm (nonpos_of_left hc hac hmin) (nonneg_of_right hc hcb hmin)

/-- Darboux's theorem for the order derivative. An extremum of `x ↦ f x - y * x` for a slope
`y` strictly between the endpoint derivatives is attained in the interior, where its derivative
vanishes. This supplies the intermediate value property used in Lemma 2.43. -/
theorem isDarbouxOn_orderDerivative {f f' : R → R} {A : Set R}
    (hd : ∀ x ∈ A, HasOrderDerivativeAt f x (f' x))
    (hext : HasExtremeValuesOnIntervals f A) : IsDarbouxOn f' A := by
  intro a _ b _ hab hI y hy
  by_cases hya : y = f' a
  · exact ⟨a, left_mem_Icc.mpr hab, hya.symm⟩
  by_cases hyb : y = f' b
  · exact ⟨b, right_mem_Icc.mpr hab, hyb.symm⟩
  have hder x (hx : x ∈ Icc a b) := orderDerivative_sub_linear (hd x (hI hx)) y
  rcases mem_uIcc.mp hy with hy | hy
  · obtain ⟨c, hc, hmin⟩ := (hext a b hab hI y).1
    have hzero := orderDerivative_eq_zero_of_isMinOn hder hab
      (sub_neg.mpr (hy.1.lt_of_ne (Ne.symm hya))) (sub_pos.mpr (hy.2.lt_of_ne hyb)) hc hmin
    exact ⟨c, hc, sub_eq_zero.mp hzero⟩
  · obtain ⟨c, hc, hmax⟩ := (hext a b hab hI y).2
    have hneg x (hx : x ∈ Icc a b) :
        HasOrderDerivativeAt (fun z => -(f z - y * z)) x (-(f' x - y)) := by
      simpa using (hder x hx).affine_change 1 (-1) 0 0 one_ne_zero (neg_ne_zero.mpr one_ne_zero)
    have hzero := orderDerivative_eq_zero_of_isMinOn hneg hab
      (neg_neg_of_pos (sub_pos.mpr (hy.2.lt_of_ne hya)))
      (neg_pos.mpr (sub_neg.mpr (hy.1.lt_of_ne (Ne.symm hyb)))) hc hmax.neg
    exact ⟨c, hc, sub_eq_zero.mp (neg_eq_zero.mp hzero)⟩

variable [TopologicalSpace R] [OrderTopology R]

/-- The limit of `f` along `l` exists in `R ∪ {±∞}`. -/
@[expose]
def HasLimitInExtended (f : R → R) (l : Filter R) : Prop :=
  (∃ L, Tendsto f l (𝓝 L)) ∨ Tendsto f l atTop ∨ Tendsto f l atBot

/-- Near the right of `a`, a Darboux function cannot stay strictly above a value larger than
`f a`, nor strictly below a value smaller than `f a`. -/
private theorem not_eventually_right {f : R → R} {A : Set R} (hf : IsDarbouxOn f A) {a u : R}
    (hau : a < u) (hA : Icc a u ⊆ A) {y : R} (hy : y ≠ f a)
    (hev : ∀ᶠ x in 𝓝[>] a, (f a < y → y < f x) ∧ (y < f a → f x < y)) : False := by
  obtain ⟨v, hv, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hev.and (Ioo_mem_nhdsGT hau))
  obtain ⟨x₀, hx₀⟩ := nonempty_Ioo.mpr (mem_Ioi.mp hv)
  obtain ⟨hgood, hx₀u⟩ := hsub hx₀
  have haA : a ∈ A := hA ⟨le_rfl, hau.le⟩
  have hx₀A : x₀ ∈ A := hA ⟨hx₀.1.le, hx₀u.2.le⟩
  have hIcc : Icc a x₀ ⊆ A := fun z hz => hA ⟨hz.1, hz.2.trans hx₀u.2.le⟩
  have hyI : y ∈ uIcc (f a) (f x₀) := by
    rcases lt_or_gt_of_ne hy with hlt | hgt
    · exact mem_uIcc.mpr (Or.inr ⟨(hgood.2 hlt).le, hlt.le⟩)
    · exact mem_uIcc.mpr (Or.inl ⟨hgt.le, (hgood.1 hgt).le⟩)
  obtain ⟨c, hc, hfc⟩ := hf a haA x₀ hx₀A hx₀.1.le hIcc y hyI
  have hca : c ≠ a := by
    rintro rfl
    exact hy hfc.symm
  have hcgood := (hsub ⟨lt_of_le_of_ne hc.1 hca.symm, hc.2.trans_lt hx₀.2⟩).1
  rcases lt_or_gt_of_ne hy with hlt | hgt
  · exact (hcgood.2 hlt).ne hfc
  · exact (hcgood.1 hgt).ne' hfc

/-- The mirror image of `not_eventually_right`. -/
private theorem not_eventually_left {f : R → R} {A : Set R} (hf : IsDarbouxOn f A) {a l : R}
    (hla : l < a) (hA : Icc l a ⊆ A) {y : R} (hy : y ≠ f a)
    (hev : ∀ᶠ x in 𝓝[<] a, (f a < y → y < f x) ∧ (y < f a → f x < y)) : False := by
  obtain ⟨v, hv, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (hev.and (Ioo_mem_nhdsLT hla))
  obtain ⟨x₀, hx₀⟩ := nonempty_Ioo.mpr (mem_Iio.mp hv)
  obtain ⟨hgood, hx₀l⟩ := hsub hx₀
  have haA : a ∈ A := hA ⟨hla.le, le_rfl⟩
  have hx₀A : x₀ ∈ A := hA ⟨hx₀l.1.le, hx₀.2.le⟩
  have hIcc : Icc x₀ a ⊆ A := fun z hz => hA ⟨hx₀l.1.le.trans hz.1, hz.2⟩
  have hyI : y ∈ uIcc (f x₀) (f a) := by
    rcases lt_or_gt_of_ne hy with hlt | hgt
    · exact mem_uIcc.mpr (Or.inl ⟨(hgood.2 hlt).le, hlt.le⟩)
    · exact mem_uIcc.mpr (Or.inr ⟨hgt.le, (hgood.1 hgt).le⟩)
  obtain ⟨c, hc, hfc⟩ := hf x₀ hx₀A a haA hx₀.2.le hIcc y hyI
  have hca : c ≠ a := by
    rintro rfl
    exact hy hfc.symm
  have hcgood := (hsub ⟨hx₀.1.trans_le hc.1, lt_of_le_of_ne hc.2 hca⟩).1
  rcases lt_or_gt_of_ne hy with hlt | hgt
  · exact (hcgood.2 hlt).ne hfc
  · exact (hcgood.1 hgt).ne' hfc

/-- If the limit along `l` exists in `R ∪ {±∞}` and is not `f a`, then some value `y ≠ f a`
lies strictly between `f a` and the limit, and `f` is eventually on the far side of `y`. -/
private theorem exists_eventually_of_ne {f : R → R} {l : Filter R} {a : R}
    (hlim : HasLimitInExtended f l) (hne : ¬ Tendsto f l (𝓝 (f a))) :
    ∃ y, y ≠ f a ∧ ∀ᶠ x in l, (f a < y → y < f x) ∧ (y < f a → f x < y) := by
  rcases hlim with ⟨L, hL⟩ | htop | hbot
  · have hLa : L ≠ f a := fun h => hne (h ▸ hL)
    rcases lt_or_gt_of_ne hLa with hlt | hgt
    · obtain ⟨y, hy1, hy2⟩ := exists_between hlt
      refine ⟨y, hy2.ne, (hL.eventually (gt_mem_nhds hy1)).mono fun x hx => ⟨fun h => ?_, fun _ => hx⟩⟩
      exact absurd h (not_lt.mpr hy2.le)
    · obtain ⟨y, hy1, hy2⟩ := exists_between hgt
      refine ⟨y, hy1.ne', (hL.eventually (lt_mem_nhds hy2)).mono fun x hx => ⟨fun _ => hx, fun h => ?_⟩⟩
      exact absurd h (not_lt.mpr hy1.le)
  · refine ⟨f a + 1, (lt_add_one (f a)).ne', (htop.eventually_gt_atTop (f a + 1)).mono
      fun x hx => ⟨fun _ => hx, fun h => absurd h (not_lt.mpr (lt_add_one (f a)).le)⟩⟩
  · refine ⟨f a - 1, (sub_one_lt (f a)).ne, (hbot.eventually_lt_atBot (f a - 1)).mono
      fun x hx => ⟨fun h => absurd h (not_lt.mpr (sub_one_lt (f a)).le), fun _ => hx⟩⟩

/-- **Lemma 2.43**, the step after o-minimality: a Darboux function on an open subset of an
ordered field whose one-sided limits exist in `R ∪ {±∞}` at every point is continuous. -/
theorem continuousOn_of_darboux {f : R → R} {A : Set R} (hA : IsOpen A) (hf : IsDarbouxOn f A)
    (hright : ∀ a ∈ A, HasLimitInExtended f (𝓝[>] a))
    (hleft : ∀ a ∈ A, HasLimitInExtended f (𝓝[<] a)) : ContinuousOn f A := by
  intro a ha
  obtain ⟨l, u, ⟨hl, hu⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hA.mem_nhds ha)
  obtain ⟨u', hau', hu'u⟩ := exists_between hu
  obtain ⟨l', hll', hl'a⟩ := exists_between hl
  have hAr : Icc a u' ⊆ A := fun z hz => hsub ⟨hl.trans_le hz.1, hz.2.trans_lt hu'u⟩
  have hAl : Icc l' a ⊆ A := fun z hz => hsub ⟨hll'.trans_le hz.1, hz.2.trans_lt hu⟩
  have hr : Tendsto f (𝓝[>] a) (𝓝 (f a)) := by
    by_contra hne
    obtain ⟨y, hy, hev⟩ := exists_eventually_of_ne (hright a ha) hne
    exact not_eventually_right hf hau' hAr hy hev
  have hl' : Tendsto f (𝓝[<] a) (𝓝 (f a)) := by
    by_contra hne
    obtain ⟨y, hy, hev⟩ := exists_eventually_of_ne (hleft a ha) hne
    exact not_eventually_left hf hl'a hAl hy hev
  have hcont : ContinuousAt f a :=
    continuousAt_iff_continuous_left'_right'.mpr ⟨hl', hr⟩
  exact hcont.continuousWithinAt

/-- The derivative conclusion of Lemma 2.43 from the extreme value and one-sided limit
hypotheses. -/
theorem continuousOn_deriv_of_darboux {f f' : R → R} {A : Set R} (hA : IsOpen A)
    (hd : ∀ x ∈ A, HasOrderDerivativeAt f x (f' x)) (hext : HasExtremeValuesOnIntervals f A)
    (hright : ∀ a ∈ A, HasLimitInExtended f' (𝓝[>] a))
    (hleft : ∀ a ∈ A, HasLimitInExtended f' (𝓝[<] a)) : ContinuousOn f' A :=
  continuousOn_of_darboux hA (isDarbouxOn_orderDerivative hd hext) hright hleft

end IntegrationTCVF.Section2
