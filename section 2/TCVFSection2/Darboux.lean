module

public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Order.LeftRight
public import Mathlib.Topology.Order.DenselyOrdered

/-!
# Lemma 2.43 · Definable Darboux functions are continuous

Lemma 2.43: in an o-minimal field, a definable Darboux function on an open set is continuous;
in particular the derivative of a differentiable definable function is continuous.

The proof in the paper: by o-minimality the one-sided limits of `f` exist at every point, in
`R ∪ {±∞}`, and a Darboux function has no discontinuity at which both one-sided limits exist.
Lean proves the second step for any ordered field with its order topology
(`continuousOn_of_darboux`); the existence of the one-sided limits, which is o-minimal
monotonicity (van den Dries, *Tame topology*, Chapter 3), is the hypothesis `HasOneSidedLimit`.
The second sentence of the lemma is the first applied to `f'`, which has the Darboux property by
Darboux's theorem (an o-minimal field satisfies the extreme value theorem for definable
continuous functions on closed bounded intervals).

The Darboux property is asked only for intervals `[a, b] ⊆ A`; this is weaker than the
hypothesis of the paper, so the statement here is slightly stronger.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section2

open Set Filter Topology

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [TopologicalSpace R] [OrderTopology R]

/-- The Darboux (intermediate value) property on the closed intervals contained in `A`. -/
@[expose]
def IsDarbouxOn (f : R → R) (A : Set R) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, a ≤ b → Icc a b ⊆ A → ∀ y ∈ uIcc (f a) (f b), ∃ c ∈ Icc a b, f c = y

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

end IntegrationTCVF.Section2
