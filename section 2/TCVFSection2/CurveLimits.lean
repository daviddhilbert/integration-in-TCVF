module

public import Section2.PowerBounded
public import Section3.Monotonicity
public import TCVFSection2.DefinableTerms
public import Mathlib.Topology.Order.LeftRight
public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Topology.Algebra.Order.Field

/-!
# Limits of monotone pieces

Order-theoretic steps used to derive the limits of bounded definable curves from monotonicity
(first paper, Corollary 3.4) and from the o-minimality of `T` in the form of the first paper
(`IsOMinimal`: every definable subset of the field is a finite union of unary cells):

* a finite cover of a final segment, or of an interval `(0, t)`, by order-convex sets has a member
  containing a final segment, or an interval `(0, ε)` (`exists_Ioi_subset_of_cover`,
  `exists_Ioo_subset_of_cover`);
* in an o-minimal ordered field a nonempty definable set that is bounded above has a supremum, and
  one bounded below has an infimum (`exists_isLUB_of_isOMinimal`, `exists_isGLB_of_isOMinimal`);
* a monotone piece whose values on a final segment, or on `(0, ε)`, have a supremum and an infimum
  converges at `+∞`, or at `0⁺` (`tendsto_atTop_of_monotonePiece`,
  `tendsto_zero_of_monotonePiece`).
-/

public section

noncomputable section

namespace IntegrationTCVF.Section2

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 Set Filter Topology

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- A finite cover of a final segment by order-convex sets has a member containing a final
segment. -/
theorem exists_Ioi_subset_of_cover {ι : Type*} [Finite ι] {D : ι → Set K}
    (hD : ∀ i, (D i).OrdConnected) {c : K} (hcov : Ioi c ⊆ ⋃ i, D i) :
    ∃ i, ∃ p, Ioi p ⊆ D i := by
  by_contra hno
  push Not at hno
  -- every member is bounded above
  have hbdd (i : ι) : ∃ b, ∀ y ∈ D i, y ≤ b := by
    by_contra hub
    push Not at hub
    obtain ⟨y₀, hy₀⟩ := hub 0
    apply hno i y₀
    intro x hx
    obtain ⟨y, hy, hxy⟩ := hub x
    exact (hD i).out hy₀.1 hy ⟨(mem_Ioi.mp hx).le, hxy.le⟩
  choose b hb using hbdd
  obtain ⟨M, hM⟩ := (Set.finite_range b).bddAbove
  have hx : max M c + 1 ∈ Ioi c := lt_of_le_of_lt (le_max_right M c) (lt_add_one _)
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov hx)
  have h1 := hb i _ hi
  have h2 : b i ≤ M := hM (mem_range_self i)
  linarith [le_max_left M c]

/-- A finite cover of `(0, t)` by order-convex sets has a member containing some `(0, ε)`. -/
theorem exists_Ioo_subset_of_cover {ι : Type*} [Finite ι] {D : ι → Set K}
    (hD : ∀ i, (D i).OrdConnected) {t : K} (ht : 0 < t) (hcov : Ioo 0 t ⊆ ⋃ i, D i) :
    ∃ i, ∃ ε, 0 < ε ∧ Ioo 0 ε ⊆ D i := by
  by_contra hno
  push Not at hno
  -- the positive points of every member stay away from `0`
  have hfar (i : ι) : ∃ ε, 0 < ε ∧ ∀ y ∈ D i, 0 < y → ε ≤ y := by
    by_contra hnear
    push Not at hnear
    obtain ⟨y₀, hy₀, hy₀pos, -⟩ := hnear 1 one_pos
    apply hno i y₀ hy₀pos
    intro x hx
    obtain ⟨y, hy, hypos, hyx⟩ := hnear x hx.1
    exact (hD i).out hy hy₀ ⟨hyx.le, hx.2.le⟩
  choose ε hε hεfar using hfar
  have hne : Nonempty ι := by
    obtain ⟨i, -⟩ := mem_iUnion.mp (hcov ⟨half_pos ht, half_lt_self ht⟩)
    exact ⟨i⟩
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min ε
  set δ := min t (ε i₀) with hδ
  have hδ0 : 0 < δ := lt_min ht (hε i₀)
  have hx : δ / 2 ∈ Ioo 0 t := ⟨half_pos hδ0, (half_lt_self hδ0).trans_le (min_le_left _ _)⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov hx)
  have h1 := hεfar i _ hi (half_pos hδ0)
  have h2 : δ ≤ ε i := (min_le_right _ _).trans (hi₀ i)
  linarith [half_lt_self hδ0]

section OMinimal

variable {L : FirstOrder.Language} [L.Structure K]

/-- A nonempty bounded-above unary cell has a supremum. -/
private theorem cell_isLUB {c : Set K} (hc : IsUnaryCell c) (hne : c.Nonempty) (hb : BddAbove c) :
    ∃ a, IsLUB c a := by
  rcases hc with rfl | ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
  · obtain ⟨M, hM⟩ := hb
    exact absurd (hM (mem_univ (M + 1))) (not_le.mpr (lt_add_one M))
  · exact ⟨a, isLUB_singleton⟩
  · exact ⟨a, isLUB_Iio⟩
  · obtain ⟨M, hM⟩ := hb
    have : max a M + 1 ∈ Ioi a := lt_of_le_of_lt (le_max_left a M) (lt_add_one _)
    have h := hM this
    linarith [le_max_right a M]
  · obtain ⟨x, hx⟩ := hne
    exact ⟨b, isLUB_Ioo (hx.1.trans hx.2)⟩

/-- A nonempty bounded-below unary cell has an infimum. -/
private theorem cell_isGLB {c : Set K} (hc : IsUnaryCell c) (hne : c.Nonempty) (hb : BddBelow c) :
    ∃ a, IsGLB c a := by
  rcases hc with rfl | ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
  · obtain ⟨M, hM⟩ := hb
    exact absurd (hM (mem_univ (M - 1))) (not_le.mpr (sub_one_lt M))
  · exact ⟨a, isGLB_singleton⟩
  · obtain ⟨M, hM⟩ := hb
    have : min a M - 1 ∈ Iio a := lt_of_lt_of_le (sub_one_lt _) (min_le_left a M)
    have h := hM this
    linarith [min_le_right a M]
  · exact ⟨a, isGLB_Ioi⟩
  · obtain ⟨x, hx⟩ := hne
    exact ⟨a, isGLB_Ioo (hx.1.trans hx.2)⟩

/-- In an o-minimal ordered field, a nonempty definable set that is bounded above has a
supremum. -/
theorem exists_isLUB_of_isOMinimal (hom : IsOMinimal (K := K) L) {s : Set K}
    (hs : (univ : Set K).Definable₁ L s) (hne : s.Nonempty) (hb : BddAbove s) :
    ∃ a, IsLUB s a := by
  classical
  obtain ⟨cells, hcells, rfl⟩ := hom s hs
  let cs := cells.filter (fun c => c.Nonempty)
  have hcs : (⋃ c ∈ cells, c) = ⋃ c ∈ cs, c := by
    ext x
    simp only [mem_iUnion, exists_prop, cs, Finset.mem_filter]
    exact ⟨fun ⟨c, hc, hx⟩ => ⟨c, ⟨hc, x, hx⟩, hx⟩, fun ⟨c, ⟨hc, _⟩, hx⟩ => ⟨c, hc, hx⟩⟩
  rw [hcs] at hb hne ⊢
  have key : ∀ t : Finset (Set K), t ⊆ cs → (⋃ c ∈ t, c).Nonempty →
      ∃ a, IsLUB (⋃ c ∈ t, c) a := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _ h; simp at h
    | insert x t hx ih =>
      intro hsub hne'
      have hxcs := hsub (Finset.mem_insert_self x t)
      have hxne : x.Nonempty := (Finset.mem_filter.mp hxcs).2
      have hxb : BddAbove x := hb.mono fun y hy => mem_biUnion hxcs hy
      obtain ⟨a, ha⟩ := cell_isLUB (hcells x (Finset.mem_filter.mp hxcs).1) hxne hxb
      rw [Finset.set_biUnion_insert]
      by_cases ht : (⋃ c ∈ t, c).Nonempty
      · obtain ⟨b, hb'⟩ := ih (fun y hy => hsub (Finset.mem_insert_of_mem hy)) ht
        exact ⟨a ⊔ b, ha.union hb'⟩
      · rw [not_nonempty_iff_eq_empty.mp ht, union_empty]
        exact ⟨a, ha⟩
  exact key cs le_rfl hne

/-- In an o-minimal ordered field, a nonempty definable set that is bounded below has an
infimum. -/
theorem exists_isGLB_of_isOMinimal (hom : IsOMinimal (K := K) L) {s : Set K}
    (hs : (univ : Set K).Definable₁ L s) (hne : s.Nonempty) (hb : BddBelow s) :
    ∃ a, IsGLB s a := by
  classical
  obtain ⟨cells, hcells, rfl⟩ := hom s hs
  let cs := cells.filter (fun c => c.Nonempty)
  have hcs : (⋃ c ∈ cells, c) = ⋃ c ∈ cs, c := by
    ext x
    simp only [mem_iUnion, exists_prop, cs, Finset.mem_filter]
    exact ⟨fun ⟨c, hc, hx⟩ => ⟨c, ⟨hc, x, hx⟩, hx⟩, fun ⟨c, ⟨hc, _⟩, hx⟩ => ⟨c, hc, hx⟩⟩
  rw [hcs] at hb hne ⊢
  have key : ∀ t : Finset (Set K), t ⊆ cs → (⋃ c ∈ t, c).Nonempty →
      ∃ a, IsGLB (⋃ c ∈ t, c) a := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _ h; simp at h
    | insert x t hx ih =>
      intro hsub hne'
      have hxcs := hsub (Finset.mem_insert_self x t)
      have hxne : x.Nonempty := (Finset.mem_filter.mp hxcs).2
      have hxb : BddBelow x := hb.mono fun y hy => mem_biUnion hxcs hy
      obtain ⟨a, ha⟩ := cell_isGLB (hcells x (Finset.mem_filter.mp hxcs).1) hxne hxb
      rw [Finset.set_biUnion_insert]
      by_cases ht : (⋃ c ∈ t, c).Nonempty
      · obtain ⟨b, hb'⟩ := ih (fun y hy => hsub (Finset.mem_insert_of_mem hy)) ht
        exact ⟨a ⊓ b, ha.union hb'⟩
      · rw [not_nonempty_iff_eq_empty.mp ht, union_empty]
        exact ⟨a, ha⟩
  exact key cs le_rfl hne

end OMinimal

variable [TopologicalSpace K] [OrderTopology K]

/-- A monotone piece containing a final segment, whose values there have a supremum and an
infimum, converges at `+∞`. -/
theorem tendsto_atTop_of_monotonePiece {f : K → K} {D : Set K} (hf : MonotonePiece f D) {p : K}
    (hp : Ioi p ⊆ D) {a b : K} (ha : IsLUB (f '' Ioi p) a) (hb : IsGLB (f '' Ioi p) b) :
    ∃ l, Tendsto f atTop (𝓝 l) := by
  have hev : ∀ᶠ x in atTop, x ∈ Ioi p := eventually_gt_atTop p
  rcases hf with hc | hinc | hdec
  · refine ⟨f (p + 1), tendsto_const_nhds.congr' ?_⟩
    filter_upwards [hev] with x hx
    exact hc _ (hp (lt_add_one p)) _ (hp hx)
  · refine ⟨a, tendsto_order.mpr ⟨fun l hl => ?_, fun u hu => ?_⟩⟩
    · obtain ⟨_, ⟨x₀, hx₀, rfl⟩, hlt, -⟩ := ha.exists_between hl
      filter_upwards [eventually_gt_atTop x₀] with x hx
      exact hlt.trans (hinc (hp hx₀) (hp (mem_Ioi.mpr (lt_trans hx₀ hx))) hx)
    · filter_upwards [hev] with x hx
      exact lt_of_le_of_lt (ha.1 (mem_image_of_mem f hx)) hu
  · refine ⟨b, tendsto_order.mpr ⟨fun l hl => ?_, fun u hu => ?_⟩⟩
    · filter_upwards [hev] with x hx
      exact lt_of_lt_of_le hl (hb.1 (mem_image_of_mem f hx))
    · obtain ⟨_, ⟨x₀, hx₀, rfl⟩, -, hlt⟩ := hb.exists_between hu
      filter_upwards [eventually_gt_atTop x₀] with x hx
      exact (hdec (hp hx₀) (hp (mem_Ioi.mpr (lt_trans hx₀ hx))) hx).trans hlt

/-- A monotone piece containing an interval `(0, ε)`, whose values there have a supremum and an
infimum, converges at `0⁺`. -/
theorem tendsto_zero_of_monotonePiece {f : K → K} {D : Set K} (hf : MonotonePiece f D) {ε : K}
    (hε : 0 < ε) (hp : Ioo 0 ε ⊆ D) {a b : K} (ha : IsLUB (f '' Ioo 0 ε) a)
    (hb : IsGLB (f '' Ioo 0 ε) b) : ∃ l, Tendsto f (𝓝[>] 0) (𝓝 l) := by
  have hev : ∀ᶠ x in 𝓝[>] (0 : K), x ∈ Ioo 0 ε := Ioo_mem_nhdsGT hε
  rcases hf with hc | hinc | hdec
  · refine ⟨f (ε / 2), tendsto_const_nhds.congr' ?_⟩
    filter_upwards [hev] with x hx
    exact hc _ (hp ⟨half_pos hε, half_lt_self hε⟩) _ (hp hx)
  · refine ⟨b, tendsto_order.mpr ⟨fun l hl => ?_, fun u hu => ?_⟩⟩
    · filter_upwards [hev] with x hx
      exact lt_of_lt_of_le hl (hb.1 (mem_image_of_mem f hx))
    · obtain ⟨_, ⟨x₀, hx₀, rfl⟩, -, hlt⟩ := hb.exists_between hu
      filter_upwards [Ioo_mem_nhdsGT hx₀.1] with x hx
      exact (hinc (hp ⟨hx.1, hx.2.trans hx₀.2⟩) (hp hx₀) hx.2).trans hlt
  · refine ⟨a, tendsto_order.mpr ⟨fun l hl => ?_, fun u hu => ?_⟩⟩
    · obtain ⟨_, ⟨x₀, hx₀, rfl⟩, hlt, -⟩ := ha.exists_between hl
      filter_upwards [Ioo_mem_nhdsGT hx₀.1] with x hx
      exact hlt.trans (hdec (hp ⟨hx.1, hx.2.trans hx₀.2⟩) (hp hx₀) hx.2)
    · filter_upwards [hev] with x hx
      exact lt_of_le_of_lt (ha.1 (mem_image_of_mem f hx)) hu

end IntegrationTCVF.Section2
