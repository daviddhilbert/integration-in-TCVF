module

public import TCVFSection2.Darboux
public import TCVFSection2.CurveLimits
public import TCVFSection2.FiberContinuity
public import Section3.Monotonicity
public import TCVFSection2.Unfoldings

/-!
# Lemma 2.43 in an o-minimal field

Lemma 2.43 concerns an o-minimal field `(R, <, …)`: a definable Darboux function on an open set
is continuous, and the derivative of a differentiable definable function is continuous.

`Darboux` proves both conclusions over any ordered field with its order topology, assuming the
one-sided limits (`HasLimitInExtended`) and, for the derivative, the extreme values of the
functions `x ↦ f x - y * x` on closed intervals (`HasExtremeValuesOnIntervals`). Here these
hypotheses are derived for definable functions in an o-minimal field from two theorems of
van den Dries, *Tame topology and o-minimal structures*, collected with the definability of the
order and of the field operations in `OMinimalFieldLiterature`:

* the monotonicity theorem (Chapter 3, (1.2)), in the form that a definable function on an open
  interval is constant or strictly monotone on an interval at each end;
* the extreme value theorem for definable continuous functions on closed bounded intervals
  (Chapter 6, §1).

Suprema of definable sets come from o-minimality itself (`exists_isLUB_of_isOMinimal`). The graph
of the derivative of a definable function is definable (`OMinimalFieldLiterature.def_deriv`).
The results are `OMinimalFieldLiterature.lemma_2_43` and `OMinimalFieldLiterature.lemma_2_43_deriv`.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section2

open FirstOrder FirstOrder.Language Set Filter Topology
open GeneralizedEuler.Section2 GeneralizedEuler.Section3

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [TopologicalSpace R]
  [OrderTopology R]

section Limits

/-- A function constant or strictly monotone on `(a, c)` has a limit at `a⁺` in `R ∪ {±∞}`, when
the needed infimum or supremum of its values exists. -/
theorem hasLimitInExtended_right_of_monotonePiece {f : R → R} {a c : R} (hac : a < c)
    (hm : MonotonePiece f (Ioo a c))
    (hglb : BddBelow (f '' Ioo a c) → ∃ l, IsGLB (f '' Ioo a c) l)
    (hlub : BddAbove (f '' Ioo a c) → ∃ l, IsLUB (f '' Ioo a c) l) :
    HasLimitInExtended f (𝓝[>] a) := by
  have hev : ∀ᶠ x in 𝓝[>] a, x ∈ Ioo a c := Ioo_mem_nhdsGT hac
  rcases hm with hconst | hinc | hdec
  · left
    refine ⟨f ((a + c) / 2), tendsto_const_nhds.congr' ?_⟩
    filter_upwards [hev] with x hx
    exact hconst _ ⟨by linarith, by linarith⟩ _ hx
  · by_cases hb : BddBelow (f '' Ioo a c)
    · obtain ⟨l, hl⟩ := hglb hb
      left
      refine ⟨l, tendsto_order.mpr ⟨fun l' hl' => ?_, fun u hu => ?_⟩⟩
      · filter_upwards [hev] with x hx
        exact lt_of_lt_of_le hl' (hl.1 (mem_image_of_mem f hx))
      · obtain ⟨_, ⟨x₀, hx₀, rfl⟩, -, hlt⟩ := hl.exists_between hu
        filter_upwards [Ioo_mem_nhdsGT hx₀.1] with x hx
        exact (hinc ⟨hx.1, hx.2.trans hx₀.2⟩ hx₀ hx.2).trans hlt
    · right; right
      rw [tendsto_atBot]
      intro M
      obtain ⟨_, ⟨x₀, hx₀, rfl⟩, hlt⟩ : ∃ y ∈ f '' Ioo a c, y < M := by
        by_contra! h
        exact hb ⟨M, fun y hy => h y hy⟩
      filter_upwards [Ioo_mem_nhdsGT hx₀.1] with x hx
      exact ((hinc ⟨hx.1, hx.2.trans hx₀.2⟩ hx₀ hx.2).trans hlt).le
  · by_cases hb : BddAbove (f '' Ioo a c)
    · obtain ⟨l, hl⟩ := hlub hb
      left
      refine ⟨l, tendsto_order.mpr ⟨fun l' hl' => ?_, fun u hu => ?_⟩⟩
      · obtain ⟨_, ⟨x₀, hx₀, rfl⟩, hlt, -⟩ := hl.exists_between hl'
        filter_upwards [Ioo_mem_nhdsGT hx₀.1] with x hx
        exact hlt.trans (hdec ⟨hx.1, hx.2.trans hx₀.2⟩ hx₀ hx.2)
      · filter_upwards [hev] with x hx
        exact lt_of_le_of_lt (hl.1 (mem_image_of_mem f hx)) hu
    · right; left
      rw [tendsto_atTop]
      intro M
      obtain ⟨_, ⟨x₀, hx₀, rfl⟩, hlt⟩ : ∃ y ∈ f '' Ioo a c, M < y := by
        by_contra! h
        exact hb ⟨M, fun y hy => h y hy⟩
      filter_upwards [Ioo_mem_nhdsGT hx₀.1] with x hx
      exact (hlt.trans (hdec ⟨hx.1, hx.2.trans hx₀.2⟩ hx₀ hx.2)).le

/-- A function constant or strictly monotone on `(c, a)` has a limit at `a⁻` in `R ∪ {±∞}`, when
the needed infimum or supremum of its values exists. -/
theorem hasLimitInExtended_left_of_monotonePiece {f : R → R} {a c : R} (hca : c < a)
    (hm : MonotonePiece f (Ioo c a))
    (hglb : BddBelow (f '' Ioo c a) → ∃ l, IsGLB (f '' Ioo c a) l)
    (hlub : BddAbove (f '' Ioo c a) → ∃ l, IsLUB (f '' Ioo c a) l) :
    HasLimitInExtended f (𝓝[<] a) := by
  have hev : ∀ᶠ x in 𝓝[<] a, x ∈ Ioo c a := Ioo_mem_nhdsLT hca
  rcases hm with hconst | hinc | hdec
  · left
    refine ⟨f ((c + a) / 2), tendsto_const_nhds.congr' ?_⟩
    filter_upwards [hev] with x hx
    exact hconst _ ⟨by linarith, by linarith⟩ _ hx
  · by_cases hb : BddAbove (f '' Ioo c a)
    · obtain ⟨l, hl⟩ := hlub hb
      left
      refine ⟨l, tendsto_order.mpr ⟨fun l' hl' => ?_, fun u hu => ?_⟩⟩
      · obtain ⟨_, ⟨x₀, hx₀, rfl⟩, hlt, -⟩ := hl.exists_between hl'
        filter_upwards [Ioo_mem_nhdsLT hx₀.2] with x hx
        exact hlt.trans (hinc hx₀ ⟨hx₀.1.trans hx.1, hx.2⟩ hx.1)
      · filter_upwards [hev] with x hx
        exact lt_of_le_of_lt (hl.1 (mem_image_of_mem f hx)) hu
    · right; left
      rw [tendsto_atTop]
      intro M
      obtain ⟨_, ⟨x₀, hx₀, rfl⟩, hlt⟩ : ∃ y ∈ f '' Ioo c a, M < y := by
        by_contra! h
        exact hb ⟨M, fun y hy => h y hy⟩
      filter_upwards [Ioo_mem_nhdsLT hx₀.2] with x hx
      exact (hlt.trans (hinc hx₀ ⟨hx₀.1.trans hx.1, hx.2⟩ hx.1)).le
  · by_cases hb : BddBelow (f '' Ioo c a)
    · obtain ⟨l, hl⟩ := hglb hb
      left
      refine ⟨l, tendsto_order.mpr ⟨fun l' hl' => ?_, fun u hu => ?_⟩⟩
      · filter_upwards [hev] with x hx
        exact lt_of_lt_of_le hl' (hl.1 (mem_image_of_mem f hx))
      · obtain ⟨_, ⟨x₀, hx₀, rfl⟩, -, hlt⟩ := hl.exists_between hu
        filter_upwards [Ioo_mem_nhdsLT hx₀.2] with x hx
        exact (hdec hx₀ ⟨hx₀.1.trans hx.1, hx.2⟩ hx.1).trans hlt
    · right; right
      rw [tendsto_atBot]
      intro M
      obtain ⟨_, ⟨x₀, hx₀, rfl⟩, hlt⟩ : ∃ y ∈ f '' Ioo c a, y < M := by
        by_contra! h
        exact hb ⟨M, fun y hy => h y hy⟩
      filter_upwards [Ioo_mem_nhdsLT hx₀.2] with x hx
      exact ((hdec hx₀ ⟨hx₀.1.trans hx.1, hx.2⟩ hx.1).trans hlt).le

/-- A function with a derivative at `x` is continuous at `x`. -/
theorem continuousAt_of_hasOrderDerivativeAt {f : R → R} {x d : R}
    (h : HasOrderDerivativeAt f x d) : ContinuousAt f x := by
  obtain ⟨δ, hδ, hq⟩ := hasOrderDerivativeAt_iff.mp h 1 one_pos
  have key : ∀ ε > 0, ∀ᶠ y in 𝓝 x, |f y - f x| < ε := by
    intro ε hε
    have hC : 0 < |d| + 1 := by positivity
    set η := min δ (ε / (|d| + 1)) with hηdef
    have hη : 0 < η := lt_min hδ (div_pos hε hC)
    filter_upwards [Ioo_mem_nhds (show x - η < x by linarith) (show x < x + η by linarith)]
      with y hy
    by_cases hyx : y = x
    · rw [hyx, sub_self, abs_zero]
      exact hε
    have hh : y - x ≠ 0 := sub_ne_zero.mpr hyx
    have habs : |y - x| < η :=
      abs_sub_lt_iff.mpr ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have hq' := hq (y - x) hh (habs.trans_le (min_le_left _ _))
    have hxy : x + (y - x) = y := by ring
    rw [hxy] at hq'
    have hb : |(f y - f x) / (y - x)| < |d| + 1 := by
      calc |(f y - f x) / (y - x)| = |((f y - f x) / (y - x) - d) + d| := by ring_nf
        _ ≤ |(f y - f x) / (y - x) - d| + |d| := abs_add_le _ _
        _ < 1 + |d| := by linarith
        _ = |d| + 1 := by ring
    rw [abs_div] at hb
    have hpos : 0 < |y - x| := abs_pos.mpr hh
    have h1 : |f y - f x| < (|d| + 1) * |y - x| := (div_lt_iff₀ hpos).mp hb
    calc |f y - f x| < (|d| + 1) * |y - x| := h1
      _ ≤ (|d| + 1) * (ε / (|d| + 1)) := by
          gcongr
          exact habs.le.trans (min_le_right _ _)
      _ = ε := by field_simp
  show Tendsto f (𝓝 x) (𝓝 (f x))
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun b hb => ?_⟩
  · filter_upwards [key (f x - a) (sub_pos.mpr ha)] with y hy
    linarith [(abs_sub_lt_iff.mp hy).2]
  · filter_upwards [key (b - f x) (sub_pos.mpr hb)] with y hy
    linarith [(abs_sub_lt_iff.mp hy).1]

end Limits

section Literature

variable (R) (L' : Language) [L'.Structure R]

/-- **The o-minimal inputs of Lemma 2.43.** `R` is an o-minimal expansion of an ordered field in
the language `L'`: o-minimality, definability of the order and of the field operations, and two
theorems of van den Dries, *Tame topology and o-minimal structures*: the monotonicity theorem
(Chapter 3, (1.2)), at each end of an open interval, and the extreme value theorem for definable
continuous functions on closed bounded intervals (Chapter 6, §1). -/
structure OMinimalFieldLiterature : Prop where
  /-- Every definable subset of `R` is a finite union of points and open intervals. -/
  omin : IsOMinimal (K := R) L'
  lt : Def L' {x : Fin 2 → R | x 0 < x 1}
  add : Def L' {x : Fin 3 → R | x 2 = x 0 + x 1}
  mul : Def L' {x : Fin 3 → R | x 2 = x 0 * x 1}
  /-- Monotonicity theorem, at the left end of an interval. -/
  mono_right : ∀ (f : R → R) {a b : R}, a < b →
    Def L' {w : Fin 2 → R | w 0 ∈ Ioo a b ∧ f (w 0) = w 1} →
    ∃ c, a < c ∧ c ≤ b ∧ MonotonePiece f (Ioo a c)
  /-- Monotonicity theorem, at the right end of an interval. -/
  mono_left : ∀ (f : R → R) {a b : R}, a < b →
    Def L' {w : Fin 2 → R | w 0 ∈ Ioo a b ∧ f (w 0) = w 1} →
    ∃ c, a ≤ c ∧ c < b ∧ MonotonePiece f (Ioo c b)
  /-- Extreme value theorem. -/
  extreme : ∀ (g : R → R) {a b : R}, a ≤ b →
    Def L' {w : Fin 2 → R | w 0 ∈ Icc a b ∧ g (w 0) = w 1} → ContinuousOn g (Icc a b) →
    ∃ c ∈ Icc a b, IsMinOn g (Icc a b) c

end Literature

namespace OMinimalFieldLiterature

variable {L' : Language} [L'.Structure R] (H : OMinimalFieldLiterature R L')
include H

set_option linter.unusedSectionVars false in
theorem def_lt' {β : Type*} [Finite β] {s t : (β → R) → R} (hs : IsDefTerm L' s)
    (ht : IsDefTerm L' t) : Def L' {v | s v < t v} :=
  def_rel₂ (R := (· < ·)) H.lt hs ht

set_option linter.unusedSectionVars false in
omit H in
theorem def_eq' {β : Type*} [Finite β] {s t : (β → R) → R} (hs : IsDefTerm L' s)
    (ht : IsDefTerm L' t) : Def L' {v | s v = t v} :=
  def_rel₂ (R := (· = ·)) def_eq_diagonal hs ht

theorem def_le' {β : Type*} [Finite β] {s t : (β → R) → R} (hs : IsDefTerm L' s)
    (ht : IsDefTerm L' t) : Def L' {v | s v ≤ t v} := by
  convert (H.def_lt' hs ht).union (def_eq' hs ht) using 1
  ext v
  simp only [mem_ofPred_eq, mem_union, le_iff_lt_or_eq]

set_option linter.unusedSectionVars false in
theorem isDefTerm_add' {β : Type*} [Finite β] {s t : (β → R) → R} (hs : IsDefTerm L' s)
    (ht : IsDefTerm L' t) : IsDefTerm L' (fun v => s v + t v) :=
  IsDefTerm.comp₂ (F := (· + ·)) H.add hs ht

set_option linter.unusedSectionVars false in
theorem isDefTerm_mul' {β : Type*} [Finite β] {s t : (β → R) → R} (hs : IsDefTerm L' s)
    (ht : IsDefTerm L' t) : IsDefTerm L' (fun v => s v * t v) :=
  IsDefTerm.comp₂ (F := (· * ·)) H.mul hs ht

/-- The graph of `f` on an interval inside `A`. -/
theorem def_graph_Ioo {A : Set R} {f : R → R}
    (hf : Def L' {w : Fin 2 → R | w 0 ∈ A ∧ f (w 0) = w 1}) {p q : R} (hpq : Ioo p q ⊆ A) :
    Def L' {w : Fin 2 → R | w 0 ∈ Ioo p q ∧ f (w 0) = w 1} := by
  have h1 := H.def_lt' (isDefTerm_const (β := Fin 2) p) (isDefTerm_coord 0)
  have h2 := H.def_lt' (isDefTerm_coord (β := Fin 2) 0) (isDefTerm_const q)
  convert (h1.inter h2).inter hf using 1
  ext w
  simp only [mem_ofPred_eq, mem_inter_iff, mem_Ioo]
  constructor
  · rintro ⟨hw, hfw⟩
    exact ⟨⟨hw.1, hw.2⟩, hpq hw, hfw⟩
  · rintro ⟨⟨h1, h2⟩, -, hfw⟩
    exact ⟨⟨h1, h2⟩, hfw⟩

set_option linter.unusedSectionVars false in
/-- The image of an interval under a function definable there. -/
theorem definable₁_image {f : R → R} {p q : R}
    (hf : Def L' {w : Fin 2 → R | w 0 ∈ Ioo p q ∧ f (w 0) = w 1}) :
    (univ : Set R).Definable₁ L' (f '' Ioo p q) := by
  have h := (hf.preimage (![Sum.inr 0, Sum.inl 0] : Fin 2 → Fin 1 ⊕ Fin 1)).exists_coords
  unfold Set.Definable₁
  convert h using 1
  ext x
  simp only [mem_ofPred_eq, mem_image]
  constructor
  · rintro ⟨y, hy, hfy⟩
    exact ⟨fun _ => y, by simpa using hy, by simpa using hfy⟩
  · rintro ⟨u, hu, hfu⟩
    exact ⟨u 0, by simpa using hu, by simpa using hfu⟩

/-- **One-sided limits.** A definable function on an open set has, at every point, a limit from
the right in `R ∪ {±∞}`. -/
theorem hasLimitInExtended_right {A : Set R} (hA : IsOpen A) {f : R → R}
    (hf : Def L' {w : Fin 2 → R | w 0 ∈ A ∧ f (w 0) = w 1}) {a : R} (ha : a ∈ A) :
    HasLimitInExtended f (𝓝[>] a) := by
  obtain ⟨l, u, ⟨hl, hu⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hA.mem_nhds ha)
  have hg := H.def_graph_Ioo hf (p := a) (q := u) fun x hx => hsub ⟨hl.trans hx.1, hx.2⟩
  obtain ⟨c, hac, hcu, hm⟩ := H.mono_right f hu hg
  have hgc := H.def_graph_Ioo hf (p := a) (q := c)
    fun x hx => hsub ⟨hl.trans hx.1, hx.2.trans_le hcu⟩
  have himg := H.definable₁_image hgc
  have hne : (f '' Ioo a c).Nonempty := (nonempty_Ioo.mpr hac).image f
  exact hasLimitInExtended_right_of_monotonePiece hac hm
    (fun hb => exists_isGLB_of_isOMinimal H.omin himg hne hb)
    (fun hb => exists_isLUB_of_isOMinimal H.omin himg hne hb)

/-- **One-sided limits.** A definable function on an open set has, at every point, a limit from
the left in `R ∪ {±∞}`. -/
theorem hasLimitInExtended_left {A : Set R} (hA : IsOpen A) {f : R → R}
    (hf : Def L' {w : Fin 2 → R | w 0 ∈ A ∧ f (w 0) = w 1}) {a : R} (ha : a ∈ A) :
    HasLimitInExtended f (𝓝[<] a) := by
  obtain ⟨l, u, ⟨hl, hu⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hA.mem_nhds ha)
  have hg := H.def_graph_Ioo hf (p := l) (q := a) fun x hx => hsub ⟨hx.1, hx.2.trans hu⟩
  obtain ⟨c, hlc, hca, hm⟩ := H.mono_left f hl hg
  have hgc := H.def_graph_Ioo hf (p := c) (q := a)
    fun x hx => hsub ⟨hlc.trans_lt hx.1, hx.2.trans hu⟩
  have himg := H.definable₁_image hgc
  have hne : (f '' Ioo c a).Nonempty := (nonempty_Ioo.mpr hca).image f
  exact hasLimitInExtended_left_of_monotonePiece hca hm
    (fun hb => exists_isGLB_of_isOMinimal H.omin himg hne hb)
    (fun hb => exists_isLUB_of_isOMinimal H.omin himg hne hb)

/-- **Extreme values.** For a definable function with a derivative at every point of `A`, every
function `x ↦ f x - y * x` attains a minimum and a maximum on each closed interval in `A`. -/
theorem hasExtremeValuesOnIntervals {A : Set R} {f f' : R → R}
    (hf : Def L' {w : Fin 2 → R | w 0 ∈ A ∧ f (w 0) = w 1})
    (hd : ∀ x ∈ A, HasOrderDerivativeAt f x (f' x)) : HasExtremeValuesOnIntervals f A := by
  intro a b hab hsub y
  have hcont : ContinuousOn (fun x => f x - y * x) (Icc a b) := by
    intro x hx
    exact ((continuousAt_of_hasOrderDerivativeAt (hd x (hsub hx))).sub
      (continuousAt_const.mul continuousAt_id)).continuousWithinAt
  have hdefs (s : R) :
      Def L' {w : Fin 2 → R | w 0 ∈ Icc a b ∧ s * (f (w 0) - y * w 0) = w 1} := by
    let x0 : Fin 2 ⊕ Fin 1 := Sum.inl 0
    let x1 : Fin 2 ⊕ Fin 1 := Sum.inl 1
    let u0 : Fin 2 ⊕ Fin 1 := Sum.inr 0
    have hS : Def L' {v : Fin 2 ⊕ Fin 1 → R | (a ≤ v x0 ∧ v x0 ≤ b) ∧
        (v x0 ∈ A ∧ f (v x0) = v u0) ∧ v x1 = s * (v u0 + (-y) * v x0)} := by
      have hle1 := H.def_le' (isDefTerm_const (β := Fin 2 ⊕ Fin 1) a) (isDefTerm_coord x0)
      have hle2 := H.def_le' (isDefTerm_coord (β := Fin 2 ⊕ Fin 1) x0) (isDefTerm_const b)
      have hg := hf.preimage (![x0, u0] : Fin 2 → Fin 2 ⊕ Fin 1)
      have heq := def_eq' (L' := L') (isDefTerm_coord (β := Fin 2 ⊕ Fin 1) x1)
        (H.isDefTerm_mul' (isDefTerm_const s) (H.isDefTerm_add' (isDefTerm_coord u0)
          (H.isDefTerm_mul' (isDefTerm_const (-y)) (isDefTerm_coord x0))))
      convert (hle1.inter hle2).inter (hg.inter heq) using 1
      ext v
      simp only [mem_ofPred_eq, mem_inter_iff, Function.comp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
    convert hS.exists_coords using 1
    ext w
    simp only [mem_ofPred_eq, mem_Icc, x0, x1, u0, Sum.elim_inl, Sum.elim_inr]
    constructor
    · rintro ⟨hw, hfw⟩
      refine ⟨fun _ => f (w 0), ⟨hw, ⟨hsub hw, rfl⟩, ?_⟩⟩
      rw [← hfw]
      ring
    · rintro ⟨u, hw, ⟨-, hfu⟩, hval⟩
      refine ⟨hw, ?_⟩
      rw [hval, ← hfu]
      ring
  obtain ⟨c₁, hc₁, hmin⟩ := H.extreme (fun x => 1 * (f x - y * x)) hab (hdefs 1)
    (continuousOn_const.mul hcont)
  obtain ⟨c₂, hc₂, hmax⟩ := H.extreme (fun x => -1 * (f x - y * x)) hab (hdefs (-1))
    (continuousOn_const.mul hcont)
  refine ⟨⟨c₁, hc₁, isMinOn_iff.mpr fun x hx => ?_⟩, ⟨c₂, hc₂, isMaxOn_iff.mpr fun x hx => ?_⟩⟩
  · have := isMinOn_iff.mp hmin x hx
    simp only [one_mul] at this
    exact this
  · have := isMinOn_iff.mp hmax x hx
    simp only [neg_one_mul, neg_le_neg_iff] at this
    exact this

omit H in
/-- The defining condition of the derivative, in the form used for its definability. -/
private theorem deriv_eq_iff {A : Set R} (hA : IsOpen A) {f f' : R → R}
    (hd : ∀ x ∈ A, HasOrderDerivativeAt f x (f' x)) {x d : R} (hx : x ∈ A) :
    f' x = d ↔ ∀ ε : R, 0 < ε → ∃ δ : R, 0 < δ ∧ ∀ h u v : R, h ≠ 0 → h * h < δ * δ →
      (x + h ∈ A ∧ f (x + h) = u) → (x ∈ A ∧ f x = v) →
      (u + (-1) * v + (-1) * (d * h)) * (u + (-1) * v + (-1) * (d * h)) <
        (ε * h) * (ε * h) := by
  have hsq (X : R) {ε h : R} (hε : 0 < ε) (hh : h ≠ 0) :
      X * X < (ε * h) * (ε * h) ↔ |X| < ε * |h| := by
    rw [← abs_mul_abs_self X, ← abs_mul_abs_self (ε * h), abs_mul, abs_of_pos hε]
    exact (mul_self_lt_mul_self_iff (abs_nonneg X)
      (mul_nonneg hε.le (abs_nonneg h))).symm
  have hsqδ {δ h : R} (hδ : 0 < δ) : h * h < δ * δ ↔ |h| < δ := by
    rw [← abs_mul_abs_self h]
    exact (mul_self_lt_mul_self_iff (abs_nonneg h) hδ.le).symm
  constructor
  · rintro rfl ε hε
    obtain ⟨δ, hδ, hq⟩ := hasOrderDerivativeAt_iff.mp (hd x hx) ε hε
    refine ⟨δ, hδ, fun h u v hh hhδ hu hv => ?_⟩
    rw [hsq _ hε hh, ← hu.2, ← hv.2]
    have hq' := hq h hh ((hsqδ hδ).mp hhδ)
    have hpos : 0 < |h| := abs_pos.mpr hh
    have heq : f (x + h) + (-1) * f x + (-1) * (f' x * h) =
        ((f (x + h) - f x) / h - f' x) * h := by
      field_simp
      ring
    rw [heq, abs_mul]
    exact mul_lt_mul_of_pos_right hq' hpos
  · intro H'
    have hderiv : HasOrderDerivativeAt f x d := by
      rw [hasOrderDerivativeAt_iff]
      intro ε hε
      obtain ⟨δ, hδ, hq⟩ := H' ε hε
      obtain ⟨l, r, ⟨hl, hr⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hA.mem_nhds hx)
      have hm : 0 < min δ (min (x - l) (r - x)) :=
        lt_min hδ (lt_min (sub_pos.mpr hl) (sub_pos.mpr hr))
      refine ⟨min δ (min (x - l) (r - x)), hm, fun h hh hhδ => ?_⟩
      have hhδ' : |h| < δ := hhδ.trans_le (min_le_left _ _)
      have hxh : x + h ∈ A := by
        have h1 := hhδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
        have h2 := hhδ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
        exact hsub ⟨by linarith [neg_abs_le h], by linarith [le_abs_self h]⟩
      have := hq h (f (x + h)) (f x) hh ((hsqδ hδ).mpr hhδ') ⟨hxh, rfl⟩ ⟨hx, rfl⟩
      rw [hsq _ hε hh] at this
      have hpos : 0 < |h| := abs_pos.mpr hh
      have heq : f (x + h) + (-1) * f x + (-1) * (d * h) = ((f (x + h) - f x) / h - d) * h := by
        field_simp
        ring
      rw [heq, abs_mul] at this
      exact lt_of_mul_lt_mul_right this hpos.le
    exact (hd x hx).unique hderiv

/-- **The derivative is definable.** If `f` is definable and has a derivative at every point of
the open set `A`, then the graph of the derivative on `A` is definable. -/
theorem def_deriv {A : Set R} (hA : IsOpen A) {f f' : R → R}
    (hf : Def L' {w : Fin 2 → R | w 0 ∈ A ∧ f (w 0) = w 1})
    (hd : ∀ x ∈ A, HasOrderDerivativeAt f x (f' x)) :
    Def L' {w : Fin 2 → R | w 0 ∈ A ∧ f' (w 0) = w 1} := by
  -- coordinates: the point and the value, then `ε`, then `δ`, then `h, u, v`
  let I3 := ((Fin 2 ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 3
  let cx : I3 := Sum.inl (Sum.inl (Sum.inl 0))
  let cd : I3 := Sum.inl (Sum.inl (Sum.inl 1))
  let ce : I3 := Sum.inl (Sum.inl (Sum.inr 0))
  let cδ : I3 := Sum.inl (Sum.inr 0)
  let ch : I3 := Sum.inr 0
  let cu : I3 := Sum.inr 1
  let cv : I3 := Sum.inr 2
  have tx : IsDefTerm L' (fun z : I3 → R => z cx) := isDefTerm_coord cx
  have th : IsDefTerm L' (fun z : I3 → R => z ch) := isDefTerm_coord ch
  have tδ : IsDefTerm L' (fun z : I3 → R => z cδ) := isDefTerm_coord cδ
  have te : IsDefTerm L' (fun z : I3 → R => z ce) := isDefTerm_coord ce
  have tu : IsDefTerm L' (fun z : I3 → R => z cu) := isDefTerm_coord cu
  have tv : IsDefTerm L' (fun z : I3 → R => z cv) := isDefTerm_coord cv
  have td : IsDefTerm L' (fun z : I3 → R => z cd) := isDefTerm_coord cd
  have tX : IsDefTerm L' (fun z : I3 → R =>
      z cu + (-1) * z cv + (-1) * (z cd * z ch)) :=
    H.isDefTerm_add' (H.isDefTerm_add' tu (H.isDefTerm_mul' (isDefTerm_const _) tv))
      (H.isDefTerm_mul' (isDefTerm_const _) (H.isDefTerm_mul' td th))
  have hG {s t : (I3 → R) → R} (hs : IsDefTerm L' s) (ht : IsDefTerm L' t) :
      Def L' {z : I3 → R | s z ∈ A ∧ f (s z) = t z} :=
    def_rel₂ (R := fun p q => p ∈ A ∧ f p = q) hf hs ht
  have h3 : Def L' {z : I3 → R | z ch ≠ 0 → z ch * z ch < z cδ * z cδ →
      (z cx + z ch ∈ A ∧ f (z cx + z ch) = z cu) → (z cx ∈ A ∧ f (z cx) = z cv) →
      (z cu + (-1) * z cv + (-1) * (z cd * z ch)) * (z cu + (-1) * z cv + (-1) * (z cd * z ch)) <
        (z ce * z ch) * (z ce * z ch)} := by
    have a1 := def_eq' (L' := L') th (isDefTerm_const 0)
    have a2 := (H.def_lt' (H.isDefTerm_mul' th th) (H.isDefTerm_mul' tδ tδ)).compl
    have a3 := (hG (H.isDefTerm_add' tx th) tu).compl
    have a4 := (hG tx tv).compl
    have a5 := H.def_lt' (H.isDefTerm_mul' tX tX)
      (H.isDefTerm_mul' (H.isDefTerm_mul' te th) (H.isDefTerm_mul' te th))
    convert a1.union (a2.union (a3.union (a4.union a5))) using 1
    ext z
    simp only [mem_ofPred_eq, mem_union, mem_compl_iff]
    tauto
  -- quantify `h, u, v`, then `δ`, then `ε`
  have h2 := Def.forall_coords h3
  have h2' : Def L' {z : (Fin 2 ⊕ Fin 1) ⊕ Fin 1 → R | 0 < z (Sum.inr 0) ∧
      ∀ w : Fin 3 → R, Sum.elim z w ∈ {z : I3 → R | z ch ≠ 0 → z ch * z ch < z cδ * z cδ →
      (z cx + z ch ∈ A ∧ f (z cx + z ch) = z cu) → (z cx ∈ A ∧ f (z cx) = z cv) →
      (z cu + (-1) * z cv + (-1) * (z cd * z ch)) * (z cu + (-1) * z cv + (-1) * (z cd * z ch)) <
        (z ce * z ch) * (z ce * z ch)}} :=
    (H.def_lt' (isDefTerm_const 0) (isDefTerm_coord _)).inter h2
  have h1 := Def.exists_coords h2'
  have h1' : Def L' {z : Fin 2 ⊕ Fin 1 → R | 0 < z (Sum.inr 0) →
      ∃ w : Fin 1 → R, Sum.elim z w ∈ {z : (Fin 2 ⊕ Fin 1) ⊕ Fin 1 → R | 0 < z (Sum.inr 0) ∧
      ∀ w : Fin 3 → R, Sum.elim z w ∈ {z : I3 → R | z ch ≠ 0 → z ch * z ch < z cδ * z cδ →
      (z cx + z ch ∈ A ∧ f (z cx + z ch) = z cu) → (z cx ∈ A ∧ f (z cx) = z cv) →
      (z cu + (-1) * z cv + (-1) * (z cd * z ch)) * (z cu + (-1) * z cv + (-1) * (z cd * z ch)) <
        (z ce * z ch) * (z ce * z ch)}}} := by
    convert (H.def_lt' (isDefTerm_const 0)
      (isDefTerm_coord (β := Fin 2 ⊕ Fin 1) (Sum.inr 0))).compl.union h1 using 1
    ext z
    simp only [mem_ofPred_eq, mem_union, mem_compl_iff]
    tauto
  have h0 := Def.forall_coords h1'
  have hAdef : Def L' {w : Fin 2 → R | w 0 ∈ A} := by
    have h := (hf.preimage (![Sum.inl 0, Sum.inr 0] : Fin 2 → Fin 2 ⊕ Fin 1)).exists_coords
    convert h using 1
    ext w
    simp only [mem_ofPred_eq]
    constructor
    · intro hw
      exact ⟨fun _ => f (w 0), by simpa using hw, by simp⟩
    · rintro ⟨u, hu, -⟩
      simpa using hu
  convert hAdef.inter h0 using 1
  ext w
  simp only [mem_ofPred_eq, mem_inter_iff]
  constructor
  · rintro ⟨hw, hfw⟩
    refine ⟨hw, fun ε hε => ?_⟩
    obtain ⟨δ, hδ, hq⟩ := (deriv_eq_iff hA hd hw).mp hfw (ε 0) (by simpa using hε)
    refine ⟨fun _ => δ, ?_⟩
    simp only [Sum.elim_inr]
    refine ⟨hδ, fun z => ?_⟩
    exact hq (z 0) (z 1) (z 2)
  · rintro ⟨hw, hall⟩
    refine ⟨hw, (deriv_eq_iff hA hd hw).mpr fun ε hε => ?_⟩
    obtain ⟨δ, hδ⟩ := hall (fun _ => ε) (by simpa using hε)
    simp only [Sum.elim_inr] at hδ
    refine ⟨δ 0, hδ.1, fun h u v hh hhδ hu hv => ?_⟩
    exact hδ.2 ![h, u, v] hh hhδ hu hv

/-- **Lemma 2.43.** In an o-minimal field, a definable Darboux function on an open set is
continuous. The Darboux property is asked on the closed intervals contained in `A`. -/
theorem lemma_2_43 {A : Set R} (hA : IsOpen A) {f : R → R}
    (hf : Def L' {w : Fin 2 → R | w 0 ∈ A ∧ f (w 0) = w 1}) (hD : IsDarbouxOn f A) :
    ContinuousOn f A :=
  continuousOn_of_darboux hA hD (fun _ ha => H.hasLimitInExtended_right hA hf ha)
    (fun _ ha => H.hasLimitInExtended_left hA hf ha)

/-- **Lemma 2.43**, second claim. In an o-minimal field, if a definable function has a
derivative at every point of an open set, the derivative is continuous there. -/
theorem lemma_2_43_deriv {A : Set R} (hA : IsOpen A) {f f' : R → R}
    (hf : Def L' {w : Fin 2 → R | w 0 ∈ A ∧ f (w 0) = w 1})
    (hd : ∀ x ∈ A, HasOrderDerivativeAt f x (f' x)) : ContinuousOn f' A := by
  have hf' := H.def_deriv hA hf hd
  exact continuousOn_deriv_of_darboux hA hd (H.hasExtremeValuesOnIntervals hf hd)
    (fun _ ha => H.hasLimitInExtended_right hA hf' ha)
    (fun _ ha => H.hasLimitInExtended_left hA hf' ha)

end OMinimalFieldLiterature

end IntegrationTCVF.Section2
