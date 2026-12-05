module

public import TCVFSection2.CurveLimits
public import TCVFSection2.Unfoldings
public import TCVFSection2.DiscToDisc
public import TCVFSection2.CanonicalCurveInputs

/-!
# Facts about o-minimal valued fields used in Lemmas 2.41 and 2.42

* In an o-minimal ordered field every nonnegative element has a square root
  (`exists_mul_self_eq_of_isOMinimal`), so the value group of a nontrivial order-convex valuation
  is densely ordered (`denselyOrdered_valueGroup`).
* For an order-convex valuation ring, the value of a sum of two nonnegative elements is the larger
  value (`valuation_add_of_nonneg`), and the valuation is locally constant away from `0`
  (`eventually_valuation_eq`).
* A finite cover of a one-sided neighbourhood of a point by order-convex sets has a member
  containing a smaller one-sided neighbourhood (`exists_Ioo_right_subset_of_cover`,
  `exists_Ioo_left_subset_of_cover`).
* The first paper's derivative is local (`HasOrderDerivativeAt.congr_of_eqOn`).
* An injective function with the intermediate value property on an order-convex set is strictly
  monotone there (`strictMonoOn_or_strictAntiOn_of_injOn`).
-/

public section

noncomputable section

namespace IntegrationTCVF.Section2

open FirstOrder FirstOrder.Language GeneralizedEuler.Section2 Set Filter Topology

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

section Valuation

variable {O : ValuationSubring K}

/-- The value of a sum of two nonnegative elements is the larger of their values. -/
theorem valuation_add_of_nonneg (hO : IsOrderConvex O) {p q : K} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    O.valuation (p + q) = max (O.valuation p) (O.valuation q) := by
  apply le_antisymm (O.valuation.map_add p q)
  exact max_le (valuation_le_of_nonneg_le O hO hp (le_add_of_nonneg_right hq))
    (valuation_le_of_nonneg_le O hO hq (le_add_of_nonneg_left hp))

/-- Away from `0` the valuation is locally constant in the order topology. -/
theorem eventually_valuation_eq [TopologicalSpace K] [OrderTopology K] (hO : IsOrderConvex O)
    {c : K} (hc0 : c ≠ 0) (hc : O.valuation c < 1) {t₀ : K} (ht₀ : t₀ ≠ 0) :
    ∀ᶠ t in 𝓝 t₀, O.valuation t = O.valuation t₀ := by
  have hs : 0 < |t₀ * c| := abs_pos.mpr (mul_ne_zero ht₀ hc0)
  filter_upwards [Ioo_mem_nhds (sub_lt_self t₀ hs) (lt_add_of_pos_right t₀ hs)] with t ht
  have hlt : O.valuation (t - t₀) < O.valuation t₀ := by
    have habs : |t - t₀| ≤ |t₀ * c| := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    refine (valuation_le_of_abs_le_abs O hO habs).trans_lt ?_
    rw [map_mul]
    calc O.valuation t₀ * O.valuation c < O.valuation t₀ * 1 :=
          mul_lt_mul_of_pos_left hc (zero_lt_iff.mpr ((map_ne_zero _).mpr ht₀))
      _ = O.valuation t₀ := mul_one _
  have h := O.valuation.map_add_eq_of_lt_left hlt
  rwa [add_sub_cancel] at h

/-- In a field where nonnegative elements have square roots, the value group of a nontrivial
order-convex valuation is densely ordered. -/
theorem denselyOrdered_valueGroup (sqrt : ∀ c : K, 0 ≤ c → ∃ s, s * s = c) {c : K} (hc0 : c ≠ 0)
    (hc : O.valuation c < 1) : DenselyOrdered O.ValueGroup := by
  refine ⟨fun r s hrs => ?_⟩
  have hs0 : s ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hrs)
  obtain ⟨b, rfl⟩ := O.valuation_surjective s
  have hb0 : b ≠ 0 := (map_ne_zero _).mp hs0
  by_cases hr0 : r = 0
  · subst hr0
    refine ⟨O.valuation (b * c), ?_, ?_⟩
    · exact zero_lt_iff.mpr ((map_ne_zero _).mpr (mul_ne_zero hb0 hc0))
    · rw [map_mul]
      calc O.valuation b * O.valuation c < O.valuation b * 1 :=
            mul_lt_mul_of_pos_left hc (zero_lt_iff.mpr hs0)
        _ = O.valuation b := mul_one _
  · obtain ⟨a, rfl⟩ := O.valuation_surjective r
    have ha0 : a ≠ 0 := (map_ne_zero _).mp hr0
    obtain ⟨y, hy⟩ := sqrt (|a| * |b|) (mul_nonneg (abs_nonneg a) (abs_nonneg b))
    have hyy : O.valuation y * O.valuation y = O.valuation a * O.valuation b := by
      rw [← map_mul, hy, map_mul, valuation_abs, valuation_abs]
    have hpos : 0 < O.valuation a := zero_lt_iff.mpr hr0
    refine ⟨O.valuation y, ?_, ?_⟩
    · by_contra! hle
      have h1 : O.valuation y * O.valuation y ≤ O.valuation a * O.valuation a :=
        mul_le_mul' hle hle
      have h2 : O.valuation a * O.valuation a < O.valuation a * O.valuation b :=
        mul_lt_mul_of_pos_left hrs hpos
      rw [hyy] at h1
      exact lt_irrefl _ (lt_of_le_of_lt h1 h2)
    · by_contra! hle
      have h1 : O.valuation b * O.valuation b ≤ O.valuation y * O.valuation y :=
        mul_le_mul' hle hle
      have h2 : O.valuation a * O.valuation b < O.valuation b * O.valuation b :=
        mul_lt_mul_of_pos_right hrs (zero_lt_iff.mpr hs0)
      rw [hyy] at h1
      exact lt_irrefl _ (lt_of_lt_of_le h2 h1)

end Valuation

section SquareRoots

variable {L : Language} [L.Structure K]

omit [IsStrictOrderedRing K] in
/-- The graph of multiplication is definable with parameters in the language of `T` (`Def`).
The proof uses a parameter-free term. -/
theorem def_mul_of_terms (F : OrderedFieldTerms L) (hF : InterpretsOrderedFieldTerms (A := K) F) :
    Def L {x : Fin 3 → K | x 2 = x 0 * x 1} := by
  have h := ((F.mul.definableFun_realize (L := L) (M := K)).mono (empty_subset univ)).preimage_comp
    (fun o : Option (Fin 2) => o.elim (2 : Fin 3) Fin.castSucc)
  convert h using 1
  ext x
  simp only [mem_ofPred_eq, mem_preimage, Function.tupleGraph]
  rw [hF.mul]
  simp only [Function.comp_apply, Option.elim]
  constructor
  · intro hx
    rw [hx]
    rfl
  · intro hx
    rw [← hx]
    rfl

/-- In an o-minimal ordered field every nonnegative element has a square root: the supremum of
`{x ≥ 0 : x² ≤ c}`. -/
theorem exists_mul_self_eq_of_isOMinimal (F : OrderedFieldTerms L)
    (hF : InterpretsOrderedFieldTerms (A := K) F) (hom : IsOMinimal (K := K) L) {c : K}
    (hc : 0 ≤ c) : ∃ s, s * s = c := by
  let S : Set K := {x | 0 ≤ x ∧ x * x ≤ c}
  have hle := def_le_of_terms F hF
  have hsq : IsDefTerm L (fun v : Fin 1 → K => v 0 * v 0) :=
    IsDefTerm.comp₂ (F := (· * ·)) (def_mul_of_terms F hF) (isDefTerm_coord 0) (isDefTerm_coord 0)
  have hdef : (univ : Set K).Definable₁ L S :=
    (def_rel₂ (R := (· ≤ ·)) hle (isDefTerm_const 0) (isDefTerm_coord 0)).inter
      (def_rel₂ (R := (· ≤ ·)) hle hsq (isDefTerm_const c))
  have hne : S.Nonempty := ⟨0, le_rfl, by simpa using hc⟩
  have hbdd : BddAbove S := by
    refine ⟨max 1 c, fun x hx => ?_⟩
    by_contra! hlt
    have h1 : 1 < x := lt_of_le_of_lt (le_max_left _ _) hlt
    have h2 : c < x := lt_of_le_of_lt (le_max_right _ _) hlt
    nlinarith [hx.2]
  obtain ⟨s, hs⟩ := exists_isLUB_of_isOMinimal hom hdef hne hbdd
  have hs0 : 0 ≤ s := hs.1 ⟨le_rfl, by simpa using hc⟩
  refine ⟨s, ?_⟩
  rcases lt_trichotomy (s * s) c with hlt | heq | hgt
  · exfalso
    set δ := min 1 ((c - s * s) / (2 * s + 1)) with hδ
    have hden : 0 < 2 * s + 1 := by linarith
    have hδ0 : 0 < δ := lt_min one_pos (div_pos (sub_pos.mpr hlt) hden)
    have hδ1 : δ ≤ 1 := min_le_left _ _
    have hδ2 : δ * (2 * s + 1) ≤ c - s * s := by
      have := min_le_right 1 ((c - s * s) / (2 * s + 1))
      rw [← hδ] at this
      calc δ * (2 * s + 1) ≤ (c - s * s) / (2 * s + 1) * (2 * s + 1) :=
            mul_le_mul_of_nonneg_right this hden.le
        _ = c - s * s := div_mul_cancel₀ _ hden.ne'
    have hmem : s + δ ∈ S := ⟨by linarith, by nlinarith⟩
    have := hs.1 hmem
    linarith
  · exact heq
  · exfalso
    have hs0' : 0 < s := by
      rcases hs0.lt_or_eq with h | h
      · exact h
      · subst h; linarith
    set δ := min s ((s * s - c) / (2 * s)) with hδ
    have hδ0 : 0 < δ := lt_min hs0' (div_pos (sub_pos.mpr hgt) (by linarith))
    have hδs : δ ≤ s := min_le_left _ _
    have hδ2 : δ * (2 * s) ≤ s * s - c := by
      have := min_le_right s ((s * s - c) / (2 * s))
      rw [← hδ] at this
      calc δ * (2 * s) ≤ (s * s - c) / (2 * s) * (2 * s) :=
            mul_le_mul_of_nonneg_right this (by linarith)
        _ = s * s - c := div_mul_cancel₀ _ (by linarith)
    have hub : s - δ ∈ upperBounds S := by
      intro x hx
      by_contra! hlt
      have hx2 : (s - δ) * (s - δ) < x * x := by
        have h0 : 0 ≤ s - δ := by linarith
        nlinarith
      nlinarith [hx.2]
    have := hs.2 hub
    linarith

end SquareRoots

section Covers

/-- A finite cover of `(a, u)` by order-convex sets has a member containing some `(a, a + ε)`. -/
theorem exists_Ioo_right_subset_of_cover {ι : Type*} [Finite ι] {D : ι → Set K}
    (hD : ∀ i, (D i).OrdConnected) {a u : K} (hau : a < u) (hcov : Ioo a u ⊆ ⋃ i, D i) :
    ∃ i, ∃ ε, 0 < ε ∧ Ioo a (a + ε) ⊆ D i := by
  by_contra hno
  push Not at hno
  have hfar (i : ι) : ∃ ε, 0 < ε ∧ ∀ y ∈ D i, a < y → a + ε ≤ y := by
    by_contra hnear
    push Not at hnear
    obtain ⟨y₀, hy₀, hy₀a, -⟩ := hnear 1 one_pos
    apply hno i (y₀ - a) (sub_pos.mpr hy₀a)
    intro x hx
    obtain ⟨y, hy, hya, hyx⟩ := hnear (x - a) (sub_pos.mpr hx.1)
    exact (hD i).out hy hy₀ ⟨by linarith, by linarith [hx.2]⟩
  choose ε hε hεfar using hfar
  have hne : Nonempty ι := by
    have hm : a + (u - a) / 2 ∈ Ioo a u := ⟨by linarith, by linarith⟩
    obtain ⟨i, -⟩ := mem_iUnion.mp (hcov hm)
    exact ⟨i⟩
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min ε
  set δ := min (u - a) (ε i₀) with hδ
  have hδ0 : 0 < δ := lt_min (sub_pos.mpr hau) (hε i₀)
  have hx : a + δ / 2 ∈ Ioo a u :=
    ⟨by linarith [half_pos hδ0], by linarith [half_lt_self hδ0, min_le_left (u - a) (ε i₀)]⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov hx)
  have h1 := hεfar i _ hi hx.1
  have h2 : δ ≤ ε i := (min_le_right _ _).trans (hi₀ i)
  linarith [half_lt_self hδ0]

/-- A finite cover of `(l, a)` by order-convex sets has a member containing some `(a - ε, a)`. -/
theorem exists_Ioo_left_subset_of_cover {ι : Type*} [Finite ι] {D : ι → Set K}
    (hD : ∀ i, (D i).OrdConnected) {l a : K} (hla : l < a) (hcov : Ioo l a ⊆ ⋃ i, D i) :
    ∃ i, ∃ ε, 0 < ε ∧ Ioo (a - ε) a ⊆ D i := by
  by_contra hno
  push Not at hno
  have hfar (i : ι) : ∃ ε, 0 < ε ∧ ∀ y ∈ D i, y < a → y ≤ a - ε := by
    by_contra hnear
    push Not at hnear
    obtain ⟨y₀, hy₀, hy₀a, -⟩ := hnear 1 one_pos
    apply hno i (a - y₀) (sub_pos.mpr hy₀a)
    intro x hx
    obtain ⟨y, hy, hya, hyx⟩ := hnear (a - x) (sub_pos.mpr hx.2)
    exact (hD i).out hy₀ hy ⟨by linarith [hx.1], by linarith⟩
  choose ε hε hεfar using hfar
  have hne : Nonempty ι := by
    have hm : a - (a - l) / 2 ∈ Ioo l a := ⟨by linarith, by linarith⟩
    obtain ⟨i, -⟩ := mem_iUnion.mp (hcov hm)
    exact ⟨i⟩
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min ε
  set δ := min (a - l) (ε i₀) with hδ
  have hδ0 : 0 < δ := lt_min (sub_pos.mpr hla) (hε i₀)
  have hx : a - δ / 2 ∈ Ioo l a :=
    ⟨by linarith [half_lt_self hδ0, min_le_left (a - l) (ε i₀)], by linarith [half_pos hδ0]⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov hx)
  have h1 := hεfar i _ hi hx.2
  have h2 : δ ≤ ε i := (min_le_right _ _).trans (hi₀ i)
  linarith [half_lt_self hδ0]

end Covers

section Derivative

/-- The first paper's derivative is local: functions that agree near a point have the same
derivatives there. -/
theorem HasOrderDerivativeAt.congr_of_eqOn {f g : K → K} {x d r : K} (hr : 0 < r)
    (hg : HasOrderDerivativeAt g x d) (hfg : ∀ y ∈ Ioo (x - r) (x + r), f y = g y) :
    HasOrderDerivativeAt f x d := by
  rw [hasOrderDerivativeAt_iff] at hg ⊢
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hg ε hε
  refine ⟨min δ r, lt_min hδ hr, fun h' hh' hlt => ?_⟩
  have hx : f x = g x := hfg x ⟨by linarith, by linarith⟩
  have hxh : f (x + h') = g (x + h') := by
    have := abs_lt.mp (hlt.trans_le (min_le_right δ r))
    exact hfg _ ⟨by linarith [this.1], by linarith [this.2]⟩
  rw [hx, hxh]
  exact h h' hh' (hlt.trans_le (min_le_left δ r))

end Derivative

section Monotone

/-- The intermediate value property on the closed intervals inside `J`. -/
@[expose]
def HasIVTOn (f : K → K) (J : Set K) : Prop :=
  ∀ x ∈ J, ∀ y ∈ J, x ≤ y → Icc x y ⊆ J → ∀ w ∈ uIcc (f x) (f y), ∃ c ∈ Icc x y, f c = w

/-- For an injective function with the intermediate value property, the value at a middle point
lies strictly between the values at the ends. -/
private theorem between_of_injOn {f : K → K} {J : Set K} (hJ : J.OrdConnected) (hinj : InjOn f J)
    (hivt : HasIVTOn f J) {x y z : K} (hx : x ∈ J) (hz : z ∈ J) (hxy : x < y) (hyz : y < z) :
    (f x < f y ∧ f y < f z) ∨ (f y < f x ∧ f z < f y) := by
  have hy : y ∈ J := hJ.out hx hz ⟨hxy.le, hyz.le⟩
  have hxy' : f x ≠ f y := fun h => hxy.ne (hinj hx hy h)
  have hyz' : f y ≠ f z := fun h => hyz.ne (hinj hy hz h)
  have hsubl : Icc x y ⊆ J := hJ.out hx hy
  have hsubr : Icc y z ⊆ J := hJ.out hy hz
  -- a value close to `f y` on the far side of both ends is taken on both sides of `y`
  have hcontra (w : K) (h1 : w ∈ uIcc (f x) (f y)) (h2 : w ∈ uIcc (f y) (f z)) (hw : w ≠ f y) :
      False := by
    obtain ⟨c₁, hc₁, hfc₁⟩ := hivt x hx y hy hxy.le hsubl w h1
    obtain ⟨c₂, hc₂, hfc₂⟩ := hivt y hy z hz hyz.le hsubr w h2
    have hc₁y : c₁ ≠ y := fun h => hw (h ▸ hfc₁.symm)
    have hc₂y : c₂ ≠ y := fun h => hw (h ▸ hfc₂.symm)
    have hlt : c₁ < c₂ := lt_of_lt_of_le (lt_of_le_of_ne hc₁.2 hc₁y) hc₂.1 |>.trans_le le_rfl
      |> fun h => by
        rcases lt_or_eq_of_le hc₂.1 with h' | h'
        · exact lt_of_le_of_lt hc₁.2 h'
        · exact absurd h'.symm hc₂y
    exact hlt.ne (hinj (hsubl hc₁) (hsubr hc₂) (hfc₁.trans hfc₂.symm))
  rcases lt_or_gt_of_ne hxy' with h1 | h1 <;> rcases lt_or_gt_of_ne hyz' with h2 | h2
  · exact Or.inl ⟨h1, h2⟩
  · -- `f y` above both ends
    exfalso
    obtain ⟨w, hw1, hw2⟩ := exists_between (max_lt h1 h2)
    exact hcontra w (mem_uIcc.mpr (Or.inl ⟨(le_max_left _ _).trans hw1.le, hw2.le⟩))
      (mem_uIcc.mpr (Or.inr ⟨(le_max_right _ _).trans hw1.le, hw2.le⟩)) hw2.ne
  · -- `f y` below both ends
    exfalso
    obtain ⟨w, hw1, hw2⟩ := exists_between (lt_min h1 h2)
    exact hcontra w (mem_uIcc.mpr (Or.inr ⟨hw1.le, hw2.le.trans (min_le_left _ _)⟩))
      (mem_uIcc.mpr (Or.inl ⟨hw1.le, hw2.le.trans (min_le_right _ _)⟩)) hw1.ne'
  · exact Or.inr ⟨h1, h2⟩

/-- An injective function with the intermediate value property on an order-convex set is
strictly monotone there. -/
theorem strictMonoOn_or_strictAntiOn_of_injOn {f : K → K} {J : Set K} (hJ : J.OrdConnected)
    (hinj : InjOn f J) (hivt : HasIVTOn f J) : StrictMonoOn f J ∨ StrictAntiOn f J := by
  -- the comparison of the values at two points does not depend on the points
  have key : ∀ ⦃x y p q⦄, x ∈ J → y ∈ J → p ∈ J → q ∈ J → x < y → p < q →
      (f x < f y ↔ f p < f q) := by
    have step₁ : ∀ ⦃a b c⦄, a ∈ J → c ∈ J → a < b → b < c → (f a < f b ↔ f a < f c) := by
      intro a b c ha hc hab hbc
      rcases between_of_injOn hJ hinj hivt ha hc hab hbc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨fun _ => h1.trans h2, fun _ => h1⟩
      · exact ⟨fun h => absurd h (not_lt.mpr h1.le), fun h => absurd (h2.trans h1) (lt_asymm h)⟩
    have step₂ : ∀ ⦃a b c⦄, a ∈ J → c ∈ J → a < b → b < c → (f b < f c ↔ f a < f c) := by
      intro a b c ha hc hab hbc
      rcases between_of_injOn hJ hinj hivt ha hc hab hbc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨fun _ => h1.trans h2, fun _ => h2⟩
      · exact ⟨fun h => absurd h (not_lt.mpr h2.le), fun h => absurd (h2.trans h1) (lt_asymm h)⟩
    -- reduce both pairs to the pair of extreme points
    have extend : ∀ ⦃x y m M⦄, x ∈ J → y ∈ J → m ∈ J → M ∈ J → m ≤ x → x < y → y ≤ M →
        (f x < f y ↔ f m < f M) := by
      intro x y m M hx hy hm hM hmx hxy hyM
      have hA : f x < f y ↔ f x < f M := by
        rcases hyM.lt_or_eq with h | h
        · exact step₁ hx hM hxy h
        · rw [h]
      have hB : f x < f M ↔ f m < f M := by
        rcases hmx.lt_or_eq with h | h
        · exact (step₂ hm hM h (hxy.trans_le hyM)).symm |>.symm |> fun e => e
        · rw [h]
      exact hA.trans hB
    intro x y p q hx hy hp hq hxy hpq
    have hm : min x p ∈ J := by rcases min_choice x p with h | h <;> rw [h] <;> assumption
    have hM : max y q ∈ J := by rcases max_choice y q with h | h <;> rw [h] <;> assumption
    exact (extend hx hy hm hM (min_le_left _ _) hxy (le_max_left _ _)).trans
      (extend hp hq hm hM (min_le_right _ _) hpq (le_max_right _ _)).symm
  by_cases htwo : ∃ p ∈ J, ∃ q ∈ J, p < q
  · obtain ⟨p, hp, q, hq, hpq⟩ := htwo
    have hne : f p ≠ f q := fun h => hpq.ne (hinj hp hq h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl fun x hx y hy hxy => (key hx hy hp hq hxy hpq).mpr hlt
    · refine Or.inr fun x hx y hy hxy => ?_
      have hnot : ¬ f x < f y := fun h => absurd ((key hx hy hp hq hxy hpq).mp h) (not_lt.mpr hgt.le)
      exact lt_of_le_of_ne (not_lt.mp hnot) (fun h => hxy.ne (hinj hx hy h.symm))
  · push Not at htwo
    exact Or.inl fun x hx y hy hxy => absurd hxy (not_lt.mpr (htwo x hx y hy))

end Monotone

end IntegrationTCVF.Section2
