module

public import TCVFSection2.ClosedBoundedImage
public import TCVFSection2.OPartition

/-!
# Lemma 2.35 · The values of an `𝔬`-partition of a closed bounded set

Lemma 2.35 bounds the radii of a definable `𝔬`-partition on both sides. Its domain has
closed bounded field fibers over a doubly bounded set of `RV` parameters.

This module proves the case without `RV`-coordinates, which carries the argument of the paper:

* `p(A)` is bounded: if `p(a)` is larger than the radius of a closed polydisc containing `A`,
  then `𝔬(a, p(a))` contains `A` and `p` is constant on `A`;
* `p(A)` is bounded away from `∞`: otherwise definable choice gives a definable curve
  `g : (0, t₀) → A` with `p(g(x)) < |val(x)|` (multiplicative notation); it has a limit
  `a⁺ ∈ A` at `0⁺`, eventually `g(x) ∈ 𝔬(a⁺, p(a⁺))` and `|val(x)| < p(a⁺)`, so
  `p(a⁺) = p(g(x)) < |val(x)| < p(a⁺)`.

The paper takes both one-sided limits at `0`; one of them suffices. The inputs are those of
Lemma 2.36 (`CurveInputs`), together with the definability of the order of values and of the
graph of `p`, and a nonzero element of the maximal ideal (the valuation is nontrivial).

The general case follows, as in the paper, from this case applied to each fiber and from the core
of Lemma 2.31; it is `CanonicalQEModel.lemma_2_35` in `TCVFSection2.OPartitionBoundedDerived`.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section2

open FirstOrder Set Filter Topology GeneralizedEuler.Section2

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [TopologicalSpace K] [OrderTopology K] {L' : FirstOrder.Language} [L'.Structure K]
  {O : ValuationSubring K}

/-- An open polydisc of nonzero radius is a neighbourhood of its center in the order topology,
when the valuation is nontrivial and the valuation ring is order-convex. -/
theorem openPolydisc_mem_nhds (hO : IsOrderConvex O) {c : K} (hc0 : c ≠ 0)
    (hc : O.valuation c < 1) {n : Type*} [Finite n] (a : n → K) {r : O.ValueGroup}
    (hr : r ≠ 0) : openPolydisc O a r ∈ 𝓝 a := by
  obtain ⟨t, ht⟩ := O.valuation_surjective r
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact hr (by rw [← ht, map_zero])
  set s := |t * c| with hs
  have hs0 : 0 < s := abs_pos.mpr (mul_ne_zero ht0 hc0)
  have hvs : O.valuation s < r := by
    rw [hs, valuation_abs, map_mul, ht]
    calc r * O.valuation c < r * 1 := mul_lt_mul_of_pos_left hc (zero_lt_iff.mpr hr)
      _ = r := mul_one r
  rw [openPolydisc_eq_pi]
  refine set_pi_mem_nhds Set.finite_univ fun i _ => ?_
  refine mem_of_superset (Ioo_mem_nhds (sub_lt_self (a i) hs0) (lt_add_of_pos_right (a i) hs0))
    fun y hy => ?_
  have hy' : |y - a i| ≤ |s| := by
    rw [abs_of_pos hs0, abs_le]
    constructor <;> linarith [hy.1, hy.2]
  exact (valuation_le_of_abs_le_abs O hO hy').trans_lt hvs

/-- Small positive elements have small values. -/
theorem eventually_valuation_lt (hO : IsOrderConvex O) {c : K} (hc0 : c ≠ 0)
    (hc : O.valuation c < 1) {r : O.ValueGroup} (hr : r ≠ 0) :
    ∀ᶠ x in 𝓝[>] (0 : K), O.valuation x < r := by
  obtain ⟨t, ht⟩ := O.valuation_surjective r
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact hr (by rw [← ht, map_zero])
  have hs0 : 0 < |t * c| := abs_pos.mpr (mul_ne_zero ht0 hc0)
  filter_upwards [Ioo_mem_nhdsGT hs0] with x hx
  have hx' : |x| ≤ |(|t * c|)| := by
    rw [abs_of_pos hx.1, abs_abs]
    exact hx.2.le
  refine (valuation_le_of_abs_le_abs O hO hx').trans_lt ?_
  rw [valuation_abs, map_mul, ht]
  calc r * O.valuation c < r * 1 := mul_lt_mul_of_pos_left hc (zero_lt_iff.mpr hr)
    _ = r := mul_one r

omit [TopologicalSpace K] [OrderTopology K] in
/-- The upper bound in Lemma 2.35: the values of an `𝔬`-partition of a bounded set are bounded
(at most some nonzero `δ` in the multiplicative notation). -/
theorem IsOPartitionVF.exists_le_of_isOrderBounded (hO : IsOrderConvex O) {n : Type*}
    {A : Set (n → K)} {p : (n → K) → O.ValueGroup} (hp : IsOPartitionVF O A p)
    (hAb : IsOrderBounded A) : ∃ δ : O.ValueGroup, δ ≠ 0 ∧ ∀ a ∈ A, p a ≤ δ := by
  classical
  obtain ⟨c, hc⟩ := hAb
  set β : O.ValueGroup := max 1 (O.valuation c) with hβ
  have hβ0 : β ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have hval (a : n → K) (ha : a ∈ A) (i : n) : O.valuation (a i) ≤ β :=
    (valuation_le_of_abs_le_abs O hO ((hc a ha i).trans (le_abs_self c))).trans (le_max_right _ _)
  by_cases hbig : ∃ a₀ ∈ A, β < p a₀
  · obtain ⟨a₀, ha₀, hlt⟩ := hbig
    refine ⟨p a₀, hp.1 a₀ ha₀, fun a ha => le_of_eq (hp.2 a₀ ha₀ a ha fun i => ?_)⟩
    exact ((O.valuation.map_sub _ _).trans (max_le (hval a ha i) (hval a₀ ha₀ i))).trans_lt hlt
  · push Not at hbig
    exact ⟨β, hβ0, hbig⟩

/-- The lower bound in Lemma 2.35: the values of a definable `𝔬`-partition of a closed bounded
set stay away from `∞` (at least some nonzero `γ` in the multiplicative notation). -/
theorem IsOPartitionVF.exists_le_of_isClosed (H : CurveInputs K L') (hO : IsOrderConvex O)
    {c : K} (hc0 : c ≠ 0) (hc : O.valuation c < 1)
    (hval : Def L' {x : Fin 2 → K | O.valuation (x 0) < O.valuation (x 1)})
    {n : ℕ} {A : Set (Fin n → K)} {p : (Fin n → K) → O.ValueGroup} (hp : IsOPartitionVF O A p)
    (hpdef : Def L' {v : Option (Fin n) → K | v ∘ some ∈ A ∧ O.valuation (v none) = p (v ∘ some)})
    (hAc : IsClosed A) (hAb : IsOrderBounded A) :
    ∃ γ : O.ValueGroup, γ ≠ 0 ∧ ∀ a ∈ A, γ ≤ p a := by
  classical
  by_contra hsmall
  push Not at hsmall
  set t₀ := |c| with ht₀
  have ht₀0 : 0 < t₀ := abs_pos.mpr hc0
  -- the definable family `x ↦ {a ∈ A : p(a) < |val(x)|}`
  let σ : Option (Fin n) → (Unit ⊕ Fin n) ⊕ Unit := fun o =>
    o.elim (Sum.inr ()) (fun i => Sum.inl (Sum.inr i))
  let x₀ : (Unit ⊕ Fin n) ⊕ Unit := Sum.inl (Sum.inl ())
  let d₀ : (Unit ⊕ Fin n) ⊕ Unit := Sum.inr ()
  let Y : Set ((Unit ⊕ Fin n) ⊕ Unit → K) :=
    {u | u ∘ σ ∈ {v : Option (Fin n) → K | v ∘ some ∈ A ∧ O.valuation (v none) = p (v ∘ some)} ∧
      O.valuation (u d₀) < O.valuation (u x₀)}
  have hY : Def L' Y :=
    (hpdef.preimage σ).inter (def_rel₂ (R := fun a b => O.valuation a < O.valuation b) hval
      (isDefTerm_coord d₀) (isDefTerm_coord x₀))
  have hX := hY.exists_coords
  have hσ (x : K) (a : Fin n → K) (d : Unit → K) :
      (Sum.elim (Sum.elim (fun _ : Unit => x) a) d ∘ σ) ∘ some = a := rfl
  have hI : Def L' {v : Unit → K | v () ∈ Ioo (0 : K) t₀} := by
    convert (H.def_lt (isDefTerm_const 0) (isDefTerm_coord ())).inter
      (H.def_lt (isDefTerm_coord ()) (isDefTerm_const t₀)) using 1
    ext v
    simp [mem_Ioo]
  obtain ⟨g, hg, hgX⟩ := H.choice (Ioo 0 t₀) _ hI hX (by
    intro x hx
    have hx0 : O.valuation x ≠ 0 := (map_ne_zero O.valuation).mpr hx.1.ne'
    obtain ⟨a, ha, hpa⟩ := hsmall (O.valuation x) hx0
    obtain ⟨d, hd⟩ := O.valuation_surjective (p a)
    refine ⟨a, fun _ => d, ⟨⟨?_, ?_⟩, ?_⟩⟩
    · rw [hσ]; exact ha
    · rw [hσ]; exact hd
    · change O.valuation d < O.valuation x
      rwa [hd])
  have hgA : ∀ x ∈ Ioo (0 : K) t₀, g x ∈ A ∧ p (g x) < O.valuation x := by
    intro x hx
    obtain ⟨d, ⟨hgx, hd⟩, hlt⟩ := hgX x hx
    rw [hσ] at hgx hd
    refine ⟨hgx, ?_⟩
    change O.valuation (d ()) = p (g x) at hd
    change O.valuation (d ()) < O.valuation x at hlt
    rwa [← hd]
  obtain ⟨a, ha⟩ := H.limit_zero t₀ ht₀0 g hg
    (hAb.subset (by rintro _ ⟨x, hx, rfl⟩; exact (hgA x hx).1))
  have hev : ∀ᶠ x in 𝓝[>] (0 : K), x ∈ Ioo (0 : K) t₀ := Ioo_mem_nhdsGT ht₀0
  have hevA : ∀ᶠ x in 𝓝[>] (0 : K), g x ∈ A := hev.mono fun x hx => (hgA x hx).1
  have haA : a ∈ A := hAc.mem_of_tendsto ha hevA
  have hdisc : ∀ᶠ x in 𝓝[>] (0 : K), g x ∈ openPolydisc O a (p a) :=
    ha (openPolydisc_mem_nhds hO hc0 hc a (hp.1 a haA))
  obtain ⟨x, hx, hxd, hxv⟩ :=
    (hev.and (hdisc.and (eventually_valuation_lt hO hc0 hc (hp.1 a haA)))).exists
  have hpg : p (g x) = p a := hp.2 a haA (g x) (hgA x hx).1 hxd
  have := (hgA x hx).2
  rw [hpg] at this
  exact lt_asymm this hxv

/-- **Lemma 2.35**, for a set without `RV`-coordinates: the values of a definable `𝔬`-partition
of a closed and bounded set are doubly bounded. -/
theorem IsOPartitionVF.isDoublyValueBounded (H : CurveInputs K L') (hO : IsOrderConvex O)
    {c : K} (hc0 : c ≠ 0) (hc : O.valuation c < 1)
    (hval : Def L' {x : Fin 2 → K | O.valuation (x 0) < O.valuation (x 1)})
    {n : ℕ} {A : Set (Fin n → K)} {p : (Fin n → K) → O.ValueGroup} (hp : IsOPartitionVF O A p)
    (hpdef : Def L' {v : Option (Fin n) → K | v ∘ some ∈ A ∧ O.valuation (v none) = p (v ∘ some)})
    (hAc : IsClosed A) (hAb : IsOrderBounded A) :
    IsDoublyValueBounded ((fun a (_ : Unit) => p a) '' A) := by
  obtain ⟨γ, hγ, hlow⟩ := hp.exists_le_of_isClosed H hO hc0 hc hval hpdef hAc hAb
  obtain ⟨δ, hδ, hup⟩ := hp.exists_le_of_isOrderBounded hO hAb
  rw [isDoublyValueBounded_iff]
  exact ⟨⟨γ, hγ, by rintro _ ⟨a, ha, rfl⟩ _; exact hlow a ha⟩,
    ⟨δ, hδ, by rintro _ ⟨a, ha, rfl⟩ _; exact hup a ha⟩⟩

end IntegrationTCVF.Section2
