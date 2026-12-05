module

public import TCVFSection2.OPartitionBounded

/-!
# Lemma 2.33 · Functions constant on the discs of one radius

Lemma 2.33 gives a double bound for the image of a definable map into `|Γ|`. The domain has
a bounded field projection and a doubly bounded `RV` projection. The map is constant on
the intersection of the domain with each open polydisc of a fixed radius.

This module proves the case without `RV`-coordinates (`IsConstOnDiscs.isDoublyValueBounded`); the
general case is `CanonicalQEModel.lemma_2_33` in `TCVFSection2.InvariantBoundedDerived`.

The paper reduces this case to `n = 1` and argues with Holly normal form, the end-discs of the
fibers `f⁻¹(α)` and their codes, Lemmas 2.6, 2.19, 2.20 and Theorem B. The Lean proof uses instead
the argument of the proof of Lemma 2.35, which applies directly for every `n`:

* `f(A)` is bounded away from `∞`: otherwise definable choice gives a definable curve
  `g : (0, t₀) → A` with `f(g(x)) < |val(x)|` (multiplicative notation); `g` is bounded, so it has
  a limit `a` at `0⁺`, and eventually `g(x)` lies in the open polydisc of radius `γ` around `a`,
  where `f` is constant; so `f(g(x))` is eventually constant and nonzero, which contradicts
  `f(g(x)) < |val(x)|`;
* `f(A)` is bounded: the same with a curve `g : (0, +∞) → A` with `|val(x)| < f(g(x))` and its
  limit at `+∞`.

Since the radius `γ` is fixed, the limit `a` need not lie in `A`, and `A` need not be closed. The
inputs are those of Lemma 2.36 (`CurveInputs`), together with the definability of the order of
values and of the graph of `f`, and a nonzero element of the maximal ideal.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section2

open FirstOrder Set Filter Topology GeneralizedEuler.Section2

section Def

variable {K : Type*} [Field K] {O : ValuationSubring K} {n : Type*} {Γ : Type*}

/-- The constancy hypothesis of Lemma 2.33: `f` is constant on `A ∩ 𝔞` for every open polydisc
`𝔞` of radius `γ`. A polydisc of radius `γ` that meets `A` can be recentered at any point of
its intersection with `A`. -/
@[expose]
def IsConstOnDiscs (A : Set (n → K)) (γ : O.ValueGroup) (f : (n → K) → Γ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, b ∈ openPolydisc O a γ → f b = f a

/-- Two points of `A` in one open polydisc of radius `γ`, with any centre, have the same value. -/
theorem IsConstOnDiscs.eq_of_mem {A : Set (n → K)} {γ : O.ValueGroup} {f : (n → K) → Γ}
    (hf : IsConstOnDiscs A γ f) {a b c : n → K} (hb : b ∈ A) (hc : c ∈ A)
    (hba : b ∈ openPolydisc O a γ) (hca : c ∈ openPolydisc O a γ) : f c = f b := by
  apply hf b hb c hc
  rw [openPolydisc_change_center hba]
  exact hca

end Def

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [TopologicalSpace K] [OrderTopology K] {L' : FirstOrder.Language} [L'.Structure K]
  {O : ValuationSubring K}

omit [TopologicalSpace K] [OrderTopology K] in
/-- Large elements have large values. -/
theorem eventually_lt_valuation_atTop (hO : IsOrderConvex O) {c : K} (hc0 : c ≠ 0)
    (hc : O.valuation c < 1) (r : O.ValueGroup) : ∀ᶠ x in atTop, r < O.valuation x := by
  -- an element of value larger than `r`
  have hs : ∃ s : K, r < O.valuation s := by
    by_cases hr : r = 0
    · exact ⟨1, by rw [hr, map_one]; exact zero_lt_one⟩
    obtain ⟨t, ht⟩ := O.valuation_surjective r
    have hw0 : O.valuation (t / c) ≠ 0 := by
      rw [map_div₀, ht]
      exact div_ne_zero hr ((map_ne_zero O.valuation).mpr hc0)
    refine ⟨t / c, ?_⟩
    calc r = O.valuation (t / c) * O.valuation c := by
            rw [← map_mul, div_mul_cancel₀ t hc0, ht]
      _ < O.valuation (t / c) * 1 := mul_lt_mul_of_pos_left hc (zero_lt_iff.mpr hw0)
      _ = O.valuation (t / c) := mul_one _
  obtain ⟨s, hrs⟩ := hs
  filter_upwards [Ici_mem_atTop |s|] with x hx
  have hsx : |s| ≤ |x| := (mem_Ici.mp hx).trans (le_abs_self x)
  exact hrs.trans_le (valuation_le_of_abs_le_abs O hO hsx)

/-- The lower bound in Lemma 2.33: the values of a definable function on a bounded set that is
constant on the open polydiscs of radius `γ` stay away from `∞` (at least some nonzero `δ` in the
multiplicative notation). -/
theorem IsConstOnDiscs.exists_le (H : CurveInputs K L') (hO : IsOrderConvex O)
    {c : K} (hc0 : c ≠ 0) (hc : O.valuation c < 1)
    (hval : Def L' {x : Fin 2 → K | O.valuation (x 0) < O.valuation (x 1)})
    {n : ℕ} {A : Set (Fin n → K)} {γ : O.ValueGroup} (hγ : γ ≠ 0)
    {f : (Fin n → K) → O.ValueGroup} (hf : IsConstOnDiscs A γ f) (hf0 : ∀ a ∈ A, f a ≠ 0)
    (hfdef : Def L' {v : Option (Fin n) → K | v ∘ some ∈ A ∧ O.valuation (v none) = f (v ∘ some)})
    (hAb : IsOrderBounded A) :
    ∃ δ : O.ValueGroup, δ ≠ 0 ∧ ∀ a ∈ A, δ ≤ f a := by
  classical
  by_contra hsmall
  push Not at hsmall
  set t₀ := |c| with ht₀
  have ht₀0 : 0 < t₀ := abs_pos.mpr hc0
  -- the definable family `x ↦ {a ∈ A : f(a) < |val(x)|}`
  let σ : Option (Fin n) → (Unit ⊕ Fin n) ⊕ Unit := fun o =>
    o.elim (Sum.inr ()) (fun i => Sum.inl (Sum.inr i))
  let x₀ : (Unit ⊕ Fin n) ⊕ Unit := Sum.inl (Sum.inl ())
  let d₀ : (Unit ⊕ Fin n) ⊕ Unit := Sum.inr ()
  let Y : Set ((Unit ⊕ Fin n) ⊕ Unit → K) :=
    {u | u ∘ σ ∈ {v : Option (Fin n) → K | v ∘ some ∈ A ∧ O.valuation (v none) = f (v ∘ some)} ∧
      O.valuation (u d₀) < O.valuation (u x₀)}
  have hY : Def L' Y :=
    (hfdef.preimage σ).inter (def_rel₂ (R := fun a b => O.valuation a < O.valuation b) hval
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
    obtain ⟨a, ha, hfa⟩ := hsmall (O.valuation x) hx0
    obtain ⟨d, hd⟩ := O.valuation_surjective (f a)
    refine ⟨a, fun _ => d, ⟨⟨?_, ?_⟩, ?_⟩⟩
    · rw [hσ]; exact ha
    · rw [hσ]; exact hd
    · change O.valuation d < O.valuation x
      rwa [hd])
  have hgA : ∀ x ∈ Ioo (0 : K) t₀, g x ∈ A ∧ f (g x) < O.valuation x := by
    intro x hx
    obtain ⟨d, ⟨hgx, hd⟩, hlt⟩ := hgX x hx
    rw [hσ] at hgx hd
    refine ⟨hgx, ?_⟩
    change O.valuation (d ()) = f (g x) at hd
    change O.valuation (d ()) < O.valuation x at hlt
    rwa [← hd]
  obtain ⟨a, ha⟩ := H.limit_zero t₀ ht₀0 g hg
    (hAb.subset (by rintro _ ⟨x, hx, rfl⟩; exact (hgA x hx).1))
  -- eventually the curve stays in the open polydisc of radius `γ` around its limit
  have hev : ∀ᶠ x in 𝓝[>] (0 : K), x ∈ Ioo (0 : K) t₀ := Ioo_mem_nhdsGT ht₀0
  have hdisc : ∀ᶠ x in 𝓝[>] (0 : K), g x ∈ openPolydisc O a γ :=
    ha (openPolydisc_mem_nhds hO hc0 hc a hγ)
  obtain ⟨x₁, hx₁, hx₁d⟩ := (hev.and hdisc).exists
  obtain ⟨x, hx, hxd, hxv⟩ :=
    (hev.and (hdisc.and (eventually_valuation_lt hO hc0 hc (hf0 _ (hgA x₁ hx₁).1)))).exists
  have heq : f (g x) = f (g x₁) := hf.eq_of_mem (hgA x₁ hx₁).1 (hgA x hx).1 hx₁d hxd
  have := (hgA x hx).2
  rw [heq] at this
  exact lt_asymm this hxv

/-- The upper bound in Lemma 2.33: the values of a definable function on a bounded set that is
constant on the open polydiscs of radius `γ` are bounded (at most some nonzero `δ` in the
multiplicative notation). -/
theorem IsConstOnDiscs.exists_ge (H : CurveInputs K L') (hO : IsOrderConvex O)
    {c : K} (hc0 : c ≠ 0) (hc : O.valuation c < 1)
    (hval : Def L' {x : Fin 2 → K | O.valuation (x 0) < O.valuation (x 1)})
    {n : ℕ} {A : Set (Fin n → K)} {γ : O.ValueGroup} (hγ : γ ≠ 0)
    {f : (Fin n → K) → O.ValueGroup} (hf : IsConstOnDiscs A γ f)
    (hfdef : Def L' {v : Option (Fin n) → K | v ∘ some ∈ A ∧ O.valuation (v none) = f (v ∘ some)})
    (hAb : IsOrderBounded A) :
    ∃ δ : O.ValueGroup, δ ≠ 0 ∧ ∀ a ∈ A, f a ≤ δ := by
  classical
  by_contra hbig
  push Not at hbig
  -- the definable family `x ↦ {a ∈ A : |val(x)| < f(a)}` for `x > 0`
  let σ : Option (Fin n) → (Unit ⊕ Fin n) ⊕ Unit := fun o =>
    o.elim (Sum.inr ()) (fun i => Sum.inl (Sum.inr i))
  let x₀ : (Unit ⊕ Fin n) ⊕ Unit := Sum.inl (Sum.inl ())
  let d₀ : (Unit ⊕ Fin n) ⊕ Unit := Sum.inr ()
  let Y : Set ((Unit ⊕ Fin n) ⊕ Unit → K) :=
    {u | u ∘ σ ∈ {v : Option (Fin n) → K | v ∘ some ∈ A ∧ O.valuation (v none) = f (v ∘ some)} ∧
      O.valuation (u x₀) < O.valuation (u d₀)}
  have hY : Def L' Y :=
    (hfdef.preimage σ).inter (def_rel₂ (R := fun a b => O.valuation a < O.valuation b) hval
      (isDefTerm_coord x₀) (isDefTerm_coord d₀))
  have hX := hY.exists_coords
  have hσ (x : K) (a : Fin n → K) (d : Unit → K) :
      (Sum.elim (Sum.elim (fun _ : Unit => x) a) d ∘ σ) ∘ some = a := rfl
  have hI : Def L' {v : Unit → K | v () ∈ Ioi (0 : K)} := by
    convert H.def_lt (isDefTerm_const 0) (isDefTerm_coord ()) using 1
    ext v
    simp [mem_Ioi]
  obtain ⟨g, hg, hgX⟩ := H.choice (Ioi 0) _ hI hX (by
    intro x hx
    have hx0 : O.valuation x ≠ 0 := (map_ne_zero O.valuation).mpr (ne_of_gt hx)
    obtain ⟨a, ha, hfa⟩ := hbig (O.valuation x) hx0
    obtain ⟨d, hd⟩ := O.valuation_surjective (f a)
    refine ⟨a, fun _ => d, ⟨⟨?_, ?_⟩, ?_⟩⟩
    · rw [hσ]; exact ha
    · rw [hσ]; exact hd
    · change O.valuation x < O.valuation d
      rwa [hd])
  have hgA : ∀ x ∈ Ioi (0 : K), g x ∈ A ∧ O.valuation x < f (g x) := by
    intro x hx
    obtain ⟨d, ⟨hgx, hd⟩, hlt⟩ := hgX x hx
    rw [hσ] at hgx hd
    refine ⟨hgx, ?_⟩
    change O.valuation (d ()) = f (g x) at hd
    change O.valuation x < O.valuation (d ()) at hlt
    rwa [← hd]
  obtain ⟨a, ha⟩ := H.limit_atTop g hg
    (hAb.subset (by rintro _ ⟨x, hx, rfl⟩; exact (hgA x hx).1))
  -- eventually the curve stays in the open polydisc of radius `γ` around its limit
  have hev : ∀ᶠ x in atTop, x ∈ Ioi (0 : K) := Ioi_mem_atTop 0
  have hdisc : ∀ᶠ x in atTop, g x ∈ openPolydisc O a γ :=
    ha (openPolydisc_mem_nhds hO hc0 hc a hγ)
  obtain ⟨x₁, hx₁, hx₁d⟩ := (hev.and hdisc).exists
  obtain ⟨x, hx, hxd, hxv⟩ :=
    (hev.and (hdisc.and (eventually_lt_valuation_atTop hO hc0 hc (f (g x₁))))).exists
  have heq : f (g x) = f (g x₁) := hf.eq_of_mem (hgA x₁ hx₁).1 (hgA x hx).1 hx₁d hxd
  have := (hgA x hx).2
  rw [heq] at this
  exact lt_asymm this hxv

/-- **Lemma 2.33**, for a set without `RV`-coordinates: a definable function `f : A → |Γ|` on a
bounded set `A ⊆ VF^n` that is constant on `A ∩ 𝔞` for every open polydisc `𝔞` of radius `γ` has a
doubly bounded image. -/
theorem IsConstOnDiscs.isDoublyValueBounded (H : CurveInputs K L') (hO : IsOrderConvex O)
    {c : K} (hc0 : c ≠ 0) (hc : O.valuation c < 1)
    (hval : Def L' {x : Fin 2 → K | O.valuation (x 0) < O.valuation (x 1)})
    {n : ℕ} {A : Set (Fin n → K)} {γ : O.ValueGroup} (hγ : γ ≠ 0)
    {f : (Fin n → K) → O.ValueGroup} (hf : IsConstOnDiscs A γ f) (hf0 : ∀ a ∈ A, f a ≠ 0)
    (hfdef : Def L' {v : Option (Fin n) → K | v ∘ some ∈ A ∧ O.valuation (v none) = f (v ∘ some)})
    (hAb : IsOrderBounded A) :
    IsDoublyValueBounded ((fun a (_ : Unit) => f a) '' A) := by
  obtain ⟨γ₁, hγ₁, hlow⟩ := hf.exists_le H hO hc0 hc hval hγ hf0 hfdef hAb
  obtain ⟨δ, hδ, hup⟩ := hf.exists_ge H hO hc0 hc hval hγ hfdef hAb
  rw [isDoublyValueBounded_iff]
  exact ⟨⟨γ₁, hγ₁, by rintro _ ⟨a, ha, rfl⟩ _; exact hlow a ha⟩,
    ⟨δ, hδ, by rintro _ ⟨a, ha, rfl⟩ _; exact hup a ha⟩⟩

end IntegrationTCVF.Section2
