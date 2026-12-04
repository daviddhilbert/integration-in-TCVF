module

public import TCVFSection3.Jacobians
public import Section3.TorsorRegularity
public import Section3.PiecewiseOrderCalculus
public import Section2.CanonicalRecovery
import all Section3.TorsorRegularity

/-!
# Generic smoothness of maps of residue torsors, from the canonical setting

Comparing two decompositions of an object of `μΓRV[k]` into products (the injectivity of `μΓD`)
needs the derivative of a morphism along the monomial curves `s ↦ x · s^λ`, not only its partial
derivatives. Such derivatives exist at the points where the map, read in residue charts, is
continuously differentiable. That a definable map of residue torsors is `C^p` off a set of smaller
dimension is the first paper's Remark 3.29 (`canonical_torsor_generic_smoothness`).

As for Section 2 (`Section2Inputs`), the property is stated here for a structure of the shape used
throughout this package (`TorsorGenericSmoothness`), and derived in the first paper's canonical
models (`CanonicalQEModel.torsorGenericSmoothness`) from the hypotheses of
`canonical_torsor_generic_smoothness`: the o-minimal calculus inputs for models of `T` and the
induced residue structure (van den Dries 1997, Theorem A).

The comparison also uses the one-variable mean value theorem for definable functions of the residue
field. In a canonical model the residue field is a model of `T`, and the theorem is the first
paper's input `HasPureUnaryCalculus` for models of `T` (`CanonicalQEModel.residueUnaryCalculus`).
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 FirstOrder FirstOrder.Language Set

universe u

section Statement

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (O : ValuationSubring K)
  [hO : Fact (IsOrderConvex O)] {L : Language} {E : Type*}
  (M : SortedStructure L E (CanonicalSort O))

/-- **Remark 3.29 of the first paper (part one)** for `M`: a map of residue torsors
`tor(α) → tor(β)` whose coordinates have definable graphs (with any parameters) is `C^p`, read in
residue charts, off a set of `RV`-dimension less than `n`. -/
@[expose]
def TorsorGenericSmoothness : Prop :=
  letI := residueLinearOrder O hO.out
  letI := residue_isOrderedRing O hO.out
  letI := Preorder.topology (Residue O)
  haveI : OrderTopology (Residue O) := ⟨rfl⟩
  letI := rvLinearOrder O hO.out
  letI := rvOrderTopology O hO.out
  ∀ {n m : ℕ} (α : Fin n → O.ValueGroup) (β : Fin m → O.ValueGroup)
    (f : (Fin n → RV0 O) → Fin m → RV0 O),
    MapsTo f (torsorSet O α) (torsorSet O β) →
    (∀ j, SortedDefinableOver M (fun _ => univ)
      {w : ∀ s, RVVariables (Option (Fin n)) s → CanonicalSort O s |
        w .rv ∘ some ∈ torsorSet O α ∧ w .rv none = f (w .rv ∘ some) j}) →
    ∀ (t : Fin n → RV0 O) (s : Fin m → RV0 O),
      IsTorChart α t → (∀ i, 0 < t i) → IsTorChart β s →
    ∀ p : ℕ, ∃ U ⊆ torsorSet O α, IsOpen (torCoord O t '' U) ∧
      projectionDimensionWithBot (torsorSet O α \ U) < (n : WithBot ℕ) ∧
      Nonempty (OrderJetOn (torConj O t s f) p (torCoord O t '' U))

/-- The one-variable mean value theorem for definable functions of the residue field. -/
@[expose]
def ResidueUnaryCalculus [L.Structure (Residue O)] : Prop :=
  letI := residueLinearOrder O hO.out
  letI := residue_isOrderedRing O hO.out
  HasPureUnaryCalculus (K := Residue O) L

end Statement

section Canonical

variable {L : Language.{u, u}} {E : Type u} [Field E]
  {T : L.Theory} {Tv : (convexLanguage L).Theory} {F : OrderedFieldTerms L}
  {graph : E → L.Formula (Fin 2)} {K : Type u}

set_option linter.style.haveILetI false in
/-- **In a canonical model, maps of residue torsors are generically smooth**: the first paper's
`canonical_torsor_generic_smoothness`. -/
theorem CanonicalQEModel.torsorGenericSmoothness (d : CanonicalQEModel T Tv F graph K)
    (hd : d.satisfiesTCVF)
    (calculus : ∀ (N : Type u) [Field N] [LinearOrder N] [IsStrictOrderedRing N] [L.Structure N],
      letI := Preorder.topology N
      haveI : OrderTopology N := ⟨rfl⟩
      N ⊨ T → InterpretsOrderedFieldTerms (A := N) F →
        HasOMinimalGenericSmoothness L N ∧ HasConstantRankFibers L N) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI : Fact (IsOrderConvex d.ring) := ⟨d.convex⟩
    HasInducedResidueDefinability d.ring d.structureOn →
      TorsorGenericSmoothness d.ring d.structureOn := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI : Fact (IsOrderConvex d.ring) := ⟨d.convex⟩
  intro induced
  exact canonical_torsor_generic_smoothness d hd calculus induced

set_option linter.style.haveILetI false in
/-- **In a canonical model, the residue field has the one-variable calculus of definable
functions**: the residue field is a model of `T` (first paper, Theorem A), and the first paper's
input `HasPureUnaryCalculus` holds in models of `T`. -/
theorem CanonicalQEModel.residueUnaryCalculus (d : CanonicalQEModel T Tv F graph K)
    (hd : d.satisfiesTCVF)
    (pure : ∀ (N : Type u) [Field N] [LinearOrder N] [IsStrictOrderedRing N] [L.Structure N],
      N ⊨ T → InterpretsOrderedFieldTerms (A := N) F → HasPureUnaryCalculus (K := N) L) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI : Fact (IsOrderConvex d.ring) := ⟨d.convex⟩
    ResidueUnaryCalculus (L := L) d.ring := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := residueLinearOrder d.ring d.convex
  letI := residue_isOrderedRing d.ring d.convex
  letI := Preorder.topology (Residue d.ring)
  haveI : OrderTopology (Residue d.ring) := ⟨rfl⟩
  have model : Residue d.ring ⊨ T := by
    letI := Preorder.topology K
    exact hd.1.residueModel
  exact pure (Residue d.ring) model (d.residueOrderedTerms hd)

end Canonical

section Induced

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {J : Language.{u, u}} [J.Structure K] [J.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}

set_option linter.style.haveILetI false in
/-- **Maps of residue torsors are generically smooth when the residue field is**: a map of torsors
with definable coordinate graphs reads in residue charts as a definable map of the residue field
(the first paper's `torConj_definableFun`, from the induced structure on the residue field,
`HasInducedResidueDefinability`), to which o-minimal generic smoothness applies. This is the proof
of the first paper's `canonical_torsor_generic_smoothness`, for any structure of the canonical
shape. -/
theorem torsorGenericSmoothness_of_induced
    (induced : HasInducedResidueDefinability O (canonicalStructure (L := J) O hO.out P))
    (smooth : letI := residueLinearOrder O hO.out
      letI := residue_isOrderedRing O hO.out
      letI := Preorder.topology (Residue O)
      haveI : OrderTopology (Residue O) := ⟨rfl⟩
      HasOMinimalGenericSmoothness J (Residue O)) :
    TorsorGenericSmoothness O (canonicalStructure (L := J) O hO.out P) := by
  letI := residueLinearOrder O hO.out
  letI := residue_isOrderedRing O hO.out
  letI := Preorder.topology (Residue O)
  haveI : OrderTopology (Residue O) := ⟨rfl⟩
  letI := rvLinearOrder O hO.out
  letI := rvOrderTopology O hO.out
  dsimp only [TorsorGenericSmoothness]
  intro n m α β f hf graphs t s ht pos hs p
  have dg : (univ : Set (Residue O)).DefinableMap J (torConj O t s f) := fun j =>
    torConj_definableFun O hO.out P induced hf ht hs j (graphs j)
  obtain ⟨V, -, oV, thin, ⟨Jt⟩⟩ := smooth p (torConj O t s f) dg
  have coordImage : torCoord O t '' (torChart O t '' V) = V := by
    rw [image_image]
    simp only [torCoord_torChart (fun i => (ht i).1), image_id']
  refine ⟨torChart O t '' V, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨r, _, rfl⟩
    exact torChart_mem ht r
  · rw [coordImage]
    exact oV
  · apply dimensionWithBot_lt_arity_iff.mpr
    apply (torsor_interior_eq_empty_iff ht pos sdiff_subset).mpr
    apply eq_empty_of_subset_empty
    refine (interior_mono ?_).trans thin.subset
    rintro _ ⟨x, ⟨hx, hn⟩, rfl⟩ hv
    exact hn ⟨_, hv, torChart_torCoord ht hx⟩
  · rw [coordImage]
    exact ⟨Jt⟩

end Induced

end IntegrationTCVF.Section3

/-!
# Derivatives along curves of continuously differentiable definable maps

In an ordered field with the order topology, let `f : kⁿ → kᵐ` be definable and have a jet of
order `p ≥ 1` on an open set `V` (`OrderJetOn`: partial derivatives that exist and are continuous
on `V`). If every definable function of one variable satisfies the mean value theorem
(`HasPureUnaryCalculus`), then `f` is differentiable along every curve `γ` through a point of `V`
that is differentiable at that point: `(f ∘ γ)'(a) = Σ_i ∂_i f(γ a) γ_i'(a)`
(`OrderJetOn.hasOrderDerivativeAt_curve`). The proof writes the increment of `f` as the sum of
its increments along the coordinate directions and applies the mean value theorem to each.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 FirstOrder FirstOrder.Language Set Filter
open scoped Topology

variable {k : Type*} [Field k] [LinearOrder k] [IsStrictOrderedRing k]

/-- A positive radius that works for finitely many conditions, each monotone in the radius. -/
theorem exists_pos_forall_fin {n : ℕ} {P : Fin n → k → Prop}
    (mono : ∀ i δ δ', 0 < δ' → δ' ≤ δ → P i δ → P i δ') (h : ∀ i, ∃ δ > 0, P i δ) :
    ∃ δ > 0, ∀ i, P i δ := by
  choose δs hpos hP using h
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    exact ⟨1, one_pos, fun i => i.elim0⟩
  · have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    refine ⟨Finset.univ.inf' hne δs, (Finset.lt_inf'_iff hne).mpr fun i _ => hpos i,
      fun i => mono i _ _ ((Finset.lt_inf'_iff hne).mpr fun i _ => hpos i)
        (Finset.inf'_le _ (Finset.mem_univ i)) (hP i)⟩

variable [TopologicalSpace k] [OrderTopology k]

/-- A neighbourhood of a point of `kⁿ` contains a box around it. -/
theorem exists_box_subset {n : ℕ} {V : Set (Fin n → k)} {x : Fin n → k} (hV : V ∈ 𝓝 x) :
    ∃ δ > 0, ∀ y : Fin n → k, (∀ i, |y i - x i| < δ) → y ∈ V := by
  rw [nhds_pi, Filter.mem_pi'] at hV
  obtain ⟨I, t, ht, hsub⟩ := hV
  have hbox (i : Fin n) : ∃ δ > 0, ∀ z : k, |z - x i| < δ → z ∈ t i := by
    obtain ⟨l, u, ⟨hl, hu⟩, hlu⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ht i)
    refine ⟨min (x i - l) (u - x i), lt_min (sub_pos.mpr hl) (sub_pos.mpr hu), fun z hz => ?_⟩
    rw [abs_lt] at hz
    refine hlu ⟨?_, ?_⟩
    · linarith [min_le_left (x i - l) (u - x i)]
    · linarith [min_le_right (x i - l) (u - x i)]
  obtain ⟨δ, hδ, hP⟩ := exists_pos_forall_fin (P := fun i δ => ∀ z : k, |z - x i| < δ → z ∈ t i)
    (fun i δ δ' _ hle h z hz => h z (lt_of_lt_of_le hz hle)) hbox
  exact ⟨δ, hδ, fun y hy => hsub fun i _ => hP i (y i) (hy i)⟩

omit [TopologicalSpace k] [OrderTopology k] in
/-- A function with a derivative at a point stays close to its value there. -/
theorem orderDerivative_abs_sub_le {g : k → k} {a d : k} (hg : HasOrderDerivativeAt g a d) :
    ∃ η > 0, ∀ h : k, h ≠ 0 → |h| < η → |g (a + h) - g a| ≤ (|d| + 1) * |h| := by
  obtain ⟨η, hη, H⟩ := IntegrationTCVF.Section2.hasOrderDerivativeAt_iff.mp hg 1 one_pos
  refine ⟨η, hη, fun h hh hlt => ?_⟩
  have h1 := H h hh hlt
  have hq : |(g (a + h) - g a) / h| ≤ |d| + 1 := by
    have := abs_sub_abs_le_abs_sub ((g (a + h) - g a) / h) d
    linarith
  rw [abs_div] at hq
  have hpos : 0 < |h| := abs_pos.mpr hh
  rwa [div_le_iff₀ hpos] at hq

omit [Field k] [LinearOrder k] [IsStrictOrderedRing k] [TopologicalSpace k] [OrderTopology k] in
/-- The slice `t ↦ f(y with coordinate i replaced by t)` of a definable map is definable. -/
theorem definableFun_slice {L : Language} [L.Structure k] {n m : ℕ}
    {f : (Fin n → k) → Fin m → k} (hf : (univ : Set k).DefinableMap L f) (y : Fin n → k)
    (i : Fin n) (j : Fin m) :
    (univ : Set k).DefinableFun L (fun a : Fin 1 → k => f (Function.update y i (a 0)) j) := by
  classical
  have hG : (univ : Set k).DefinableMap L (fun a : Fin 1 → k => Function.update y i (a 0)) := by
    intro c
    by_cases hc : c = i
    · subst hc
      simp only [Function.update_self]
      exact Set.DefinableFun.proj L
    · simp only [Function.update_of_ne hc]
      exact L.definableFun_const (Fin 1) (mem_univ (y c))
  exact Set.DefinableFun.comp hG (hf j)

/-- **The derivative of a `C¹` definable map along a differentiable curve.** -/
theorem OrderJetOn.hasOrderDerivativeAt_curve {L : Language} [L.Structure k]
    (pure : HasPureUnaryCalculus (K := k) L) {n m : ℕ} {f : (Fin n → k) → Fin m → k}
    (hf : (univ : Set k).DefinableMap L f) {V : Set (Fin n → k)} (hV : IsOpen V) {p : ℕ}
    (hp : 1 ≤ p) (J : OrderJetOn f p V) {x : Fin n → k} (hx : x ∈ V) {γ : k → Fin n → k} {a : k}
    (hγa : γ a = x) {γ' : Fin n → k} (hγ : ∀ i, HasOrderDerivativeAt (fun s => γ s i) a (γ' i))
    (j : Fin m) :
    HasOrderDerivativeAt (fun s => f (γ s) j) a (∑ i, J.entry [i] x j * γ' i) := by
  classical
  set D : Fin n → k := fun i => J.entry [i] x j with hDdef
  set C : k := ∑ i, |γ' i| + 1 with hCdef
  set B : k := ∑ i, |D i| + 1 with hBdef
  have hC : 0 < C := by
    have : 0 ≤ ∑ i, |γ' i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    linarith
  have hB : 0 < B := by
    have : 0 ≤ ∑ i, |D i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    linarith
  have hCi (i : Fin n) : |γ' i| + 1 ≤ C := by
    have := Finset.single_le_sum (fun c _ => abs_nonneg (γ' c)) (Finset.mem_univ i)
    linarith
  have hBi (i : Fin n) : |D i| ≤ B := by
    have := Finset.single_le_sum (fun c _ => abs_nonneg (D c)) (Finset.mem_univ i)
    linarith
  rw [IntegrationTCVF.Section2.hasOrderDerivativeAt_iff]
  intro ε hε
  have hn1 : (0 : k) < (n : k) + 1 := by positivity
  set ε₁ : k := ε / (4 * ((n : k) + 1) * C) with hε₁def
  set ε₂ : k := min 1 (ε / (4 * B)) with hε₂def
  have hε₁ : 0 < ε₁ := by positivity
  have hε₂ : 0 < ε₂ := lt_min one_pos (by positivity)
  -- a box around `x` inside `V` on which the partials are `ε₁`-close to their values at `x`
  have hnhds : V ∩ ⋂ i, {y | |J.entry [i] y j - D i| < ε₁} ∈ 𝓝 x := by
    refine Filter.inter_mem (hV.mem_nhds hx) (Filter.iInter_mem.mpr fun i => ?_)
    have hcont : ContinuousAt (fun y => J.entry [i] y j) x :=
      ((continuous_apply j).continuousAt).comp
        ((J.continuous [i] (by simpa using hp)).continuousAt (hV.mem_nhds hx))
    have hopen : {z : k | |z - D i| < ε₁} ∈ 𝓝 (D i) := by
      have : Ioo (D i - ε₁) (D i + ε₁) ∈ 𝓝 (D i) :=
        Ioo_mem_nhds (by linarith) (by linarith)
      refine Filter.mem_of_superset this fun z hz => ?_
      rw [mem_ofPred_eq, abs_lt]
      exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
    exact hcont hopen
  obtain ⟨δ₁, hδ₁, hbox⟩ := exists_box_subset hnhds
  -- the curve stays in that box and its difference quotients are `ε₂`-close
  have hcurve : ∀ i, ∃ η > 0, ∀ h : k, h ≠ 0 → |h| < η →
      |(γ (a + h) i - x i) / h - γ' i| < ε₂ ∧ |γ (a + h) i - x i| < δ₁ := by
    intro i
    obtain ⟨η₁, hη₁, H₁⟩ := IntegrationTCVF.Section2.hasOrderDerivativeAt_iff.mp (hγ i) ε₂ hε₂
    obtain ⟨η₂, hη₂, H₂⟩ := orderDerivative_abs_sub_le (hγ i)
    have hci : 0 < |γ' i| + 1 := by positivity
    refine ⟨min (min η₁ η₂) (δ₁ / (|γ' i| + 1)), lt_min (lt_min hη₁ hη₂) (by positivity),
      fun h hh hlt => ⟨?_, ?_⟩⟩
    · have := H₁ h hh (lt_of_lt_of_le hlt ((min_le_left _ _).trans (min_le_left _ _)))
      simpa [hγa] using this
    · have h2 := H₂ h hh (lt_of_lt_of_le hlt ((min_le_left _ _).trans (min_le_right _ _)))
      have h3 : |h| < δ₁ / (|γ' i| + 1) := lt_of_lt_of_le hlt (min_le_right _ _)
      rw [lt_div_iff₀ hci] at h3
      have : |γ (a + h) i - γ a i| < δ₁ := by nlinarith [abs_nonneg h]
      simpa [hγa] using this
  obtain ⟨η, hη, hη'⟩ := exists_pos_forall_fin
    (P := fun i η => ∀ h : k, h ≠ 0 → |h| < η →
      |(γ (a + h) i - x i) / h - γ' i| < ε₂ ∧ |γ (a + h) i - x i| < δ₁)
    (fun i η η' _ hle H h hh hlt => H h hh (lt_of_lt_of_le hlt hle)) hcurve
  refine ⟨η, hη, fun h hh hlt => ?_⟩
  set Δ : Fin n → k := fun i => γ (a + h) i - x i with hΔdef
  have hΔ (i : Fin n) := hη' i h hh hlt
  -- the intermediate points of the coordinatewise path from `x` to `γ (a + h)`
  let pt (l : ℕ) : Fin n → k := fun c => if (c : ℕ) < l then γ (a + h) c else x c
  have hpt0 : pt 0 = x := funext fun c => by simp [pt]
  have hptn : pt n = γ (a + h) := funext fun c => by simp [pt, c.isLt]
  have hptbox (l : ℕ) (i : Fin n) (t : k) (ht : |t - x i| < δ₁) :
      Function.update (pt l) i t ∈ V ∧
        |J.entry [i] (Function.update (pt l) i t) j - D i| < ε₁ := by
    have hmem := hbox (Function.update (pt l) i t) fun c => by
      by_cases hc : c = i
      · subst hc
        simpa using ht
      · rw [Function.update_of_ne hc]
        by_cases hcl : (c : ℕ) < l
        · simpa [pt, hcl] using (hΔ c).2
        · simp [pt, hcl, hδ₁]
    exact ⟨hmem.1, mem_iInter.mp hmem.2 i⟩
  have hstep (i : Fin n) : ∃ d : k, f (pt (i + 1)) j - f (pt i) j = Δ i * d ∧ |d - D i| < ε₁ := by
    have hsucc : pt (i + 1) = Function.update (pt i) i (γ (a + h) i) := by
      funext c
      by_cases hc : c = i
      · subst hc
        simp [pt]
      · rw [Function.update_of_ne hc]
        have : (c : ℕ) ≠ i := fun h' => hc (Fin.ext h')
        simp only [pt]
        by_cases hcl : (c : ℕ) < i
        · simp [hcl, show (c : ℕ) < i + 1 by omega]
        · simp [hcl, show ¬ (c : ℕ) < i + 1 by omega]
    have hself : Function.update (pt i) i (x i) = pt i := by
      funext c
      by_cases hc : c = i
      · subst hc
        simp [pt]
      · rw [Function.update_of_ne hc]
    let g : k → k := fun t => f (Function.update (pt i) i t) j
    have hgdef : (univ : Set k).DefinableFun L (fun b : Fin 1 → k => g (b 0)) :=
      definableFun_slice hf (pt i) i j
    have hderiv (t : k) (ht : |t - x i| < δ₁) :
        HasOrderDerivativeAt g t (J.entry [i] (Function.update (pt i) i t) j) := by
      have h0 := J.derivative [] (by simp; omega) _ (hptbox i i t ht).1 i j
      rw [J.base] at h0
      simp only [Function.update_idem, Function.update_self] at h0
      exact h0
    have hgx : g (x i) = f (pt i) j := by simp only [g, hself]
    have hgy : g (γ (a + h) i) = f (pt (i + 1)) j := by simp only [g, hsucc]
    rcases lt_trichotomy (x i) (γ (a + h) i) with hlt' | heq | hgt
    · obtain ⟨c, hc, d, hd, hmv⟩ := (pure g hgdef).2 (x i) (γ (a + h) i) hlt' fun t ht => by
        refine ⟨_, hderiv t ?_⟩
        rw [abs_lt]
        constructor <;> linarith [ht.1, ht.2, (abs_lt.mp (hΔ i).2).2]
      have hcbox : |c - x i| < δ₁ := by
        rw [abs_lt]
        constructor <;> linarith [hc.1, hc.2, (abs_lt.mp (hΔ i).2).2]
      have hdc := hd.unique (hderiv c hcbox)
      refine ⟨d, ?_, ?_⟩
      · rw [← hgx, ← hgy, hmv]
      · rw [hdc]
        exact (hptbox i i c hcbox).2
    · refine ⟨D i, ?_, by simp [hε₁]⟩
      have hΔ0 : Δ i = 0 := by simp [hΔdef, heq]
      rw [hΔ0, zero_mul, ← hgx, ← hgy, heq, sub_self]
    · obtain ⟨c, hc, d, hd, hmv⟩ := (pure g hgdef).2 (γ (a + h) i) (x i) hgt fun t ht => by
        refine ⟨_, hderiv t ?_⟩
        rw [abs_lt]
        constructor <;> linarith [ht.1, ht.2, (abs_lt.mp (hΔ i).2).1]
      have hcbox : |c - x i| < δ₁ := by
        rw [abs_lt]
        constructor <;> linarith [hc.1, hc.2, (abs_lt.mp (hΔ i).2).1]
      have hdc := hd.unique (hderiv c hcbox)
      refine ⟨d, ?_, ?_⟩
      · rw [← hgx, ← hgy]
        have : g (x i) - g (γ (a + h) i) = (x i - γ (a + h) i) * d := hmv
        simp only [hΔdef]
        linarith
      · rw [hdc]
        exact (hptbox i i c hcbox).2
  choose d hd using hstep
  -- the increment of `f` is the sum of the coordinate increments
  have hsum : f (γ (a + h)) j - f (γ a) j = ∑ i, Δ i * d i := by
    rw [hγa, ← hptn, ← hpt0, ← Finset.sum_range_sub (fun l => f (pt l) j) n,
      ← Fin.sum_univ_eq_sum_range (fun l => f (pt (l + 1)) j - f (pt l) j) n]
    exact Finset.sum_congr rfl fun i _ => (hd i).1
  have hh0 : 0 < |h| := abs_pos.mpr hh
  rw [hsum, Finset.sum_div, ← Finset.sum_sub_distrib]
  have hterm (i : Fin n) : |Δ i * d i / h - D i * γ' i| ≤ C * ε₁ + ε₂ * |D i| := by
    have hq : |Δ i / h| ≤ C := by
      have := abs_sub_abs_le_abs_sub (Δ i / h) (γ' i)
      have h2 : |Δ i / h - γ' i| < ε₂ := (hΔ i).1
      have h3 : ε₂ ≤ 1 := min_le_left _ _
      linarith [hCi i]
    have hsplit : Δ i * d i / h - D i * γ' i =
        Δ i / h * (d i - D i) + (Δ i / h - γ' i) * D i := by
      field_simp
      ring
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have e1 : |Δ i / h| * |d i - D i| ≤ C * ε₁ :=
      mul_le_mul hq (hd i).2.le (abs_nonneg _) hC.le
    have e2 : |Δ i / h - γ' i| * |D i| ≤ ε₂ * |D i| :=
      mul_le_mul_of_nonneg_right (hΔ i).1.le (abs_nonneg _)
    linarith
  calc |∑ i, (Δ i * d i / h - D i * γ' i)|
      ≤ ∑ i, |Δ i * d i / h - D i * γ' i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, (C * ε₁ + ε₂ * |D i|) := Finset.sum_le_sum fun i _ => hterm i
    _ = n * (C * ε₁) + ε₂ * ∑ i, |D i| := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Finset.mul_sum]
    _ ≤ ε / 4 + ε / 4 := by
        apply add_le_add
        · have : (n : k) * (C * ε₁) = ε / 4 * ((n : k) / ((n : k) + 1)) := by
            rw [hε₁def]
            field_simp
          rw [this]
          have : (n : k) / ((n : k) + 1) ≤ 1 := by
            rw [div_le_one hn1]
            linarith
          nlinarith
        · have hsum' : ∑ i, |D i| ≤ B := by linarith
          have h4 : ε₂ ≤ ε / (4 * B) := min_le_right _ _
          calc ε₂ * ∑ i, |D i| ≤ ε / (4 * B) * B :=
                mul_le_mul h4 hsum' (Finset.sum_nonneg fun i _ => abs_nonneg _) (by positivity)
            _ = ε / 4 := by field_simp
    _ < ε := by linarith

end IntegrationTCVF.Section3
