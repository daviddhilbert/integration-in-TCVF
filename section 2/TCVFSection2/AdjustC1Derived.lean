module

public import TCVFSection2.DiscToDiscDerived
public import TCVFSection2.AdjustC1
public import Section3.DerivativeFormula
public import Mathlib.Data.Finset.Fold

/-!
# Lemma 2.42 · A `C¹` adjustment preserving signed derivative values

`AdjustC1` proves Lemma 2.42 from the choice of the discs `𝔞ᵢ`, the slopes `dᵢ` and the images
`f(𝔞ᵢ)`. This module derives those inputs from `Section2Inputs`: `f` is `C¹` away from a finite
set (monotone pieces of `f`, the calculus pieces of their pure branches, and the calculus pieces of
the derivatives of the branches, which are definable by the first paper's
`definable_order_derivative_family`; a monotone function with intermediate values is continuous);
the discs around the exceptional points are chosen pairwise disjoint.

`adjust_C1_of_derivative_signed` preserves `signedValuation` of the derivative wherever
`f'` exists, as the paper's `vv` does. The paper chooses each slope `dᵢ` as the right-hand
limit of `f'` at `aᵢ`. On each disc, `f` is strictly monotone or strictly antitone. The Lean
proof takes a difference quotient of `f` with the same sign and unsigned value as `f'`
near `aᵢ`, giving the signed value required for the affine replacement.
`adjust_C1_of_derivative` follows from this theorem and records preservation of the unsigned
value alone.

The paper asks for `f*` and the discs to be definable over the base. Lean gives definability
with parameters only. The graph of `f*` is definable in the sense of `Def`, and each disc
can use its center and a field representative of its radius as parameters.
-/

public section

noncomputable section

set_option linter.style.haveILetI false

namespace IntegrationTCVF.Section2

open FirstOrder FirstOrder.Language GeneralizedEuler.Section2 GeneralizedEuler.Section3
  GeneralizedEuler.Section5 Set Filter Topology SignType

section Generic

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [TopologicalSpace K]
  [OrderTopology K]

/-- The derivative in the order topology of `AdjustC1` is the first paper's derivative. -/
theorem hasOrderDerivAt_iff_hasOrderDerivativeAt {f : K → K} {d x : K} :
    HasOrderDerivAt f d x ↔ HasOrderDerivativeAt f x d := by
  rw [hasOrderDerivativeAt_iff]
  constructor
  · intro h ε hε
    have hmem := h (Ioo_mem_nhds (sub_lt_self d hε) (lt_add_of_pos_right d hε))
    obtain ⟨u, hu, h0u, hsub⟩ := mem_nhdsWithin.mp hmem
    obtain ⟨l, r, ⟨hl, hr⟩, hlr⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hu.mem_nhds h0u)
    refine ⟨min (-l) r, lt_min (neg_pos.mpr hl) hr, fun t ht htδ => ?_⟩
    have htu : t ∈ u := by
      apply hlr
      have := abs_lt.mp htδ
      constructor
      · linarith [this.1, min_le_left (-l) r]
      · linarith [this.2, min_le_right (-l) r]
    have hq := hsub ⟨htu, ht⟩
    rw [abs_lt]
    exact ⟨by linarith [hq.1], by linarith [hq.2]⟩
  · intro h
    refine tendsto_order.mpr ⟨fun l hl => ?_, fun u hu => ?_⟩
    · obtain ⟨δ, hδ, hq⟩ := h (d - l) (sub_pos.mpr hl)
      have hmem : Ioo (-δ) δ ∈ 𝓝[≠] (0 : K) :=
        nhdsWithin_le_nhds (Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ)
      filter_upwards [hmem, self_mem_nhdsWithin] with t ht ht0
      have := abs_lt.mp (hq t ht0 (abs_lt.mpr ⟨ht.1, ht.2⟩))
      linarith [this.1]
    · obtain ⟨δ, hδ, hq⟩ := h (u - d) (sub_pos.mpr hu)
      have hmem : Ioo (-δ) δ ∈ 𝓝[≠] (0 : K) :=
        nhdsWithin_le_nhds (Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ)
      filter_upwards [hmem, self_mem_nhdsWithin] with t ht ht0
      have := abs_lt.mp (hq t ht0 (abs_lt.mpr ⟨ht.1, ht.2⟩))
      linarith [this.2]

/-- A monotone piece with the intermediate value property on an open interval is continuous at
the points of the interval. -/
theorem continuousAt_of_monotonePiece_ivt {g : K → K} {p q x : K} (hx : x ∈ Ioo p q)
    (hmono : MonotonePiece g (Ioo p q)) (hivt : HasIVTOn g (Ioo p q)) : ContinuousAt g x := by
  have hnhds : Ioo p q ∈ 𝓝 x := Ioo_mem_nhds hx.1 hx.2
  rcases hmono with hc | hinc | hdec
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hnhds] with y hy
    exact (hc x hx y hy)
  · refine tendsto_order.mpr ⟨fun l hl => ?_, fun u hu => ?_⟩
    · -- a point on the left of `x` with value above `l`
      obtain ⟨y, hy⟩ : ∃ y, y ∈ Ioo p x := nonempty_Ioo.mpr hx.1
      have hyJ : y ∈ Ioo p q := ⟨hy.1, hy.2.trans hx.2⟩
      by_cases hgy : l < g y
      · filter_upwards [Ioo_mem_nhds hy.2 hx.2] with z hz
        exact hgy.trans (hinc hyJ ⟨hy.1.trans hz.1, hz.2⟩ hz.1)
      · push Not at hgy
        obtain ⟨w, hw1, hw2⟩ := exists_between hl
        obtain ⟨c, hc, hgc⟩ := hivt y hyJ x hx hy.2.le (ordConnected_Ioo.out hyJ hx) w
          (mem_uIcc.mpr (Or.inl ⟨hgy.trans hw1.le, hw2.le⟩))
        have hcx : c < x := lt_of_le_of_ne hc.2 (fun h => by rw [h] at hgc; exact hw2.ne' hgc)
        have hcJ : c ∈ Ioo p q := ⟨hy.1.trans_le hc.1, hcx.trans hx.2⟩
        filter_upwards [Ioo_mem_nhds hcx hx.2] with z hz
        exact hw1.trans (hgc ▸ hinc hcJ ⟨hcJ.1.trans hz.1, hz.2⟩ hz.1)
    · obtain ⟨y, hy⟩ : ∃ y, y ∈ Ioo x q := nonempty_Ioo.mpr hx.2
      have hyJ : y ∈ Ioo p q := ⟨hx.1.trans hy.1, hy.2⟩
      by_cases hgy : g y < u
      · filter_upwards [Ioo_mem_nhds hx.1 hy.1] with z hz
        exact (hinc ⟨hz.1, hz.2.trans hy.2⟩ hyJ hz.2).trans hgy
      · push Not at hgy
        obtain ⟨w, hw1, hw2⟩ := exists_between hu
        obtain ⟨c, hc, hgc⟩ := hivt x hx y hyJ hy.1.le (ordConnected_Ioo.out hx hyJ) w
          (mem_uIcc.mpr (Or.inl ⟨hw1.le, hw2.le.trans hgy⟩))
        have hxc : x < c := lt_of_le_of_ne hc.1 (fun h => by rw [← h] at hgc; exact hw1.ne' hgc.symm)
        have hcJ : c ∈ Ioo p q := ⟨hx.1.trans hxc, hc.2.trans_lt hy.2⟩
        filter_upwards [Ioo_mem_nhds hx.1 hxc] with z hz
        exact (hgc ▸ hinc ⟨hz.1, hz.2.trans hcJ.2⟩ hcJ hz.2).trans hw2
  · refine tendsto_order.mpr ⟨fun l hl => ?_, fun u hu => ?_⟩
    · obtain ⟨y, hy⟩ : ∃ y, y ∈ Ioo x q := nonempty_Ioo.mpr hx.2
      have hyJ : y ∈ Ioo p q := ⟨hx.1.trans hy.1, hy.2⟩
      by_cases hgy : l < g y
      · filter_upwards [Ioo_mem_nhds hx.1 hy.1] with z hz
        exact hgy.trans (hdec ⟨hz.1, hz.2.trans hy.2⟩ hyJ hz.2)
      · push Not at hgy
        obtain ⟨w, hw1, hw2⟩ := exists_between hl
        obtain ⟨c, hc, hgc⟩ := hivt x hx y hyJ hy.1.le (ordConnected_Ioo.out hx hyJ) w
          (mem_uIcc.mpr (Or.inr ⟨hgy.trans hw1.le, hw2.le⟩))
        have hxc : x < c := lt_of_le_of_ne hc.1 (fun h => by rw [← h] at hgc; exact hw2.ne' hgc)
        have hcJ : c ∈ Ioo p q := ⟨hx.1.trans hxc, hc.2.trans_lt hy.2⟩
        filter_upwards [Ioo_mem_nhds hx.1 hxc] with z hz
        exact hw1.trans (hgc ▸ hdec ⟨hz.1, hz.2.trans hcJ.2⟩ hcJ hz.2)
    · obtain ⟨y, hy⟩ : ∃ y, y ∈ Ioo p x := nonempty_Ioo.mpr hx.1
      have hyJ : y ∈ Ioo p q := ⟨hy.1, hy.2.trans hx.2⟩
      by_cases hgy : g y < u
      · filter_upwards [Ioo_mem_nhds hy.2 hx.2] with z hz
        exact (hdec hyJ ⟨hy.1.trans hz.1, hz.2⟩ hz.1).trans hgy
      · push Not at hgy
        obtain ⟨w, hw1, hw2⟩ := exists_between hu
        obtain ⟨c, hc, hgc⟩ := hivt y hyJ x hx hy.2.le (ordConnected_Ioo.out hyJ hx) w
          (mem_uIcc.mpr (Or.inr ⟨hw1.le, hw2.le.trans hgy⟩))
        have hcx : c < x := lt_of_le_of_ne hc.2 (fun h => by rw [h] at hgc; exact hw1.ne' hgc.symm)
        have hcJ : c ∈ Ioo p q := ⟨hy.1.trans_le hc.1, hcx.trans hx.2⟩
        filter_upwards [Ioo_mem_nhds hcx hx.2] with z hz
        exact (hgc ▸ hdec hcJ ⟨hcJ.1.trans hz.1, hz.2⟩ hz.1).trans hw2

/-- A monotone piece containing `(a, a + ε)`, whose values there have a supremum and an infimum,
converges at `a⁺`. -/
theorem tendsto_right_of_monotonePiece {f : K → K} {D : Set K} (hf : MonotonePiece f D)
    {a ε : K} (hε : 0 < ε) (hp : Ioo a (a + ε) ⊆ D) {s i : K} (hs : IsLUB (f '' Ioo a (a + ε)) s)
    (hi : IsGLB (f '' Ioo a (a + ε)) i) : ∃ l, Tendsto f (𝓝[>] a) (𝓝 l) := by
  have haε : a < a + ε := lt_add_of_pos_right a hε
  have hev : ∀ᶠ x in 𝓝[>] a, x ∈ Ioo a (a + ε) := Ioo_mem_nhdsGT haε
  rcases hf with hc | hinc | hdec
  · refine ⟨f (a + ε / 2), tendsto_const_nhds.congr' ?_⟩
    filter_upwards [hev] with x hx
    exact hc _ (hp ⟨by linarith, by linarith⟩) _ (hp hx)
  · refine ⟨i, tendsto_order.mpr ⟨fun l hl => ?_, fun u hu => ?_⟩⟩
    · filter_upwards [hev] with x hx
      exact lt_of_lt_of_le hl (hi.1 (mem_image_of_mem f hx))
    · obtain ⟨_, ⟨x₀, hx₀, rfl⟩, -, hlt⟩ := hi.exists_between hu
      filter_upwards [Ioo_mem_nhdsGT hx₀.1] with x hx
      exact (hinc (hp ⟨hx.1, hx.2.trans hx₀.2⟩) (hp hx₀) hx.2).trans hlt
  · refine ⟨s, tendsto_order.mpr ⟨fun l hl => ?_, fun u hu => ?_⟩⟩
    · obtain ⟨_, ⟨x₀, hx₀, rfl⟩, hlt, -⟩ := hs.exists_between hl
      filter_upwards [Ioo_mem_nhdsGT hx₀.1] with x hx
      exact hlt.trans (hdec (hp ⟨hx.1, hx.2.trans hx₀.2⟩) (hp hx₀) hx.2)
    · filter_upwards [hev] with x hx
      exact lt_of_le_of_lt (hs.1 (mem_image_of_mem f hx)) hu

omit [Field K] [IsStrictOrderedRing K] in
/-- The points of an order-convex set at which it is not a neighbourhood are at most its least and
its greatest element. -/
theorem finite_nonInterior_of_ordConnected {D : Set K} (hD : D.OrdConnected) :
    {x ∈ D | D ∉ 𝓝 x}.Finite := by
  have hmin : {x ∈ D | ∀ y ∈ D, x ≤ y}.Subsingleton :=
    fun x hx x' hx' => le_antisymm (hx.2 x' hx'.1) (hx'.2 x hx.1)
  have hmax : {x ∈ D | ∀ y ∈ D, y ≤ x}.Subsingleton :=
    fun x hx x' hx' => le_antisymm (hx'.2 x hx.1) (hx.2 x' hx'.1)
  refine (hmin.finite.union hmax.finite).subset ?_
  rintro x ⟨hxD, hnot⟩
  by_cases h1 : ∀ y ∈ D, x ≤ y
  · exact Or.inl ⟨hxD, h1⟩
  by_cases h2 : ∀ y ∈ D, y ≤ x
  · exact Or.inr ⟨hxD, h2⟩
  push Not at h1 h2
  obtain ⟨y, hy, hyx⟩ := h1
  obtain ⟨z, hz, hxz⟩ := h2
  exact absurd (mem_of_superset (Ioo_mem_nhds hyx hxz)
    (fun w hw => hD.out hy hz ⟨hw.1.le, hw.2.le⟩)) hnot

end Generic

section Derivatives

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The derivative of `g` where it exists, `0` elsewhere. -/
@[expose]
def derivFun (g : K → K) (x : K) : K := by
  classical
  exact if h : ∃ d, HasOrderDerivativeAt g x d then h.choose else 0

omit [IsStrictOrderedRing K] in
theorem derivFun_spec {g : K → K} {x : K} (h : ∃ d, HasOrderDerivativeAt g x d) :
    HasOrderDerivativeAt g x (derivFun g x) := by
  classical
  rw [derivFun, dite_eq_left h]
  exact h.choose_spec

theorem derivFun_eq {g : K → K} {x d : K} (h : HasOrderDerivativeAt g x d) : derivFun g x = d :=
  (derivFun_spec ⟨d, h⟩).unique h

omit [IsStrictOrderedRing K] in
theorem derivFun_eq_zero {g : K → K} {x : K} (h : ¬ ∃ d, HasOrderDerivativeAt g x d) :
    derivFun g x = 0 := by
  classical
  rw [derivFun, dite_eq_right h]

variable {L : Language} [L.Structure K]

/-- The derivative of a function definable in the language of `T` is definable there (first
paper, `definable_order_derivative_family`). -/
theorem derivFun_definableFun (F : OrderedFieldTerms L) (hF : InterpretsOrderedFieldTerms (A := K) F)
    {g : K → K} (hg : (Set.univ : Set K).DefinableFun L (fun v : Unit → K => g (v ()))) :
    (Set.univ : Set K).DefinableFun L (fun v : Unit → K => derivFun g (v ())) := by
  classical
  have hG : (Set.univ : Set K).DefinableFun L
      (fun a : Empty ⊕ Unit → K => (fun (_ : Empty → K) => g) (a ∘ Sum.inl) (a (Sum.inr ()))) := by
    have hg' : (Set.univ : Set K).Definable L (Function.tupleGraph fun v : Unit → K => g (v ())) :=
      hg
    have h := Set.Definable.preimage_comp
      (Option.map (fun _ : Unit => (Sum.inr () : Empty ⊕ Unit))) hg'
    show (Set.univ : Set K).Definable L (Function.tupleGraph _)
    convert h using 1
    ext w
    rfl
  have hDer := definable_order_derivative_family F hF (I := Empty) (P := Set.univ)
    (fun _ => g) hG
  have hDer2 : Def L {w : Fin 2 → K | HasOrderDerivativeAt g (w 0) (w 1)} := by
    have h := Set.Definable.preimage_comp (Sum.elim (Empty.elim : Empty → Fin 2) id) hDer
    convert h using 1
    ext w
    rfl
  -- the graph, by cases on the existence of the derivative
  have hrel : Def L {v : Option Unit → K | HasOrderDerivativeAt g (v (some ())) (v none)} :=
    def_rel₂ (R := fun a b => HasOrderDerivativeAt g a b) hDer2 (isDefTerm_coord _)
      (isDefTerm_coord _)
  have hex : Def L {v : Option Unit → K | ∃ d, HasOrderDerivativeAt g (v (some ())) d} := by
    have h1 : Def L {u : Option Unit ⊕ Unit → K |
        HasOrderDerivativeAt g (u (Sum.inl (some ()))) (u (Sum.inr ()))} :=
      def_rel₂ (R := fun a b => HasOrderDerivativeAt g a b) hDer2 (isDefTerm_coord _)
        (isDefTerm_coord _)
    convert h1.exists_of_finite (β := Unit) using 1
    ext v
    simp only [mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr]
    exact ⟨fun ⟨d, hd⟩ => ⟨fun _ => d, hd⟩, fun ⟨u, hu⟩ => ⟨u (), hu⟩⟩
  have hzero : Def L {v : Option Unit → K | v none = 0} :=
    def_rel₂ (R := (· = ·)) def_eq_diagonal (isDefTerm_coord _) (isDefTerm_const 0)
  show (Set.univ : Set K).Definable L (Function.tupleGraph _)
  convert (hex.inter hrel).union (hex.compl.inter hzero) using 1
  ext v
  simp only [Function.tupleGraph, mem_ofPred_eq, mem_union, mem_inter_iff, mem_compl_iff]
  change derivFun g (v (some ())) = v none ↔ _
  by_cases h : ∃ d, HasOrderDerivativeAt g (v (some ())) d
  · constructor
    · intro hv
      exact Or.inl ⟨h, hv ▸ derivFun_spec h⟩
    · rintro (⟨-, hd⟩ | ⟨hn, -⟩)
      · exact derivFun_eq hd
      · exact absurd h hn
  · rw [derivFun_eq_zero h]
    constructor
    · intro hv
      exact Or.inr ⟨h, hv.symm⟩
    · rintro (⟨hn, -⟩ | ⟨-, hv⟩)
      · exact absurd hn h
      · exact hv.symm

end Derivatives

section Exceptional

universe w

variable {K : Type w} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [TopologicalSpace K]
  [OrderTopology K] {L : Language.{w, w}} [L.Structure K] {E : Type w} {O : ValuationSubring K}
  [L.Structure (Residue O)] {hO : IsOrderConvex O} {power : E → RV0 O → RV0 O}
  {F : OrderedFieldTerms L}

omit [OrderTopology K] in
/-- The graph of a definable function on its domain, as a relation over the base of all
elements. -/
theorem graph_relation (h : Section2Inputs K L O hO power F) {A : Set K} {f : K → K}
    (hf : letI := convexStructure O L
      Def (convexLanguage L) {w : Fin 1 ⊕ Fin 1 → K | w (Sum.inl 0) ∈ A ∧ f (w (Sum.inl 0)) = w (Sum.inr 0)}) :
    DefinableRelation (canonicalStructure (L := L) O hO power)
      (topSubstructure (L := L) (O := O) (hO := hO) (power := power)).carrier
      (fun a b : fieldAssignment 1 (CanonicalSort O) => a .vf 0 ∈ A ∧ f (a .vf 0) = b .vf 0) :=
  (definableRelation_of_convexDefinable (hO := hO) (power := power) F.minusOne
    h.terms.realize_minusOne (Q := Set.univ) hf
    (topSubstructure (L := L) (O := O) (hO := hO) (power := power)).carrier
    (fun _ _ => trivial)).congr fun _ _ => Iff.rfl

/-- **`f` is `C¹` away from a finite set.** A definable injection on `A` has a derivative at every
point of `A` outside a finite set, and its derivative is continuous there. -/
theorem exists_finite_nonC1 (h : Section2Inputs K L O hO power F) {A : Set K} {f : K → K}
    (hf : letI := convexStructure O L
      Def (convexLanguage L) {w : Fin 1 ⊕ Fin 1 → K | w (Sum.inl 0) ∈ A ∧ f (w (Sum.inl 0)) = w (Sum.inr 0)})
    (hinj : InjOn f A) :
    ∃ N : Set K, N.Finite ∧ ∀ x ∈ A, x ∉ N →
      (∃ d, HasOrderDerivativeAt f x d) ∧ ContinuousAt (derivFun f) x := by
  classical
  obtain ⟨m, D, hcov, hD⟩ := h.mono A f (graph_relation h hf)
  have hbranch (i : Fin m) : ∃ g : K → K,
      (Set.univ : Set K).DefinableFun L (fun v : Unit → K => g (v ())) ∧ EqOn g f (D i) :=
    (hD i).2.2.1
  choose g hg hgf using hbranch
  have hcal (i : Fin m) := h.calculus (g i) (hg i)
  choose m₁ C d hcov₁ hC using hcal
  have hcells (i : Fin m) (j : Fin (m₁ i)) := h.omin (C i j) (hC i j).1
  choose cells hcellsC hcellsEq using hcells
  have hcal' (i : Fin m) := h.calculus (derivFun (g i)) (derivFun_definableFun F h.terms (hg i))
  choose m₂ C' d' hcov₂ hC' using hcal'
  have hcells' (i : Fin m) (k : Fin (m₂ i)) := h.omin (C' i k) (hC' i k).1
  choose cells' hcellsC' hcellsEq' using hcells'
  let bad (S : Set K) : Set K := {x ∈ S | S ∉ 𝓝 x}
  have hDconv (i : Fin m) : (D i).OrdConnected := by
    obtain ⟨-, lo, hi, -, -, hlohi⟩ := (hD i).2.1
    rw [hlohi]
    exact valuativeInterval_ordConnected lo hi
  refine ⟨(⋃ i, bad (D i)) ∪ (⋃ i, ⋃ j, ⋃ c ∈ cells i j, bad c) ∪
    (⋃ i, ⋃ k, ⋃ c ∈ cells' i k, bad c), ?_, ?_⟩
  · refine ((Set.finite_iUnion fun i => finite_nonInterior_of_ordConnected (hDconv i)).union
      (Set.finite_iUnion fun i => Set.finite_iUnion fun j =>
        (cells i j).finite_toSet.biUnion fun c hc =>
          finite_nonInterior_of_ordConnected (IsUnaryCell.ordConnected (hcellsC i j c hc)))).union
      (Set.finite_iUnion fun i => Set.finite_iUnion fun k =>
        (cells' i k).finite_toSet.biUnion fun c hc =>
          finite_nonInterior_of_ordConnected (IsUnaryCell.ordConnected (hcellsC' i k c hc)))
  intro x hxA hxN
  simp only [mem_union, mem_iUnion, not_or, not_exists] at hxN
  obtain ⟨⟨hN₁, hN₂⟩, hN₃⟩ := hxN
  obtain ⟨i, hxi, -⟩ := hcov x hxA
  have hDi : D i ∈ 𝓝 x := by
    by_contra hn
    exact hN₁ i ⟨hxi, hn⟩
  -- the calculus cell of the branch at `x`
  obtain ⟨j, hxj, -⟩ := hcov₁ i x
  have hxj' := hxj
  rw [hcellsEq i j] at hxj'
  obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.mp hxj'
  have hcn : c ∈ 𝓝 x := by
    by_contra hn
    exact hN₂ i j c hc ⟨hxc, hn⟩
  have hcC : c ⊆ C i j := by
    intro y hy
    rw [hcellsEq i j]
    exact mem_biUnion hc hy
  -- the calculus cell of the derivative of the branch at `x`
  obtain ⟨k, hxk, -⟩ := hcov₂ i x
  have hxk' := hxk
  rw [hcellsEq' i k] at hxk'
  obtain ⟨c', hc', hxc'⟩ := mem_iUnion₂.mp hxk'
  have hcn' : c' ∈ 𝓝 x := by
    by_contra hn
    exact hN₃ i k c' hc' ⟨hxc', hn⟩
  have hcC' : c' ⊆ C' i k := by
    intro y hy
    rw [hcellsEq' i k]
    exact mem_biUnion hc' hy
  -- an open interval around `x` inside all three sets
  set U := D i ∩ c ∩ c' with hU
  have hUn : U ∈ 𝓝 x := inter_mem (inter_mem hDi hcn) hcn'
  obtain ⟨p, q, ⟨hpx, hxq⟩, hpq⟩ := mem_nhds_iff_exists_Ioo_subset.mp hUn
  have hJ : Ioo p q ∈ 𝓝 x := Ioo_mem_nhds hpx hxq
  -- the branch has derivatives on `Ioo p q`
  have hder : ∀ y ∈ Ioo p q, HasOrderDerivativeAt (g i) y (d i j y) := by
    rcases (hC i j).2.2.1 with hd | hd
    · exact fun y hy => hd y (hcC (hpq hy).1.2)
    · exfalso
      obtain ⟨y, hy⟩ : ∃ y, y ∈ Ioo x q := nonempty_Ioo.mpr hxq
      obtain ⟨c₀, hc₀, hgc⟩ := (hC i j).2.2.2.1 x (hcC (hpq ⟨hpx, hxq⟩).1.2) y
        (hcC (hpq ⟨hpx.trans hy.1, hy.2⟩).1.2) hy.1.ne
      have hc₀J : c₀ ∈ Ioo p q := ordConnected_Ioo.uIcc_subset ⟨hpx, hxq⟩
        ⟨hpx.trans hy.1, hy.2⟩ hc₀
      rw [hd c₀ (hcC (hpq hc₀J).1.2), zero_mul, sub_eq_zero] at hgc
      have hfx : f x = g i x := (hgf i (hpq ⟨hpx, hxq⟩).1.1).symm
      have hfy : f y = g i y := (hgf i (hpq ⟨hpx.trans hy.1, hy.2⟩).1.1).symm
      exact hy.1.ne' (hinj ((hD i).1 (hpq ⟨hpx.trans hy.1, hy.2⟩).1.1)
        ((hD i).1 (hpq ⟨hpx, hxq⟩).1.1) (by rw [hfx, hfy]; exact hgc.symm))
  -- `f` has the same derivatives as the branch near `x`
  have hderf : ∀ y ∈ Ioo p q, HasOrderDerivativeAt f y (d i j y) := by
    intro y hy
    refine HasOrderDerivativeAt.congr_of_eqOn (r := min (y - p) (q - y))
      (lt_min (sub_pos.mpr hy.1) (sub_pos.mpr hy.2)) (hder y hy) fun z hz => ?_
    have hzJ : z ∈ Ioo p q :=
      ⟨by linarith [hz.1, min_le_left (y - p) (q - y)], by linarith [hz.2, min_le_right (y - p) (q - y)]⟩
    exact (hgf i (hpq hzJ).1.1).symm
  have heq : derivFun f =ᶠ[𝓝 x] derivFun (g i) := by
    filter_upwards [hJ] with y hy
    rw [derivFun_eq (hderf y hy), derivFun_eq (hder y hy)]
  refine ⟨⟨_, hderf x ⟨hpx, hxq⟩⟩, ?_⟩
  -- the derivative of the branch is monotone with intermediate values near `x`
  have hmono : MonotonePiece (derivFun (g i)) (Ioo p q) :=
    (hC' i k).2.1.restrict fun y hy => hcC' (hpq hy).2
  have hivt : HasIVTOn (derivFun (g i)) (Ioo p q) := by
    intro y hy z hz hyz _ w hw
    obtain ⟨c₀, hc₀, hfc⟩ := (hC' i k).2.2.2.2 y (hcC' (hpq hy).2) z (hcC' (hpq hz).2) w hw
    rw [uIcc_of_le hyz] at hc₀
    exact ⟨c₀, hc₀, hfc⟩
  exact (continuousAt_of_monotonePiece_ivt ⟨hpx, hxq⟩ hmono hivt).congr heq.symm

end Exceptional

section ValueAtPoint

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [TopologicalSpace K]
  [OrderTopology K] {O : ValuationSubring K}

/-- A derivative at `a` has the value of the difference quotients near `a`, since the elements of
one nonzero value form a closed set. -/
theorem valuation_deriv_eq_of_quotients (hO : IsOrderConvex O) {c : K} (hc0 : c ≠ 0)
    (hc : O.valuation c < 1) {f : K → K} {a ε e : K} {α : O.ValueGroup} (hε : 0 < ε)
    (hα : α ≠ 0)
    (hQ : ∀ x ∈ Ioo (a - ε) (a + ε), ∀ y ∈ Ioo (a - ε) (a + ε),
      O.valuation (f y - f x) = O.valuation (y - x) * α)
    (he : HasOrderDerivativeAt f a e) : O.valuation e = α := by
  have hne : (𝓝[≠] (0 : K)).NeBot :=
    Filter.NeBot.mono (inferInstanceAs (𝓝[>] (0 : K)).NeBot)
      (nhdsWithin_mono (0 : K) fun y (hy : 0 < y) => hy.ne')
  have hT : Tendsto (fun t => (f (a + t) - f a) / t) (𝓝[≠] 0) (𝓝 e) :=
    hasOrderDerivAt_iff_hasOrderDerivativeAt.mpr he
  have hq : ∀ᶠ t in 𝓝[≠] (0 : K), O.valuation ((f (a + t) - f a) / t) = α := by
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (neg_lt_zero.mpr hε) hε),
      self_mem_nhdsWithin] with t ht ht0
    have ht0' : t ≠ 0 := ht0
    have h1 := hQ a ⟨by linarith, by linarith⟩ (a + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [add_sub_cancel_left] at h1
    have hvt : O.valuation t ≠ 0 := (map_ne_zero _).mpr ht0'
    rw [map_div₀, h1, mul_comm, mul_div_assoc, div_self hvt, mul_one]
  by_cases he0 : e = 0
  · subst he0
    exfalso
    obtain ⟨t, ht0, ht⟩ := exists_valuation_lt hc0 hc hα
    have hsmall : ∀ᶠ s in 𝓝[≠] (0 : K), (f (a + s) - f a) / s ∈ Ioo (-|t|) |t| :=
      hT (Ioo_mem_nhds (neg_lt_zero.mpr (abs_pos.mpr ht0)) (abs_pos.mpr ht0))
    obtain ⟨s, hs1, hs2⟩ := (hq.and hsmall).exists
    have habs : |(f (a + s) - f a) / s| ≤ |t| := (abs_lt.mpr hs2).le
    have := (valuation_le_of_abs_le_abs O hO habs).trans_lt ht
    rw [hs1] at this
    exact lt_irrefl _ this
  · obtain ⟨s, hs1, hs2⟩ := (hq.and (hT.eventually (eventually_valuation_eq hO hc0 hc he0))).exists
    rw [← hs2, hs1]

end ValueAtPoint

section Main

universe w

variable {K : Type w} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [TopologicalSpace K]
  [OrderTopology K] {L : Language.{w, w}} [L.Structure K] {E : Type w} {O : ValuationSubring K}
  [L.Structure (Residue O)] {hO : IsOrderConvex O} {power : E → RV0 O → RV0 O}
  {F : OrderedFieldTerms L}

/-- **Lemma 2.42.** For `f` as in Lemma 2.41, there are finitely many pairwise disjoint open
discs in `A` and a bijection `f*` from `A` onto `f(A)` with a continuous derivative on `A`.
Both `f*` and the discs are definable with parameters. The map `f*` agrees with `f` off the
discs, and its derivative is constant on each disc and preserves the signed value of the
derivative of `f` wherever that derivative exists. -/
theorem adjust_C1_of_derivative_signed (h : Section2Inputs K L O hO power F)
    {A : Set K} (hA : IsOpen A) {f : K → K}
    (hf : letI := convexStructure O L
      Def (convexLanguage L) {w : Fin 1 ⊕ Fin 1 → K | w (Sum.inl 0) ∈ A ∧ f (w (Sum.inl 0)) = w (Sum.inr 0)})
    (hcont : ContinuousOn f A) (hinj : InjOn f A)
    (hloc : ∀ a ∈ A, ∃ l u, a ∈ Ioo l u ∧ Ioo l u ⊆ A ∧ ∃ α : O.ValueGroup,
      ∀ x ∈ Ioo l u, x ≠ a → ∀ e, HasOrderDerivativeAt f x e → O.valuation e = α) :
    ∃ (N : Finset K) (ρ : K → O.ValueGroup) (d : K → K) (fs fs' : K → K),
      (∀ a ∈ N, ρ a ≠ 0 ∧ openDisc O a (ρ a) ⊆ A) ∧
      (∀ a ∈ N, ∀ b ∈ N, a ≠ b → Disjoint (openDisc O a (ρ a)) (openDisc O b (ρ b))) ∧
      (∀ x, (∀ a ∈ N, x ∉ openDisc O a (ρ a)) → fs x = f x) ∧
      BijOn fs A (f '' A) ∧
      (∀ x ∈ A, HasOrderDerivativeAt fs x (fs' x)) ∧ ContinuousOn fs' A ∧
      (∀ a ∈ N, ∀ x ∈ openDisc O a (ρ a), fs' x = d a) ∧
      (∀ x ∈ A, ∀ e, HasOrderDerivativeAt f x e → O.valuation (fs' x) = O.valuation e) ∧
      (letI := convexStructure O L; Def (convexLanguage L)
          {w : Fin 1 ⊕ Fin 1 → K | w (Sum.inl 0) ∈ A ∧ fs (w (Sum.inl 0)) = w (Sum.inr 0)}) ∧
      (∀ x ∈ A, ∀ e, HasOrderDerivativeAt f x e →
        GeneralizedEuler.Section2.signedValuation O hO (fs' x) =
          GeneralizedEuler.Section2.signedValuation O hO e) := by
  classical
  letI := convexStructure O L
  obtain ⟨c, hc0, hc⟩ := h.nontrivial
  have : DenselyOrdered O.ValueGroup := denselyOrdered_valueGroup
    (fun x hx => exists_mul_self_eq_of_isOMinimal F h.terms h.omin hx) hc0 hc
  obtain ⟨Nset, hNfin, hNgood⟩ := exists_finite_nonC1 h hf hinj
  let N : Finset K := (hNfin.inter_of_left A).toFinset
  have hmemN (a : K) : a ∈ N ↔ a ∈ Nset ∧ a ∈ A := by simp [N]
  -- the data of Lemma 2.41 at every point
  have hdata : ∀ a ∈ A, ∃ ε : K, ∃ α : O.ValueGroup, 0 < ε ∧ Ioo (a - ε) (a + ε) ⊆ A ∧ α ≠ 0 ∧
      HasIVTOn f (Ioo (a - ε) (a + ε)) ∧
      (StrictMonoOn f (Ioo (a - ε) (a + ε)) ∨ StrictAntiOn f (Ioo (a - ε) (a + ε))) ∧
      (∀ x ∈ Ioo (a - ε) (a + ε), ∀ y ∈ Ioo (a - ε) (a + ε),
        O.valuation (f y - f x) = O.valuation (y - x) * α) ∧
      ∀ x ∈ Ioo (a - ε) (a + ε), x ≠ a → ∀ e, HasOrderDerivativeAt f x e → O.valuation e = α := by
    intro a ha
    obtain ⟨l, u, hlu₀, hlu, α, hα⟩ := hloc a ha
    obtain ⟨ε, hε, hJlu, hα0, hivt, hmono, hQ⟩ :=
      local_quotient_data h hA hf hcont hinj ha hlu₀ hlu hα
    exact ⟨ε, α, hε, hJlu.trans hlu, hα0, hivt, hmono, hQ, fun x hx hxa => hα x (hJlu hx) hxa⟩
  choose! ε α hε hJA hα0 hivt hmono hQ hder using hdata
  -- radii: inside the interval of Lemma 2.41 and below the distances to the other points
  have hγ : ∀ a ∈ A, ∃ γ : O.ValueGroup, γ ≠ 0 ∧ openDisc O a γ ⊆ Ioo (a - ε a) (a + ε a) :=
    fun a ha => exists_openDisc_subset_of_isOpen hO isOpen_Ioo
      ⟨by linarith [hε a ha], by linarith [hε a ha]⟩
  choose! γ hγ0 hγsub using hγ
  let ρ : K → O.ValueGroup := fun a => (N.erase a).fold min (γ a) (fun b => O.valuation (a - b))
  have hρle (a : K) : ρ a ≤ γ a ∧ ∀ b ∈ N.erase a, ρ a ≤ O.valuation (a - b) :=
    (Finset.le_fold_min (ρ a)).mp le_rfl
  have hρ0 (a : K) (ha : a ∈ N) : ρ a ≠ 0 := by
    have : 0 < ρ a := by
      refine (Finset.lt_fold_min 0).mpr ⟨zero_lt_iff.mpr (hγ0 a ((hmemN a).mp ha).2), fun b hb => ?_⟩
      exact zero_lt_iff.mpr ((map_ne_zero _).mpr (sub_ne_zero.mpr (Finset.ne_of_mem_erase hb).symm))
    exact this.ne'
  have hdiscJ (a : K) (ha : a ∈ N) : openDisc O a (ρ a) ⊆ Ioo (a - ε a) (a + ε a) :=
    (openDisc_mono' a (hρle a).1).trans (hγsub a ((hmemN a).mp ha).2)
  have hdiscA (a : K) (ha : a ∈ N) : openDisc O a (ρ a) ⊆ A :=
    (hdiscJ a ha).trans (hJA a ((hmemN a).mp ha).2)
  have hcenter (a : K) (ha : a ∈ N) : a ∈ openDisc O a (ρ a) := mem_openDisc_center O (hρ0 a ha) a
  have hdisj (a : K) (ha : a ∈ N) (b : K) (hb : b ∈ N) (hab : a ≠ b) :
      Disjoint (openDisc O a (ρ a)) (openDisc O b (ρ b)) := by
    rw [Set.disjoint_left]
    intro x hxa hxb
    rcases le_total (ρ a) (ρ b) with hle | hle
    · have hsub : openDisc O a (ρ a) ⊆ openDisc O b (ρ b) := by
        rw [← openDisc_change_center O hxa, ← openDisc_change_center O hxb]
        exact openDisc_mono' x hle
      have hab' : O.valuation (a - b) < ρ b := hsub (hcenter a ha)
      have := (hρle b).2 a (Finset.mem_erase.mpr ⟨hab, ha⟩)
      rw [← Valuation.map_neg, neg_sub] at this
      exact lt_irrefl _ (hab'.trans_le this)
    · have hsub : openDisc O b (ρ b) ⊆ openDisc O a (ρ a) := by
        rw [← openDisc_change_center O hxa, ← openDisc_change_center O hxb]
        exact openDisc_mono' x hle
      have hba : O.valuation (b - a) < ρ a := hsub (hcenter b hb)
      have := (hρle a).2 b (Finset.mem_erase.mpr ⟨hab.symm, hb⟩)
      rw [← Valuation.map_neg, neg_sub] at this
      exact lt_irrefl _ (hba.trans_le this)
  -- A right-hand difference quotient supplies the value and the sign of the slope.
  let d (a : K) : K := (f (a + ε a / 2) - f a) / (ε a / 2)
  have hhalf (a : K) (ha : a ∈ A) : 0 < ε a / 2 := half_pos (hε a ha)
  have haJ (a : K) (ha : a ∈ A) : a ∈ Ioo (a - ε a) (a + ε a) :=
    ⟨sub_lt_self _ (hε a ha), lt_add_of_pos_right _ (hε a ha)⟩
  have hmidJ (a : K) (ha : a ∈ A) : a + ε a / 2 ∈ Ioo (a - ε a) (a + ε a) :=
    ⟨by linarith [hε a ha], by linarith [hε a ha]⟩
  have hd (a : K) (ha : a ∈ A) : O.valuation (d a) = α a := by
    have hdiff := hQ a ha a (haJ a ha) (a + ε a / 2) (hmidJ a ha)
    rw [add_sub_cancel_left] at hdiff
    have hv : O.valuation (ε a / 2) ≠ 0 := (map_ne_zero _).mpr (hhalf a ha).ne'
    dsimp only [d]
    rw [map_div₀, hdiff, mul_comm, mul_div_assoc, div_self hv, mul_one]
  have hval_d (a : K) (ha : a ∈ N) (x : K) (hx : x ∈ openDisc O a (ρ a))
      (e : K) (he : HasOrderDerivativeAt f x e) : O.valuation e = O.valuation (d a) := by
    have haA := ((hmemN a).mp ha).2
    rw [hd a haA]
    by_cases hxa : x = a
    · subst x
      exact valuation_deriv_eq_of_quotients hO hc0 hc (hε a haA) (hα0 a haA) (hQ a haA) he
    · exact hder a haA x (hdiscJ a ha hx) hxa e he
  have hsign_d (a : K) (ha : a ∈ N) (x : K) (hx : x ∈ openDisc O a (ρ a))
      (e : K) (he : HasOrderDerivativeAt f x e) : sign (d a) = sign e := by
    have haA := ((hmemN a).mp ha).2
    have hxJ := hdiscJ a ha hx
    have he0 : e ≠ 0 := by
      intro hzero
      apply hα0 a haA
      simpa [hzero, hd a haA] using (hval_d a ha x hx e he).symm
    have hT : Tendsto (fun t => (f (x + t) - f x) / t) (𝓝[>] 0) (𝓝 e) :=
      (show Tendsto (fun t => (f (x + t) - f x) / t) (𝓝[≠] 0) (𝓝 e) from
        hasOrderDerivAt_iff_hasOrderDerivativeAt.mpr he).mono_left
          (nhdsWithin_mono _ fun t (ht : 0 < t) => ht.ne')
    have hnear : ∀ᶠ t in 𝓝[>] (0 : K), 0 < t ∧ x + t ∈ Ioo (a - ε a) (a + ε a) := by
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hxJ.2)] with t ht
      exact ⟨ht.1, hxJ.1.trans (lt_add_of_pos_right _ ht.1), by linarith [ht.2]⟩
    have hsign : ∀ᶠ t in 𝓝[>] (0 : K), sign ((f (x + t) - f x) / t) = sign e := by
      rcases lt_or_gt_of_ne he0 with hen | hep
      · filter_upwards [hT.eventually (gt_mem_nhds hen)] with t ht
        rw [sign_eq_neg_one_iff.mpr ht, sign_eq_neg_one_iff.mpr hen]
      · filter_upwards [hT.eventually (lt_mem_nhds hep)] with t ht
        rw [sign_eq_one_iff.mpr ht, sign_eq_one_iff.mpr hep]
    obtain ⟨t, ⟨ht, hxt⟩, htsign⟩ := (hnear.and hsign).exists
    rw [← htsign]
    have hamid : a < a + ε a / 2 := lt_add_of_pos_right _ (hhalf a haA)
    have hxt' : x < x + t := lt_add_of_pos_right _ ht
    rcases hmono a haA with hinc | hdec
    · have hdp : 0 < d a := div_pos
        (sub_pos.mpr (hinc (haJ a haA) (hmidJ a haA) hamid)) (hhalf a haA)
      rw [sign_eq_one_iff.mpr hdp, sign_eq_one_iff.mpr (div_pos (sub_pos.mpr (hinc hxJ hxt hxt')) ht)]
    · have hdn : d a < 0 := div_neg_of_neg_of_pos
        (sub_neg.mpr (hdec (haJ a haA) (hmidJ a haA) hamid)) (hhalf a haA)
      rw [sign_eq_neg_one_iff.mpr hdn,
        sign_eq_neg_one_iff.mpr (div_neg_of_neg_of_pos (sub_neg.mpr (hdec hxJ hxt hxt')) ht)]
  -- points off the discs are good points
  have hgood (x : K) (hx : x ∈ A) (hoff : ∀ a ∈ N, x ∉ openDisc O a (ρ a)) : x ∉ Nset := by
    intro hxN
    exact hoff x ((hmemN x).mpr ⟨hxN, hx⟩) (hcenter x ((hmemN x).mpr ⟨hxN, hx⟩))
  let ι := {a // a ∈ N}
  have himg (i : ι) : f '' openDisc O i.1 (ρ i.1) =
      openDisc O (f i.1) (ρ i.1 * O.valuation (d i.1)) := by
    have hiA := ((hmemN i.1).mp i.2).2
    rw [hd i.1 hiA]
    exact image_openDisc_eq_of_quotients hO (hα0 i.1 hiA) (hQ i.1 hiA) (hmono i.1 hiA)
      (hivt i.1 hiA) (hρ0 i.1 i.2) (hdiscJ i.1 i.2)
  obtain ⟨fs, fs', hfsin, hout, hbij, hderfs, hcontfs, hconst, hvalfs⟩ :=
    adjust_C1_deriv hO hc0 hc (ι := ι) hA (f' := derivFun f) (fun i => i.1) (fun i => ρ i.1)
      (fun i => d i.1) (fun i => hρ0 i.1 i.2)
      (fun i => by
        intro h0
        have := hd i.1 ((hmemN i.1).mp i.2).2
        rw [h0, map_zero] at this
        exact hα0 i.1 ((hmemN i.1).mp i.2).2 this.symm)
      (fun i => hdiscA i.1 i.2)
      (fun i j hij => hdisj i.1 i.2 j.1 j.2 (fun h => hij (Subtype.ext h)))
      hinj himg
      (fun x hx hoff => by
        have hxN := hgood x hx (fun a ha => hoff ⟨a, ha⟩)
        exact hasOrderDerivAt_iff_hasOrderDerivativeAt.mpr
          (derivFun_spec (hNgood x hx hxN).1))
      (fun x hx => by
        have hoff : ∀ a ∈ N, x ∉ openDisc O a (ρ a) := by
          intro a ha hxa
          exact hx.2 (mem_iUnion.mpr ⟨⟨a, ha⟩, hxa⟩)
        exact (hNgood x hx.1 (hgood x hx.1 hoff)).2.continuousWithinAt)
      (fun i x hx e he => hval_d i.1 i.2 x hx e (hasOrderDerivAt_iff_hasOrderDerivativeAt.mp he))
  have hsigned (x : K) (hx : x ∈ A) (e : K) (he : HasOrderDerivativeAt f x e) :
      signedValuation O hO (fs' x) = signedValuation O hO e := by
    by_cases hon : ∃ i : ι, x ∈ openDisc O i.1 (ρ i.1)
    · obtain ⟨i, hi⟩ := hon
      rw [hconst i x hi, signedValuation_eq_iff]
      exact ⟨hsign_d i.1 i.2 x hi e he, (hval_d i.1 i.2 x hi e he).symm⟩
    · push Not at hon
      have hcl : IsClosed (⋃ i : ι, openDisc O i.1 (ρ i.1)) :=
        isClosed_iUnion_of_finite fun i => isClosed_openDisc hO hc0 hc i.1 (hρ0 i.1 i.2)
      have hxn : x ∉ ⋃ i : ι, openDisc O i.1 (ρ i.1) := by
        simpa only [mem_iUnion, not_exists] using hon
      have heq : f =ᶠ[𝓝 x] fs := by
        filter_upwards [hcl.isOpen_compl.mem_nhds hxn] with y hy
        exact (hout y (by simpa only [mem_compl_iff, mem_iUnion, not_exists] using hy)).symm
      have hfs := (hasOrderDerivAt_iff_hasOrderDerivativeAt.mpr he).congr_of_eventuallyEq heq
      rw [(hderfs x hx).unique hfs]
  refine ⟨N, ρ, d, fs, fs', fun a ha => ⟨hρ0 a ha, hdiscA a ha⟩, hdisj,
    fun x hx => hout x (fun i => hx i.1 i.2), hbij,
    fun x hx => hasOrderDerivAt_iff_hasOrderDerivativeAt.mp (hderfs x hx), hcontfs,
    fun a ha x hx => hconst ⟨a, ha⟩ x hx,
    fun x hx e he => hvalfs x hx e (hasOrderDerivAt_iff_hasOrderDerivativeAt.mpr he), ?_, hsigned⟩
  -- the graph of `f*` is definable
  have H := h.curve
  have hval := def_valuation_lt F.toFieldTerms h.terms.toInterpretsFieldTerms O
  have hmul : Def (convexLanguage L) {x : Fin 3 → K | x 2 = x 0 * x 1} :=
    (def_mul_of_terms F h.terms).toConvex
  have hradius (a : K) : ∃ r : K, O.valuation r = ρ a := O.valuation_surjective (ρ a)
  choose r hr using hradius
  let x₀ : Fin 1 ⊕ Fin 1 := Sum.inl 0
  let y₀ : Fin 1 ⊕ Fin 1 := Sum.inr 0
  have hdisc (a : K) : Def (convexLanguage L)
      {w : Fin 1 ⊕ Fin 1 → K | w x₀ ∈ openDisc O a (ρ a)} := by
    have h1 := def_rel₂ (R := fun s t => O.valuation s < O.valuation t) hval
      (H.isDefTerm_sub (isDefTerm_coord x₀) (isDefTerm_const a)) (isDefTerm_const (r a))
    convert h1 using 1
    ext w
    simp only [mem_ofPred_eq, hr]
    rfl
  have haff (a : K) : Def (convexLanguage L)
      {w : Fin 1 ⊕ Fin 1 → K | w y₀ - f a = d a * (w x₀ - a)} :=
    def_rel₂ (R := (· = ·)) def_eq_diagonal
      (H.isDefTerm_sub (isDefTerm_coord y₀) (isDefTerm_const (f a)))
      (IsDefTerm.comp₂ (F := (· * ·)) hmul (isDefTerm_const (d a))
        (H.isDefTerm_sub (isDefTerm_coord x₀) (isDefTerm_const a)))
  have hoffdef : Def (convexLanguage L)
      {w : Fin 1 ⊕ Fin 1 → K | ∀ i : ι, w ∈ {w : Fin 1 ⊕ Fin 1 → K | w x₀ ∈ openDisc O i.1 (ρ i.1)}ᶜ} :=
    def_iInter fun i => (hdisc i.1).compl
  have hondef : Def (convexLanguage L)
      {w : Fin 1 ⊕ Fin 1 → K | ∃ i : ι, w ∈ {w : Fin 1 ⊕ Fin 1 → K |
        w x₀ ∈ openDisc O i.1 (ρ i.1) ∧ w y₀ - f i.1 = d i.1 * (w x₀ - i.1)}} :=
    def_iUnion fun i => (hdisc i.1).inter (haff i.1)
  convert (hf.inter hoffdef).union hondef using 1
  ext w
  simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_compl_iff]
  constructor
  · rintro ⟨hwA, hfs⟩
    by_cases hon : ∃ i : ι, w x₀ ∈ openDisc O i.1 (ρ i.1)
    · obtain ⟨i, hi⟩ := hon
      refine Or.inr ⟨i, hi, ?_⟩
      have := hfsin i (w x₀) hi
      change fs (w x₀) = w y₀ at hfs
      rw [← hfs, this]
      ring
    · push Not at hon
      refine Or.inl ⟨⟨hwA, ?_⟩, hon⟩
      change fs (w x₀) = w y₀ at hfs
      rw [← hfs]
      exact (hout (w x₀) hon).symm
  · rintro (⟨⟨hwA, hfw⟩, hoff⟩ | ⟨i, hi, haffw⟩)
    · refine ⟨hwA, ?_⟩
      change fs (w x₀) = w y₀
      rw [hout (w x₀) hoff]
      exact hfw
    · refine ⟨hdiscA i.1 i.2 hi, ?_⟩
      change fs (w x₀) = w y₀
      rw [hfsin i (w x₀) hi]
      linear_combination -haffw

/-- The unsigned conclusion of **Lemma 2.42**, derived from `adjust_C1_of_derivative_signed`.
The bijection `f*` has a graph definable with parameters and a continuous derivative on `A`.
It agrees with `f` outside finitely many pairwise disjoint open discs in `A`, has constant
derivative on each disc and preserves the unsigned value of `f'` wherever `f'` exists. -/
theorem adjust_C1_of_derivative (h : Section2Inputs K L O hO power F)
    {A : Set K} (hA : IsOpen A) {f : K → K}
    (hf : letI := convexStructure O L
      Def (convexLanguage L) {w : Fin 1 ⊕ Fin 1 → K | w (Sum.inl 0) ∈ A ∧ f (w (Sum.inl 0)) = w (Sum.inr 0)})
    (hcont : ContinuousOn f A) (hinj : InjOn f A)
    (hloc : ∀ a ∈ A, ∃ l u, a ∈ Ioo l u ∧ Ioo l u ⊆ A ∧ ∃ α : O.ValueGroup,
      ∀ x ∈ Ioo l u, x ≠ a → ∀ e, HasOrderDerivativeAt f x e → O.valuation e = α) :
    ∃ (N : Finset K) (ρ : K → O.ValueGroup) (d : K → K) (fs fs' : K → K),
      (∀ a ∈ N, ρ a ≠ 0 ∧ openDisc O a (ρ a) ⊆ A) ∧
      (∀ a ∈ N, ∀ b ∈ N, a ≠ b → Disjoint (openDisc O a (ρ a)) (openDisc O b (ρ b))) ∧
      (∀ x, (∀ a ∈ N, x ∉ openDisc O a (ρ a)) → fs x = f x) ∧
      BijOn fs A (f '' A) ∧
      (∀ x ∈ A, HasOrderDerivativeAt fs x (fs' x)) ∧ ContinuousOn fs' A ∧
      (∀ a ∈ N, ∀ x ∈ openDisc O a (ρ a), fs' x = d a) ∧
      (∀ x ∈ A, ∀ e, HasOrderDerivativeAt f x e → O.valuation (fs' x) = O.valuation e) ∧
      (letI := convexStructure O L; Def (convexLanguage L)
          {w : Fin 1 ⊕ Fin 1 → K | w (Sum.inl 0) ∈ A ∧ fs (w (Sum.inl 0)) = w (Sum.inr 0)}) := by
  obtain ⟨N, ρ, d, fs, fs', hsub, hdisj, hout, hbij, hder, hcont', hconst, hval, hdef, -⟩ :=
    adjust_C1_of_derivative_signed h hA hf hcont hinj hloc
  exact ⟨N, ρ, d, fs, fs', hsub, hdisj, hout, hbij, hder, hcont', hconst, hval, hdef⟩

end Main

end IntegrationTCVF.Section2
