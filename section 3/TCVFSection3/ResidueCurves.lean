module

public import TCVFSection3.CurveDerivatives
public import TCVFSection3.GenericContinuity
public import TCVFSection3.NegOneTrivial
public import Section2.ResidueFiber
public import Section3.ExponentialObstruction
import all Section2.PowerBounded
import all Section2.ResidueClassification
import all Section2.ResidueTopology
import all Section2.TorsorDerivative
import all Section2.ContinuousDefinitions

/-!
# Residue curves and order derivatives

Definable tails support the one-variable calculus used to rule out a primitive of a
nonzero multiple of `1 / x` in a power-bounded o-minimal field. In an RV chart, the
order derivative transforms by the normalized Jacobian. Induced residue definability
gives differentiable charts on tails and finiteness of zero-dimensional subsets with
finitely many value classes.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 FirstOrder FirstOrder.Language Set

section TailCalculus

variable {k : Type*} [Field k] [LinearOrder k] [IsStrictOrderedRing k]
  {L : Language} [L.Structure k]

omit [IsStrictOrderedRing k] in
/-- A definable subset of the line either contains a final segment or misses one. -/
theorem definable_tail_dichotomy (hom : IsOMinimal (K := k) L) {D : Set k}
    (hD : (univ : Set k).Definable₁ L D) :
    (∃ a, Ioi a ⊆ D) ∨ ∃ a, Ioi a ⊆ Dᶜ := by
  classical
  obtain ⟨cells, hcells, rfl⟩ := hom D hD
  clear hD
  induction cells using Finset.induction with
  | empty => exact Or.inr ⟨0, by simp⟩
  | insert C cs hC ih =>
    simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left] at *
    have combine (b : k) (hb : Ioi b ⊆ Cᶜ) :
        (∃ a, Ioi a ⊆ C ∪ ⋃ c ∈ cs, c) ∨ ∃ a, Ioi a ⊆ (C ∪ ⋃ c ∈ cs, c)ᶜ := by
      rcases ih (fun c hc => hcells c (Or.inr hc)) with ⟨a, ha⟩ | ⟨a, ha⟩
      · exact Or.inl ⟨a, ha.trans subset_union_right⟩
      · exact Or.inr ⟨max a b, fun x hx h => by
          rcases h with h | h
          · exact hb ((le_max_right _ _).trans_lt hx) h
          · exact ha ((le_max_left _ _).trans_lt hx) h⟩
    rcases hcells C (Or.inl rfl) with rfl | ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
    · exact Or.inl ⟨0, (subset_univ _).trans subset_union_left⟩
    · exact combine a (fun _ hx => ne_of_gt hx)
    · exact combine a (fun _ hx => not_lt_of_ge hx.le)
    · exact Or.inl ⟨a, subset_union_left⟩
    · exact combine b (fun _ hx hy => not_lt_of_ge hx.le hy.2)

variable {F : OrderedFieldTerms L} (hF : InterpretsOrderedFieldTerms (A := k) F)

omit [Field k] [LinearOrder k] [IsStrictOrderedRing k] in
private theorem definable_residue_const (I : Type*) (c : k) :
    (univ : Set k).DefinableFun L (fun _ : I → k => c) := by
  rw [Set.definableFun_iff_empty_definableFun_with_params]
  exact ((L.con (⟨c, mem_univ c⟩ : (univ : Set k))).term).definableFun_realize

omit [IsStrictOrderedRing k] in
include hF in
private theorem definable_residue_mul {I : Type*} {f g : (I → k) → k}
    (hf : (univ : Set k).DefinableFun L f) (hg : (univ : Set k).DefinableFun L g) :
    (univ : Set k).DefinableFun L (fun x => f x * g x) := by
  have hMap : (univ : Set k).DefinableMap L (fun x => ![f x, g x]) := by
    intro i
    fin_cases i <;> assumption
  simpa only [hF.mul, Matrix.cons_val_zero, Matrix.cons_val_one] using
    (F.mul.definableFun_realize (M := k)).of_empty.comp hMap

omit [IsStrictOrderedRing k] in
include hF in
/-- Extend a definable unary function on a right ray by zero. -/
theorem definable_zero_extension_of_tail {a : k} {y : k → k}
    (hy : (univ : Set k).Definable₂ L (fieldGraph (Ioi a) y)) :
    (univ : Set k).DefinableFun L (fun v : Fin 1 → k => if a < v 0 then y (v 0) else 0) := by
  let arg : Fin 2 → Option (Fin 1) := ![some 0, none]
  have htail : (univ : Set k).Definable L {v : Option (Fin 1) → k | a < v (some 0)} :=
    definable_lt_of_definableFunctions F hF
      (definable_residue_const _ a) (DefinableFun.proj L)
  have hzero : (univ : Set k).Definable L {v : Option (Fin 1) → k | v none = 0} :=
    (DefinableFun.proj L).ofPred_eq (definable_residue_const _ 0)
  have h := (Definable.preimage_comp arg hy).union (htail.compl.inter hzero)
  unfold Set.DefinableFun
  convert h using 1
  ext v
  change (if a < v (some 0) then y (v (some 0)) else 0) = v none ↔
    (a < v (some 0) ∧ v none = y (v (some 0))) ∨ (¬ a < v (some 0) ∧ v none = 0)
  by_cases ht : a < v (some 0) <;> simp [ht, eq_comm]

include hF in
/-- A nonzero constant multiple of `1 / t` cannot have a definable primitive on a tail of a
power-bounded o-minimal field. -/
theorem no_definable_orderDerivative_div_on_tail (hom : IsOMinimal (K := k) L)
    (hpb : IsPowerBounded (K := k) L) (pure : HasPureUnaryCalculus (K := k) L)
    {a c : k} {y : k → k} (hy : (univ : Set k).Definable₂ L (fieldGraph (Ioi a) y))
    (hc : c ≠ 0) (hder : ∀ t > a, HasOrderDerivativeAt y t (c / t)) : False := by
  classical
  let z (t : k) := if a < t then y t else 0
  have hz : (univ : Set k).DefinableFun L (fun v : Fin 1 → k => z (v 0)) :=
    definable_zero_extension_of_tail hF hy
  let A := max a 0
  have hAz (t : k) (ht : A < t) : HasOrderDerivativeAt z t (c / t) := by
    have ha : a < t := (le_max_left _ _).trans_lt ht
    intro ε hε
    obtain ⟨d, hd, H⟩ := hder t ha ε hε
    refine ⟨min d (t - a), lt_min hd (sub_pos.mpr ha), fun h hh hsmall => ?_⟩
    have hnear : a < t + h := by
      have hl := (abs_lt.mp (hsmall.trans_le (min_le_right _ _))).1
      linarith
    simpa only [z, ite_eq_left ha, ite_eq_left hnear] using
      H h hh (hsmall.trans_le (min_le_left _ _))
  let threshold (s : k) := max A (A / s)
  have ht₁ {s t : k} (h : threshold s < t) : A < t :=
    (le_max_left _ _).trans_lt h
  have ht₂ {s t : k} (hs : 0 < s) (h : threshold s < t) : A < s * t := by
    rw [mul_comm]
    exact (div_lt_iff₀ hs).mp ((le_max_right _ _).trans_lt h)
  have tpos {t : k} (ht : A < t) : 0 < t := (le_max_right _ _).trans_lt ht
  let G (s t : k) := z (s * t) - z t
  have defG : (univ : Set k).DefinableFun L (fun v : Fin 2 → k => G (v 0) (v 1)) :=
    definable_sub_of_definableFunctions F hF
      (hz.comp fun _ => definable_residue_mul hF (DefinableFun.proj L) (DefinableFun.proj L))
      (hz.comp fun _ => DefinableFun.proj L)
  have dG (s t : k) (hs : 0 < s) (ht : threshold s < t) :
      HasOrderDerivativeAt (G s) t 0 := by
    have hst := (hAz _ (ht₂ hs ht)).affine_change s⁻¹ 1 0 0 (inv_ne_zero hs.ne') one_ne_zero
    have slope : (1 / s⁻¹) * (c / (s * t)) = c / t := by
      rw [one_div, inv_inv, ← mul_div_assoc, mul_div_mul_left _ _ hs.ne']
    rw [zero_add, inv_mul_cancel_left₀ hs.ne', slope] at hst
    simp only [zero_add, one_mul, sub_zero, div_inv_eq_mul] at hst
    simpa only [sub_self, mul_comm _ s] using orderDerivative_sub hst (hAz _ (ht₁ ht))
  have meanG (s : k) (hs : 0 < s) {u v : k} (hu : threshold s < u) (huv : u < v) :
      G s v = G s u := by
    have hg : (univ : Set k).DefinableFun L (fun w : Fin 1 → k => G s (w 0)) := by
      have hm : (univ : Set k).DefinableMap L (fun w : Fin 1 → k => ![s, w 0]) := by
        intro j
        fin_cases j
        · exact definable_residue_const _ s
        · exact DefinableFun.proj L
      exact defG.comp hm
    obtain ⟨b, hb, d, hd, he⟩ := (pure (G s) hg).2 u v huv
      (fun t ht => ⟨0, dG s t hs (hu.trans_le ht.1)⟩)
    rw [hd.unique (dG s b hs (hu.trans hb.1)), mul_zero] at he
    exact sub_eq_zero.mp he
  let log (s : k) := G s (threshold s + 1) / c
  have eqLog (s t : k) (hs : 0 < s) (ht : threshold s < t) : G s t = c * log s := by
    have he : G s t = G s (threshold s + 1) := by
      rcases lt_trichotomy t (threshold s + 1) with h | rfl | h
      · exact (meanG s hs ht h).symm
      · rfl
      · exact meanG s hs (lt_add_one _) h
    rw [he]
    dsimp [log]
    field_simp
  have strictLog : StrictMonoOn log (Ioi 0) := by
    intro s hs u hu hsu
    obtain ⟨t, ht⟩ := exists_gt (max (threshold s) (threshold u))
    have hst : threshold s < t := (le_max_left _ _).trans_lt ht
    have hut : threshold u < t := (le_max_right _ _).trans_lt ht
    have hpos := tpos (ht₁ hst)
    have hmul := mul_lt_mul_of_pos_right hsu hpos
    obtain ⟨b, hb, d, hd, he⟩ := (pure z hz).2 (s * t) (u * t) hmul
      (fun x hx => ⟨_, hAz x ((ht₂ hs hst).trans_le hx.1)⟩)
    rw [hd.unique (hAz b ((ht₂ hs hst).trans hb.1))] at he
    have hdif : z (u * t) - z (s * t) = c * (log u - log s) := by
      have h₁ := eqLog s t hs hst
      have h₂ := eqLog u t hu hut
      dsimp only [G] at h₁ h₂
      linear_combination h₂ - h₁
    rw [hdif] at he
    have hcalc : log u - log s = (u * t - s * t) / b := by
      apply mul_left_cancel₀ hc
      rw [he]
      ring
    exact sub_pos.mp (hcalc ▸ div_pos (sub_pos.mpr hmul) (tpos ((ht₂ hs hst).trans hb.1)))
  have lawLog {s u : k} (hs : 0 < s) (hu : 0 < u) : log (s * u) = log s + log u := by
    obtain ⟨t, ht⟩ := exists_gt (max (threshold (s * u))
      (max (threshold u) (threshold s / u)))
    have hsu := eqLog (s * u) t (mul_pos hs hu) ((le_max_left _ _).trans_lt ht)
    have hu' := eqLog u t hu ((le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt ht))
    have hs' := eqLog s (u * t) hs (by
      rw [mul_comm]
      exact (div_lt_iff₀ hu).mp ((le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt ht)))
    dsimp only [G] at *
    rw [mul_assoc] at hsu
    apply mul_left_cancel₀ hc
    linear_combination -hsu + hs' + hu'
  have hlog₁ : log 1 = 0 := by
    have h := lawLog (s := 1) (u := 1) zero_lt_one zero_lt_one
    rw [one_mul] at h
    linarith
  have graph : (univ : Set k).Definable₂ L (fieldGraph (Ioi 0) log) := by
    let s : (Fin 2 ⊕ Unit → k) → k := fun v => v (.inl 0)
    let l : (Fin 2 ⊕ Unit → k) → k := fun v => v (.inl 1)
    let t : (Fin 2 ⊕ Unit → k) → k := fun v => v (.inr ())
    have ds : (univ : Set k).DefinableFun L s := DefinableFun.proj L
    have dl : (univ : Set k).DefinableFun L l := DefinableFun.proj L
    have dt : (univ : Set k).DefinableFun L t := DefinableFun.proj L
    have dmul := definable_residue_mul hF ds dt
    have dpos := definable_lt_of_definableFunctions F hF (definable_residue_const _ 0) ds
    have dA : (univ : Set k).DefinableFun L (fun _ : Fin 2 ⊕ Unit → k => A) :=
      definable_residue_const _ A
    have dt₁ := definable_lt_of_definableFunctions F hF dA dt
    have dt₂ := definable_lt_of_definableFunctions F hF dA dmul
    have dg : (univ : Set k).DefinableFun L (fun v => G (s v) (t v)) :=
      defG.comp (show (univ : Set k).DefinableMap L (fun v => ![s v, t v]) from by
        intro i; fin_cases i <;> assumption)
    have de := dg.ofPred_eq (definable_residue_mul hF (definable_residue_const _ c) dl)
    have h := (dpos.inter (dt₁.inter (dt₂.inter de))).exists_of_finite
    unfold Set.Definable₂
    convert h using 1
    ext v
    change (0 < v 0 ∧ v 1 = log (v 0)) ↔
      ∃ q : Unit → k, 0 < v 0 ∧ A < q () ∧ A < v 0 * q () ∧ G (v 0) (q ()) = c * v 1
    constructor
    · rintro ⟨hs, he⟩
      rw [he]
      let b := threshold (v 0) + 1
      have hb : threshold (v 0) < b := lt_add_one _
      exact ⟨fun _ => b, hs, ht₁ hb, ht₂ hs hb, eqLog _ _ hs hb⟩
    · rintro ⟨q, hs, ht, hst, he⟩
      have hb : threshold (v 0) < q () := max_lt ht
        ((div_lt_iff₀ hs).mpr (mul_comm (v 0) (q ()) ▸ hst))
      exact ⟨hs, mul_left_cancel₀ hc (he.symm.trans (eqLog _ _ hs hb))⟩
  let H := log '' Ioi 0
  have hH : (univ : Set k).Definable₁ L H := by
    let swap : Fin 2 → Fin 1 ⊕ Unit := ![.inr (), .inl 0]
    have hp := (Definable.preimage_comp swap graph).exists_of_finite
    unfold Set.Definable₁
    convert hp using 1
    ext v
    change (∃ s, 0 < s ∧ log s = v 0) ↔ (∃ w : Unit → k, 0 < w () ∧ v 0 = log (w ()))
    exact ⟨fun ⟨s, hs, he⟩ => ⟨fun _ => s, hs, he.symm⟩, fun ⟨w, hw, he⟩ => ⟨w (), hw, he.symm⟩⟩
  have hHadd {x y : k} (hx : x ∈ H) (hy : y ∈ H) : x + y ∈ H := by
    obtain ⟨s, hs, rfl⟩ := hx
    obtain ⟨u, hu, rfl⟩ := hy
    exact ⟨s * u, mul_pos hs hu, lawLog hs hu⟩
  have hHneg {x : k} (hx : x ∈ H) : -x ∈ H := by
    obtain ⟨s, hs, rfl⟩ := hx
    refine ⟨s⁻¹, inv_pos.mpr hs, ?_⟩
    have h := lawLog hs (inv_pos.mpr hs)
    rw [mul_inv_cancel₀ hs.ne', hlog₁] at h
    linarith
  have hUnbound : ¬ BddAbove H := by
    intro hb
    obtain ⟨m, hm⟩ := exists_lub_of_ominimal hom hH ⟨0, 1, zero_lt_one, hlog₁⟩ hb
    have hpos : 0 < log 2 := hlog₁ ▸ strictLog zero_lt_one zero_lt_two one_lt_two
    have hnear : m - log 2 < m := sub_lt_self m hpos
    obtain ⟨x, hx, hmx, _⟩ := hm.exists_between hnear
    have hupper := hm.1 (hHadd hx ⟨2, zero_lt_two, rfl⟩)
    linarith
  have hAll (x : k) : x ∈ H := by
    rcases definable_tail_dichotomy hom hH with ⟨b, hb⟩ | ⟨b, hb⟩
    · obtain ⟨t, ht⟩ := exists_gt (max b (b - x))
      have h₁ := hb ((le_max_left _ _).trans_lt ht)
      have h₂ : x + t ∈ H := hb (show b < x + t by
        linarith [(le_max_right b (b - x)).trans_lt ht])
      simpa using hHadd h₂ (hHneg h₁)
    · exact (hUnbound ⟨b, fun t ht => le_of_not_gt fun h => hb h ht⟩).elim
  let E (x : k) : k := (hAll x).choose
  have hE (x : k) : 0 < E x ∧ log (E x) = x := (hAll x).choose_spec
  have hdef : (univ : Set k).Definable₂ L (fieldGraph univ E) := by
    unfold Set.Definable₂
    convert Definable.preimage_comp (![1, 0] : Fin 2 → Fin 2) graph using 1
    ext v
    change (v 0 ∈ univ ∧ v 1 = E (v 0)) ↔ (0 < v 1 ∧ v 0 = log (v 1))
    rw [and_iff_right (mem_univ _)]
    exact ⟨fun h => h.symm ▸ ⟨(hE _).1, (hE _).2.symm⟩,
      fun ⟨hp, he⟩ => strictLog.injOn hp (hE _).1 (he.symm.trans (hE _).2.symm)⟩
  apply no_definable_exponential hom hpb hF E hdef (fun x => (hE x).1)
  · intro x
    let b := max x 0 + 1
    have hb : 0 < b := (le_max_right _ _).trans_lt (lt_add_one _)
    have hxb : x < b := (le_max_left _ _).trans_lt (lt_add_one _)
    refine ⟨log b, fun t ht => lt_trans hxb ?_⟩
    by_contra! h
    have hlog : log b < log (E t) := by
      rw [(hE t).2]
      exact ht
    exact (strictLog.monotoneOn (hE t).1 hb h).not_gt hlog
  · intro x y
    apply strictLog.injOn (hE _).1 (mul_pos (hE _).1 (hE _).1)
    rw [(hE _).2, lawLog (hE _).1 (hE _).1, (hE _).2, (hE _).2]

end TailCalculus

open IntegrationTCVF.Section2 Filter Topology

section ChainRule

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [TopologicalSpace R]
  [OrderTopology R]

/-- The chain rule for the one-variable derivative in an ordered field. -/
theorem hasOrderDerivAt_comp_order {f g : R → R} {s d e : R}
    (hf : HasOrderDerivAt f d s) (hg : HasOrderDerivAt g e (f s)) :
    HasOrderDerivAt (g ∘ f) (e * d) s := by
  classical
  let q (h : R) := if h = 0 then e else (g (f s + h) - g (f s)) / h
  have hq : Tendsto q (𝓝 0) (𝓝 e) := by
    rw [← nhdsNE_sup_pure]
    refine (hg.congr' ?_).sup ?_
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact (ite_eq_right (show h ≠ 0 from hh)).symm
    · simpa only [q, ite_eq_left rfl] using tendsto_pure_nhds q 0
  have hΔ : Tendsto (fun h => f (s + h) - f s) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [sub_self] using
      (tendsto_value_of_hasOrderDerivAt hf).sub (tendsto_const_nhds (x := f s))
  refine ((hq.comp hΔ).mul hf).congr' ?_
  filter_upwards [self_mem_nhdsWithin (a := (0 : R)) (s := {0}ᶜ)] with h hh
  change q (f (s + h) - f s) * ((f (s + h) - f s) / h) =
    (g (f (s + h)) - g (f s)) / h
  by_cases hzero : f (s + h) - f s = 0
  · simp only [zero_div, mul_zero, sub_eq_zero.mp hzero, sub_self]
  · simp only [q, ite_eq_right hzero, add_sub_cancel]
    field_simp

/-- Multiplying a function by an ordered-field constant multiplies its derivative by it. -/
theorem hasOrderDerivativeAt_const_mul {f : R → R} {s d : R} (b : R)
    (h : HasOrderDerivativeAt f s d) : HasOrderDerivativeAt (fun t => b * f t) s (b * d) :=
  hasOrderDerivativeAt_of_hasOrderDerivAt
    (hasOrderDerivAt_const_mul b (hasOrderDerivAt_iff_hasOrderDerivativeAt.mpr h))

/-- A derivative depends only on the function in a neighbourhood of the point. -/
theorem hasOrderDerivativeAt_congr_nhds {f g : R → R} {s d : R}
    (h : HasOrderDerivativeAt f s d) (heq : ∀ᶠ t in 𝓝 s, f t = g t) :
    HasOrderDerivativeAt g s d :=
  hasOrderDerivativeAt_of_hasOrderDerivAt
    (hasOrderDerivAt_congr_nhds (hasOrderDerivAt_iff_hasOrderDerivativeAt.mpr h) heq)

end ChainRule

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [Fact (IsOrderConvex O)]

/-- Along one-dimensional curves through a local graph, the normalized Jacobian multiplies
the normalized derivative of the source curve. -/
theorem hasOrderDerivativeAt_normalizedCurve
    {C : Set ((Fin 1 → RV0 O) × (Fin 1 → RV0 O))}
    {c e : Residue O → Fin 1 → RV0 O} {s d J : Residue O}
    (hc : c s 0 ≠ 0) (he : ContinuousAt e s)
    (hvalue : ∀ᶠ t in 𝓝 s, unsignedValue O (c t 0) = unsignedValue O (c s 0))
    (hC : ∀ᶠ t in 𝓝 s, (c t, e t) ∈ C)
    (hJ : HasNormalizedJacobian O C (c s) (e s) J)
    (hd : HasOrderDerivativeAt (fun t => rvResidue O (c t 0 / c s 0)) s d) :
    HasOrderDerivativeAt (fun t => rvResidue O (e t 0 / e s 0)) s (J * d) := by
  obtain ⟨φ, D, ⟨U, V, hU, hV, hsU, hsV, _, hgraph⟩, hD, hdet⟩ := hJ
  let f (t : Residue O) := rvResidue O (c t 0 / c s 0)
  let g (t : Residue O) := rvResidue O
    (φ (normalizedChart O (c s) (Function.update 1 0 t)) 0 / φ (c s) 0)
  have hf : HasOrderDerivAt f d s := hasOrderDerivAt_iff_hasOrderDerivativeAt.mpr hd
  have hfs : f s = 1 := by
    dsimp only [f]
    rw [div_self (G₀ := RV0 O) hc, ← residueRV_one O, rvResidue_residueRV]
  have hg : HasOrderDerivAt g J (f s) := by
    rw [hfs, ← hdet, Matrix.det_fin_one]
    exact hasOrderDerivAt_iff_hasOrderDerivativeAt.mpr (hD 0 0)
  have hchart : ∀ᶠ t in 𝓝 s, normalizedChart O (c s) (Function.update 1 0 (f t)) = c t := by
    filter_upwards [hvalue] with t ht
    funext i
    have : i = 0 := Subsingleton.elim _ _
    subst i
    rw [normalizedChart, Function.update_self]
    change c s 0 * residueRV O (rvResidue O (c t 0 / c s 0)) = c t 0
    rw [residueRV_rvResidue_of_mem_range O (div_mem_residueRV_of_equal_unsignedValue O ht),
      mul_comm (G := RV0 O), div_mul_cancel₀ (G₀ := RV0 O) _ hc]
  have hchartCont : ContinuousAt
      (fun t => normalizedChart O (c s) (Function.update 1 0 (f t))) s := by
    apply continuousAt_pi.mpr
    intro i
    have : i = 0 := Subsingleton.elim _ _
    subst i
    simp only [normalizedChart, Function.update_self]
    have hfcont : ContinuousAt f s := continuousAt_of_hasOrderDerivAt hf
    have hιcont : ContinuousAt (residueRV O) (f s) :=
      continuousAt_residueRV (by rw [hfs]; exact one_ne_zero)
    exact (continuous_rv_mul hc).continuousAt.comp (hιcont.comp hfcont)
  have hccont : ContinuousAt c s := ContinuousAt.congr hchartCont hchart
  have hpair : (c s, e s) ∈ C := hC.self_of_nhds
  have hbase : e s = φ (c s) := (hgraph _ hsU _ hsV).mp hpair
  refine hasOrderDerivativeAt_of_hasOrderDerivAt
    (hasOrderDerivAt_congr_nhds (hasOrderDerivAt_comp_order hf hg) ?_)
  filter_upwards [hchart, hccont (hU.mem_nhds hsU), he (hV.mem_nhds hsV), hC] with t ht htU htV htC
  have het : e t = φ (c t) := (hgraph _ htU _ htV).mp htC
  change g (f t) = rvResidue O (e t 0 / e s 0)
  simp only [g, ht, het, hbase]

omit [LinearOrder K] [IsStrictOrderedRing K] [Fact (IsOrderConvex O)] in
/-- For a single nonzero label, the Jacobian identity equates the two pulled-back forms. -/
theorem normalizedCurve_form_eq {u v : Fin 1 → RV0 O} {J d : Residue O} {ω σ : RV0 O}
    (hu : u 0 ≠ 0) (hform : ω = σ * rvJacobian O u v J) :
    ω * u 0 * residueRV O d = σ * v 0 * residueRV O (J * d) := by
  rw [hform, rvJacobian, Fin.prod_univ_one, Fin.prod_univ_one, residueRV_mul]
  calc
    σ * ((u 0)⁻¹ * v 0 * residueRV O J) * u 0 * residueRV O d =
        σ * v 0 * (residueRV O J * residueRV O d) * ((u 0)⁻¹ * u 0) := by
          simp only [mul_assoc (G := RV0 O), mul_comm (G := RV0 O), mul_left_comm (G := RV0 O)]
    _ = σ * v 0 * (residueRV O J * residueRV O d) := by
      rw [inv_mul_cancel₀ (G₀ := RV0 O) hu, mul_one (M := RV0 O)]

private theorem normalizedCurve_eq_div {c : Residue O → RV0 O} {y : Residue O → Residue O}
    {s : Residue O} {b : RV0 O} (hb : b ≠ 0)
    (hchart : ∀ᶠ t in 𝓝 s, b * residueRV O (y t) = c t) :
    ∀ᶠ t in 𝓝 s, y t / y s = rvResidue O (c t / c s) := by
  have hcs : b * residueRV O (y s) = c s := hchart.self_of_nhds
  filter_upwards [hchart] with t ht
  rw [← ht, ← hcs, mul_div_mul_left (G₀ := RV0 O) _ _ hb]
  rw [div_eq_mul_inv (G := RV0 O), ← residueRV_inv, ← residueRV_mul, rvResidue_residueRV,
    ← div_eq_mul_inv]

/-- A differentiable residue coordinate in a fixed nonzero value fibre gives continuity of
the curve and its normalized derivative. -/
theorem hasOrderDerivativeAt_residueCurve {c : Residue O → RV0 O} {y : Residue O → Residue O}
    {s d : Residue O} {b : RV0 O} (hb : b ≠ 0) (hy0 : y s ≠ 0)
    (hchart : ∀ᶠ t in 𝓝 s, b * residueRV O (y t) = c t)
    (hd : HasOrderDerivativeAt y s d) :
    ContinuousAt c s ∧ HasOrderDerivativeAt (fun t => rvResidue O (c t / c s)) s (d / y s) := by
  have hd' := hasOrderDerivAt_iff_hasOrderDerivativeAt.mpr hd
  constructor
  · refine ContinuousAt.congr ?_ hchart
    exact (continuous_rv_mul hb).continuousAt.comp
      ((continuousAt_residueRV hy0).comp (continuousAt_of_hasOrderDerivAt hd'))
  · have h := hasOrderDerivAt_div hd' (hasOrderDerivAt_const (y s) s) hy0
    have h' : HasOrderDerivAt (fun t => y t / y s) (d / y s) s := by
      convert h using 1
      field_simp
      ring
    exact hasOrderDerivativeAt_congr_nhds (hasOrderDerivativeAt_of_hasOrderDerivAt h')
      (normalizedCurve_eq_div hb hchart)

/-- The normalized derivative recovers the derivative of the residue coordinate. -/
theorem hasOrderDerivativeAt_of_residueCurve {c : Residue O → RV0 O}
    {y : Residue O → Residue O} {s d : Residue O} {b : RV0 O} (hb : b ≠ 0) (hy0 : y s ≠ 0)
    (hchart : ∀ᶠ t in 𝓝 s, b * residueRV O (y t) = c t)
    (hd : HasOrderDerivativeAt (fun t => rvResidue O (c t / c s)) s d) :
    HasOrderDerivativeAt y s (y s * d) := by
  have hdiv := hasOrderDerivativeAt_congr_nhds hd ((normalizedCurve_eq_div hb hchart).mono
    fun _ h => h.symm)
  refine hasOrderDerivativeAt_congr_nhds (hasOrderDerivativeAt_const_mul (y s) hdiv) ?_
  exact Filter.Eventually.of_forall fun t => mul_div_cancel₀ _ hy0

section ResidueGraphs

open GeneralizedEuler.Section4 GeneralizedEuler.Section5

set_option backward.isDefEq.respectTransparency false


variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]
  {J : Language} [J.Structure K] [J.Structure (Residue O)] {E : Type*}
  {P : E → RV0 O → RV0 O} {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}

local notation "M₀" => canonicalStructure (L := J) O hO.out P
local notation "𝔸" => (allParams (O := O) (J := J) (P := P))

local instance : LinearOrder (RV0 O) := rvLinearOrder O hO.out
local instance : OrderTopology (RV0 O) := ⟨rfl⟩
local instance : TopologicalSpace (Residue O) := Preorder.topology _
local instance : OrderTopology (Residue O) := ⟨rfl⟩

/-- The residue pullback of a definable RV set in scaled residue coordinates is definable. -/
theorem definable_scaled_residue_pullback
    (induced : HasInducedResidueDefinability O M₀) {I : Type} [Finite I]
    {D : Set (I → RV0 O)} (hD : isRVSet M₀ 𝔸 D) (c : I → RV0 O) :
    (univ : Set (Residue O)).Definable J
      {r : I → Residue O | (fun i => c i * residueRV O (r i)) ∈ D} := by
  let R := {r : I → Residue O | (fun i => c i * residueRV O (r i)) ∈ D}
  have hscaled := isRVSet_mul_preimage hD c (fun _ => mem_univ _)
  have hembed := (induced (univ : Set (I → Residue O))).mp Set.definable_univ
  apply (induced R).mpr
  convert hscaled.inter hembed using 1
  ext w
  simp only [mem_ofPred_eq, mem_inter_iff, embeddedResidueSet_eq_image, mem_image,
    mem_univ, true_and]
  constructor
  · rintro ⟨r, hr, he⟩
    exact ⟨by rw [← he]; exact hr, r, he⟩
  · rintro ⟨h, r, hr⟩
    exact ⟨r, by rw [← hr] at h; exact h, hr⟩

/-- For a curve given by its definable RV graph, the preimage of a definable set is definable
in the residue structure. -/
theorem residueCurve_preimage_definable
    (induced : HasInducedResidueDefinability O M₀) {n : ℕ} {a : Residue O}
    {g : Residue O → Fin n → RV0 O}
    (hg : isRVSet M₀ 𝔸
      {w : Fin 1 ⊕ Fin n → RV0 O | ∃ s > a, w (.inl 0) = residueRV O s ∧
        w ∘ Sum.inr = g s})
    {D : Set (Fin n → RV0 O)} (hD : isRVSet M₀ 𝔸 D) :
    (univ : Set (Residue O)).Definable₁ J {s | a < s ∧ g s ∈ D} := by
  have hp := isRVSet_project (isRVSet_inter hg (isRVSet_precomp Sum.inr hD))
  have h := definable_scaled_residue_pullback induced hp (fun _ => 1)
  unfold Set.Definable₁
  convert h using 2
  ext r
  simp only [mem_ofPred_eq, mem_inter_iff, Sum.elim_inl, Sum.elim_comp_inr]
  constructor
  · rintro ⟨ha, hd⟩
    exact ⟨_, ⟨r 0, ha, by exact one_mul (residueRV O (r 0)), rfl⟩, hd⟩
  · rintro ⟨v, ⟨s, ha, hs, rfl⟩, hv⟩
    have he := residueRV_injective O ((one_mul _).symm.trans hs)
    rw [he]
    exact ⟨ha, hv⟩

variable (O) in
omit [J.Structure K] in
/-- A definable subset of an o-minimal field with empty interior is finite. -/
private theorem residueFinite_of_empty_interior
    (hom : IsOMinimal (K := Residue O) J) {D : Set (Residue O)}
    (hD : (univ : Set (Residue O)).Definable₁ J D) (hI : interior D = ∅) : D.Finite := by
  classical
  obtain ⟨C, hC, rfl⟩ := hom D hD
  refine C.finite_toSet.biUnion fun B hB => ?_
  have h := interior_mono (fun _ hx => mem_iUnion.mpr ⟨B, mem_iUnion.mpr ⟨hB, hx⟩⟩ :
    B ⊆ ⋃ c ∈ C, c)
  rw [hI] at h
  have he : interior B = ∅ := eq_empty_of_subset_empty h
  rcases hC B hB with rfl | ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨b, c, rfl⟩
  · simp at he
  · exact finite_singleton b
  · rw [isOpen_Iio.interior_eq] at he
    exact he ▸ finite_empty
  · rw [isOpen_Ioi.interior_eq] at he
    exact he ▸ finite_empty
  · rw [isOpen_Ioo.interior_eq] at he
    exact he ▸ finite_empty

/-- A definable RV set of dimension zero with finitely many unsigned values in every
coordinate is finite. -/
theorem finite_of_rvDimLT_one
    (induced : HasInducedResidueDefinability O M₀) (hom : IsOMinimal (K := Residue O) J)
    {n : ℕ} {D : Set (Fin n → RV0 O)} (hD : isRVSet M₀ S D)
    (hdim : RVDimLT O D 1)
    (hvalues : ∀ i, ((fun x => unsignedValue O (x i)) '' D).Finite) : D.Finite := by
  classical
  let A (i : Fin n) := (fun x : Fin n → RV0 O => x i) '' D
  suffices hf : ∀ i, (A i).Finite by
    exact (Set.Finite.pi hf).subset fun x hx i _ => ⟨x, hx, rfl⟩
  intro i
  let e : Fin 1 ↪ Fin n := ⟨fun _ => i, fun _ _ _ => Subsingleton.elim ..⟩
  have hAi : interior (A i) = ∅ := by
    apply Set.not_nonempty_iff_eq_empty.mp
    intro hne
    have hproj : HasInteriorProjection (k := 1) D := by
      obtain ⟨t, ht⟩ := hne
      refine ⟨e, fun _ => t, interior_maximal ?_ (isOpen_interior.preimage
        (continuous_apply (0 : Fin 1))) ht⟩
      intro v hv
      obtain ⟨x, hx, he⟩ := interior_subset hv
      exact ⟨x, hx, funext fun j => he.trans (congrArg v (Subsingleton.elim 0 j))⟩
    obtain ⟨_, ht⟩ := hne
    obtain ⟨x, hx, _⟩ := interior_subset ht
    have hl := le_projectionDimension hproj
    unfold RVDimLT at hdim
    rw [projectionDimensionWithBot, dimensionWithBot_of_nonempty ⟨x, hx⟩] at hdim
    exact (not_lt_of_ge (WithBot.coe_le_coe.mpr hl)) hdim
  have hAdef : isRVSet M₀ 𝔸 {w : Fin 1 → RV0 O | w 0 ∈ A i} := by
    have h := isRVSet_project (isRVSet_inter (isRVSet_precomp Sum.inr (isRVSet_all hD))
      (isRVSet_eq (S := 𝔸) (Sum.inl 0 : Fin 1 ⊕ Fin n) (.inr i)))
    convert h using 1
    ext w
    simp only [mem_ofPred_eq, mem_inter_iff, Sum.elim_comp_inr, Sum.elim_inl, Sum.elim_inr, A,
      mem_image]
    exact exists_congr (fun x => and_congr_right (fun _ => eq_comm))
  have hfib (γ : O.ValueGroup) (hγ : γ ∈ unsignedValue O '' A i) :
      ((A i) ∩ unsignedValue O ⁻¹' {γ}).Finite := by
    by_cases hγ0 : γ = 0
    · apply (finite_singleton (0 : RV0 O)).subset
      intro v hv
      rw [mem_singleton_iff]
      by_contra h
      exact unsignedValue_ne_zero O h (hv.2.trans hγ0)
    obtain ⟨v, -, hv⟩ := hγ
    obtain ⟨x, rfl⟩ := rv_surjective O v
    let c := rv O |x|
    have hc : 0 < c := by
      refine (zero_lt_rv_iff O hO.out).mpr (abs_pos.mpr fun h => hγ0 ?_)
      exact hv.symm.trans (by rw [h, map_zero, map_zero])
    have hcv : unsignedValue O c = γ := by
      simpa only [c, unsignedValue_rv, valuation_abs] using hv
    let R : Set (Residue O) := {r | c * residueRV O r ∈ A i ∧
      unsignedValue O (c * residueRV O r) = γ}
    have defR : (univ : Set (Residue O)).Definable₁ J R := by
      have hE := isRVSet_inter hAdef
        (isRVSet_unsignedValue_eq_param (J := J) (P := P) (0 : Fin 1) c)
      have h := definable_scaled_residue_pullback induced hE (fun _ => c)
      simpa only [Set.Definable₁, R, mem_ofPred_eq, mem_inter_iff, hcv] using h
    have hint : interior R = ∅ := by
      apply Set.not_nonempty_iff_eq_empty.mp
      rintro ⟨r, hr⟩
      have hr0 : r ≠ 0 := by
        intro h
        have hv := (interior_subset hr).2
        rw [h, residueRV_zero, show c * (0 : RV0 O) = 0 from mul_zero c, map_zero] at hv
        exact hγ0 hv.symm
      obtain ⟨b, hb⟩ := exists_nonzeroSignRegion_of_ne_zero hr0
      let f := fun z : nonzeroSignRegion b => c * residueRV O z.val
      have hf : IsOpenEmbedding f :=
        (positive_scale_isOpenEmbedding O c hc).comp (residueRV_signed_isOpenEmbedding O b)
      have hsub : f '' (Subtype.val ⁻¹' interior R) ⊆ A i := by
        rintro _ ⟨z, hz, rfl⟩
        exact (interior_subset hz).1
      have hopen : IsOpen (f '' (Subtype.val ⁻¹' interior R)) :=
        hf.isOpenMap _ (isOpen_interior.preimage continuous_subtype_val)
      have hh : f ⟨r, hb⟩ ∈ interior (A i) :=
        interior_maximal hsub hopen ⟨⟨r, hb⟩, hr, rfl⟩
      rw [hAi] at hh
      exact hh
    have hRfin := residueFinite_of_empty_interior O hom defR hint
    refine (hRfin.image fun r => c * residueRV O r).subset ?_
    intro z hz
    obtain ⟨r, hr⟩ := div_mem_residueRV_of_equal_unsignedValue O (hz.2.trans hcv.symm)
    have he : c * residueRV O r = z := by
      rw [hr, mul_div_cancel₀ (a := z) (b := c) hc.ne']
    exact ⟨r, ⟨he ▸ hz.1, he ▸ hz.2⟩, he⟩
  have hFin : (unsignedValue O '' A i).Finite := by
    change (unsignedValue O '' ((fun x : Fin n → RV0 O => x i) '' D)).Finite
    rw [image_image]
    exact hvalues i
  apply (hFin.biUnion hfib).subset
  intro t ht
  exact mem_iUnion.mpr ⟨unsignedValue O t, mem_iUnion.mpr ⟨⟨t, ht, rfl⟩, ht, rfl⟩⟩

/-- A residue curve in one nonzero value fibre has a definable residue coordinate on its tail. -/
theorem residueCurve_scaled_coordinate
    (induced : HasInducedResidueDefinability O M₀)
    {F : OrderedFieldTerms J} (hF : InterpretsOrderedFieldTerms (A := Residue O) F)
    {a b : Residue O} (hab : a ≤ b) {g : Residue O → RV0 O}
    (hg : isRVSet M₀ 𝔸
      {w : Fin 1 ⊕ Fin 1 → RV0 O | ∃ s > a, w (.inl 0) = residueRV O s ∧
        w ∘ Sum.inr = fun _ => g s})
    {t : RV0 O} (ht : t ≠ 0)
    (hvalue : ∀ s > b, unsignedValue O (g s) = unsignedValue O t) :
    ∃ y : Residue O → Residue O, (univ : Set (Residue O)).Definable₂ J (fieldGraph (Ioi b) y) ∧
      ∀ s > b, g s = t * residueRV O (y s) := by
  let y : Residue O → Residue O := fun s => rvResidue O (g s / t)
  have hy (s : Residue O) (hs : b < s) : t * residueRV O (y s) = g s := by
    unfold y
    rw [residueRV_rvResidue_of_mem_range O (div_mem_residueRV_of_equal_unsignedValue O (hvalue s hs))]
    exact mul_div_cancel₀ (G₀ := RV0 O) _ ht
  refine ⟨y, ?_, fun s hs => (hy s hs).symm⟩
  let scale : Fin 1 ⊕ Fin 1 → RV0 O := Sum.elim (fun _ => 1) (fun _ => t)
  let coord : Fin 1 ⊕ Fin 1 → Fin 2 := Sum.elim (fun _ => 0) (fun _ => 1)
  have htdef : (univ : Set (Residue O)).Definable J {v : Fin 2 → Residue O | b < v 0} :=
    definable_lt_of_definableFunctions F hF (J.definableFun_const _ (mem_univ b)) (DefinableFun.proj J)
  have h := htdef.inter ((definable_scaled_residue_pullback induced hg scale).preimage_comp coord)
  unfold Set.Definable₂
  convert h using 2
  ext r
  simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, fieldGraph, mem_Ioi, scale, coord,
    Sum.elim_inl, Function.comp_apply]
  constructor
  · rintro ⟨hb, he⟩
    refine ⟨hb, r 0, hab.trans_lt hb, one_mul (residueRV O (r 0)), ?_⟩
    funext i
    change t * residueRV O (r 1) = g (r 0)
    rw [he, hy _ hb]
  · rintro ⟨hb, s, -, he, hg'⟩
    have hs : r 0 = s := residueRV_injective O ((one_mul _).symm.trans he)
    have hh : t * residueRV O (r 1) = t * residueRV O (y (r 0)) := by
      rw [hy _ hb]
      exact (congrFun hg' 0).trans (congrArg g hs.symm)
    have hh' := congrArg (fun v : RV0 O => v / t) hh
    simp only [rv_mul_div_cancel_left O ht] at hh'
    exact ⟨hb, residueRV_injective O hh'⟩

/-- A definable residue curve with finitely many unsigned values and nonzero labels has
a differentiable coordinate in one fixed value fibre on a smaller tail. -/
theorem residueCurve_eventually_chart
    (induced : HasInducedResidueDefinability O M₀) (hom : IsOMinimal (K := Residue O) J)
    {F : OrderedFieldTerms J} (hF : InterpretsOrderedFieldTerms (A := Residue O) F)
    (pure : HasPureUnaryCalculus (K := Residue O) J)
    {a : Residue O} {g : Residue O → RV0 O}
    (hg : isRVSet M₀ 𝔸
      {w : Fin 1 ⊕ Fin 1 → RV0 O | ∃ s > a, w (.inl 0) = residueRV O s ∧
        w ∘ Sum.inr = fun _ => g s})
    (hvalues : ((unsignedValue O ∘ g) '' Ioi a).Finite) (hnz : ∀ s > a, g s ≠ 0) :
    ∃ b ≥ a, ∃ t : RV0 O, t ≠ 0 ∧ ∃ y : Residue O → Residue O,
      (∀ s > b, t * residueRV O (y s) = g s) ∧
      ∀ s > b, y s ≠ 0 ∧ ∃ d, HasOrderDerivativeAt y s d := by
  classical
  let V := (unsignedValue O ∘ g) '' Ioi a
  let _ : Finite V := hvalues
  let D (v : V) : Set (Residue O) := {s | a < s ∧ unsignedValue O (g s) = v.val}
  have hdef (v : V) : (univ : Set (Residue O)).Definable₁ J (D v) := by
    obtain ⟨s, -, hs⟩ := v.property
    have h := residueCurve_preimage_definable induced hg
      (isRVSet_unsignedValue_eq_param (J := J) (P := P) (0 : Fin 1) (g s))
    simpa only [D, ← hs, Function.comp_apply, mem_ofPred_eq] using h
  have htail : ∃ v : V, ∃ b, Ioi b ⊆ D v := by
    by_contra h
    have hmiss (v : V) : ∃ b, Ioi b ⊆ (D v)ᶜ := by
      rcases definable_tail_dichotomy hom (hdef v) with hv | hv
      · exact (h ⟨v, hv⟩).elim
      · exact hv
    choose b hb using hmiss
    obtain ⟨B, hB⟩ := (finite_range b).bddAbove
    let s := max a B + 1
    have hsa : a < s := (le_max_left a B).trans_lt (lt_add_one _)
    have hsb : B < s := (le_max_right a B).trans_lt (lt_add_one _)
    let v : V := ⟨unsignedValue O (g s), ⟨s, hsa, rfl⟩⟩
    exact hb v ((hB (mem_range_self v)).trans_lt hsb) ⟨hsa, rfl⟩
  obtain ⟨v, b, hb⟩ := htail
  obtain ⟨s, hs, hv⟩ := v.property
  let B := max a b
  have ht := hnz s hs
  have hval (q : Residue O) (hq : B < q) : unsignedValue O (g q) = unsignedValue O (g s) :=
    (hb ((le_max_right a b).trans_lt hq)).2.trans hv.symm
  obtain ⟨y, hy, hchart⟩ :=
    residueCurve_scaled_coordinate induced hF (le_max_left a b) hg ht hval
  let z (r : Residue O) := if B < r then y r else 0
  have hz : (univ : Set (Residue O)).DefinableFun J (fun w : Fin 1 → Residue O => z (w 0)) :=
    definable_zero_extension_of_tail hF hy
  obtain ⟨p, hp⟩ := (pure z hz).1.bddAbove
  refine ⟨max B p, (le_max_left a b).trans (le_max_left B p), g s, ht, z, ?_, ?_⟩
  · intro q hq
    have hq' : B < q := (le_max_left B p).trans_lt hq
    simpa [z, hq'] using (hchart q hq').symm
  · intro q hq
    have hq' : B < q := (le_max_left B p).trans_lt hq
    refine ⟨?_, ?_⟩
    · intro he
      have he' := hchart q hq'
      have hzq : y q = 0 := by simpa [z, hq'] using he
      rw [hzq, residueRV_zero, show g s * (0 : RV0 O) = 0 from mul_zero (g s)] at he'
      exact hnz q ((le_max_left a b).trans_lt hq') he'
    · by_contra hd
      exact ((le_max_right B p).trans_lt hq).not_ge (hp hd)

end ResidueGraphs

end IntegrationTCVF.Section3
