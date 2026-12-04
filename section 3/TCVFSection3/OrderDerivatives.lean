module

public import TCVFSection2.AdjustC1Derived
public import Mathlib.Topology.Algebra.Order.Field

/-!
# Derivatives of rational functions in an ordered field

The Jacobians of the maps written down in this section are computed from the derivatives of
rational functions in the residue field, an ordered field with its order topology. Section 2
provides the derivative `HasOrderDerivAt` (convergence of the difference quotients in the order
topology) and its agreement with the first paper's derivative `HasOrderDerivativeAt`
(`hasOrderDerivAt_iff_hasOrderDerivativeAt`). This module proves the rules for constants,
the identity, sums, products and inverses.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open IntegrationTCVF.Section2 Filter Topology

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [TopologicalSpace R]
  [OrderTopology R]

omit [LinearOrder R] [IsStrictOrderedRing R] [OrderTopology R] in
theorem hasOrderDerivAt_const (c x : R) : HasOrderDerivAt (fun _ : R => c) 0 x := by
  refine tendsto_nhds_of_eventually_eq ?_
  filter_upwards [self_mem_nhdsWithin] with h _
  simp

omit [LinearOrder R] [IsStrictOrderedRing R] [OrderTopology R] in
theorem hasOrderDerivAt_id' (x : R) : HasOrderDerivAt (fun y : R => y) 1 x := by
  refine tendsto_nhds_of_eventually_eq ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh' : h ≠ 0 := hh
  field_simp
  ring

/-- A function with a derivative at `x` is continuous at `x` along the punctured neighbourhood. -/
theorem tendsto_value_of_hasOrderDerivAt {f : R → R} {d x : R} (hf : HasOrderDerivAt f d x) :
    Tendsto (fun h => f (x + h)) (𝓝[≠] 0) (𝓝 (f x)) := by
  have hmul : Tendsto (fun h => (f (x + h) - f x) / h * h + f x) (𝓝[≠] 0) (𝓝 (d * 0 + f x)) :=
    (hf.mul (tendsto_id.mono_left nhdsWithin_le_nhds)).add tendsto_const_nhds
  rw [mul_zero, zero_add] at hmul
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh' : h ≠ 0 := hh
  field_simp
  ring

theorem hasOrderDerivAt_add {f g : R → R} {d e x : R} (hf : HasOrderDerivAt f d x)
    (hg : HasOrderDerivAt g e x) : HasOrderDerivAt (fun y => f y + g y) (d + e) x := by
  refine (Tendsto.add hf hg).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh' : h ≠ 0 := hh
  field_simp
  ring

theorem hasOrderDerivAt_mul {f g : R → R} {d e x : R} (hf : HasOrderDerivAt f d x)
    (hg : HasOrderDerivAt g e x) :
    HasOrderDerivAt (fun y => f y * g y) (d * g x + f x * e) x := by
  have h := (Tendsto.mul hf (tendsto_const_nhds (x := g x))).add
    ((tendsto_value_of_hasOrderDerivAt hf).mul hg)
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh' : h ≠ 0 := hh
  field_simp
  ring

theorem hasOrderDerivAt_const_mul {f : R → R} {d x : R} (c : R) (hf : HasOrderDerivAt f d x) :
    HasOrderDerivAt (fun y => c * f y) (c * d) x := by
  have := hasOrderDerivAt_mul (hasOrderDerivAt_const c x) hf
  convert this using 1
  ring

theorem hasOrderDerivAt_inv {f : R → R} {d x : R} (hf : HasOrderDerivAt f d x) (hx : f x ≠ 0) :
    HasOrderDerivAt (fun y => (f y)⁻¹) (-d / (f x) ^ 2) x := by
  have hv := tendsto_value_of_hasOrderDerivAt hf
  have hinv : Tendsto (fun h => (f (x + h))⁻¹) (𝓝[≠] 0) (𝓝 (f x)⁻¹) := hv.inv₀ hx
  have h := ((Tendsto.neg hf).mul hinv).mul (tendsto_const_nhds (x := (f x)⁻¹))
  have heq : -d * (f x)⁻¹ * (f x)⁻¹ = -d / f x ^ 2 := by field_simp
  rw [heq] at h
  refine h.congr' ?_
  have hne : ∀ᶠ h in 𝓝[≠] (0 : R), f (x + h) ≠ 0 := hv.eventually_ne hx
  filter_upwards [self_mem_nhdsWithin, hne] with h hh hfh
  have hh' : h ≠ 0 := hh
  field_simp
  ring

theorem hasOrderDerivAt_div {f g : R → R} {d e x : R} (hf : HasOrderDerivAt f d x)
    (hg : HasOrderDerivAt g e x) (hx : g x ≠ 0) :
    HasOrderDerivAt (fun y => f y / g y) ((d * g x - f x * e) / (g x) ^ 2) x := by
  have := hasOrderDerivAt_mul hf (hasOrderDerivAt_inv hg hx)
  convert this using 1
  · funext y
    rw [div_eq_mul_inv]
  · field_simp
    ring

/-- The first paper's derivative of a function with a derivative in the order topology. -/
theorem hasOrderDerivativeAt_of_hasOrderDerivAt {f : R → R} {d x : R} (hf : HasOrderDerivAt f d x) :
    GeneralizedEuler.Section2.HasOrderDerivativeAt f x d :=
  hasOrderDerivAt_iff_hasOrderDerivativeAt.mp hf

/-- Changing the function away from a neighbourhood of the point does not change the
derivative. -/
theorem hasOrderDerivAt_congr_nhds {f g : R → R} {d x : R} (hf : HasOrderDerivAt f d x)
    (hfg : ∀ᶠ y in 𝓝 x, f y = g y) : HasOrderDerivAt g d x :=
  HasOrderDerivAt.congr_of_eventuallyEq hf hfg

end IntegrationTCVF.Section3
