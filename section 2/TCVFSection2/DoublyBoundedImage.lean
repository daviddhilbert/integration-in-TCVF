module

public import TCVFSection2.Bounded
public import Mathlib.Algebra.Order.Module.Basic

/-!
# Lemma 2.31 · Doubly bounded sets of values

Lemma 2.31 preserves double boundedness under definable maps from an `RV` set into `RV`
or the signed value group. The signed conclusion concerns the double boundedness of the
absolute values of the image (Terminology 2.30). `TCVFSection2.DoublyBoundedImageDerived`
proves the result in a canonical model.

The proof bounds values written additively, in the unsigned value group `V`, an ordered vector
space over the field of exponents `E` (for a canonical model, `Additive O.ValueGroupˣ`; the first
paper proves the ordered module structure in `unsignedValueModule_isStrictOrderedModule`). A set of
values is bounded in absolute value (`IsAbsBounded`) exactly when it is doubly bounded in the sense
of Terminology 2.30 (`isAbsBounded_iff_isDoublyValueBounded`).
-/

public section

noncomputable section

namespace IntegrationTCVF.Section2

open Set

section Abstract

variable {V : Type*} [AddCommGroup V] [LinearOrder V] [IsOrderedAddMonoid V]

/-- A set of values is doubly bounded if its absolute values are bounded. -/
@[expose]
def IsAbsBounded (S : Set V) : Prop :=
  ∃ g : V, ∀ x ∈ S, |x| ≤ g

end Abstract

section Bridge

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

/-- For the unsigned value group written additively, bounded absolute values are double
boundedness in the sense of Terminology 2.30. -/
theorem isAbsBounded_iff_isDoublyValueBounded (S : Set (Additive Γ₀ˣ)) :
    IsAbsBounded S ↔
      IsDoublyValueBounded ((fun x (_ : Unit) => ((Additive.toMul x : Γ₀ˣ) : Γ₀)) '' S) := by
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨((Additive.toMul g)⁻¹ : Γ₀ˣ), Units.ne_zero _, ?_⟩
    rintro _ ⟨x, hx, rfl⟩ -
    obtain ⟨h1, h2⟩ := abs_le.mp (hg x hx)
    have h1' : (Additive.toMul g)⁻¹ ≤ Additive.toMul x := by
      rwa [← Additive.toMul_le, toMul_neg] at h1
    have h2' : Additive.toMul x ≤ Additive.toMul g := Additive.toMul_le.mpr h2
    refine ⟨Units.val_le_val.mpr h1', ?_⟩
    rw [← Units.val_inv_eq_inv_val, inv_inv]
    exact Units.val_le_val.mpr h2'
  · rintro ⟨γ, hγ, hγS⟩
    let u : Γ₀ˣ := Units.mk0 γ hγ
    refine ⟨Additive.ofMul u⁻¹, fun x hx => abs_le.mpr ⟨?_, ?_⟩⟩
    · obtain ⟨h1, -⟩ := hγS _ ⟨x, hx, rfl⟩ ()
      rw [← Additive.toMul_le, toMul_neg, toMul_ofMul, inv_inv, ← Units.val_le_val]
      exact h1
    · obtain ⟨-, h2⟩ := hγS _ ⟨x, hx, rfl⟩ ()
      rw [← Additive.toMul_le, toMul_ofMul, ← Units.val_le_val, Units.val_inv_eq_inv_val]
      exact h2

end Bridge

end IntegrationTCVF.Section2
