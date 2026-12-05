module

public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.Order.Setoid.Basic

/-! Finite sums of representatives for the proper function semimodules. -/

public section
noncomputable section

namespace IntegrationTCVF.Section5

abbrev FiniteRepresentativeQuotient {X M : Type*} [AddCommMonoid M] (cls : X → M) :=
  Quotient (Setoid.ker fun U : Multiset X => (U.map cls).sum)

namespace FiniteRepresentativeQuotient

variable {X M : Type*} [AddCommMonoid M] (cls : X → M)

@[expose] def mk (U : Multiset X) : FiniteRepresentativeQuotient cls := Quotient.mk _ U

@[expose] def toSum : FiniteRepresentativeQuotient cls → M :=
  Quotient.lift (fun U => (U.map cls).sum) fun _ _ h => h

@[simp] theorem toSum_mk (U : Multiset X) : toSum cls (mk cls U) = (U.map cls).sum := rfl

theorem toSum_injective : Function.Injective (toSum cls) :=
  fun U V => Quotient.inductionOn₂ U V fun _ _ h => Quotient.sound h

variable (hsurj : Function.Surjective (fun U : Multiset X => (U.map cls).sum))

@[expose] def equiv : FiniteRepresentativeQuotient cls ≃ M :=
  Equiv.ofBijective (toSum cls) ⟨toSum_injective cls, fun m => by
    obtain ⟨U, hU⟩ := hsurj m
    exact ⟨mk cls U, hU⟩⟩

@[expose, instance_reducible] def addCommMonoid : AddCommMonoid (FiniteRepresentativeQuotient cls) :=
  (equiv cls hsurj).addCommMonoid

@[expose] def addEquiv :
    letI _addition := addCommMonoid cls hsurj
    FiniteRepresentativeQuotient cls ≃+ M :=
  letI _addition := addCommMonoid cls hsurj
  { equiv cls hsurj with
    map_add' := fun _ _ => (equiv cls hsurj).apply_symm_apply _ }

variable {R : Type*} [Semiring R] [Module R M]

@[expose, instance_reducible] def module :
    letI _addition := addCommMonoid cls hsurj
    Module R (FiniteRepresentativeQuotient cls) :=
  letI _addition := addCommMonoid cls hsurj
  (addEquiv cls hsurj).module R

@[expose] def linearEquiv :
    letI _addition := addCommMonoid cls hsurj
    letI _scalars := module (R := R) cls hsurj
    FiniteRepresentativeQuotient cls ≃ₗ[R] M :=
  letI _addition := addCommMonoid cls hsurj
  (addEquiv cls hsurj).linearEquiv R

@[simp] theorem linearEquiv_mk (U : Multiset X) :
    linearEquiv (R := R) cls hsurj (mk cls U) = (U.map cls).sum := rfl

end FiniteRepresentativeQuotient

end IntegrationTCVF.Section5
