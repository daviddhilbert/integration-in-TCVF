module

public import TCVFSection3.LevelSemigroups

/-!
# Equal classes and isomorphic objects

In the Grothendieck semigroup `K₊ C[k]` of a presentation (`GradedScissors.LevelPlus`), two
objects have the same class exactly when they are isomorphic, provided the category has binary
disjoint sums and an empty object compatible with isomorphisms and cuts, and isomorphism is an
equivalence relation (`SumData`, `lpcls_eq_iff`). Section 5 uses
this to turn equalities of classes (Lemmas 5.4, 5.6, 5.15, Proposition 5.25) into morphisms.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section5

open IntegrationTCVF.Section3 IntegrationTCVF.Section3.GradedScissors

universe u

variable {C : GradedScissors.{u}} {k : ℕ}

/-- Binary disjoint sums and an empty object in degree `k`, compatible with isomorphisms, cuts
and empty objects, with isomorphism an equivalence relation. -/
structure SumData (C : GradedScissors.{u}) (k : ℕ) where
  sum : C.Obj k → C.Obj k → C.Obj k
  empty : C.Obj k
  iso_refl : ∀ U : C.Obj k, C.Iso U U
  iso_symm : ∀ {U V : C.Obj k}, C.Iso U V → C.Iso V U
  iso_trans : ∀ {U V W : C.Obj k}, C.Iso U V → C.Iso V W → C.Iso U W
  iso_sum : ∀ {U U' V V' : C.Obj k}, C.Iso U U' → C.Iso V V' → C.Iso (sum U V) (sum U' V')
  sum_comm : ∀ U V : C.Obj k, C.Iso (sum U V) (sum V U)
  sum_assoc : ∀ U V W : C.Obj k, C.Iso (sum (sum U V) W) (sum U (sum V W))
  sum_empty : ∀ U : C.Obj k, C.Iso (sum U empty) U
  iso_empty : ∀ {U : C.Obj k}, C.IsEmpty U → C.Iso U empty
  iso_cut : ∀ {U V W : C.Obj k}, C.IsCut U V W → C.Iso U (sum V W)

/-- **Equal classes are isomorphic objects.** -/
theorem lpcls_eq_iff (D : SumData C k) {U V : C.Obj k} :
    C.lpcls U = C.lpcls V ↔ C.Iso U V := by
  let s : Setoid (C.Obj k) := ⟨C.Iso, ⟨D.iso_refl, D.iso_symm, D.iso_trans⟩⟩
  let cls := Quotient.mk s
  let add : Quotient s → Quotient s → Quotient s :=
    Quotient.map₂ D.sum fun {_ _} h₁ {_ _} h₂ => D.iso_sum h₁ h₂
  let : AddCommMonoid (Quotient s) := {
    zero := cls D.empty
    add := add
    zero_add := Quotient.ind fun X =>
      Quotient.sound (D.iso_trans (D.sum_comm D.empty X) (D.sum_empty X))
    add_zero := Quotient.ind fun X => Quotient.sound (D.sum_empty X)
    add_assoc a b c := Quotient.inductionOn₃ a b c fun X Y Z =>
      Quotient.sound (D.sum_assoc X Y Z)
    add_comm a b := Quotient.inductionOn₂ a b fun X Y => Quotient.sound (D.sum_comm X Y)
    nsmul := @nsmulRec _ ⟨cls D.empty⟩ ⟨add⟩ }
  have hiso (X Y : C.Obj k) (h : C.Iso X Y) : cls X = cls Y := Quotient.sound h
  have hcut (X Y Z : C.Obj k) (h : C.IsCut X Y Z) : cls X = cls Y + cls Z :=
    Quotient.sound (D.iso_cut h)
  have hempty (X : C.Obj k) (h : C.IsEmpty X) : cls X = 0 := Quotient.sound (D.iso_empty h)
  refine ⟨fun h => ?_, lpcls_eq_of_iso⟩
  have heq := congrArg (LevelPlus.lift cls hiso hcut hempty) h
  rw [LevelPlus.lift_lpcls, LevelPlus.lift_lpcls] at heq
  exact Quotient.exact heq

end IntegrationTCVF.Section5
