module

public import TCVFSection3.EssentialBijections
public import TCVFSection3.StrictPartials

/-!
# Remark 3.5 · Regular points of essential bijections

The Jacobian of Definition 3.4 only asks for partial derivatives of the `VF`-part of an essential
bijection `H` at a fixed `RV`-part. To compose morphisms and to invert them, `H` is used at its
*regular points* (`EssentialBijection.IsRegularAt`): near `x = (a, t)` the map `H(·, t)` is
defined with constant `RV`-part, and its `VF`-part (`EssentialBijection.vfPart`) has strict partial
derivatives at `a` (`HasStrictPartialsAt`). `VFRegularity S` says that every essential bijection
is regular outside a definable set of `VF`-dimension less than `k`.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5 FirstOrder Set

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]

attribute [local instance] Preorder.topology

section General

variable {L : Language} {E : Type*} {M : SortedStructure L E (CanonicalSort O)}
  {S : SortedSubstructure M} {k r r' : ℕ}
  {A : Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r)))}
  {B : Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r')))}

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
@[simp]
theorem mixedPoint_vf {r : ℕ} (a : Fin k → K) (t : Fin r → RV0 O) : mixedPoint a t .vf = a := rfl

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
@[simp]
theorem mixedPoint_rv {r : ℕ} (a : Fin k → K) (t : Fin r → RV0 O) : mixedPoint a t .rv = t := rfl

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- A point of `VF^k × RV^r` is the point with its own `VF`- and `RV`-parts. -/
theorem mixedPoint_eta {r : ℕ} (x : SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r))) :
    mixedPoint (x .vf) (x .rv) = x := by
  funext s
  cases s <;> rfl

/-- The `VF`-part of `H` at the `RV`-coordinates `t`, extended by `0` off the domain. -/
@[expose]
def EssentialBijection.vfPart (H : EssentialBijection (M := M) (S := S) k A B)
    (t : Fin r → RV0 O) : (Fin k → K) → Fin k → K :=
  open Classical in
  fun a => if h : mixedPoint a t ∈ H.domain then (H.equiv ⟨_, h⟩).val .vf else 0

omit [IsStrictOrderedRing K] hO in
theorem EssentialBijection.vfPart_of_mem (H : EssentialBijection (M := M) (S := S) k A B)
    {t : Fin r → RV0 O} {a : Fin k → K} (h : mixedPoint a t ∈ H.domain) :
    H.vfPart t a = (H.equiv ⟨_, h⟩).val .vf := by
  classical
  simp only [EssentialBijection.vfPart]
  exact dite_eq_left h

/-- **`H` is regular at `x = (a, t)`**: near `a`, `H(·, t)` is defined with the `RV`-part of
`H(x)`, and the `VF`-part of `H` at `t` has strict partial derivatives at `a`. -/
@[expose]
def EssentialBijection.IsRegularAt (H : EssentialBijection (M := M) (S := S) k A B)
    (x : H.domain) : Prop :=
  (∃ U : Set (Fin k → K), IsOpen U ∧ x.val .vf ∈ U ∧ ∀ a ∈ U,
    ∃ h : mixedPoint a (x.val .rv) ∈ H.domain, (H.equiv ⟨_, h⟩).val .rv = (H.equiv x).val .rv) ∧
  ∃ D : Matrix (Fin k) (Fin k) K, HasStrictPartialsAt (H.vfPart (x.val .rv)) (x.val .vf) D

end General

section Canonical

variable {J : Language} [J.Structure K] [J.Structure (Residue O)] {E : Type*}
  {P : E → RV0 O → RV0 O}

local notation "M₀" => canonicalStructure (L := J) O hO.out P

/-- **Generic regularity of essential bijections**: every essential bijection between sets of
`VF`-dimension at most `k` is regular outside a definable set of `VF`-dimension less than `k`. -/
@[expose]
def VFRegularity (S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)) : Prop :=
  ∀ {k r r' : ℕ} {A : Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r)))}
    {B : Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r')))}
    (H : EssentialBijection (M := M₀) (S := S) k A B),
    ∃ N : Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r))),
      SortedDefinableOver M₀ S.carrier N ∧ VFDimLT N k ∧ ∀ x : H.domain, x.val ∉ N → H.IsRegularAt x

end Canonical

end IntegrationTCVF.Section3
