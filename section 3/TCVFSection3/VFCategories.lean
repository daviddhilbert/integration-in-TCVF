module

public import TCVFSection3.Jacobians
public import Section5.FieldScissors
public import Section5.DefinableRelations

/-!
# Definitions 3.1–3.4 and Remark 3.5 · The `VF`-categories with volume forms

`RV`-fiber dimension (Definition 3.1) and its invariance (Lemma 3.2) come from the first paper:
`mixedRVFiberDimension`, with Lemma 3.2 recorded in `TCVFSection3.Cited`. The objects of `VF[k]`
(Definition 3.3) are the first paper's `FieldObject`s (definable, `VF`-dimension `≤ k`, finite
`RV`-fibers), with definable bijections as morphisms.

Definition 3.4 attaches a definable volume form to such an object, with values in `RV` for
`μVF[k]` (`MuVFObject`) and in `Γ` for `μΓVF[k]` (`MuGammaVFObject`); the `VF`-coordinates of the
carrier lie in `VF^k`. Morphisms (`MuVFObject.Hom`, `MuGammaVFObject.Hom`) are definable
essential bijections (`EssentialBijection`: bijections off sets of `VF`-dimension `< k`, see
`VFDimLT`) that transport the volume form up to the Jacobian, generically: the form at `x` equals
the form at `F x` times `rv(jcb_VF F(x))`, respectively times its signed valuation
(`signedValuation`, that is `vrv ∘ rv`).

`jcb_VF F` at `(a, t)` is the Jacobian in `a` of the `VF`-part of `F(·, t)` near `a`, on a
neighbourhood where the `RV`-part of `F` is constant (`EssentialBijection.HasVFJacobian`; as in
§2.3, the `RV`-coordinates do not enter the derivative).

For Remark 3.5, `EssentialBijection.Congruent` relates essential bijections that agree off a set of
`VF`-dimension `< k`; it is an equivalence relation (`TCVFSection3.Remark35`), and the quotient
categories are groupoids with the same isomorphism classes of objects
(`TCVFSection3.Remark35Groupoid`, under the inputs `MuVFInputs`), so the Grothendieck semigroups are unaffected.

`K` carries its order topology, as a local instance.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5 FirstOrder

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language} {E : Type*}
  (M : SortedStructure L E (CanonicalSort O)) (S : SortedSubstructure M)

attribute [local instance] Preorder.topology

/-- A point `(a, t)` of `VF^k × RV^r`. -/
@[expose]
def mixedPoint {k r : ℕ} (a : Fin k → K) (t : Fin r → RV0 O) :
    SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r))
  | .vf => a
  | .rv => t

/-- `VF`-dimension less than `k` of a set of mixed tuples, with `⊥` for the empty set. -/
@[expose]
def VFDimLT {n r : ℕ} (D : Set (SortedAssignment (CanonicalSort O) (MixedVariables n (Fin r))))
    (k : ℕ) : Prop :=
  vfDimensionWithBot (mixedTuple '' D) < (k : WithBot ℕ)

/-- Definition 3.4: an object `(A, ω)` of `μVF[k]`. The set `A` is in `VF[k]` and lies in
`VF^k × RV₀^r`; `ω : A → RV` is a definable volume form. -/
structure MuVFObject (k : ℕ) where
  /-- The number of `RV`-coordinates. -/
  rvArity : ℕ
  carrier : Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin rvArity)))
  definable : SortedDefinableOver M S.carrier carrier
  dimension : vfDimension (mixedTuple '' carrier) ≤ k
  finiteFibers : ∀ b : Fin k → K, {r : Fin rvArity → RV0 O | (b, r) ∈ mixedTuple '' carrier}.Finite
  /-- The volume form. -/
  form : carrier → RV0 O
  form_ne_zero : ∀ x, form x ≠ 0
  form_graph : DefinableRelation M S.carrier
    (fun (a : SortedAssignment (CanonicalSort O) (MixedVariables k (Fin rvArity)))
      (b : SortedAssignment (CanonicalSort O) (RVVariables (Fin 1))) =>
        ∃ h : a ∈ carrier, b .rv 0 = form ⟨a, h⟩)

/-- Definition 3.4: an object `(A, ω)` of `μΓVF[k]`, with a `Γ`-volume form. -/
structure MuGammaVFObject (k : ℕ) where
  /-- The number of `RV`-coordinates. -/
  rvArity : ℕ
  carrier : Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin rvArity)))
  definable : SortedDefinableOver M S.carrier carrier
  dimension : vfDimension (mixedTuple '' carrier) ≤ k
  finiteFibers : ∀ b : Fin k → K, {r : Fin rvArity → RV0 O | (b, r) ∈ mixedTuple '' carrier}.Finite
  /-- The volume form, with values in the signed value group. -/
  form : carrier → SignedValueGroup O
  form_graph : DefinableRelation M S.carrier
    (fun (a : SortedAssignment (CanonicalSort O) (MixedVariables k (Fin rvArity)))
      (b : SortedAssignment (CanonicalSort O) (RVVariables (Fin 1))) =>
        ∃ h : a ∈ carrier,
          signedValue O hO.out (b .rv 0) = (form ⟨a, h⟩ : WithZero (SignedValueGroup O)))

variable {M S}

/-- The object of `VF[k]` underlying an object of `μVF[k]` (Definition 3.3). -/
@[expose]
def MuVFObject.toFieldObject {k : ℕ} (A : MuVFObject M S k) : FieldObject M S k where
  vfArity := k
  rvArity := A.rvArity
  carrier := A.carrier
  definable := A.definable
  dimension := A.dimension
  finiteFibers := A.finiteFibers

/-- The object of `VF[k]` underlying an object of `μΓVF[k]` (Definition 3.3). -/
@[expose]
def MuGammaVFObject.toFieldObject {k : ℕ} (A : MuGammaVFObject M S k) : FieldObject M S k where
  vfArity := k
  rvArity := A.rvArity
  carrier := A.carrier
  definable := A.definable
  dimension := A.dimension
  finiteFibers := A.finiteFibers

/-- Definition 3.4: a definable essential bijection between two sets of `VF`-dimension at most
`k` in `VF^k × RV₀^r` and `VF^k × RV₀^r'`: a definable bijection from a definable subset of `A`
onto a definable subset of `B`, both with complements of `VF`-dimension less than `k`. -/
structure EssentialBijection (k : ℕ) {r r' : ℕ}
    (A : Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r))))
    (B : Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r')))) where
  /-- The domain of `F`. -/
  domain : Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r)))
  /-- The range of `F`. -/
  range : Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r')))
  domain_subset : domain ⊆ A
  range_subset : range ⊆ B
  domain_definable : SortedDefinableOver M S.carrier domain
  range_definable : SortedDefinableOver M S.carrier range
  domain_small : VFDimLT (A \ domain) k
  range_small : VFDimLT (B \ range) k
  equiv : domain ≃ range
  definable : DefinableRelation M S.carrier (fun a b => ∃ h : a ∈ domain, (equiv ⟨a, h⟩).val = b)

/-- §2.3: the `VF`-Jacobian of the essential bijection `F` at `x = (a, t) ∈ dom(F)` is `J`:
on an open neighbourhood `U` of `a`, `F(·, t)` is defined with constant `RV`-part and its
`VF`-part `g` has partial derivatives at `a` with determinant `J`. -/
@[expose]
def EssentialBijection.HasVFJacobian {k r r' : ℕ}
    {A : Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r)))}
    {B : Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r')))}
    (F : EssentialBijection (M := M) (S := S) k A B) (x : F.domain) (J : K) : Prop :=
  ∃ (U : Set (Fin k → K)) (g : (Fin k → K) → Fin k → K), IsOpen U ∧ x.val .vf ∈ U ∧
    (∀ a ∈ U, ∃ h : mixedPoint a (x.val .rv) ∈ F.domain,
      (F.equiv ⟨_, h⟩).val .rv = (F.equiv x).val .rv ∧ (F.equiv ⟨_, h⟩).val .vf = g a) ∧
    HasVFJacobianAt g (x.val .vf) J

/-- Definition 3.4: a morphism of `μVF[k]`, a measure-preserving essential bijection. -/
structure MuVFObject.Hom {k : ℕ} (A B : MuVFObject M S k) where
  /-- The underlying essential bijection. -/
  toEssential : EssentialBijection (M := M) (S := S) k A.carrier B.carrier
  /-- The Jacobian identity outside a definable subset of `VF`-dimension less than `k`. -/
  generic : ∃ N : Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin A.rvArity))),
    SortedDefinableOver M S.carrier N ∧ VFDimLT N k ∧
    ∀ x : toEssential.domain, x.val ∉ N → ∃ J : K, toEssential.HasVFJacobian x J ∧
      A.form ⟨x.val, toEssential.domain_subset x.property⟩ =
        B.form ⟨(toEssential.equiv x).val, toEssential.range_subset (toEssential.equiv x).property⟩ *
          rv O J

/-- Definition 3.4: a morphism of `μΓVF[k]`, a `Γ`-measure-preserving essential bijection. -/
structure MuGammaVFObject.Hom {k : ℕ} (A B : MuGammaVFObject M S k) where
  /-- The underlying essential bijection. -/
  toEssential : EssentialBijection (M := M) (S := S) k A.carrier B.carrier
  /-- The Jacobian identity, with the signed valuation, outside a definable subset of
  `VF`-dimension less than `k`. -/
  generic : ∃ N : Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin A.rvArity))),
    SortedDefinableOver M S.carrier N ∧ VFDimLT N k ∧
    ∀ x : toEssential.domain, x.val ∉ N → ∃ J : K, toEssential.HasVFJacobian x J ∧
      (A.form ⟨x.val, toEssential.domain_subset x.property⟩ : WithZero (SignedValueGroup O)) =
        B.form ⟨(toEssential.equiv x).val, toEssential.range_subset (toEssential.equiv x).property⟩ *
          signedValuation O hO.out J

/-- Two objects of `μVF[k]` are isomorphic. -/
@[expose]
def MuVFObject.Isomorphic {k : ℕ} (A B : MuVFObject M S k) : Prop := Nonempty (A.Hom B)

/-- Two objects of `μΓVF[k]` are isomorphic. -/
@[expose]
def MuGammaVFObject.Isomorphic {k : ℕ} (A B : MuGammaVFObject M S k) : Prop :=
  Nonempty (A.Hom B)

/-- Remark 3.5: two essential bijections are congruent when they agree outside a definable
subset of `VF`-dimension less than `k`. -/
@[expose]
def EssentialBijection.Congruent {k r r' : ℕ}
    {A : Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r)))}
    {B : Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r')))}
    (F G : EssentialBijection (M := M) (S := S) k A B) : Prop :=
  ∃ N : Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r))),
    SortedDefinableOver M S.carrier N ∧ VFDimLT N k ∧
    ∀ (x : F.domain) (y : G.domain), x.val = y.val → x.val ∉ N →
      (F.equiv x).val = (G.equiv y).val

end IntegrationTCVF.Section3
