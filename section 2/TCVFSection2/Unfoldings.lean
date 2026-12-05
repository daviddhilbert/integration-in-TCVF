module

public import Section2.FieldCellTransfer
public import Section2.TorsorDerivative
public import Section2.RVCoordinatePrimitives
public import Section4.LinearSignTransfer
import all Section2.FieldCellTransfer
import all Section2.TorsorDerivative
import all Section2.RVCoordinatePrimitives
import all Section4.LinearSignTransfer

/-!
# Unfolding four definitions of the first paper

Four definitions of the first paper have bodies that are not exposed outside their modules: the
hypothesis `IsOMinimalFieldTheory T` (o-minimality of `T`, in its models whose order and field
operations are named by the language), the derivative `HasOrderDerivativeAt` in the order
topology, the linear form `linearTest` of its semilinear sets, and the coordinate presentation
`RVValueSection.canonicalCoordinatePresentation` for orthogonality (Lemma 2.10 here and
Lemma 2.23 of the first paper). This module uses `import all` to access those four bodies in the
proofs below. The resulting lemmas let other modules in this package use the definitions through
ordinary imports.
-/

public section

namespace IntegrationTCVF.Section2

open FirstOrder FirstOrder.Language GeneralizedEuler.Section2

universe u v z

/-- A model of an o-minimal field theory whose order and field operations are named by the
language is o-minimal. -/
theorem IsOMinimalFieldTheory.isOMinimal {L : Language.{u, v}} {T : L.Theory}
    (hOM : IsOMinimalFieldTheory.{u, v, z} T) (A : Type z) [Field A] [LinearOrder A]
    [IsStrictOrderedRing A] [L.Structure A] [A ⊨ T] (F : OrderedFieldTerms L)
    (hF : InterpretsOrderedFieldTerms (A := A) F) : IsOMinimal (K := A) L :=
  hOM A F hF

/-- The definition of the first paper's derivative in the order topology. -/
theorem hasOrderDerivativeAt_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {f : K → K} {x d : K} :
    HasOrderDerivativeAt f x d ↔ ∀ ε > 0, ∃ δ > 0, ∀ h : K, h ≠ 0 → |h| < δ →
      |(f (x + h) - f x) / h - d| < ε :=
  Iff.rfl

/-- The definition of the first paper's linear form `∑ i, a i • x i`. -/
theorem linearTest_eq {F V : Type*} [Field F] [AddCommGroup V] [Module F V] {I : Type*}
    [Fintype I] (a : I → F) (x : I → V) :
    GeneralizedEuler.Section4.Polyhedral.linearTest a x = ∑ i, a i • x i := by
  unfold GeneralizedEuler.Section4.Polyhedral.linearTest
  rfl

/-- In the coordinate presentation for orthogonality (Lemma 2.10 here and Lemma 2.23 of the
first paper), encoding is the coordinate map of the section. -/
theorem canonicalCoordinatePresentation_encode {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {O : ValuationSubring K} {L : Language} [L.Structure (Residue O)]
    {E : Type*} {JG JH : Language} [JG.Structure O.ValueGroupˣ] [JH.Structure (Residue O)]
    {A : Set O.ValueGroupˣ} {B : Set (Residue O)} (S : RVValueSection O) {hO : IsOrderConvex O}
    {p : E → O.ValueGroupˣ → O.ValueGroupˣ} {P : E → RV0 O → RV0 O}
    (D : RVCoordinateDefinability (L := L) (JG := JG) (JH := JH) hO A B p P) [L.Structure K]
    (g : E → PositiveField K →* PositiveField K) (hP : ∀ e, AgreesWithFieldPower O (g e) (P e))
    (hclamp : ∀ e t, ¬IsPositiveRV O t → P e t = 0)
    (hunit : ∀ e (x : PositiveField K), O.valuation (x : K) = 1 → O.valuation (g e x : K) = 1)
    (hsection : ∀ e γ, P e (S.representative γ) = S.representative (p e γ)) :
    (S.canonicalCoordinatePresentation (L := L) D g hP hclamp hunit hsection).encode = S.encode := by
  unfold RVValueSection.canonicalCoordinatePresentation
  rfl

/-- In the coordinate presentation for orthogonality (Lemma 2.10 here and Lemma 2.23 of the
first paper), decoding joins a value and a residue by the section. -/
theorem canonicalCoordinatePresentation_decode {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {O : ValuationSubring K} {L : Language} [L.Structure (Residue O)]
    {E : Type*} {JG JH : Language} [JG.Structure O.ValueGroupˣ] [JH.Structure (Residue O)]
    {A : Set O.ValueGroupˣ} {B : Set (Residue O)} (S : RVValueSection O) {hO : IsOrderConvex O}
    {p : E → O.ValueGroupˣ → O.ValueGroupˣ} {P : E → RV0 O → RV0 O}
    (D : RVCoordinateDefinability (L := L) (JG := JG) (JH := JH) hO A B p P) [L.Structure K]
    (g : E → PositiveField K →* PositiveField K) (hP : ∀ e, AgreesWithFieldPower O (g e) (P e))
    (hclamp : ∀ e t, ¬IsPositiveRV O t → P e t = 0)
    (hunit : ∀ e (x : PositiveField K), O.valuation (x : K) = 1 → O.valuation (g e x : K) = 1)
    (hsection : ∀ e γ, P e (S.representative γ) = S.representative (p e γ))
    (x : O.ValueGroupˣ × Residue O) :
    (S.canonicalCoordinatePresentation (L := L) D g hP hclamp hunit hsection).decode x =
      S.join x.1 x.2 := by
  unfold RVValueSection.canonicalCoordinatePresentation
  rfl

end IntegrationTCVF.Section2
