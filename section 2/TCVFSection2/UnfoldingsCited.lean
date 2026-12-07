module

public import Section2.RVSplitCoordinates
public import Section4.AffineLifts
public import Section4.PiecewiseValueLift
public import Section4.ResidueEulerMeasure
public import Section4.SemilinearBoxDecomposition
public import TCVFSection2.Unfoldings
public import Section2.SignedValue
public import Section3.FieldCalculusDefinability
import all Section2.RVSplitCoordinates
import all Section2.SignedValue
import all Section3.FieldCalculusDefinability
import all Section4.AffineLifts
import all Section4.PiecewiseValueLift
import all Section4.ResidueEulerMeasure
import all Section4.SignedValueGeneration
import all Section4.ValuePullback
import all Section4.SemilinearBoxDecomposition
import all Section4.SpecializedConePartitions

/-!
# Defining equations for value coordinates and affine lifts

Remark 2.9 and Lemma 2.29 use the defining equations of
`RVValueSection.representative`, `RVValueSection.join`, `signInsert`, `affineLift`, `actRows`,
`sharp`, `residueTrace`, and the semilinear tests `SemilinearOver`, `signs`, and `evalRow`.
The eliminator for `HasSignedAffinePartitions` applies the affine partition theorem to a
definable value bijection. Remark 2.2 (module `SignedValueQuotient`) uses the defining equations
of `signedToUnsignedWithZero`, `signedValuation` and `signedValue`, and the paper statement of
Lemma 2.44 the defining equation of `HasValuedUnaryConvexity`, to derive it from the Holly normal
form.
-/

public section

namespace IntegrationTCVF.Section2

open FirstOrder GeneralizedEuler.Section2 GeneralizedEuler.Section4
open GeneralizedEuler.Section4.ValueObject

/-- The representative of a value is its positive lift viewed in `RV₀`. -/
theorem representative_eq {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {O : ValuationSubring K} (S : RVValueSection O) (γ : O.ValueGroupˣ) :
    S.representative γ = positiveRVToRV0 O (S.lift γ) := by
  unfold RVValueSection.representative
  rfl

/-- Joining a value and a residue multiplies the positive representative by the residue lift. -/
theorem rvValueSection_join_eq {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {O : ValuationSubring K} (S : RVValueSection O) (γ : O.ValueGroupˣ) (r : Residue O) :
    S.join γ r = S.representative γ * residueRV O r := by
  unfold RVValueSection.join
  rfl

/-- Inserting the specified signs pairs each sign with its ordered value coordinate. -/
theorem signInsert_apply {I Z : Type} {V : Type*} (b : I → Z) (x : I → V) (i : I) :
    signInsert b x i = (b i, x i) := by
  unfold signInsert
  rfl

/-- Each output coordinate of the affine lift is a matrix row plus its intercept. -/
theorem affineLift_apply {F V I : Type*} [CommSemiring F] [AddCommGroup V] [Module F V]
    [Fintype I] [DecidableEq I] (A : (Matrix I I F)ˣ) (u x : I → V) (i : I) :
    affineLift A u x i = (∑ j, A.val i j • x j) + u i := by
  unfold affineLift actRows
  rfl

/-- The sharp pullback consists of nonzero RV tuples whose label belongs to the value set. -/
theorem sharp_mem_iff {L : Language} {E : Type*} {Z : TCsort → Type*}
    (M : SortedStructure L E Z) {Γ : Type*} (v : Z .rv → Γ) {k : ℕ}
    {D : Set (Fin k → Γ)} {x : Fin k → Z .rv} :
    x ∈ sharp M v D ↔ (∀ j, x j ≠ M.funMap .rvZero (fun i => i.elim0)) ∧ v ∘ x ∈ D := by
  unfold sharp
  rfl

/-- The residue trace tests membership after embedding each coordinate in `RV₀`. -/
theorem residueTrace_mem_iff {K : Type*} [Field K] (O : ValuationSubring K) {I : Type}
    {D : Set (I → RV0 O)} {x : I → Residue O} :
    x ∈ residueTrace O D ↔ residueRV O ∘ x ∈ D := by
  unfold residueTrace
  rfl

section Semilinear

open Polyhedral

variable {F V : Type*} [Field F] [AddCommGroup V] [LinearOrder V] [Module F V]

/-- A semilinear set is described by finitely many sign tests with parameters in the submodule. -/
theorem semilinearOver_iff {G : Submodule F V} {k : ℕ} {D : Set (Fin k → V)} :
    SemilinearOver G D ↔
      ∃ (m : ℕ) (p : Fin m → G) (n : ℕ)
        (a : Fin n → PairSpace (Fin k) (Fin m) F →ₗ[F] F) (accept : (Fin n → Bool) → Prop),
        ∀ x, x ∈ D ↔ accept (signs a (x, fun j => (p j : V))) := by
  unfold SemilinearOver
  rfl

/-- A sign test compares the evaluation of its packed linear row with zero. -/
theorem polyhedralSigns_apply {k m : ℕ} {I : Type}
    (a : I → PairSpace (Fin k) (Fin m) F →ₗ[F] F) (x : Fin k → V) (y : Fin m → V) (i : I) :
    signs a (x, y) i =
      decide (0 ≤ ∑ j, ((a i).comp packLinear.symm.toLinearMap)
        (@Pi.single _ _ _ (Classical.decEq _) j 1) • Sum.elim x y j) := by
  unfold signs evalRow
  rw [linearTest_eq]
  rfl

end Semilinear

/-- Apply the affine partition property to a definable bijection in the signed value sort. -/
theorem HasSignedAffinePartitions.partition {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {JG JS : Language} [JG.Structure V] [JS.Structure (SignTypeˣ × V)]
    {G : Submodule F V} {A : Set (SignTypeˣ × V)}
    (h : HasSignedAffinePartitions (JG := JG) (JS := JS) G A)
    {k : ℕ} {D C : Set (Fin k → SignTypeˣ × V)} (hd : A.Definable JS D)
    (hc : A.Definable JS C) (e : D ≃ C)
    (he : A.Definable JS {w : Fin k ⊕ Fin k → SignTypeˣ × V |
      ∃ x : D, x.val = w ∘ Sum.inl ∧ (e x).val = w ∘ Sum.inr}) :
    Nonempty (SignedAffinePartition (JG := JG) G e) :=
  h D C hd hc e he

section SignedValues

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (O : ValuationSubring K)

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Forgetting the sign of a nonzero signed value. -/
theorem signedToUnsignedWithZero_coe (g : SignedValueGroup O) :
    signedToUnsignedWithZero O (g : WithZero (SignedValueGroup O)) = (g.2 : O.ValueGroup) := by
  unfold signedToUnsignedWithZero
  rfl

/-- The signed valuation is `vrv ∘ rv`. -/
theorem signedValuation_apply (hO : IsOrderConvex O) (x : K) :
    signedValuation O hO x = signedValue O hO (rv O x) := by
  unfold signedValuation
  rfl

/-- The signed value of a nonzero leading term. -/
theorem signedValue_coe_unit (hO : IsOrderConvex O) (t : RV O) :
    signedValue O hO (t : RV0 O) = (signedValueUnit O hO t : WithZero (SignedValueGroup O)) := by
  unfold signedValue
  rfl

end SignedValues

/-- `HasValuedUnaryConvexity`: every subset of `VF` definable with parameters in the valued field
language is a finite union of convex sets. -/
theorem hasValuedUnaryConvexity_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (L : FirstOrder.Language) [L.Structure K] (O : ValuationSubring K) :
    GeneralizedEuler.Section3.HasValuedUnaryConvexity L O ↔
      (letI := convexStructure O L
       ∀ B : Set K, (Set.univ : Set K).Definable₁ (convexLanguage L) B → FiniteConvexUnion B) := by
  unfold GeneralizedEuler.Section3.HasValuedUnaryConvexity
  rfl

end IntegrationTCVF.Section2
