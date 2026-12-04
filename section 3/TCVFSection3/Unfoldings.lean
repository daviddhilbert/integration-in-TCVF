module

public import Section5.FixedBaseRVFiberDimension
public import Section4.Objects
public import Section4.FixedBaseFiberPartition
import all Section5.FixedBaseRVFiberDimension
import all Section4.Objects
import all Section4.FixedBaseFiberPartition

/-!
# Unfolding definitions of the first paper

The bodies of some of the first paper's definitions are not exposed outside their modules. The
first paper's own modules unfold them with `import all`; this module does the same for the lemmas
below, which state them, and uses no other declaration of those modules, so that no other module of
this package needs `import all` for them:

* the two clauses of the hypothesis `OrdinaryRVProjectionLaws` (the weakly o-minimal dimension laws
  of Macpherson–Marker–Steinhorn, Corollary 4.4 and Theorem 4.7);
* `RVObject.IsResidue` (the set `U` has finitely many values) and `mixedValuePullback` (the
  `RV`-pullback of a set in `RV^k × Γ^l`).
-/

public section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5 FirstOrder

universe u v w z

variable {L : Language.{u, v}} {E : Type w} {X : TCsort → Type z} [TopologicalSpace (X .rv)]
  {M : SortedStructure L E X}

/-- The finite-union law of `OrdinaryRVProjectionLaws` (Macpherson–Marker–Steinhorn,
Corollary 4.4). -/
theorem OrdinaryRVProjectionLaws.union_le (laws : OrdinaryRVProjectionLaws M) {m : ℕ}
    {I : Type z} (F : Finset I) (A : I → Set (Fin m → X .rv)) (k : WithBot ℕ)
    (hA : ∀ i ∈ F, isRVSet M (⟨fun _ => Set.univ, fun _ _ _ => Set.mem_univ _⟩ :
      SortedSubstructure M) (A i))
    (hk : ∀ i ∈ F, projectionDimensionWithBot (A i) ≤ k) :
    projectionDimensionWithBot (⋃ i ∈ F, A i) ≤ k :=
  laws.1 F A k hA hk

/-- The bijection law of `OrdinaryRVProjectionLaws` (Macpherson–Marker–Steinhorn,
Theorem 4.7): definably bijective sets have the same dimension. -/
theorem OrdinaryRVProjectionLaws.dim_eq (laws : OrdinaryRVProjectionLaws M) {m n : ℕ}
    {A : Set (Fin m → X .rv)} {B : Set (Fin n → X .rv)}
    (h : RVDefinablyEquivalent M (fun _ => Set.univ) A B) :
    projectionDimensionWithBot A = projectionDimensionWithBot B :=
  laws.2 h

section Residue

open GeneralizedEuler.Section4

/-- An object of `RV` is in `RES` when its set has finitely many values. -/
theorem rvObject_isResidue_iff {L : Language} {E : Type*} {Z : TCsort → Type*}
    (M : SortedStructure L E Z) (S : SortedSubstructure M) {Γ : Type*} (value : Z .rv → Γ)
    {k : ℕ} (U : RVObject M S k) :
    U.IsResidue M S value ↔ (Set.range fun x : U.carrier => value ∘ x.val).Finite :=
  Iff.rfl

/-- Membership in the `RV`-pullback of a set in `RV^k × Γ^l`. -/
theorem mem_mixedValuePullback_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (O : ValuationSubring K) (hO : IsOrderConvex O) {k l : ℕ}
    (A : Set ((Fin k → RV0 O) × (Fin l → SignedValueGroup O))) (w : Fin k ⊕ Fin l → RV0 O) :
    w ∈ mixedValuePullback O hO A ↔
      (∀ j, w (.inr j) ≠ 0) ∧ (w ∘ Sum.inl, signedLabel O hO ∘ (w ∘ Sum.inr)) ∈ A :=
  Iff.rfl

end Residue

end IntegrationTCVF.Section3
