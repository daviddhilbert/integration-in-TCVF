module

public import TCVFSection3.RVDimension
public import TCVFSection3.Semirings
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Isomorphisms that permute the labels

The morphisms built in this section move the coordinates of the labels by a permutation `σ`:
the label of `F(x)` is `f(x) ∘ σ`. Then `F† ⊆ f(U) × g(V)` is, near every label in the interior
of `f(U)`, the graph of the coordinate permutation `y ↦ y ∘ σ`, whose normalized Jacobian is the
sign of `σ` and whose `RV`-Jacobian is `±1` (`hasNormalizedJacobian_perm`). The labels on the
boundary of `f(U)` form a definable set of `RV`-dimension less than `k` (`labelBoundary`), so `F` is
a morphism as soon as the volume forms differ by the sign of `σ` (`gammaHom_of_perm`,
`rvHom_of_perm`). This gives in particular that every object is isomorphic to itself.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5 FirstOrder Set

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]

/-- A correspondence contained in the graph of `φ` has, at a point interior to its domain, the
normalized Jacobian of `φ`: there it is the graph of `φ` (with the whole of `RV^k` as the open set
of values). -/
theorem hasNormalizedJacobian_of_graph {k : ℕ} {ι : Type*} (a b : ι → Fin k → RV0 O)
    (φ : (Fin k → RV0 O) → Fin k → RV0 O) (hb : ∀ i, b i = φ (a i)) (i₀ : ι)
    (hint : a i₀ ∈ interior (range a)) {D : Matrix (Fin k) (Fin k) (Residue O)}
    (hD : HasNormalizedPartials O φ (a i₀) D) :
    HasNormalizedJacobian O (range fun i => (a i, b i)) (a i₀) (b i₀) D.det := by
  refine ⟨φ, D, ⟨interior (range a), univ, isOpen_interior, isOpen_univ, hint, mem_univ _,
    fun _ _ => mem_univ _, fun y hy z _ => ?_⟩, hD, rfl⟩
  constructor
  · rintro ⟨i, hi⟩
    simp only [Prod.mk.injEq] at hi
    obtain ⟨rfl, rfl⟩ := hi
    exact hb i
  · intro hz
    obtain ⟨i, hi⟩ := interior_subset hy
    refine ⟨i, Prod.ext hi ?_⟩
    change b i = z
    rw [hb i, hi, hz]

/-- A correspondence that is the graph of the coordinate permutation `y ↦ y ∘ σ` on the
interior of its domain has, at a label in that interior, normalized Jacobian `sgn σ`. -/
theorem hasNormalizedJacobian_perm {k : ℕ} {ι : Type*} (a b : ι → Fin k → RV0 O)
    (σ : Equiv.Perm (Fin k)) (hb : ∀ i, b i = a i ∘ σ) (i₀ : ι) (hnz : ∀ j, a i₀ j ≠ 0)
    (hint : a i₀ ∈ interior (range a)) :
    HasNormalizedJacobian O (range fun i => (a i, b i)) (a i₀) (b i₀)
      ((Equiv.Perm.sign σ : ℤ) : Residue O) := by
  have h := hasNormalizedJacobian_of_graph a b (· ∘ σ) hb i₀ hint
    (hasNormalizedPartials_perm O hnz σ)
  rwa [Matrix.det_permutation] at h

section Canonical

variable {L : Language} [L.Structure K] [L.Structure (Residue O)] {E : Type*}
  {P : E → RV0 O → RV0 O} {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

/-- The labels of an object of the canonical structure are nonzero. -/
theorem label_ne_zero {k : ℕ} (U : RVObject M₀ S k) (x : U.carrier) (j : Fin k) :
    (U.label x j : RV0 O) ≠ 0 :=
  U.nonzero x j

/-- A definable bijection of `μΓRV[k]`-objects that permutes the labels by `σ` and multiplies
the volume forms by `sgn σ` is a morphism. -/
theorem gammaHom_of_perm (laws : OrdinaryRVProjectionLaws M₀) (sat : RVCountableSaturation S)
    {k : ℕ} (U V : MuGammaRVObject M₀ S k) (F : U.carrier ≃ V.carrier)
    (hF : SortedDefinableOver M₀ S.carrier
      (rvGraph (X := CanonicalSort O) fun x : U.carrier => (F x).val))
    (σ : Equiv.Perm (Fin k)) (hlabel : ∀ x, (V.label (F x) : Fin k → RV0 O) = U.label x ∘ σ)
    (hform : ∀ x, U.form x = V.form (F x) * signElement O (Equiv.Perm.sign σ)) :
    Nonempty (FormedSet.GammaHom M₀ S U.data V.data) := by
  refine ⟨⟨F, hF, ⟨labelBoundary U.toRVObject, isRVSet_labelBoundary _,
    rvDimLT_labelBoundary laws sat _, fun x hx => ?_⟩, fun x => ?_⟩⟩
  · refine ⟨((Equiv.Perm.sign σ : ℤ) : Residue O), ?_, ?_⟩
    · exact hasNormalizedJacobian_perm (fun y : U.carrier => (U.label y : Fin k → RV0 O))
        (fun y => (V.label (F y) : Fin k → RV0 O)) σ hlabel x (label_ne_zero U.toRVObject x)
        (label_mem_interior U.toRVObject x hx)
    · change (U.form x : WithZero (SignedValueGroup O)) = V.form (F x) *
        signedValue O hO.out (rvJacobian O (U.label x) (V.label (F x)) _)
      rw [hlabel x, rvJacobian_perm O (label_ne_zero U.toRVObject x) σ,
        signedValue_residueRV_units, hform x, WithZero.coe_mul]
  · change (((U.form x).2 : O.ValueGroupˣ) : O.ValueGroup) =
      ((V.form (F x)).2 : O.ValueGroupˣ) * absGammaJacobian O (U.label x) (V.label (F x))
    rw [hlabel x, absGammaJacobian_perm O (label_ne_zero U.toRVObject x) σ, mul_one, hform x,
      Prod.snd_mul, signElement_snd, mul_one]

/-- A definable bijection of `μRV[k]`-objects that permutes the labels by `σ` and multiplies
the volume forms by `sgn σ` is a morphism. -/
theorem rvHom_of_perm (laws : OrdinaryRVProjectionLaws M₀) (sat : RVCountableSaturation S)
    {k : ℕ} (U V : MuRVObject M₀ S k) (F : U.carrier ≃ V.carrier)
    (hF : SortedDefinableOver M₀ S.carrier
      (rvGraph (X := CanonicalSort O) fun x : U.carrier => (F x).val))
    (σ : Equiv.Perm (Fin k)) (hlabel : ∀ x, (V.label (F x) : Fin k → RV0 O) = U.label x ∘ σ)
    (hform : ∀ x, U.form x = V.form (F x) * residueRV O ((Equiv.Perm.sign σ : ℤ) : Residue O)) :
    Nonempty (FormedSet.RVHom M₀ S U.data V.data) := by
  refine ⟨⟨F, hF, ⟨labelBoundary U.toRVObject, isRVSet_labelBoundary _,
    rvDimLT_labelBoundary laws sat _, fun x hx => ?_⟩, fun x => ?_⟩⟩
  · refine ⟨((Equiv.Perm.sign σ : ℤ) : Residue O), ?_, ?_⟩
    · exact hasNormalizedJacobian_perm (fun y : U.carrier => (U.label y : Fin k → RV0 O))
        (fun y => (V.label (F y) : Fin k → RV0 O)) σ hlabel x (label_ne_zero U.toRVObject x)
        (label_mem_interior U.toRVObject x hx)
    · change U.form x = V.form (F x) * rvJacobian O (U.label x) (V.label (F x)) _
      rw [hlabel x, rvJacobian_perm O (label_ne_zero U.toRVObject x) σ, hform x]
  · change unsignedValue O (U.form x) =
      unsignedValue O (V.form (F x)) * absGammaJacobian O (U.label x) (V.label (F x))
    rw [hlabel x, absGammaJacobian_perm O (label_ne_zero U.toRVObject x) σ, mul_one, hform x,
      map_mul, unsignedValue_residueRV_units, mul_one]

/-- Every object of `μΓRV[k]` is isomorphic to itself. -/
theorem MuGammaRVObject.isomorphic_refl (laws : OrdinaryRVProjectionLaws M₀)
    (sat : RVCountableSaturation S) {k : ℕ} (U : MuGammaRVObject M₀ S k) : U.Isomorphic U :=
  gammaHom_of_perm laws sat U U (Equiv.refl _) (definable_identity_label M₀ S U.definable) 1
    (fun _ => rfl) (fun _ => by simp)

/-- Every object of `μRV[k]` is isomorphic to itself. -/
theorem MuRVObject.isomorphic_refl (laws : OrdinaryRVProjectionLaws M₀)
    (sat : RVCountableSaturation S) {k : ℕ} (U : MuRVObject M₀ S k) : U.Isomorphic U :=
  rvHom_of_perm laws sat U U (Equiv.refl _) (definable_identity_label M₀ S U.definable) 1
    (fun _ => rfl) (fun x => by
      rw [show ((Equiv.Perm.sign (1 : Equiv.Perm (Fin k)) : ℤ) : Residue O) = 1 by simp,
        residueRV_one]
      exact (mul_one (U.form x)).symm)

/-- A definable bijection of `μΓRV[k]`-objects whose labels move by a map `φ` with normalized
partial derivatives at the labels off the label boundary is a morphism as soon as the Jacobian
identity holds there and the total weights agree everywhere. -/
theorem gammaHom_of_graph (laws : OrdinaryRVProjectionLaws M₀) (sat : RVCountableSaturation S)
    {k : ℕ} (U V : MuGammaRVObject M₀ S k) (F : U.carrier ≃ V.carrier)
    (hF : SortedDefinableOver M₀ S.carrier
      (rvGraph (X := CanonicalSort O) fun x : U.carrier => (F x).val))
    (φ : (Fin k → RV0 O) → Fin k → RV0 O)
    (hlabel : ∀ x, (V.label (F x) : Fin k → RV0 O) = φ (U.label x))
    (D : U.carrier → Matrix (Fin k) (Fin k) (Residue O))
    (hD : ∀ x : U.carrier, x.val ∉ labelBoundary U.toRVObject →
      HasNormalizedPartials O φ (U.label x) (D x))
    (hgen : ∀ x : U.carrier, x.val ∉ labelBoundary U.toRVObject →
      (U.form x : WithZero (SignedValueGroup O)) =
        V.form (F x) * signedValue O hO.out (rvJacobian O (U.label x) (φ (U.label x)) (D x).det))
    (hall : ∀ x : U.carrier,
      (((U.form x).2 : O.ValueGroupˣ) : O.ValueGroup) =
        ((V.form (F x)).2 : O.ValueGroupˣ) *
          absGammaJacobian O (U.label x) (φ (U.label x))) :
    U.Isomorphic V := by
  refine ⟨⟨F, hF, ⟨labelBoundary U.toRVObject, isRVSet_labelBoundary _,
    rvDimLT_labelBoundary laws sat _, fun x hx => ⟨(D x).det, ?_, ?_⟩⟩, fun x => ?_⟩⟩
  · exact hasNormalizedJacobian_of_graph (fun y : U.carrier => (U.label y : Fin k → RV0 O))
      (fun y => (V.label (F y) : Fin k → RV0 O)) φ hlabel x
      (label_mem_interior U.toRVObject x hx) (hD x hx)
  · change (U.form x : WithZero (SignedValueGroup O)) = V.form (F x) *
      signedValue O hO.out (rvJacobian O (U.label x) (V.label (F x)) _)
    rw [hlabel x]
    exact hgen x hx
  · change (((U.form x).2 : O.ValueGroupˣ) : O.ValueGroup) =
      ((V.form (F x)).2 : O.ValueGroupˣ) *
        absGammaJacobian O (U.label x) (V.label (F x))
    rw [hlabel x]
    exact hall x

end Canonical

end IntegrationTCVF.Section3
