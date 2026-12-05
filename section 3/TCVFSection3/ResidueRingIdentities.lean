module

public import TCVFSection3.Notation322

/-!
# Propositions 3.23 and 3.31 and Notation 3.29 on the Grothendieck rings

The residue identities `prop_3_23_residue` and `prop_3_31_residue` and the independence statement
`lambdaDB_indep` are stated on the Grothendieck semirings `K₊ μΓRES[*]` and `K₊ μΓ^db[*]`. Here they
are stated on the Grothendieck rings `K μΓRES[*]` and `K μΓ^db[*]`, so that they cover formal
differences of classes.

The maps out of the Grothendieck rings are the extensions `GradedScissors.ringLift` of the maps out
of the semirings:

* the inclusion `K μΓRES[*] → K μΓRV[*]` is the extension of `K₊ μΓRES[*] → K₊ μΓRV[*] → K μΓRV[*]`,
  and the inclusion `K μΓRES[*] → K μΓRV^db[*]` is the extension of
  `resToDB : K₊ μΓRES[*] → K₊ μΓRV^db[*]` followed by `K₊ μΓRV^db[*] → K μΓRV^db[*]`;
* `φ` on `K μΓRES[*]` is `phiRing`, the extension of `phiHom`;
* `λ` on `K μΓ[*]` is the extension of `lambdaHom`, and `λ^db` on `K μΓ^db[*]` the extension of
  `lambdaDB`.

Every element of a Grothendieck ring is a difference `[a] - [b]` of images of elements of the
semiring (`GradedScissors.exists_toRing_sub`). All the maps involved are additive and agree with the
semiring maps on such images (`GradedScissors.ringLift_toRing`), so each identity on the semiring
passes to differences:

* `prop_3_23_residue_ring`: `𝔼(x) = φ(x) / I` for `x ∈ K μΓRES[*]`;
* `prop_3_31_residue_ring`: `𝔼^db(x)` is the image of `φ(x)` under `eulerPoly`, for
  `x ∈ K μΓRES[*]`;
* `lambdaDB_indep_ring`: the coefficients of `λ^db(x)`, as functions on `|Γ|`, do not depend on the
  Euler characteristic, for `x ∈ K μΓ^db[*]`.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
open GeneralizedEuler.Section5 GeneralizedEuler.Section4.ValueObject FirstOrder Set Polynomial
open GeneralizedEuler.Section4.Polyhedral

set_option backward.isDefEq.respectTransparency false

/-! ### Elements of the Grothendieck ring as differences -/

namespace GradedScissors

universe u

/-- Every element of `K C[*]` is a difference of images of elements of `K₊ C[*]`. -/
theorem exists_toRing_sub (C : GradedScissors.{u}) (x : C.Ring) :
    ∃ a b : C.Semiring, x = C.toRing a - C.toRing b := by
  obtain ⟨a, rfl⟩ := RingCon.mk'_surjective (c := ringConGen (C.Rel ℤ)) x
  induction a using FreeAlgebra.induction with
  | grade0 r =>
    refine ⟨(r.toNat : C.Semiring), ((-r).toNat : C.Semiring), ?_⟩
    rw [eq_intCast (algebraMap ℤ (FreeAlgebra ℤ C.Generator)) r, map_intCast, map_natCast,
      map_natCast]
    rw [← Int.cast_natCast, ← Int.cast_natCast (-r).toNat, ← Int.cast_sub, Int.toNat_sub_toNat_neg]
  | grade1 g =>
    refine ⟨C.cls g.2, 0, ?_⟩
    rw [map_zero, sub_zero, toRing_cls]
    rfl
  | mul a b ha hb =>
    obtain ⟨a₁, a₂, ha⟩ := ha
    obtain ⟨b₁, b₂, hb⟩ := hb
    refine ⟨a₁ * b₁ + a₂ * b₂, a₁ * b₂ + a₂ * b₁, ?_⟩
    rw [map_mul, ha, hb]
    simp only [map_add, map_mul, sub_mul, mul_sub]
    abel
  | add a b ha hb =>
    obtain ⟨a₁, a₂, ha⟩ := ha
    obtain ⟨b₁, b₂, hb⟩ := hb
    refine ⟨a₁ + b₁, a₂ + b₂, ?_⟩
    rw [map_add, ha, hb, map_add, map_add]
    abel

end GradedScissors

variable {K F : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]

/-! ### The residue identities of Propositions 3.23 and 3.31 -/

section Retraction

variable [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [Module F (Additive (PositiveRV O))] [Module F (Additive O.ValueGroupˣ)]
  [IsStrictOrderedModule F (Additive O.ValueGroupˣ)]
  [DenselyOrdered O.ValueGroupˣ] [Nontrivial O.ValueGroupˣ]
  {J JG JS JH : Language} [J.Structure K] [J.Structure (Residue O)] [JG.Structure O.ValueGroupˣ]
  [JS.Structure (SignedValueGroup O)] [JH.Structure (Residue O)] {P : F → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}
  {v : Additive (PositiveRV O) →ₗ[F] Additive O.ValueGroupˣ}
  (hv : ∀ x, v x = Additive.ofMul (positiveValueMap O x.toMul))
  {s : Additive O.ValueGroupˣ →ₗ[F] Additive (PositiveRV O)} (hs : v.comp s = LinearMap.id)
  (powers : ∀ e (x : Additive (PositiveRV O)), positiveRVToRV0 O (e • x).toMul =
    P e (positiveRVToRV0 O x.toMul))
  {G : Submodule F (Additive O.ValueGroupˣ)} {A : Set (SignedValueGroup O)}
  (reps : ∀ γ : G, positiveRVToRV0 O (s γ.val).toMul ∈ S.carrier .rv)

attribute [local instance] lambdaRingAdditiveStructure lambdaHomSignedStructure

variable (interpret : SignedInterpretation (J := JG) (H := JS) (G : Set (Additive O.ValueGroupˣ)) A)
  (defSharp : ∀ {k} {D : Set (Fin k → SignedValueGroup O)}, A.Definable JS D →
    isRVSet (canonicalStructure (L := J) O hO.out P) S
      (sharp (canonicalStructure (L := J) O hO.out P) (signedLabel O hO.out) D))
  (witness : ∀ {n} (D : Set (Fin n → RV0 O)),
    isRVSet (canonicalStructure (L := J) O hO.out P) S D → D.Nonempty →
    ∃ x ∈ D, ∀ i, x i ∈ S.carrier .rv)
  (lang : ValueLanguage (J := JG) G)
  (semi : ∀ {k} (D : Set (Fin k → Additive O.ValueGroupˣ)),
    (G : Set (Additive O.ValueGroupˣ)).Definable JG D → SemilinearOver G D)
  (affine : HasSignedAffinePartitions (JG := JG) (JS := JS) G A)
  (laws : OrdinaryRVProjectionLaws (canonicalStructure (L := J) O hO.out P))
  (sat : RVCountableSaturation S)
  (pd : PowerDerivatives O P)
  (B : Set (Residue O)) (g : F → PositiveField K →* PositiveField K)
  (agrees : ∀ e, AgreesWithFieldPower O (g e) (P e))
  (units : ∀ e (x : PositiveField K), O.valuation (x : K) = 1 → O.valuation (g e x : K) = 1)
  (clamp : ∀ e t, ¬ IsPositiveRV O t → P e t = 0)
  (primitives : RVCoordinateDefinability (L := J) (JG := JG) (JH := JH) hO.out
    (G : Set (Additive O.ValueGroupˣ)) B (fun e γ => (e • Additive.ofMul γ).toMul) P)
  (base : ∀ t : S.carrier .rv,
    ((linearValueSection v hv s hs).encode t.val).1 ∈ (G : Set (Additive O.ValueGroupˣ)) ∧
    ((linearValueSection v hv s hs).encode t.val).2 ∈ B)
  (qe : ∀ {n} (φ : SortedFormula J F (FullRVVariables S (Fin n))),
    ∃ q : SortedFormula J F (FullRVVariables S (Fin n)), q.IsQF ∧
      ∀ x, q.realize (canonicalStructure (L := J) O hO.out P) x ↔
        φ.realize (canonicalStructure (L := J) O hO.out P) x)
  (gsat : ∀ m (Δ : Set (JG[[(G : Set (Additive O.ValueGroupˣ))]].Formula (Fin m))),
    (∀ t : Finset (JG[[(G : Set (Additive O.ValueGroupˣ))]].Formula (Fin m)), (↑t : Set _) ⊆ Δ →
      ∃ x : Fin m → Additive O.ValueGroupˣ, ∀ φ ∈ t, φ.Realize x) →
    ∃ x : Fin m → Additive O.ValueGroupˣ, ∀ φ ∈ Δ, φ.Realize x)
  (pull : ∀ {r} {D : Set (Fin r → Additive O.ValueGroupˣ)},
    (G : Set (Additive O.ValueGroupˣ)).Definable JG D →
      isRVSet (canonicalStructure (L := J) O hO.out P) S (positiveSharp O v D))
  (neg : rv O (-1) ∈ S.carrier .rv) (hres : ResidueFieldQE O J)
  (trace : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)),
    isRVSet (canonicalStructure (L := J) O hO.out P) S D →
      (residueRV O ⁻¹' S.carrier .rv).Definable J (residueTrace O D))
  (cells : HasCellDecomposition J (residueRV O ⁻¹' S.carrier .rv))
  (smooth : HasOMinimalGenericSmoothness J (Residue O))
  (T : RVValueSection O)
  (separate : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)),
    isRVSet (canonicalStructure (L := J) O hO.out P) S D →
    SeparatedSets (fun _ => True) (fun _ => True)
      {w : (I → O.ValueGroupˣ) × (I → Residue O) | (fun i => T.join (w.1 i) (w.2 i)) ∈ D})
  (hmul : A.Definable JS {v : Fin 3 → SignedValueGroup O | v 2 = v 0 * v 1})
  (omin : IsOMinimal (K := Residue O) J)
  (orient : HasPeterzilStarchenkoOrientation (k := Residue O) J)

  (χ : EulerCharacteristic (Additive O.ValueGroupˣ) JG)
  (hV : OrderedValueData JG G.toAddSubgroup)
  (ordinary :
    ResidueSemiring (canonicalStructure (L := J) O hO.out P) S (signedLabel O hO.out) →+* ℤ)
  (unitLine : ordinary (unitLineClass defSharp (ones_definable hmul 1)) = -1)
local notation "M₀" => canonicalStructure (L := J) O hO.out P
local notation "lab" => signedLabel O hO.out
/-- The base points have value coordinates in `G`. -/
local notation "baseG" => (fun t => base_valueCoordinate hv hs t (And.left (base t)))

/-- `𝔼`, with all its arguments. -/
local notation "𝔼" => eulerRetraction hv hs powers reps interpret defSharp witness lang semi affine
    laws sat pd B g agrees units clamp primitives base qe gsat pull neg hres trace cells smooth T
    separate hmul omin orient χ hV ordinary unitLine

/-- `𝔼^db`, with all its arguments. -/
local notation "𝔼db" => eulerRetractionDB hv hs powers reps interpret defSharp witness lang semi
    affine laws sat pd B g agrees units clamp primitives base qe gsat pull neg hres trace cells
    smooth T separate hmul omin orient χ hV ordinary unitLine

include hv hs powers reps interpret defSharp witness lang semi affine laws sat pd B g agrees units
  clamp primitives base qe gsat pull neg hres trace cells smooth separate hmul omin orient in
/-- **Proposition 3.23, second property, on `K μΓRES[*]`: `𝔼(x) = φ(x) / I`.** The inclusion
`K μΓRES[*] → K μΓRV[*]` is the `GradedScissors.ringLift` extension of the inclusion of the
semirings, and `φ` is `phiRing`. -/
theorem prop_3_23_residue_ring (x : (muGammaRES M₀ S).Ring) :
    𝔼 ((muGammaRES M₀ S).ringLift ((muGammaRV M₀ S).toRing.comp
        (GradedScissors.fullInclusion (muGammaRV M₀ S) (fun U => MuGammaRVObject.IsResidue U))) x) =
      Ideal.Quotient.mk (retractionIdeal χ hV)
        (phiRing χ hV T separate witness ordinary baseG x) := by
  obtain ⟨a, b, rfl⟩ := GradedScissors.exists_toRing_sub _ x
  simp only [map_sub, GradedScissors.ringLift_toRing, RingHom.comp_apply, phiRing]
  erw [prop_3_23_residue, prop_3_23_residue]

include hv hs powers reps interpret defSharp witness lang semi affine laws sat pd B g agrees units
  clamp primitives base qe gsat pull neg hres trace cells smooth separate hmul omin orient in
/-- **Proposition 3.31, second property, on `K μΓRES[*]`: `𝔼^db(x)` is the image of `φ(x)` under
`eulerPoly`.** The inclusion `K μΓRES[*] → K μΓRV^db[*]` is the `GradedScissors.ringLift`
extension of `resToDB`, and `φ` is `phiRing`. -/
theorem prop_3_31_residue_ring (x : (muGammaRES M₀ S).Ring) :
    𝔼db ((muGammaRES M₀ S).ringLift
        ((muGammaRVdb M₀ S).toRing.comp (resToDB T separate witness)) x) =
      eulerPoly χ hV (phiRing χ hV T separate witness ordinary baseG x) := by
  obtain ⟨a, b, rfl⟩ := GradedScissors.exists_toRing_sub _ x
  simp only [map_sub, GradedScissors.ringLift_toRing, RingHom.comp_apply, phiRing,
    prop_3_31_residue]

end Retraction

/-! ### Notation 3.29 on `K μΓ^db[*]` -/

section LambdaDBRing

variable [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Module F (Additive O.ValueGroupˣ)]
  [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] [Nontrivial O.ValueGroupˣ]
  {J JG JS : Language} [J.Structure K] [J.Structure (Residue O)] [JG.Structure O.ValueGroupˣ]
  [JS.Structure (SignedValueGroup O)] {P : F → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}
  {Gm : Submodule F (Additive O.ValueGroupˣ)} {A : Set (SignedValueGroup O)}

attribute [local instance] lambdaRingAdditiveStructure lambdaHomSignedStructure

variable (defSharp : ∀ {k} {D : Set (Fin k → SignedValueGroup O)}, A.Definable JS D →
    isRVSet (canonicalStructure (L := J) O hO.out P) S
      (sharp (canonicalStructure (L := J) O hO.out P) (signedLabel O hO.out) D))
  (witness : ∀ {n} (D : Set (Fin n → RV0 O)),
    isRVSet (canonicalStructure (L := J) O hO.out P) S D → D.Nonempty →
    ∃ x ∈ D, ∀ i, x i ∈ S.carrier .rv)
  (base : ∀ t : S.carrier .rv, Additive.ofMul (RVValueSection.valueCoordinate t.val) ∈ Gm)
  (hmul : A.Definable JS {v : Fin 3 → SignedValueGroup O | v 2 = v 0 * v 1})
  (χ χ' : EulerCharacteristic (Additive O.ValueGroupˣ) JG)
  (interpret : SignedInterpretation (J := JG) (H := JS) (Gm : Set (Additive O.ValueGroupˣ)) A)
  (hV : OrderedValueData JG Gm.toAddSubgroup)
  (semi : ∀ {k} (D : Set (Fin k → Additive O.ValueGroupˣ)),
    (Gm : Set (Additive O.ValueGroupˣ)).Definable JG D → SemilinearOver Gm D)

include defSharp witness base interpret semi hmul in
/-- **Notation 3.29 on `K μΓ^db[*]`: there is only one `λ^db`**: the `GradedScissors.ringLift`
extensions of the homomorphisms obtained from two Euler characteristics have the same
coefficients, as functions on `|Γ|`. -/
theorem lambdaDB_indep_ring (x : (muGammaDB (JS := JS) F A).Ring) (n : ℕ) :
    (((muGammaDB (JS := JS) F A).ringLift
        (lambdaDB defSharp witness base hmul χ interpret hV semi) x).val.coeff n).toFun =
      (((muGammaDB (JS := JS) F A).ringLift
        (lambdaDB defSharp witness base hmul χ' interpret hV semi) x).val.coeff n).toFun := by
  obtain ⟨a, b, rfl⟩ := GradedScissors.exists_toRing_sub _ x
  simp only [map_sub, GradedScissors.ringLift_toRing, AddSubgroupClass.coe_sub, coeff_sub]
  funext t
  exact congrArg₂ (· - ·)
    (congrFun (lambdaDB_indep defSharp witness base hmul χ χ' interpret hV semi a n) t)
    (congrFun (lambdaDB_indep defSharp witness base hmul χ χ' interpret hV semi b n) t)

end LambdaDBRing

end IntegrationTCVF.Section3
