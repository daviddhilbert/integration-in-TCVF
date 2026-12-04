module

public import TCVFSection3.PointRing

/-!
# Notation 3.29 · The unsigned `φ : K μΓRES[*] → ℤ|Γ|[X]`

Forgetting the component in `ℤΓ`, the isomorphism `φ` of Notation 3.22 induces a ring
homomorphism `φ : K μΓRES[*] → ℤ|Γ|[X]`, `[U] ↦ φ_U X^k` (`phiUnsigned`, `phiUnsigned_rcls`).
Here `ℤ|Γ|[X]` is the ring of the polynomials over `fn(|Γ|, ℤ)` with coefficients in `ℤ|Γ|`
(`ptPoly`); it is the polynomial ring over the group ring `ℤ[|Γ(S)|]` (`ptPolyEquiv`), and it lies
in `B^db = ℤ|Γ| ⊕ X fn^db(|Γ|, ℤ)[X]` (`ptPoly_le_dbTarget`).

Under the hypotheses of Notation 3.22 the unsigned `φ` is onto (`phiUnsigned_surjective`): the
constant term of a polynomial of `ℤ|Γ|[X]` is the image of an element of `ℤΓ` under
`p_γ ↦ p_{|γ|}` (`ptRing_le_range_iotaHom`), and `φ` is onto `ℤΓ ⊕ X ℤ|Γ|[X]`.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 FirstOrder Set Polynomial

set_option backward.isDefEq.respectTransparency false

variable {K : Type*} [Field K] {O : ValuationSubring K}

/-! ### `ℤ|Γ|[X]` -/

section PtPoly

variable {F : Type*} [Field F] [Module F (Additive O.ValueGroupˣ)]
  {JG : Language} [JG.Structure O.ValueGroupˣ] {Gm : Submodule F (Additive O.ValueGroupˣ)}

attribute [local instance] lambdaRingAdditiveStructure

variable (χ : EulerCharacteristic (Additive O.ValueGroupˣ) JG)
  (hV : OrderedValueData JG Gm.toAddSubgroup)

/-- **`ℤ|Γ|[X]`**: the polynomials over `fn(|Γ|, ℤ)` with coefficients in `ℤ|Γ|`. -/
@[expose]
def ptPoly : Subring (EulerFn χ hV)[X] where
  carrier := {P | ∀ k, P.coeff k ∈ EulerFn.ptRing χ hV}
  mul_mem' {a b} ha hb k := by
    rw [coeff_mul]
    exact sum_mem fun q _ => mul_mem (ha q.1) (hb q.2)
  one_mem' k := by
    rw [coeff_one]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  add_mem' {a b} ha hb k := by
    rw [coeff_add]
    exact add_mem (ha k) (hb k)
  zero_mem' k := by
    rw [coeff_zero]
    exact zero_mem _
  neg_mem' {a} ha k := by
    rw [coeff_neg]
    exact neg_mem (ha k)

/-- **`ℤ|Γ|[X]` is the polynomial ring over the group ring `ℤ[|Γ(S)|]`**, through `γ ↦ p_γ` on
the coefficients. -/
@[expose]
def ptPolyEquiv : (MonoidAlgebra ℤ (Multiplicative Gm))[X] ≃+* ptPoly χ hV :=
  RingEquiv.ofBijective ((mapRingHom (ptHom χ hV)).codRestrict (ptPoly χ hV) fun Q k => by
      change (Q.map (ptHom χ hV)).coeff k ∈ _
      rw [coeff_map]
      exact ptHom_mem χ hV _)
    ⟨fun _ _ h => map_injective _ (ptHom_injective χ hV) (congrArg Subtype.val h), fun P => by
      obtain ⟨Q, hQ⟩ := (mem_lifts P.val).mp ((lifts_iff_coeff_lifts _).mpr fun k =>
        ptRing_le_range_ptHom χ hV (P.property k))
      exact ⟨Q, Subtype.ext hQ⟩⟩

theorem ptPolyEquiv_apply (Q : (MonoidAlgebra ℤ (Multiplicative Gm))[X]) :
    (ptPolyEquiv χ hV Q : (EulerFn χ hV)[X]) = Q.map (ptHom χ hV) :=
  rfl

/-- `ℤ|Γ|` is the image of `ℤΓ` under `p_γ ↦ p_{|γ|}`. -/
theorem ptRing_le_range_iotaHom : EulerFn.ptRing χ hV ≤ (iotaHom χ hV).range := by
  refine Subring.closure_le.mpr ?_
  rintro _ ⟨g, rfl⟩
  refine ⟨MonoidAlgebra.single ⟨((1 : SignTypeˣ), g.val.toMul), g.property⟩ 1, ?_⟩
  rw [iotaHom_single]
  rfl

/-- `ℤ|Γ|[X]` lies in `B^db = ℤ|Γ| ⊕ X fn^db(|Γ|, ℤ)[X]`. -/
theorem ptPoly_le_dbTarget : ptPoly χ hV ≤ dbTarget χ hV :=
  fun _ hP => ⟨hP 0, fun k => EulerFn.ptRing_le_fnDB χ hV (hP k)⟩

end PtPoly

/-! ### The unsigned `φ` -/

section Phi

variable [LinearOrder K] [IsStrictOrderedRing K] [hO : Fact (IsOrderConvex O)]

variable {F : Type*} [Field F] [LinearOrder F] [Module F (Additive O.ValueGroupˣ)]
  {JG : Language} [JG.Structure O.ValueGroupˣ] {Gm : Submodule F (Additive O.ValueGroupˣ)}

attribute [local instance] lambdaRingAdditiveStructure

variable (χ : EulerCharacteristic (Additive O.ValueGroupˣ) JG)
  (hV : OrderedValueData JG Gm.toAddSubgroup)

variable {J : Language} [J.Structure K] [J.Structure (Residue O)] {E : Type*}
  {P : E → RV0 O → RV0 O} {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}
  (T : RVValueSection O)
  (separate : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)),
    isRVSet (canonicalStructure (L := J) O hO.out P) S D →
    SeparatedSets (fun _ => True) (fun _ => True)
      {w : (I → O.ValueGroupˣ) × (I → Residue O) | (fun i => T.join (w.1 i) (w.2 i)) ∈ D})
  (witness : ∀ {n} (D : Set (Fin n → RV0 O)),
    isRVSet (canonicalStructure (L := J) O hO.out P) S D → D.Nonempty →
    ∃ x ∈ D, ∀ i, x i ∈ S.carrier .rv)
  (ordinary :
    ResidueSemiring (canonicalStructure (L := J) O hO.out P) S (signedLabel O hO.out) →+* ℤ)
  (base : ∀ t : S.carrier .rv, Additive.ofMul (RVValueSection.valueCoordinate t.val) ∈ Gm)
  (laws : OrdinaryRVProjectionLaws (canonicalStructure (L := J) O hO.out P))
  (sat : RVCountableSaturation S)

local notation "M₀" => canonicalStructure (L := J) O hO.out P

/-- **Notation 3.29: the unsigned `φ : K μΓRES[*] → ℤ|Γ|[X]`**, the polynomial component of the
`φ` of Notation 3.22. -/
@[expose]
def phiUnsigned : (muGammaRES M₀ S).Ring →+* ptPoly χ hV :=
  ((RingHom.snd _ _).comp ((lambdaTarget χ hV).subtype.comp
    (phiRing χ hV T separate witness ordinary base))).codRestrict (ptPoly χ hV)
    fun y => phiRing_mem χ hV T separate witness ordinary base laws sat y

omit [LinearOrder F] in
theorem phiUnsigned_apply (x : (muGammaRES M₀ S).Ring) :
    (phiUnsigned χ hV T separate witness ordinary base laws sat x).val =
      (phiRing χ hV T separate witness ordinary base x).val.2 :=
  rfl

omit [LinearOrder F] in
/-- `φ([U]) = φ_U X^k` for an object `U` of `μΓRES[k]`. -/
theorem phiUnsigned_rcls {k : ℕ} (U : (muGammaRES M₀ S).Obj k) :
    (phiUnsigned χ hV T separate witness ordinary base laws sat ((muGammaRES M₀ S).rcls U)).val =
      monomial k (phiFn χ hV T separate witness ordinary U) := by
  rw [phiUnsigned_apply, phiRing_rcls]
  rfl

variable {JS : Language} [JS.Structure (SignedValueGroup O)] {A : Set (SignedValueGroup O)}
  (defSharp : ∀ {k} {D : Set (Fin k → SignedValueGroup O)}, A.Definable JS D →
    isRVSet (canonicalStructure (L := J) O hO.out P) S
      (sharp (canonicalStructure (L := J) O hO.out P) (signedLabel O hO.out) D))
  (hmul : A.Definable JS {v : Fin 3 → SignedValueGroup O | v 2 = v 0 * v 1})
  (hres : ResidueFieldQE O J) (neg : rv O (-1) ∈ S.carrier .rv)

include defSharp hmul hres neg in
omit [LinearOrder F] in
/-- **The unsigned `φ` is onto `ℤ|Γ|[X]`**, under the hypotheses of Notation 3.22. -/
theorem phiUnsigned_surjective [Module F (Additive (PositiveRV O))]
    {v : Additive (PositiveRV O) →ₗ[F] Additive O.ValueGroupˣ}
    (hv : ∀ x, v x = Additive.ofMul (positiveValueMap O x.toMul))
    {s : Additive O.ValueGroupˣ →ₗ[F] Additive (PositiveRV O)} (hs : v.comp s = LinearMap.id)
    (reps : ∀ γ : Gm, positiveRVToRV0 O (s γ.val).toMul ∈ S.carrier .rv)
    (unitLine : ordinary (unitLineClass defSharp (ones_definable hmul 1)) = -1) :
    Function.Surjective (phiUnsigned χ hV T separate witness ordinary base laws sat) := by
  intro Q
  obtain ⟨a, ha⟩ := ptRing_le_range_iotaHom χ hV (Q.property 0)
  obtain ⟨y, hy⟩ := phiRing_surjective χ hV T separate witness ordinary base defSharp hmul laws
    sat hres neg hv hs reps unitLine (x := ⟨(a, Q.val), ha⟩) Q.property
  exact ⟨y, Subtype.ext (by rw [phiUnsigned_apply, hy])⟩

end Phi

end IntegrationTCVF.Section3
