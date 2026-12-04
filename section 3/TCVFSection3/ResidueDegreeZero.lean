module

public import TCVFSection3.Notation322

/-!
# Notation 3.22 in degree `0`: `K vΓRES[0] ≅ ℤ` and `K μΓRES[0] ≅ ℤΓ`

An object of degree `0` has a constant label, so its set is finite
(`MuGammaRVObject.finite_carrier_zero`). The first paper's lexicographic tags cut it into
definable pieces with at most one point each, and a definable point of degree `0` with the volume
form `vrv(t)` is isomorphic to the point `t` of the base (`MuGammaRVObject.isomorphic_point`). So
two additive maps out of `K C[0]`, for a full subcategory `C` of `μΓRV` closed under restriction,
agree as soon as they agree on the objects with at most one point (`level_zero_addHom_ext`).

* **`K vΓRES[0] ≅ ℤ`** (`volGammaRESLevelZeroEquiv`): the number of points is an invariant
  (`volZeroCard`), and the class of an object with `n` points is `n` times the class of the point
  with the volume form `1` (`lcls_volZero`). The homogeneous part of degree `0` of `K vΓRES[*]` is
  therefore `ℤ` (`volGammaRESHomogZeroEquiv`).
* **`K μΓRES[0] ≅ ℤΓ`** (`muGammaRESLevelZeroEquiv`): the map is the degree-`0` part of `φ`,
  `[U] ↦ Σ_t χ(U_t) p_t` (`muGammaRESLevelZeroMap`, `phiDeg0`), and the inverse sends `p_γ` to
  the class of a point `t` of the base with `vrv(t) = γ` (`exists_point_lab`). On `K μΓRES[0]`,
  `φ` is this isomorphism, followed by `a ↦ (a, ι(a))` (`phiRing_levelToRing_zero`), and the
  homogeneous part of degree `0` of `K μΓRES[*]` is `ℤΓ` (`muGammaRESHomogZeroEquiv`). The
  inclusion `K vΓRES[0] → K μΓRES[0]` becomes `n ↦ n p_1`
  (`muGammaRESLevelZeroEquiv_volToMuLevel`).

The hypotheses are those of `φ` (`phiRing`), the dimension laws and saturation used for the
isomorphisms and the tags, and, for the inverse, those of `exists_point_lab`.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5 FirstOrder Set
open Polynomial

set_option backward.isDefEq.respectTransparency false

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]

/-! ### Objects of degree `0` -/

section Points

variable {J : Language} [J.Structure K] [J.Structure (Residue O)] {E : Type*}
  {P : E → RV0 O → RV0 O} {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}
  (laws : OrdinaryRVProjectionLaws (canonicalStructure (L := J) O hO.out P))
  (sat : RVCountableSaturation S)

local notation "M₀" => canonicalStructure (L := J) O hO.out P

/-- An object of degree `0` has finitely many points: its label is constant, with finite fibres. -/
theorem MuGammaRVObject.finite_carrier_zero (U : MuGammaRVObject M₀ S 0) : U.carrier.Finite := by
  have h := U.finiteFibers Fin.elim0
  have hu : U.label ⁻¹' {Fin.elim0} = Set.univ :=
    Set.eq_univ_of_forall fun x => Set.mem_singleton_iff.mpr (funext fun i => i.elim0)
  rw [hu] at h
  exact Set.finite_coe_iff.mp (Set.finite_univ_iff.mp h)

include laws sat in
/-- **A definable point of degree `0` with the volume form `vrv(t)` is isomorphic to the point `t`**
of the base. -/
theorem MuGammaRVObject.isomorphic_point {U : MuGammaRVObject M₀ S 0}
    {x : Fin U.arity → RV0 O} (hx : U.carrier = {x}) {t : RV0 O} (ht : t ∈ S.carrier .rv)
    (ht0 : t ≠ 0) (hform : ∀ y, U.form y = signedLabel O hO.out t) :
    U.Isomorphic (MuGammaRVObject.point t ht ht0) := by
  have hxU : x ∈ U.carrier := by
    rw [hx]
    rfl
  let F : U.carrier ≃ (MuGammaRVObject.point (S := S) t ht ht0).carrier :=
    { toFun := fun _ => ⟨Fin.elim0, mem_univ _⟩
      invFun := fun _ => ⟨x, hxU⟩
      left_inv := fun y => Subtype.ext (by
        have : y.val ∈ ({x} : Set _) := hx ▸ y.property
        exact this.symm)
      right_inv := fun y => Subtype.ext (funext fun i => i.elim0) }
  have hF : SortedDefinableOver M₀ S.carrier
      (rvGraph (X := CanonicalSort O) fun y : U.carrier => (F y).val) := by
    have h := isRVSet_precomp (M := M₀) (S := S)
      (Sum.inl : Fin U.arity → Fin U.arity ⊕ Fin (MuGammaRVObject.point (S := S) t ht ht0).arity)
      U.definable
    unfold isRVSet at h
    convert h using 1
    ext a
    constructor
    · rintro ⟨y, hy, -⟩
      show a .rv ∘ Sum.inl ∈ U.carrier
      rw [← hy]
      exact y.property
    · intro ha
      exact ⟨⟨_, ha⟩, rfl, funext fun i => i.elim0⟩
  exact gammaHom_of_perm laws sat U _ F hF 1 (fun _ => funext fun i => i.elim0) (fun y => by
    rw [hform y, Equiv.Perm.sign_one, map_one, mul_one]
    rfl)

include laws sat in
/-- **Additive maps out of `K C[0]` are determined on the objects with at most one point**, for a
full subcategory `C` of `μΓRV` closed under restriction: the lexicographic tags cut an object of
degree `0` into such pieces. -/
theorem level_zero_addHom_ext (Pred : ∀ {k : ℕ}, MuGammaRVObject M₀ S k → Prop)
    (hPred : ∀ {k : ℕ} (U : MuGammaRVObject M₀ S k) (A : Set (Fin U.arity → RV0 O))
      (hA : isRVSet M₀ S A) (hAU : A ⊆ U.carrier), Pred U → Pred (U.restrict A hA hAU))
    {G : Type*} [AddCommGroup G] {f g : ((muGammaRV M₀ S).full Pred).Level 0 →+ G}
    (h : ∀ U : ((muGammaRV M₀ S).full Pred).Obj 0, U.1.carrier.Subsingleton →
      f (GradedScissors.lcls U) = g (GradedScissors.lcls U)) : f = g := by
  refine GradedScissors.Level.addHom_ext fun U => ?_
  obtain ⟨W, hW⟩ := U
  let _ := rvLinearOrder O hO.out
  let lt (x y : Fin W.arity → RV0 O) := toLex x < toLex y
  have hlt := canonical_lex_definable (J := J) O hO.out P S (n := W.arity)
  obtain ⟨N, hdisjT, hcoverT⟩ := W.tag_partition lt (fun D hD hanti hne => sat D hD hanti hne)
  have hT (t : Fin N) : isRVSet M₀ S (W.tagPiece lt t.val) := W.tagPiece_definable lt hlt t.val
  rw [lcls_full_partition Pred hPred laws sat N W hW _ hT hdisjT (fun _ _ hx => hx.1) hcoverT,
    map_sum, map_sum]
  refine Finset.sum_congr rfl fun t _ => h _ fun a ha b hb => ?_
  have hinj := W.tagPiece_injective lt (fun a b => lt_trans a b) (fun _ => lt_irrefl _)
    (fun a b ne => lt_or_gt_of_ne (fun he => ne (toLex.injective he))) t.val
  exact congrArg Subtype.val (hinj (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) (funext fun i => i.elim0))

include laws sat in
/-- Additive maps out of `K vΓRES[0]` that agree on the objects with at most one point are
equal. -/
theorem volGammaRES_levelZero_ext {G : Type*} [AddCommGroup G]
    {f g : (volGammaRES M₀ S).Level 0 →+ G}
    (h : ∀ U : (volGammaRES M₀ S).Obj 0, U.1.carrier.Subsingleton →
      f (GradedScissors.lcls U) = g (GradedScissors.lcls U)) : f = g :=
  level_zero_addHom_ext laws sat (fun U => U.IsResidue ∧ U.HasUnitForm) volRES_restrict h

include laws sat in
/-- Additive maps out of `K μΓRES[0]` that agree on the objects with at most one point are
equal. -/
theorem muGammaRES_levelZero_ext {G : Type*} [AddCommGroup G]
    {f g : (muGammaRES M₀ S).Level 0 →+ G}
    (h : ∀ U : (muGammaRES M₀ S).Obj 0, U.1.carrier.Subsingleton →
      f (GradedScissors.lcls U) = g (GradedScissors.lcls U)) : f = g :=
  level_zero_addHom_ext laws sat (fun U => U.IsResidue)
    (fun _ A hA hAU h => MuGammaRVObject.restrict_isResidue h A hA hAU) h

end Points

/-! ### `K vΓRES[0] ≅ ℤ` -/

section VolZero

variable {J : Language} [J.Structure K] [J.Structure (Residue O)] {E : Type*}
  {P : E → RV0 O → RV0 O} {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}
  (laws : OrdinaryRVProjectionLaws (canonicalStructure (L := J) O hO.out P))
  (sat : RVCountableSaturation S)

local notation "M₀" => canonicalStructure (L := J) O hO.out P

/-- **The number of points**, an additive invariant of `K vΓRES[0]`. -/
@[expose]
def volZeroCard : (volGammaRES M₀ S).Level 0 →+ ℤ :=
  GradedScissors.Level.lift (fun U => (Nat.card U.1.carrier : ℤ))
    (fun U V h => by
      obtain ⟨Fh⟩ := h
      exact congrArg _ (Nat.card_congr Fh.toEquiv))
    (fun U V W h => by
      obtain ⟨A, B, hA, hB, hAU, hBU, hdisj, hcov, ⟨FV⟩, ⟨FW⟩⟩ := h
      have hfin := MuGammaRVObject.finite_carrier_zero U.1
      have e1 : Nat.card V.1.carrier = Nat.card A := (Nat.card_congr FV.toEquiv).symm
      have e2 : Nat.card W.1.carrier = Nat.card B := (Nat.card_congr FW.toEquiv).symm
      change ((Nat.card U.1.carrier : ℕ) : ℤ) = (Nat.card V.1.carrier : ℤ) + Nat.card W.1.carrier
      rw [e1, e2, ← hcov, Nat.card_coe_set_eq, Nat.card_coe_set_eq, Nat.card_coe_set_eq,
        Set.ncard_union_eq hdisj (hfin.subset hAU) (hfin.subset hBU)]
      push_cast
      rfl)
    (fun U h => by
      change ((Nat.card U.1.carrier : ℕ) : ℤ) = 0
      have h' : U.1.carrier = ∅ := h
      rw [h']
      simp)

theorem volZeroCard_lcls (U : (volGammaRES M₀ S).Obj 0) :
    volZeroCard (GradedScissors.lcls U) = Nat.card U.1.carrier :=
  GradedScissors.Level.lift_lcls _ _ _ _ U

/-- The point with the volume form `1`, an object of `vΓRES[0]`. -/
@[expose]
def volZeroOne : (volGammaRES M₀ S).Obj 0 :=
  ⟨onePoint, onePoint_isResidue, onePoint_hasUnitForm⟩

theorem volZeroCard_one : volZeroCard (GradedScissors.lcls (volZeroOne (S := S))) = 1 := by
  rw [volZeroCard_lcls]
  change ((Nat.card (univ : Set (Fin 0 → RV0 O)) : ℕ) : ℤ) = 1
  rw [Nat.card_univ, Nat.card_unique, Nat.cast_one]

include laws sat in
/-- **The class of an object of `vΓRES[0]` with `n` points is `n` times the class of a point.** -/
theorem lcls_volZero_comp :
    (zmultiplesHom _ (GradedScissors.lcls (volZeroOne (S := S)))).comp volZeroCard =
      AddMonoidHom.id ((volGammaRES M₀ S).Level 0) := by
  refine volGammaRES_levelZero_ext laws sat fun U hU => ?_
  change volZeroCard (GradedScissors.lcls U) • GradedScissors.lcls (volZeroOne (S := S)) =
    GradedScissors.lcls U
  rw [volZeroCard_lcls]
  rcases hU.eq_empty_or_singleton with h | ⟨x, hx⟩
  · rw [GradedScissors.lcls_eq_zero (C := volGammaRES M₀ S) (U := U) h, h]
    simp
  · rw [hx, Nat.card_unique, Nat.cast_one, one_zsmul]
    exact (GradedScissors.lcls_eq_of_iso (C := volGammaRES M₀ S) (U := U) (V := volZeroOne)
      (U.1.isomorphic_onePoint laws sat ⟨x, hx, fun y => U.2.2 y⟩)).symm

include laws sat in
theorem lcls_volZero (U : (volGammaRES M₀ S).Obj 0) :
    GradedScissors.lcls U =
      (Nat.card U.1.carrier : ℤ) • GradedScissors.lcls (volZeroOne (S := S)) := by
  have h := DFunLike.congr_fun (lcls_volZero_comp laws sat) (GradedScissors.lcls U)
  rw [AddMonoidHom.comp_apply, zmultiplesHom_apply, volZeroCard_lcls] at h
  exact h.symm

/-- **`K vΓRES[0] ≅ ℤ`** (Notation 3.22): the number of points. -/
@[expose]
def volGammaRESLevelZeroEquiv : (volGammaRES M₀ S).Level 0 ≃+ ℤ :=
  AddMonoidHom.toAddEquiv volZeroCard (zmultiplesHom _ (GradedScissors.lcls (volZeroOne (S := S))))
    (lcls_volZero_comp laws sat)
    (AddMonoidHom.ext_int (by
      change volZeroCard ((1 : ℤ) • GradedScissors.lcls (volZeroOne (S := S))) = 1
      rw [one_zsmul, volZeroCard_one]))

theorem volGammaRESLevelZeroEquiv_lcls (U : (volGammaRES M₀ S).Obj 0) :
    volGammaRESLevelZeroEquiv laws sat (GradedScissors.lcls U) = Nat.card U.1.carrier :=
  volZeroCard_lcls U

/-- **The homogeneous part of degree `0` of `K vΓRES[*]` is `ℤ`.** -/
@[expose]
def volGammaRESHomogZeroEquiv : (volGammaRES M₀ S).ringHomogeneous 0 ≃+ ℤ :=
  ((volGammaRESProducts laws sat).levelEquivHomogeneous 0).symm.trans
    (volGammaRESLevelZeroEquiv laws sat)

end VolZero

/-! ### `K μΓRES[0] ≅ ℤΓ` -/

section MuZero

variable {F : Type*} [Field F] [LinearOrder F] [Module F (Additive O.ValueGroupˣ)]
  {Gm : Submodule F (Additive O.ValueGroupˣ)}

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

local notation "lab" => signedLabel O hO.out

/-- **`φ` in degree `0`**: `[U] ↦ Σ_t χ(U_t) p_t ∈ ℤΓ` on `K μΓRES[0]`. -/
@[expose]
def muGammaRESLevelZeroMap :
    (muGammaRES M₀ S).Level 0 →+ MonoidAlgebra ℤ (baseSignedGroup F Gm) :=
  GradedScissors.Level.lift (fun U => phiDeg0 T separate witness ordinary U)
    (fun _ _ h => by
      unfold phiDeg0
      rw [weightSum_iso T separate witness ordinary h])
    (fun _ _ _ h => by
      unfold phiDeg0
      simp only [↓reduceIte]
      exact weightSum_cut T separate witness ordinary h _)
    (fun _ h => by
      unfold phiDeg0
      rw [weightSum_empty T separate witness ordinary h, ite_self])

omit [LinearOrder F] in
theorem muGammaRESLevelZeroMap_lcls (U : (muGammaRES M₀ S).Obj 0) :
    muGammaRESLevelZeroMap T separate witness ordinary (Gm := Gm) (GradedScissors.lcls U) =
      phiDeg0 T separate witness ordinary U :=
  GradedScissors.Level.lift_lcls _ _ _ _ U

include base in
omit [LinearOrder F] in
/-- On an object of degree `0` with one point, the degree-`0` part of `φ` is the point of its
volume form. -/
theorem muGammaRESLevelZeroMap_singleton {U : (muGammaRES M₀ S).Obj 0}
    {x : Fin U.1.arity → RV0 O} (hx : U.1.carrier = {x}) :
    ∃ h : Additive.ofMul (U.1.form ⟨x, hx ▸ rfl⟩).2 ∈ Gm,
      muGammaRESLevelZeroMap T separate witness ordinary (GradedScissors.lcls U) =
        MonoidAlgebra.single ⟨U.1.form ⟨x, hx ▸ rfl⟩, h⟩ 1 := by
  have hxm : x ∈ U.1.carrier := hx ▸ rfl
  have hw : U.1.weightAt ⟨x, hxm⟩ = U.1.form ⟨x, hxm⟩ := by
    change weightClass O 0 (U.1.form ⟨x, hxm⟩ * ∏ i : Fin 0, _) = _
    rw [Finset.univ_eq_empty, Finset.prod_empty, mul_one, weightClass_zero]
  have hmem : Additive.ofMul (U.1.form ⟨x, hxm⟩).2 ∈ Gm := by
    rw [← hw]
    exact U.1.weight_mem_base T separate witness (G := Gm.toAddSubgroup) base U.2 _
  refine ⟨hmem, ?_⟩
  rw [muGammaRESLevelZeroMap_lcls]
  unfold phiDeg0
  rw [ite_pos_eq rfl, weightSum_singleton T separate witness ordinary hxm
    (fun y hy => by rw [hx] at hy; exact hy), hw, pointVal_of_mem hmem]

variable [Module F (Additive (PositiveRV O))]
  {v : Additive (PositiveRV O) →ₗ[F] Additive O.ValueGroupˣ}
  (hv : ∀ x, v x = Additive.ofMul (positiveValueMap O x.toMul))
  {s : Additive O.ValueGroupˣ →ₗ[F] Additive (PositiveRV O)} (hs : v.comp s = LinearMap.id)
  (reps : ∀ γ : Gm, positiveRVToRV0 O (s γ.val).toMul ∈ S.carrier .rv)
  (neg : rv O (-1) ∈ S.carrier .rv)

include hv hs reps neg in
/-- For a signed value `γ` over the base, a point `t` of the base with `vrv(t) = γ`
(`exists_point_lab`). -/
@[expose]
def basePoint (γ : baseSignedGroup F Gm) : RV0 O :=
  (exists_point_lab hv hs reps neg γ.1 γ.2).choose

omit [LinearOrder F] in
theorem basePoint_mem (γ : baseSignedGroup F Gm) : basePoint hv hs reps neg γ ∈ S.carrier .rv :=
  (exists_point_lab hv hs reps neg γ.1 γ.2).choose_spec.choose

omit [LinearOrder F] in
theorem basePoint_ne_zero (γ : baseSignedGroup F Gm) : basePoint hv hs reps neg γ ≠ 0 :=
  (exists_point_lab hv hs reps neg γ.1 γ.2).choose_spec.choose_spec.choose

omit [LinearOrder F] in
theorem lab_basePoint (γ : baseSignedGroup F Gm) : lab (basePoint hv hs reps neg γ) = γ.1 :=
  (exists_point_lab hv hs reps neg γ.1 γ.2).choose_spec.choose_spec.choose_spec

/-- The point `basePoint γ` of degree `0`, with the volume form `γ`. -/
@[expose]
def basePointRes (γ : baseSignedGroup F Gm) : (muGammaRES M₀ S).Obj 0 :=
  ptRes (S := S) (basePoint hv hs reps neg γ) (basePoint_mem hv hs reps neg γ)
    (basePoint_ne_zero hv hs reps neg γ)

omit [LinearOrder F] in
theorem basePointRes_carrier (γ : baseSignedGroup F Gm) :
    (basePointRes hv hs reps neg γ).1.carrier = {Fin.elim0} :=
  Set.eq_singleton_iff_unique_mem.mpr ⟨mem_univ _, fun _ _ => funext fun i => i.elim0⟩

/-- The inverse `ℤΓ → K μΓRES[0]`: `p_γ ↦ [t]` for a point `t` of the base with `vrv(t) = γ`. -/
@[expose]
def muGammaRESLevelZeroInv :
    MonoidAlgebra ℤ (baseSignedGroup F Gm) →+ (muGammaRES M₀ S).Level 0 :=
  (Finsupp.liftAddHom fun γ => zmultiplesHom _
    (GradedScissors.lcls (basePointRes hv hs reps neg γ))).comp
    MonoidAlgebra.coeffAddEquiv.toAddMonoidHom

omit [LinearOrder F] in
theorem muGammaRESLevelZeroInv_single (γ : baseSignedGroup F Gm) (n : ℤ) :
    muGammaRESLevelZeroInv hv hs reps neg (MonoidAlgebra.single γ n) =
      n • GradedScissors.lcls (basePointRes hv hs reps neg γ) := by
  simp [muGammaRESLevelZeroInv, MonoidAlgebra.coeffAddEquiv]

include base laws sat in
omit [LinearOrder F] in
theorem muGammaRESLevelZero_left_inv :
    (muGammaRESLevelZeroInv hv hs reps neg).comp
        (muGammaRESLevelZeroMap T separate witness ordinary (Gm := Gm)) =
      AddMonoidHom.id ((muGammaRES M₀ S).Level 0) := by
  refine muGammaRES_levelZero_ext laws sat fun U hU => ?_
  change muGammaRESLevelZeroInv hv hs reps neg
    (muGammaRESLevelZeroMap T separate witness ordinary (GradedScissors.lcls U)) =
      GradedScissors.lcls U
  rcases hU.eq_empty_or_singleton with h | ⟨x, hx⟩
  · rw [GradedScissors.lcls_eq_zero (C := muGammaRES M₀ S) (U := U) h, map_zero, map_zero]
  · obtain ⟨hmem, hmap⟩ := muGammaRESLevelZeroMap_singleton T separate witness ordinary base hx
    rw [hmap, muGammaRESLevelZeroInv_single, one_zsmul]
    refine (GradedScissors.lcls_eq_of_iso (C := muGammaRES M₀ S) (U := U)
      (V := basePointRes hv hs reps neg _)
      (MuGammaRVObject.isomorphic_point laws sat hx (basePoint_mem hv hs reps neg _)
        (basePoint_ne_zero hv hs reps neg _) fun y => ?_)).symm
    rw [lab_basePoint, show y = ⟨x, hx ▸ rfl⟩ from
      Subtype.ext (Set.mem_singleton_iff.mp (hx ▸ y.property : y.val ∈ ({x} : Set _)))]

include base in
omit [LinearOrder F] in
theorem muGammaRESLevelZero_right_inv :
    (muGammaRESLevelZeroMap T separate witness ordinary (Gm := Gm)).comp
        (muGammaRESLevelZeroInv hv hs reps neg) =
      AddMonoidHom.id (MonoidAlgebra ℤ (baseSignedGroup F Gm)) := by
  refine MonoidAlgebra.addMonoidHom_ext fun γ n => ?_
  change muGammaRESLevelZeroMap T separate witness ordinary
    (muGammaRESLevelZeroInv hv hs reps neg (MonoidAlgebra.single γ n)) = MonoidAlgebra.single γ n
  rw [muGammaRESLevelZeroInv_single, map_zsmul]
  obtain ⟨_, hmap⟩ := muGammaRESLevelZeroMap_singleton T separate witness ordinary base
    (basePointRes_carrier hv hs reps neg γ)
  rw [hmap, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  congr 1
  exact Subtype.ext (lab_basePoint hv hs reps neg γ)

/-- **`K μΓRES[0] ≅ ℤΓ`** (Notation 3.22): the degree-`0` part of `φ`. -/
@[expose]
def muGammaRESLevelZeroEquiv :
    (muGammaRES M₀ S).Level 0 ≃+ MonoidAlgebra ℤ (baseSignedGroup F Gm) :=
  AddMonoidHom.toAddEquiv (muGammaRESLevelZeroMap T separate witness ordinary)
    (muGammaRESLevelZeroInv hv hs reps neg)
    (muGammaRESLevelZero_left_inv T separate witness ordinary base laws sat hv hs reps neg)
    (muGammaRESLevelZero_right_inv T separate witness ordinary base hv hs reps neg)

omit [LinearOrder F] in
theorem muGammaRESLevelZeroEquiv_lcls (U : (muGammaRES M₀ S).Obj 0) :
    muGammaRESLevelZeroEquiv T separate witness ordinary base laws sat hv hs reps neg
        (GradedScissors.lcls U) = phiDeg0 T separate witness ordinary U :=
  muGammaRESLevelZeroMap_lcls T separate witness ordinary U

/-- **The homogeneous part of degree `0` of `K μΓRES[*]` is `ℤΓ`.** -/
@[expose]
def muGammaRESHomogZeroEquiv :
    (muGammaRES M₀ S).ringHomogeneous 0 ≃+ MonoidAlgebra ℤ (baseSignedGroup F Gm) :=
  ((muGammaRESProducts laws sat).levelEquivHomogeneous 0).symm.trans
    (muGammaRESLevelZeroEquiv T separate witness ordinary base laws sat hv hs reps neg)

section Phi

variable {JG : Language} [JG.Structure O.ValueGroupˣ]

attribute [local instance] lambdaRingAdditiveStructure

variable (χ : EulerCharacteristic (Additive O.ValueGroupˣ) JG)
  (hV : OrderedValueData JG Gm.toAddSubgroup)

omit [LinearOrder F] in
/-- **In degree `0`, `φ` is the isomorphism `K μΓRES[0] ≅ ℤΓ`**, followed by `a ↦ (a, ι(a))`. -/
theorem phiRing_levelToRing_zero (x : (muGammaRES M₀ S).Level 0) :
    (phiRing χ hV T separate witness ordinary base ((muGammaRES M₀ S).levelToRing 0 x)).val =
      (muGammaRESLevelZeroEquiv T separate witness ordinary base laws sat hv hs reps neg x,
        C (iotaHom χ hV
          (muGammaRESLevelZeroEquiv T separate witness ordinary base laws sat hv hs reps neg
            x))) := by
  let φ₀ : (muGammaRES M₀ S).Level 0 →+
      MonoidAlgebra ℤ (baseSignedGroup F Gm) × (EulerFn χ hV)[X] :=
    ((lambdaTarget χ hV).subtype.toAddMonoidHom.comp
      (phiRing χ hV T separate witness ordinary base).toAddMonoidHom).comp
      ((muGammaRES M₀ S).levelToRing 0)
  have hφ (U : (muGammaRES M₀ S).Obj 0) : φ₀ (GradedScissors.lcls U) =
      (phiDeg0 T separate witness ordinary U, C (phiFn χ hV T separate witness ordinary U)) := by
    change (phiRing χ hV T separate witness ordinary base
      ((muGammaRES M₀ S).levelToRing 0 (GradedScissors.lcls U))).val = _
    rw [GradedScissors.levelToRing_lcls, phiRing_rcls]
    exact Prod.ext rfl (monomial_zero_left (R := EulerFn χ hV)
      (a := phiFn χ hV T separate witness ordinary U))
  have h1 : (AddMonoidHom.fst _ _).comp φ₀ = muGammaRESLevelZeroMap T separate witness ordinary :=
    GradedScissors.Level.addHom_ext fun U => by
      rw [AddMonoidHom.comp_apply, hφ, muGammaRESLevelZeroMap_lcls]
      rfl
  have h2 : (AddMonoidHom.snd _ _).comp φ₀ =
      (C.toAddMonoidHom.comp (lcoeff (EulerFn χ hV) 0).toAddMonoidHom).comp
        ((AddMonoidHom.snd _ _).comp φ₀) :=
    GradedScissors.Level.addHom_ext fun U => by
      simp only [AddMonoidHom.comp_apply, hφ]
      change C _ = C ((C (phiFn χ hV T separate witness ordinary U)).coeff 0)
      rw [coeff_C_zero]
  set y := phiRing χ hV T separate witness ordinary base ((muGammaRES M₀ S).levelToRing 0 x)
  have e1 : y.val.1 = muGammaRESLevelZeroMap T separate witness ordinary x :=
    DFunLike.congr_fun h1 x
  have e2 : y.val.2 = C (y.val.2.coeff 0) := DFunLike.congr_fun h2 x
  have e3 : iotaHom χ hV y.val.1 = y.val.2.coeff 0 := y.property
  refine Prod.ext e1 ?_
  change y.val.2 = C (iotaHom χ hV (muGammaRESLevelZeroMap T separate witness ordinary x))
  rw [e2, ← e3, e1]

end Phi

omit [LinearOrder F] in
/-- **`vΓRES[0] → μΓRES[0]`**: the class of an object of `vΓRES[0]` with `n` points goes to
`n p_1`. -/
theorem muGammaRESLevelZeroEquiv_volToMuLevel (x : (volGammaRES M₀ S).Level 0) :
    muGammaRESLevelZeroEquiv T separate witness ordinary base laws sat hv hs reps neg
        (volToMuLevel 0 x) = volGammaRESLevelZeroEquiv laws sat x • 1 := by
  have h : (muGammaRESLevelZeroMap T separate witness ordinary).comp (volToMuLevel 0) =
      (zmultiplesHom _ (1 : MonoidAlgebra ℤ (baseSignedGroup F Gm))).comp volZeroCard := by
    refine volGammaRES_levelZero_ext laws sat fun U hU => ?_
    change muGammaRESLevelZeroMap T separate witness ordinary (volToMuLevel 0
      (GradedScissors.lcls U)) = volZeroCard (GradedScissors.lcls U) • 1
    rw [volToMuLevel_lcls, volZeroCard_lcls]
    rcases hU.eq_empty_or_singleton with hU0 | ⟨x, hx⟩
    · rw [GradedScissors.lcls_eq_zero (C := muGammaRES M₀ S) (U := ⟨U.1, U.2.1⟩) hU0, hU0,
        map_zero]
      simp
    · obtain ⟨hmem, hmap⟩ := muGammaRESLevelZeroMap_singleton T separate witness ordinary base
        (U := ⟨U.1, U.2.1⟩) hx
      have hc : Nat.card U.1.carrier = 1 := by
        rw [hx]
        exact Nat.card_unique
      rw [hmap, hc, Nat.cast_one, one_zsmul]
      congr 1
      exact Subtype.ext (U.2.2 _)
  exact DFunLike.congr_fun h x

end MuZero

end IntegrationTCVF.Section3
