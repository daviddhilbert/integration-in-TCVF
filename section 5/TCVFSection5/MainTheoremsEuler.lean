module

public import TCVFSection5.MainTheoremsGraded
import all TCVFSection5.MainTheoremsGraded

/-!
# Euler retractions of the Γ-form integrals

Theorem 5.29 factors the ordinary and proper Γ-form integrals through Euler
retractions, with degreewise and independence formulas.
-/

public section
noncomputable section

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder Set

universe u
section Euler

open GeneralizedEuler.Section4.ValueObject GeneralizedEuler.Section4.Polyhedral Polynomial
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false

variable {K F : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]

variable [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [Module F (Additive (PositiveRV O))] [Module F (Additive O.ValueGroupˣ)]
  [IsStrictOrderedModule F (Additive O.ValueGroupˣ)]
  [DenselyOrdered O.ValueGroupˣ] [Nontrivial O.ValueGroupˣ]
  {J : Language.{u, u}} {JG JS JH : Language} [J.Structure K] [J.Structure (Residue O)] [JG.Structure O.ValueGroupˣ]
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
  (constRank : HasConstantRankFibers J (Residue O))

  (χ : EulerCharacteristic (Additive O.ValueGroupˣ) JG)
  (hV : OrderedValueData JG G.toAddSubgroup)
  (ordinary :
    ResidueSemiring (canonicalStructure (L := J) O hO.out P) S (signedLabel O hO.out) →+* ℤ)
  (unitLine : ordinary (unitLineClass defSharp (ones_definable hmul 1)) = -1)

local notation "M₀" => canonicalStructure (L := J) O hO.out P

local notation "𝔼" => eulerRetraction hv hs powers reps interpret defSharp witness lang semi affine
  laws sat pd B g agrees units clamp primitives base qe gsat pull neg hres trace cells smooth T
  separate hmul omin constRank χ hV ordinary unitLine

local notation "𝔼db" => eulerRetractionDB hv hs powers reps interpret defSharp witness lang semi
  affine laws sat pd B g agrees units clamp primitives base qe gsat pull neg hres trace cells
  smooth T separate hmul omin constRank χ hV ordinary unitLine

attribute [local instance] Preorder.topology

variable (H : IntegrationBaseInputs S)
  (fibers : ∀ {n : ℕ} (a : Fin n → K), IntegrationBaseInputs (baseAt S a))
  (cov : CovarianceInputs (L := J) O P H.rv.terms) (Γ : GammaLiftInputs S)

/-- The ring quotient killing a set of elements, expressed using the generated
ring congruence so it applies to Section 3's associative ring presentations. -/
@[expose] def vanishingRingCon {R : Type*} [Ring R] (Z : Set R) : RingCon R :=
  ringConGen fun x y => x ∈ Z ∧ y = 0

private theorem vanishingRingCon_le_ker {R T : Type*} [Ring R] [Ring T]
    (Z : Set R) (f : R →+* T) (hf : ∀ x ∈ Z, f x = 0) :
    vanishingRingCon Z ≤ RingCon.ker f := by
  apply RingCon.ringConGen_le.mpr
  rintro x _ ⟨hx, rfl⟩
  exact (hf x hx).trans f.map_zero.symm

private theorem vanishingRingCon_zero {R : Type*} [Ring R] {Z : Set R}
    {x : R} (hx : x ∈ Z) : (vanishingRingCon Z).mk' x = 0 := by
  rw [← map_zero (vanishingRingCon Z).mk']
  exact (vanishingRingCon Z).eq.mpr (RingConGen.Rel.of _ _ ⟨hx, rfl⟩)

omit [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Module F (Additive (PositiveRV O))]
  [Module F (Additive O.ValueGroupˣ)] [IsStrictOrderedModule F (Additive O.ValueGroupˣ)]
  [DenselyOrdered O.ValueGroupˣ] [Nontrivial O.ValueGroupˣ] in
private theorem oneObjRV_toGamma :
    (oneObjRV (S := S)).toGamma = oneObj (S := S) := by
  rw [← withUnitForm_toGamma (oneObj (S := S)) (fun _ => rfl)]
  have h : ({fun _ : Fin 1 => 1} : Set (Fin 1 → RV0 O)) = Oneset O := by
    ext x
    change x = (fun _ => 1) ↔ x 0 = 1
    exact ⟨fun hx => congrFun hx 0, fun hx => funext fun i => by
      rw [Fin.fin_one_eq_zero i, hx]⟩
  unfold oneObjRV
  congr 2
  unfold oneObj MuGammaRVObject.ofSet
  congr 1

omit [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Module F (Additive (PositiveRV O))]
  [Module F (Additive O.ValueGroupˣ)] [IsStrictOrderedModule F (Additive O.ValueGroupˣ)]
  [DenselyOrdered O.ValueGroupˣ] [Nontrivial O.ValueGroupˣ] in
private theorem rvooObjRV_toGamma :
    (rvooObjRV (S := S)).toGamma = RVooObj (S := S) neg := by
  rw [← withUnitForm_toGamma (RVooObj (S := S) neg) (fun _ => rfl)]
  rfl

private theorem levelPlusToRing_mem {C : GradedScissors.{u}} {k : ℕ} (x : C.LevelPlus k) :
    C.toRing (C.levelPlusToSemiring k x) ∈ C.ringHomogeneous k := by
  let f := C.toRing.toAddMonoidHom.comp (C.levelPlusToSemiring k)
  have h : (⊤ : AddSubmonoid (C.LevelPlus k)) ≤ (C.ringHomogeneous k).toAddSubmonoid.comap f := by
    rw [← GradedScissors.LevelPlus.closure_lpcls (C := C) k]
    apply AddSubmonoid.closure_le.mpr
    rintro _ ⟨U, rfl⟩
    change C.toRing (C.levelPlusToSemiring k (C.lpcls U)) ∈ C.ringHomogeneous k
    rw [GradedScissors.levelPlusToSemiring_lpcls, GradedScissors.toRing_cls]
    exact AddSubgroup.subset_closure ⟨U, rfl⟩
  exact h trivial

private theorem ringHomogeneous_image {C D : GradedScissors.{u}} {R : Type*} [Ring R]
    (k : ℕ) (f : C.Ring →+* R) (g : D.Ring →+* R)
    (l : D.LevelPlus k →+ C.LevelPlus k) (hl : Function.Surjective l)
    (h : ∀ U : D.Obj k, f (C.toRing (C.levelPlusToSemiring k (l (D.lpcls U)))) = g (D.rcls U)) :
    f '' (C.ringHomogeneous k : Set _) = g '' (D.ringHomogeneous k : Set _) := by
  let fₗ := f.toAddMonoidHom.comp (C.toRing.toAddMonoidHom.comp (C.levelPlusToSemiring k))
  let gₗ := g.toAddMonoidHom.comp (D.toRing.toAddMonoidHom.comp (D.levelPlusToSemiring k))
  have he : fₗ.comp l = gₗ := GradedScissors.LevelPlus.addHom_ext fun U => by
    change f (C.toRing (C.levelPlusToSemiring k (l (D.lpcls U)))) =
      g (D.toRing (D.levelPlusToSemiring k (D.lpcls U)))
    rw [GradedScissors.levelPlusToSemiring_lpcls, GradedScissors.toRing_cls]
    exact h U
  change ((C.ringHomogeneous k).map f.toAddMonoidHom : Set R) =
    ((D.ringHomogeneous k).map g.toAddMonoidHom : Set R)
  congr 1
  apply le_antisymm
  · rw [GradedScissors.ringHomogeneous, AddMonoidHom.map_closure]
    rw [AddSubgroup.closure_le]
    rintro _ ⟨_, ⟨U, rfl⟩, rfl⟩
    obtain ⟨x, hx⟩ := hl (C.lpcls U)
    refine ⟨D.toRing (D.levelPlusToSemiring k x), levelPlusToRing_mem x, ?_⟩
    change gₗ x = f (C.rcls U)
    rw [← he]
    change f (C.toRing (C.levelPlusToSemiring k (l x))) = _
    rw [hx, GradedScissors.levelPlusToSemiring_lpcls, GradedScissors.toRing_cls]
  · rw [GradedScissors.ringHomogeneous, AddMonoidHom.map_closure]
    rw [AddSubgroup.closure_le]
    rintro _ ⟨_, ⟨U, rfl⟩, rfl⟩
    exact ⟨_, levelPlusToRing_mem (l (D.lpcls U)), h U⟩

private theorem ringHomogeneous_mapsTo {C : GradedScissors.{u}} {R : Type*} [Ring R]
    (k : ℕ) (f : C.Ring →+* R) (A : AddSubgroup R) (h : ∀ U : C.Obj k, f (C.rcls U) ∈ A) :
    Set.MapsTo f (C.ringHomogeneous k : Set _) A := by
  have hh : C.ringHomogeneous k ≤ A.comap f.toAddMonoidHom := by
    rw [GradedScissors.ringHomogeneous, AddSubgroup.closure_le]
    exact Set.range_subset_iff.mpr h
  exact hh

include H fibers cov Γ in
/-- **Theorem 5.29**, for either Euler characteristic. Taking the geometric
characteristic gives `∫e^g`, and taking the bounded characteristic gives `∫e^b`.
Proposition 3.23 gives the descent through the quotient by `P`. -/
theorem theorem_5_29 :
    let c := vanishingRingCon {Pclass (S := S) neg}
    ∃ (integral : (muGammaVF S).Ring →+* c.Quotient)
      (eval : c.Quotient →+* lambdaTarget χ hV ⧸ retractionIdeal χ hV),
      eval.comp c.mk' = 𝔼 ∧ ∀ {k} (U : (muGammaRV M₀ S).Obj k),
        integral ((muGammaVF S).rcls (MuGammaRVObject.lift U)) =
          c.mk' ((muGammaRV M₀ S).rcls U) ∧
        (eval.comp integral) ((muGammaVF S).rcls (MuGammaRVObject.lift U)) =
          𝔼 ((muGammaRV M₀ S).rcls U) := by
  let G := muGammaRV M₀ S
  let V := muGammaVF S
  let c := vanishingRingCon {Pclass (S := S) neg}
  let e := (theorem_5_28_gamma H fibers cov Γ).choose
  have he {k : ℕ} (U : G.Obj k) := (theorem_5_28_gamma H fibers cov Γ).choose_spec U
  let f := c.mk'.comp G.toRing
  have hf : gammaIspRingCon S ≤ RingCon.ker f := by
    apply RingCon.ringConGen_le.mpr
    rintro _ _ ⟨a, b, hab, rfl, rfl⟩
    change RingCon.ker (f.comp (muRVToGammaSemiring S)) a b
    refine (show ispRingCon S ≤ RingCon.ker (f.comp (muRVToGammaSemiring S)) by
      rw [ispRingCon_eq_generated H.rv]
      apply RingCon.ringConGen_le.mpr
      rintro _ _ ⟨rfl, rfl⟩
      change c.mk' (G.toRing (muRVToGammaSemiring S _)) =
        c.mk' (G.toRing (muRVToGammaSemiring S _))
      rw [muRVToGammaSemiring_cls, muRVToGammaSemiring_cls, GradedScissors.toRing_cls,
        GradedScissors.toRing_cls, oneObjRV_toGamma, rvooObjRV_toGamma neg,
        ← sub_eq_zero, ← map_sub]
      exact vanishingRingCon_zero (Set.mem_singleton (Pclass (S := S) neg))) hab
  let integral := V.ringLift (((gammaIspRingCon S).lift f hf).comp e.toRingHom)
  have hv : c ≤ RingCon.ker 𝔼 :=
    vanishingRingCon_le_ker _ _ fun x hx => (Set.mem_singleton_iff.mp hx).symm ▸
      prop_3_23_P hv hs powers reps interpret defSharp witness lang semi affine laws sat pd
        B g agrees units clamp primitives base qe gsat pull neg hres trace cells smooth T
        separate hmul omin constRank χ hV ordinary unitLine
  let eval := c.lift 𝔼 hv
  refine ⟨integral, eval, RingCon.lift_comp_mk' hv, fun {_} U => ?_⟩
  have hU : integral (V.rcls (MuGammaRVObject.lift U)) = c.mk' (G.rcls U) := by
    rw [GradedScissors.ringLift_rcls, RingHom.comp_apply]
    change (gammaIspRingCon S).lift f hf (e (V.cls (MuGammaRVObject.lift U))) = _
    rw [he U, RingCon.lift_mk']
    exact congrArg c.mk' (GradedScissors.toRing_cls G U)
  exact ⟨hU, by rw [RingHom.comp_apply, hU, RingCon.lift_mk']⟩

include H fibers cov Γ in
/-- **Theorem 5.29**, proper Γ-forms. Remark 5.27 gives descent through the
ideal generated by the image of `J_var` under the forgetful ring map. -/
theorem theorem_5_29_diamond :
    let c := vanishingRingCon (muRVdbToGamma S '' (Jvar S : Set (muRVdb M₀ S).Ring))
    let V := muGammaVFDiamond S
    ∃ (integral : V.Ring →+* c.Quotient) (eval : c.Quotient →+* ℤ[X]),
      eval.comp c.mk' = 𝔼db ∧ ∀ {k} (U : (muGammaRVdb M₀ S).Obj k),
        let lift := V.toRing (V.levelPlusToSemiring k
          (gammaDiamondLiftLevel H cov Γ k ((muGammaRVdb M₀ S).lpcls U)))
        integral lift = c.mk' ((muGammaRVdb M₀ S).rcls U) ∧
        (eval.comp integral) lift = 𝔼db ((muGammaRVdb M₀ S).rcls U) := by
  let G := muGammaRVdb M₀ S
  let V := muGammaVFDiamond S
  let c := vanishingRingCon (muRVdbToGamma S '' (Jvar S : Set (muRVdb M₀ S).Ring))
  let e := (theorem_5_28_gamma_db H fibers cov Γ).choose
  have he {k : ℕ} (U : G.Obj k) := (theorem_5_28_gamma_db H fibers cov Γ).choose_spec U
  let f := c.mk'.comp G.toRing
  have forget : G.toRing.comp (muRVdbToGammaSemiring S) =
      (muRVdbToGamma S).comp (muRVdb M₀ S).toRing := by
    apply GradedScissors.semiringHom_ext (muRVdb M₀ S)
    intro k U
    change (muGammaRVdb M₀ S).toRing (muRVdbToGammaSemiring S ((muRVdb M₀ S).cls U)) =
      muRVdbToGamma S ((muRVdb M₀ S).toRing ((muRVdb M₀ S).cls U))
    rw [muRVdbToGammaSemiring_cls, GradedScissors.toRing_cls, GradedScissors.toRing_cls,
      muRVdbToGamma_rcls]
    rfl
  have hf : gammaIspDbRingCon S ≤ RingCon.ker f := by
    apply RingCon.ringConGen_le.mpr
    rintro _ _ ⟨a, b, hab, rfl, rfl⟩
    have hz : (muRVdb M₀ S).toRing a - (muRVdb M₀ S).toRing b ∈ Jvar S := by
      rw [← remark_5_27_db_ideal H]
      exact Ideal.subset_span ⟨a, b, hab, rfl⟩
    change c.mk' ((G.toRing.comp (muRVdbToGammaSemiring S)) a) =
      c.mk' ((G.toRing.comp (muRVdbToGammaSemiring S)) b)
    rw [forget, RingHom.comp_apply, RingHom.comp_apply, ← sub_eq_zero, ← map_sub, ← map_sub]
    exact vanishingRingCon_zero (Set.mem_image_of_mem (muRVdbToGamma S) hz)
  let integral := V.ringLift (((gammaIspDbRingCon S).lift f hf).comp e.toRingHom)
  have hv : c ≤ RingCon.ker 𝔼db :=
    vanishingRingCon_le_ker _ _ (by
      rintro _ ⟨x, hx, rfl⟩
      exact remark_5_27_eulerDB hv hs powers reps interpret defSharp witness lang semi
        affine laws sat pd B g agrees units clamp primitives base qe gsat pull neg hres trace
        cells smooth T separate hmul omin constRank χ hV ordinary unitLine x hx)
  let eval := c.lift 𝔼db hv
  refine ⟨integral, eval, RingCon.lift_comp_mk' hv, fun {k} U => ?_⟩
  let x := V.levelPlusToSemiring k (gammaDiamondLiftLevel H cov Γ k (G.lpcls U))
  have hU : integral (V.toRing x) = c.mk' (G.rcls U) := by
    rw [GradedScissors.ringLift_toRing, RingHom.comp_apply]
    change (gammaIspDbRingCon S).lift f hf (e x) = _
    rw [he U, RingCon.lift_mk']
    exact congrArg c.mk' (GradedScissors.toRing_cls G U)
  exact ⟨hU, by rw [RingHom.comp_apply, hU, RingCon.lift_mk']⟩

local notation "ordinaryFactorization" => theorem_5_29 hv hs powers reps interpret defSharp
  witness lang semi affine laws sat pd B g agrees units clamp primitives base qe gsat pull neg
  hres trace cells smooth T separate hmul omin constRank χ hV ordinary unitLine H fibers cov Γ

local notation "diamondFactorization" ψ => theorem_5_29_diamond hv hs powers reps interpret
  defSharp witness lang semi affine laws sat pd B g agrees units clamp primitives base qe gsat
  pull neg hres trace cells smooth T separate hmul omin constRank ψ hV ordinary unitLine H fibers cov
  Γ

/-- In degree `k`, the ordinary integral maps onto the image of the RV component,
and evaluation takes that component into the image of the degree-`k` part of the Euler target. -/
theorem theorem_5_29_homogeneous (k : ℕ) :
    let c := vanishingRingCon {Pclass (S := S) neg}
    let integral := (ordinaryFactorization).choose
    let eval := (ordinaryFactorization).choose_spec.choose
    let component := c.mk' '' ((muGammaRV M₀ S).ringHomogeneous k : Set _)
    integral '' ((muGammaVF S).ringHomogeneous k : Set _) = component ∧
      Set.MapsTo eval component
        (Ideal.Quotient.mk (retractionIdeal χ hV) '' (homogPart χ hV k : Set _)) := by
  dsimp only
  let c := vanishingRingCon {Pclass (S := S) neg}
  let integral := (ordinaryFactorization).choose
  let eval := (ordinaryFactorization).choose_spec.choose
  have h := (ordinaryFactorization).choose_spec.choose_spec
  refine ⟨ringHomogeneous_image k integral c.mk' (gammaLiftLevel H Γ k)
    (gammaLiftLevel_surjective H Γ k) (fun U => ?_), ?_⟩
  · rw [gammaLiftLevel_lpcls, GradedScissors.levelPlusToSemiring_lpcls, GradedScissors.toRing_cls]
    exact (h.2 U).1
  · rintro _ ⟨x, hx, rfl⟩
    change eval (c.mk' x) ∈ _
    rw [← RingHom.comp_apply, h.1]
    exact ringHomogeneous_mapsTo k 𝔼
      ((homogPart χ hV k).map (Ideal.Quotient.mk (retractionIdeal χ hV)).toAddMonoidHom)
      (fun U => by
        obtain ⟨b, hb, he⟩ := prop_3_23_graded hv hs powers reps interpret defSharp witness lang
          semi affine laws sat pd B g agrees units clamp primitives base qe gsat pull neg hres
          trace cells smooth T separate hmul omin constRank χ hV ordinary unitLine U
        exact ⟨b, hb, he.symm⟩) hx

/-- In degree `k`, the proper integral maps onto the image of the bounded RV component,
and its evaluation is an integer multiple of `X^k`. -/
theorem theorem_5_29_diamond_homogeneous (k : ℕ) :
    let c := vanishingRingCon (muRVdbToGamma S '' (Jvar S : Set (muRVdb M₀ S).Ring))
    let integral := (diamondFactorization χ).choose
    let eval := (diamondFactorization χ).choose_spec.choose
    let component := c.mk' '' ((muGammaRVdb M₀ S).ringHomogeneous k : Set _)
    integral '' ((muGammaVFDiamond S).ringHomogeneous k : Set _) = component ∧
      Set.MapsTo eval component (Set.range (Polynomial.monomial k : ℤ → ℤ[X])) := by
  dsimp only
  let c := vanishingRingCon (muRVdbToGamma S '' (Jvar S : Set (muRVdb M₀ S).Ring))
  let integral := (diamondFactorization χ).choose
  let eval := (diamondFactorization χ).choose_spec.choose
  have h := (diamondFactorization χ).choose_spec.choose_spec
  refine ⟨ringHomogeneous_image k integral c.mk' (gammaDiamondLiftLevel H cov Γ k)
    (gammaDiamondLiftLevel_surjective H cov Γ k) (fun U => (h.2 U).1),
    ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  change eval (c.mk' x) ∈ _
  rw [← RingHom.comp_apply, h.1]
  exact ringHomogeneous_mapsTo k 𝔼db (Polynomial.monomial k (R := ℤ)).toAddMonoidHom.range
    (fun U => by
      obtain ⟨n, hn⟩ := prop_3_31_graded hv hs powers reps interpret defSharp witness lang semi
        affine laws sat pd B g agrees units clamp primitives base qe gsat pull neg hres trace
        cells smooth T separate hmul omin constRank χ hV ordinary unitLine U
      exact ⟨n, hn.symm⟩) hx

local notation "𝔼dbAt" ψ => eulerRetractionDB hv hs powers reps interpret defSharp witness lang
    semi affine laws sat pd B g agrees units clamp primitives base qe gsat pull neg hres trace
    cells smooth T separate hmul omin constRank ψ hV ordinary unitLine

local notation "𝔼poly" ψ => RingHom.comp (eulerPoly ψ hV)
  (eulerRetractionSemiring hv hs powers reps interpret defSharp witness lang semi affine laws sat pd
    B g agrees units clamp primitives base qe gsat pull neg hres trace cells smooth T separate hmul
    omin constRank ψ hV ordinary unitLine)

local notation "baseG" => (fun t => base_valueCoordinate hv hs t (And.left (base t)))

include semi in
omit [DenselyOrdered O.ValueGroupˣ] in
private theorem lambdaIota_eulerPoly_independent
    (χ' : EulerCharacteristic (Additive O.ValueGroupˣ) JG) {r : ℕ}
    (U : MuValueObject (J := JS) A r) (hU : U.IsDoublyBounded) :
    eulerPoly χ hV (lambdaIotaHom χ hV interpret defSharp witness baseG hmul
      ((muGamma (J := JS) A F).cls U)) =
    eulerPoly χ' hV (lambdaIotaHom χ' hV interpret defSharp witness baseG hmul
      ((muGamma (J := JS) A F).cls U)) := by
  simp only [eulerPoly_apply, lambdaIotaHom, RingHom.comp_apply, lambdaInvolution_snd, lambdaHom_cls]
  change ((monomial r (U.lamE hmul χ interpret hV)).comp (-X)).map (EulerFn.totalIntegral χ hV) =
    ((monomial r (U.lamE hmul χ' interpret hV)).comp (-X)).map (EulerFn.totalIntegral χ' hV)
  rw [monomial_comp_neg, monomial_comp_neg]
  change (monomial r ((-1 : ℤ) ^ r • U.lamE hmul χ interpret hV)).map
      (EulerFn.totalIntegral χ hV) =
    (monomial r ((-1 : ℤ) ^ r • U.lamE hmul χ' interpret hV)).map
      (EulerFn.totalIntegral χ' hV)
  rw [Polynomial.map_monomial (EulerFn.totalIntegral χ hV),
    Polynomial.map_monomial (EulerFn.totalIntegral χ' hV)]
  simp only [map_zsmul]
  have hi := EulerFn.integral_eq_of_mem_genClosure χ χ' (EulerFn.mem_genClosure
    (fun D hD => semi D hD) _ (U.lamE_mem_fnDB interpret semi hmul χ hV hU))
  rw [← EulerFn.totalIntegral_apply] at hi
  change EulerFn.totalIntegral χ hV (U.lamE hmul χ interpret hV) =
    χ'.integral (fun x : Fin 1 → Additive O.ValueGroupˣ => U.lamFun χ (x 0)) at hi
  simp_rw [U.lamFun_eq_of_isDoublyBounded interpret semi hmul χ χ' hV hU] at hi
  exact congrArg (fun z => (-1 : ℤ) ^ r • monomial r z) hi

private theorem eulerPoly_ofSet_independent
    (χ' : EulerCharacteristic (Additive O.ValueGroupˣ) JG) {n : ℕ}
    (V : Set (Fin n → RV0 O)) (hVd : isRVSet M₀ S V) (hnz : ∀ x ∈ V, ∀ i, x i ≠ 0)
    (ω : (Fin n → RV0 O) → SignedValueGroup O)
    (hω : isRVSet M₀ S {w : Fin n ⊕ Fin 1 → RV0 O |
      w ∘ Sum.inl ∈ V ∧ signedValue O hO.out (w (.inr 0)) = ω (w ∘ Sum.inl)})
    {γ : Additive O.ValueGroupˣ} (hb : ∀ y ∈ V, ∀ i, |labelValue O (y i)| ≤ γ) :
    (𝔼poly χ) ((muGammaRV M₀ S).cls (MuGammaRVObject.ofSet V hVd hnz ω hω)) =
    (𝔼poly χ') ((muGammaRV M₀ S).cls (MuGammaRVObject.ofSet V hVd hnz ω hω)) := by
  have hA : isRVSet M₀ S (mixedValuePullback O hO.out (formGraph V ω)) := by
    rw [mixedValuePullback_formGraph]
    exact hω
  obtain ⟨N, p, hmono, hdisj, hcover⟩ := lemma_3_17_monomial v hv s hs P S B g agrees units clamp
    powers primitives base reps qe gsat pull neg (formGraph V ω) hA (fun q hq => hnz q.1 hq.1)
  rw [formGraph_projection] at hcover
  have himg (i : Fin N) : (p i).map '' (p i).domain ⊆ V := fun y hy => by
    have hy' : y ∈ ⋃ i, (p i).map '' (p i).domain := mem_iUnion.mpr ⟨i, hy⟩
    rwa [hcover] at hy'
  have hB (i : Fin N) : isRVSet M₀ S ((p i).map '' (p i).domain) :=
    isRVSet_image_of_graph (p i).map_definable
  rw [cls_ofSet_iUnion laws sat N hVd hnz ω hω (fun i => (p i).map '' (p i).domain) hB himg hdisj
    hcover, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨I, hI, σ, hσ, hIv, h⟩ := (p i).cls_eq_mul hv powers defSharp
    (definable_of_isRVSet_sharp hv hs powers interpret B g agrees units clamp primitives base qe)
    laws sat pd neg hnz hω (hmono i) (himg i) (hB i) _ _
  let W := MuValueObject.single I hI σ hσ
  obtain ⟨β, hβ⟩ := FiberedPiece.valueLabels_bounded hv powers (hmono i) (himg i) hb
  have hW : W.IsDoublyBounded := ⟨β, fun _ x j => hβ x.val (hIv ▸ x.property) j⟩
  let U := MuGammaRVObject.ofSet (p i).residueSet (p i).residueSet_definable
    (fun x hx j => ne_zero_of_positiveResidue ((p i).residueSet_pos x hx j)) (fun _ => 1)
    (isRVSet_unitForm (p i).residueSet_definable)
  have hU : U.IsResidue := by
    refine (rvObject_isResidue_iff _ _ _ _).mpr
      ((Set.finite_singleton (fun _ => (1 : SignedValueGroup O))).subset ?_)
    rintro _ ⟨x, rfl⟩
    exact funext fun j => signedLabel_of_positiveResidue ((p i).residueSet_pos _ x.property j)
  let res := (muGammaRES M₀ S).cls ⟨U, hU⟩
  have hrescls : (muGammaRV M₀ S).cls U =
      GradedScissors.fullInclusion (muGammaRV M₀ S) (fun U => U.IsResidue) res :=
    (GradedScissors.fullInclusion_cls (muGammaRV M₀ S) (fun U => U.IsResidue) ⟨U, hU⟩).symm
  have hvalcls : (muGammaRV M₀ S).cls (sharpObject defSharp hI σ hσ) =
      muGammaToRV hv hs powers reps interpret defSharp witness lang semi affine laws sat pd
        ((muGamma (J := JS) A F).cls W) := by
    rw [muGammaToRV_cls]
    exact (Fin.sum_univ_one (fun _ : Fin 1 =>
      (muGammaRV M₀ S).cls (sharpObject defSharp hI σ hσ))).symm
  rw [h, map_mul, map_mul]
  change (𝔼poly χ) ((muGammaRV M₀ S).cls U) * _ =
    (𝔼poly χ') ((muGammaRV M₀ S).cls U) * _
  rw [hrescls, hvalcls]
  simp only [RingHom.comp_apply, eulerRetractionSemiring_residue, eulerRetractionSemiring_value]
  congr 1
  · have hr (ψ : EulerCharacteristic (Additive O.ValueGroupˣ) JG) :
        eulerPoly ψ hV (phiHom ψ hV T separate witness ordinary baseG res) =
          eulerForgetRES ordinary ((muGammaRES M₀ S).toRing res) := by
      rw [← eulerPoly_phiRing ψ hV T separate witness ordinary baseG]
      unfold phiRing
      rw [GradedScissors.ringLift_toRing]
    rw [hr, hr]
  · exact lambdaIota_eulerPoly_independent (hv := hv) (hs := hs) (base := base)
      (interpret := interpret) (defSharp := defSharp) (witness := witness) (semi := semi)
      (B := B) (hmul := hmul) (χ := χ) (hV := hV) χ' W hW

private theorem eulerRetractionDB_independent
    (χ' : EulerCharacteristic (Additive O.ValueGroupˣ) JG) : 𝔼db = 𝔼dbAt χ' := by
  apply GradedScissors.ringHom_ext (muGammaRVdb M₀ S)
  intro k W
  simp only [eulerRetractionDB, RingHom.comp_apply, dbToRV_rcls, eulerRetractionRing_rcls]
  change (𝔼poly χ) ((muGammaRV M₀ S).cls W.1) = (𝔼poly χ') ((muGammaRV M₀ S).cls W.1)
  obtain ⟨γ, hγ⟩ := W.2
  obtain ⟨N, Q, hQ, hQW, hinj, -, hW⟩ := exists_injective_pieces laws sat W.1
  rw [hW, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [GradedScissors.cls_eq_of_iso (C := muGammaRV M₀ S)
    (isomorphic_ofSet_imageForm laws sat _ (hinj i))]
  apply eulerPoly_ofSet_independent
  rintro _ ⟨x, rfl⟩ j
  exact hγ ⟨x.val, hQW i x.property⟩ j

/-- The geometric and bounded specializations give the same proper Euler evaluation,
both on the RV quotient and after integration on VF. -/
theorem theorem_5_29_diamond_independent (χ' : EulerCharacteristic (Additive O.ValueGroupˣ) JG) :
    let integral := (diamondFactorization χ).choose
    let eval := (diamondFactorization χ).choose_spec.choose
    let integral' := (diamondFactorization χ').choose
    let eval' := (diamondFactorization χ').choose_spec.choose
    eval = eval' ∧ eval.comp integral = eval'.comp integral' := by
  dsimp only
  let c := vanishingRingCon (muRVdbToGamma S '' (Jvar S : Set (muRVdb M₀ S).Ring))
  let integral := (diamondFactorization χ).choose
  let eval := (diamondFactorization χ).choose_spec.choose
  let integral' := (diamondFactorization χ').choose
  let eval' := (diamondFactorization χ').choose_spec.choose
  have h := (diamondFactorization χ).choose_spec.choose_spec
  have h' := (diamondFactorization χ').choose_spec.choose_spec
  have hE : 𝔼db = 𝔼dbAt χ' := by apply eulerRetractionDB_independent
  refine ⟨RingCon.Quotient.hom_ext (c := c) (h.1.trans (hE.trans h'.1.symm)), ?_⟩
  let V := muGammaVFDiamond S
  let G := muGammaRVdb M₀ S
  apply GradedScissors.ringHom_ext V
  intro k U
  let f := (eval.comp integral).toAddMonoidHom.comp
    (V.toRing.toAddMonoidHom.comp (V.levelPlusToSemiring k))
  let f' := (eval'.comp integral').toAddMonoidHom.comp
    (V.toRing.toAddMonoidHom.comp (V.levelPlusToSemiring k))
  have hf : f.comp (gammaDiamondLiftLevel H cov Γ k) =
      f'.comp (gammaDiamondLiftLevel H cov Γ k) :=
    GradedScissors.LevelPlus.addHom_ext fun W =>
      ((h.2 W).2.trans (DFunLike.congr_fun hE (G.rcls W))).trans (h'.2 W).2.symm
  obtain ⟨x, hx⟩ := gammaDiamondLiftLevel_surjective H cov Γ k (V.lpcls U)
  have he := DFunLike.congr_fun hf x
  change f (gammaDiamondLiftLevel H cov Γ k x) = f' (gammaDiamondLiftLevel H cov Γ k x) at he
  rw [show gammaDiamondLiftLevel H cov Γ k x = V.lpcls U from hx] at he
  change (eval.comp integral) (V.toRing (V.levelPlusToSemiring k (V.lpcls U))) =
    (eval'.comp integral') (V.toRing (V.levelPlusToSemiring k (V.lpcls U))) at he
  rwa [GradedScissors.levelPlusToSemiring_lpcls, GradedScissors.toRing_cls] at he

end Euler

end IntegrationTCVF.Section5
