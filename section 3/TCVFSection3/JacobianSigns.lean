module

public import TCVFSection3.ResidueReflections
public import Section3.RegularOrientation
public import Section3.IteratedReduction
import all Section3.RegularOrientation
import all Section3.IteratedReduction
import all Section3.TorsorRegularity

/-!
# The sign of the Jacobian determinant on definable pieces

For a definable injective map `g` on a definable set `X` in a model of an o-minimal theory of
ordered fields, the points where all partial derivatives exist and the Jacobian determinant is
positive, resp. negative, form definable sets, and the rest of `X` has empty interior
(`HasJacobianSignPieces`). This follows from generic smoothness and the first paper's
constant-rank fibres (`hasJacobianSignPieces_of_constantRank`).
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 FirstOrder FirstOrder.Language Set

variable {N : Type*} [Field N] [LinearOrder N] [IsStrictOrderedRing N] [TopologicalSpace N]
  [OrderTopology N] {L : Language} [L.Structure N]

/-- All first partial derivatives of `g` exist at `y`. -/
@[expose] def HasAllPartials {n : ℕ} (g : (Fin n → N) → Fin n → N) (y : Fin n → N) : Prop :=
  ∀ a b, ∃ d, HasOrderDerivativeAt (fun t => g (Function.update y b t) a) (y b) d

/-- The points of `X` where `g` has partial derivatives with Jacobian determinant of sign `ε`. -/
@[expose] def jacobianSignLocus {n : ℕ} (g : (Fin n → N) → Fin n → N) (X : Set (Fin n → N))
    (ε : SignType) : Set (Fin n → N) :=
  {y | y ∈ X ∧ HasAllPartials g y ∧ SignType.sign (orderJacobian g y).det = ε}

/-- The paper's form of the orientation input: off a set with empty interior, a definable
injective map has a Jacobian of constant sign on each of two definable pieces. -/
@[expose] def HasJacobianSignPieces (L : Language) (N : Type*) [Field N] [LinearOrder N]
    [IsStrictOrderedRing N] [TopologicalSpace N] [OrderTopology N] [L.Structure N] : Prop :=
  ∀ {n : ℕ} (A : Set N) (X : Set (Fin n → N)) (g : (Fin n → N) → Fin n → N),
    A.Definable L X → A.DefinableMap L g → InjOn g X →
    A.Definable L (jacobianSignLocus g X 1) ∧ A.Definable L (jacobianSignLocus g X (-1)) ∧
      interior (X \ (jacobianSignLocus g X 1 ∪ jacobianSignLocus g X (-1))) = ∅

/-- A point of the regular locus of order one has partials and an invertible Jacobian. -/
theorem hasAllPartials_of_mem_regularLocus {n : ℕ} {g : (Fin n → N) → Fin n → N}
    {y : Fin n → N} (hy : y ∈ regularLocus g 1) :
    HasAllPartials g y ∧ (orderJacobian g y).det ≠ 0 := by
  obtain ⟨W, -, hyW, J', hrank⟩ := hy
  refine ⟨fun a b => ⟨J'.entry [b] y a, ?_⟩, ?_⟩
  · have h := J'.derivative [] (by simp) y hyW b a
    rw [J'.base] at h
    exact h
  · rw [orderJacobian_eq_jet J' hyW]
    exact (square_rank_iff_det_ne_zero (J'.jacobian y)).mp (by rw [hrank]; simp)

/-- The interior part: from generic smoothness and the constant rank theorem. -/
theorem interior_sdiff_jacobianSignLocus_eq_empty (smooth : HasOMinimalGenericSmoothness L N)
    (rank : HasConstantRankFibers L N) {n : ℕ} {A : Set N} {X : Set (Fin n → N)}
    {g : (Fin n → N) → Fin n → N} (hg : A.DefinableMap L g) (hinj : InjOn g X) :
    interior (X \ (jacobianSignLocus g X 1 ∪ jacobianSignLocus g X (-1))) = ∅ := by
  have dg : (univ : Set N).DefinableMap L g := fun j => (hg j).mono (subset_univ _)
  have linj : LocallyInjectiveOn g X := fun y _ =>
    ⟨univ, isOpen_univ, mem_univ _, fun a ha b hb h => hinj ha.1 hb.1 h⟩
  have hdim := ((ominimal_generic_regularity L (n := n) (fun p g dg => smooth p g dg)
    (fun p g dg => rank p g dg)).2 0 g X dg linj).1
  have hsub : X \ (jacobianSignLocus g X 1 ∪ jacobianSignLocus g X (-1)) ⊆
      X \ regularLocus g (0 + 1) := by
    rintro y ⟨hyX, hy⟩
    refine ⟨hyX, fun hreg => hy ?_⟩
    obtain ⟨hp, hdet⟩ := hasAllPartials_of_mem_regularLocus hreg
    rcases lt_or_gt_of_ne hdet with h | h
    · exact Or.inr ⟨hyX, hp, sign_neg h⟩
    · exact Or.inl ⟨hyX, hp, sign_pos h⟩
  exact eq_empty_of_subset_empty
    ((interior_mono hsub).trans (dimensionWithBot_lt_arity_iff.mp hdim).subset)

section Definability

variable (F : OrderedFieldTerms L) (hF : InterpretsOrderedFieldTerms (A := N) F) {A : Set N}
include hF

omit [IsStrictOrderedRing N] [TopologicalSpace N] [OrderTopology N] in
theorem fieldDefinableFun_finsetSum {I ι : Type*} (s : Finset ι) {f : ι → (I → N) → N}
    (hf : ∀ i, A.DefinableFun L (f i)) : A.DefinableFun L (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using fieldDefinableFun_zero F hF (A := A) (I := I)
  | insert j s hj ih =>
    simpa only [Finset.sum_insert hj] using fieldDefinableFun_add F hF (hf j) ih

omit [IsStrictOrderedRing N] [TopologicalSpace N] [OrderTopology N] in
theorem fieldDefinableFun_finsetProd {I ι : Type*} (s : Finset ι) {f : ι → (I → N) → N}
    (hf : ∀ i, A.DefinableFun L (f i)) : A.DefinableFun L (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using fieldDefinableFun_one F hF (A := A) (I := I)
  | insert j s hj ih =>
    simpa only [Finset.prod_insert hj] using fieldDefinableFun_mul F hF (hf j) ih

omit [IsStrictOrderedRing N] [TopologicalSpace N] [OrderTopology N] in
/-- The determinant of a matrix of definable functions is definable. -/
theorem fieldDefinableFun_det {I : Type*} {n : ℕ} {M : Fin n → Fin n → (I → N) → N}
    (hM : ∀ i j, A.DefinableFun L (M i j)) :
    A.DefinableFun L (fun x => (Matrix.of fun i j => M i j x).det) := by
  simp only [Matrix.det_apply, Matrix.of_apply]
  refine fieldDefinableFun_finsetSum F hF _ fun σ => ?_
  have hp := fieldDefinableFun_finsetProd F hF Finset.univ fun i => hM (σ i) i
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · simpa only [h, one_smul] using hp
  · have := fieldDefinableFun_sub F hF (fieldDefinableFun_zero F hF) hp
    simpa only [h, Units.neg_smul, one_smul, zero_sub] using this

omit [TopologicalSpace N] [OrderTopology N] in
theorem definable_hasAllPartials {n : ℕ} {g : (Fin n → N) → Fin n → N}
    (hg : A.DefinableMap L g) : A.Definable L {y | HasAllPartials g y} := by
  have := definable_iInter_of_finite fun a : Fin n => definable_iInter_of_finite fun b : Fin n =>
    definable_exists_orderPartial F hF (fun y => g y a) (hg a) b
  convert this using 1
  ext y
  simp [HasAllPartials]

theorem definableFun_det_orderJacobian {n : ℕ} {g : (Fin n → N) → Fin n → N}
    (hg : A.DefinableMap L g) : A.DefinableFun L (fun y => (orderJacobian g y).det) :=
  fieldDefinableFun_det F hF fun i j => definable_orderPartial F hF (fun x => g x i) (hg i) j

theorem definable_jacobianSignLocus {n : ℕ} {X : Set (Fin n → N)} {g : (Fin n → N) → Fin n → N}
    (hX : A.Definable L X) (hg : A.DefinableMap L g) :
    A.Definable L (jacobianSignLocus g X 1) ∧ A.Definable L (jacobianSignLocus g X (-1)) := by
  have hd := definableFun_det_orderJacobian F hF hg
  have h0 := fieldDefinableFun_zero F hF (A := A) (I := Fin n)
  have hpos := definable_lt_of_fun F hF h0 hd
  have hneg := definable_lt_of_fun F hF hd h0
  have hP := definable_hasAllPartials F hF hg
  constructor
  · convert hX.inter (hP.inter hpos) using 1
    ext y
    simp [jacobianSignLocus, sign_eq_one_iff]; tauto
  · convert hX.inter (hP.inter hneg) using 1
    ext y
    simp [jacobianSignLocus, sign_eq_neg_one_iff]; tauto

/-- **The paper's orientation input from generic smoothness and the constant rank theorem.** -/
theorem hasJacobianSignPieces_of_constantRank (smooth : HasOMinimalGenericSmoothness L N)
    (rank : HasConstantRankFibers L N) : HasJacobianSignPieces L N := by
  intro n A X g hX hg hinj
  obtain ⟨h1, h2⟩ := definable_jacobianSignLocus F hF hX hg
  exact ⟨h1, h2, interior_sdiff_jacobianSignLocus_eq_empty smooth rank hg hinj⟩

end Definability

end IntegrationTCVF.Section3
