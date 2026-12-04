module

public import TCVFSection3.EulerBounded
public import TCVFSection3.TensorMap

/-!
# Notation 3.29 · `λ` on `μΓ^db[*]`

An object `(I, ω)` of `μΓ[k]` is doubly bounded when `I` is (Definition 3.26,
`MuValueObject.IsDoublyBounded`); they form the full subcategory `μΓ^db[*]` (`muGammaDB`). On such
an object:

* the volume form is bounded (`MuValueObject.form_bounded`): its graph is definable, so on each sign
  stratum it is a function definable over the base on a bounded set (`bounded_of_graph`);
* hence `λ_I` has doubly bounded support (`MuValueObject.lamE_mem_fnDB`);
* `λ_I` does not depend on the Euler characteristic (`MuValueObject.lamFun_eq_of_isDoublyBounded`):
  its values are Euler characteristics of bounded fibres of families definable over the base
  (`EulerCharacteristic.chi_fiber_eq`).

So `λ` restricts to `λ^db : K₊ μΓ^db[*] → ℤ|Γ| ⊕ X fn^db(|Γ|, ℤ)[X]` (`lambdaDB`), and the
homomorphisms obtained from `χ_{Γ,g}` and `χ_{Γ,b}` are the same under the identification of their
targets by `fn^db(χ) ≅ fn^db(χ')` (`lambdaDB_indep`): there is only one such homomorphism.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
open GeneralizedEuler.Section5 GeneralizedEuler.Section4.ValueObject FirstOrder Set Polynomial
open GeneralizedEuler.Section4.Polyhedral

variable {K F : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]

section LambdaDB

variable [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Module F (Additive O.ValueGroupˣ)]
  {JG JS : Language} [JG.Structure O.ValueGroupˣ] [JS.Structure (SignedValueGroup O)]
  {Gm : Submodule F (Additive O.ValueGroupˣ)} {A : Set (SignedValueGroup O)}

attribute [local instance] lambdaRingAdditiveStructure lambdaHomSignedStructure

/-- **Definition 3.26 for `μΓ[k]`**: `(I, ω)` is doubly bounded when `I` is: the coordinates of its
points have `|·| ≤ γ` for some `γ`. -/
@[expose]
def MuValueObject.IsDoublyBounded {k : ℕ} (U : MuValueObject (J := JS) A k) : Prop :=
  ∃ γ : Additive O.ValueGroupˣ, ∀ t (x : U.piece t) i, |Additive.ofMul (x.val i).2| ≤ γ

variable (A F) in
/-- The presentation of `K₊ μΓ^db[*]` (Definition 3.26). -/
@[expose]
def muGammaDB : GradedScissors :=
  (muGamma (J := JS) A F).full fun U => MuValueObject.IsDoublyBounded U

variable [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] [Nontrivial O.ValueGroupˣ]
  (interpret : SignedInterpretation (J := JG) (H := JS) (Gm : Set (Additive O.ValueGroupˣ)) A)
  (semi : ∀ {k} (D : Set (Fin k → Additive O.ValueGroupˣ)),
    (Gm : Set (Additive O.ValueGroupˣ)).Definable JG D → SemilinearOver Gm D)

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
include interpret semi in
/-- **The paper's lemma that the definable images of doubly bounded sets are doubly bounded, in the
sort `Γ`**: if a definable `E ⊆ Γ^{k+1}` is the graph of a function of the first `k` coordinates and
these are doubly bounded on `E`, so is the last one. On each sign stratum `E` is a function
definable over the base on a bounded set (`bounded_of_graph`). -/
theorem signed_bounded_of_graph {k : ℕ} {E : Set (Fin (k + 1) → SignedValueGroup O)}
    (hE : A.Definable JS E)
    (hfun : ∀ v ∈ E, ∀ v' ∈ E, Fin.init v = Fin.init v' → v (Fin.last k) = v' (Fin.last k))
    {γ : Additive O.ValueGroupˣ}
    (hγ : ∀ v ∈ E, ∀ i, |Additive.ofMul (v (Fin.castSucc i)).2| ≤ γ) :
    ∃ b : Additive O.ValueGroupˣ, ∀ v ∈ E, |Additive.ofMul (v (Fin.last k)).2| ≤ b := by
  classical
  let sv (σ : Fin (k + 1) → SignTypeˣ) (w : Fin (k + 1) → Additive O.ValueGroupˣ) :
      Fin (k + 1) → SignedValueGroup O := fun i => (σ i, (w i).toMul)
  have hbound (σ : Fin (k + 1) → SignTypeˣ) :
      ∃ b : Additive O.ValueGroupˣ, ∀ y a,
        Fin.snoc (α := fun _ => Additive O.ValueGroupˣ) y a ∈ stratum σ E → |a| ≤ b := by
    refine bounded_of_graph (F := F) semi (definable_stratum interpret hE σ)
      (fun y a a' ha ha' => ?_) ⟨max γ 0, le_max_right _ _, fun y hy i => ?_⟩
    · have h1 : sv σ (Fin.snoc (α := fun _ => Additive O.ValueGroupˣ) y a) ∈ E := ha
      have h2 : sv σ (Fin.snoc (α := fun _ => Additive O.ValueGroupˣ) y a') ∈ E := ha'
      have h := hfun _ h1 _ h2 (funext fun i => by simp [sv, Fin.init, Fin.snoc_castSucc])
      simp only [sv, Fin.snoc_last] at h
      exact congrArg Additive.ofMul (congrArg Prod.snd h)
    · obtain ⟨a, ha⟩ := hy
      have h1 : sv σ (Fin.snoc (α := fun _ => Additive O.ValueGroupˣ) y a) ∈ E := ha
      have := hγ _ h1 i
      simp only [sv, Fin.snoc_castSucc] at this
      exact this.trans (le_max_left _ _)
  choose b hb using hbound
  refine ⟨∑ σ, |b σ|, fun v hv => ?_⟩
  let σ : Fin (k + 1) → SignTypeˣ := fun i => (v i).1
  let y : Fin k → Additive O.ValueGroupˣ := fun i => Additive.ofMul (v (Fin.castSucc i)).2
  have hv' : sv σ (Fin.snoc (α := fun _ => Additive O.ValueGroupˣ) y
      (Additive.ofMul (v (Fin.last k)).2)) = v := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [sv, σ, Fin.snoc_last]
    · simp [sv, σ, y, Fin.snoc_castSucc]
  have hmem : Fin.snoc (α := fun _ => Additive O.ValueGroupˣ) y
      (Additive.ofMul (v (Fin.last k)).2) ∈ stratum σ E := by
    change sv σ _ ∈ E
    rw [hv']
    exact hv
  calc |Additive.ofMul (v (Fin.last k)).2| ≤ b σ := hb σ y _ hmem
    _ ≤ |b σ| := le_abs_self _
    _ ≤ ∑ σ', |b σ'| := Finset.single_le_sum (f := fun σ' => |b σ'|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ σ)

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
include interpret semi in
/-- **The volume form of a doubly bounded object of `μΓ` is bounded**: its graph on each piece is a
definable function of the doubly bounded coordinates (`signed_bounded_of_graph`). -/
theorem MuValueObject.form_bounded {k : ℕ} (U : MuValueObject (J := JS) A k)
    (hU : U.IsDoublyBounded) :
    ∃ b : Additive O.ValueGroupˣ, ∀ t (x : U.piece t), |Additive.ofMul (U.form t x).2| ≤ b := by
  classical
  obtain ⟨γ, hγ⟩ := hU
  have hbound (t : Fin U.tags) : ∃ b : Additive O.ValueGroupˣ,
      ∀ v ∈ {v : Fin (k + 1) → SignedValueGroup O | ∃ x : U.piece t, x.val = Fin.init v ∧
        v (Fin.last k) = U.form t x}, |Additive.ofMul (v (Fin.last k)).2| ≤ b := by
    refine signed_bounded_of_graph (F := F) interpret semi (U.form_definable t)
      (fun v hv v' hv' hvv => ?_) (γ := γ) (fun v hv i => ?_)
    · obtain ⟨x, hx, hxv⟩ := hv
      obtain ⟨x', hx', hxv'⟩ := hv'
      rw [hxv, hxv', show x = x' from Subtype.ext (hx.trans (hvv.trans hx'.symm))]
    · obtain ⟨x, hx, -⟩ := hv
      have := hγ t x i
      rwa [hx] at this
  choose b hb using hbound
  refine ⟨∑ t, |b t|, fun t x => ?_⟩
  have hmem : Fin.snoc (α := fun _ => SignedValueGroup O) x.val (U.form t x) ∈
      {v : Fin (k + 1) → SignedValueGroup O | ∃ x : U.piece t, x.val = Fin.init v ∧
        v (Fin.last k) = U.form t x} :=
    ⟨x, by simp [Fin.init_snoc], by simp [Fin.snoc_last]⟩
  have h := hb t _ hmem
  rw [Fin.snoc_last] at h
  calc |Additive.ofMul (U.form t x).2| ≤ b t := h
    _ ≤ |b t| := le_abs_self _
    _ ≤ ∑ t', |b t'| := Finset.single_le_sum (f := fun t' => |b t'|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ t)

variable (hmul : A.Definable JS {v : Fin 3 → SignedValueGroup O | v 2 = v 0 * v 1})
  (χ χ' : EulerCharacteristic (Additive O.ValueGroupˣ) JG) (hV : OrderedValueData JG Gm.toAddSubgroup)

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
include interpret semi in
/-- **`λ_I` has doubly bounded support for a doubly bounded `(I, ω)`**: `|μ_I(γ)| = |ω(γ)| + Σ|γ_i|`
is bounded on `I`. -/
theorem MuValueObject.lamE_mem_fnDB {k : ℕ} (U : MuValueObject (J := JS) A k)
    (hU : U.IsDoublyBounded) :
    U.lamE hmul χ interpret hV ∈ (EulerFn.fnDB : Subring (EulerFn χ hV)) := by
  classical
  obtain ⟨γ, hγ⟩ := hU
  obtain ⟨b, hb⟩ := U.form_bounded interpret semi ⟨γ, hγ⟩
  refine ⟨|b| + ∑ _i : Fin k, |γ|, fun s hs => ?_⟩
  change U.lamFun χ s ≠ 0 at hs
  obtain ⟨t, x, hx, hxs⟩ : ∃ t, (U.levelSet t s).Nonempty := by
    by_contra h
    apply hs
    unfold MuValueObject.lamFun
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [Set.not_nonempty_iff_eq_empty.mp fun h' => h ⟨t, h'⟩]
    exact signedChi_empty χ
  rw [← hxs]
  change |Additive.ofMul (U.form t ⟨x, hx⟩ * ∏ i, x i).2| ≤ _
  rw [Prod.snd_mul, Prod.snd_prod, ofMul_mul, ofMul_prod]
  calc |Additive.ofMul (U.form t ⟨x, hx⟩).2 + ∑ i, Additive.ofMul (x i).2|
      ≤ |Additive.ofMul (U.form t ⟨x, hx⟩).2| + |∑ i, Additive.ofMul (x i).2| := abs_add_le _ _
    _ ≤ |b| + ∑ _i : Fin k, |γ| := by
      refine add_le_add ((hb t ⟨x, hx⟩).trans (le_abs_self b)) ?_
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      exact (hγ t ⟨x, hx⟩ i).trans (le_abs_self γ)

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
include interpret hmul semi hV in
/-- **Notation 3.29: `λ_I` does not depend on the Euler characteristic for a doubly bounded
`(I, ω)`**: its values are the Euler characteristics of the bounded fibres of the families
`levelFamily`, definable over the base. -/
theorem MuValueObject.lamFun_eq_of_isDoublyBounded {k : ℕ} (U : MuValueObject (J := JS) A k)
    (hU : U.IsDoublyBounded) (s : Additive O.ValueGroupˣ) : U.lamFun χ s = U.lamFun χ' s := by
  classical
  obtain ⟨γ, hγ⟩ := hU
  unfold MuValueObject.lamFun signedChi
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun σ _ => ?_
  have h := U.stratum_levelSet t σ (fun _ => s)
  change stratum σ (U.levelSet t s) = _ at h
  rw [h]
  refine χ.chi_fiber_eq hV χ' semi k (U.levelFamily t σ)
    (U.definable_levelFamily interpret hmul t σ) (fun _ => s)
    ⟨max γ 0, le_max_right _ _, fun y hy i => ?_⟩
  rw [← h] at hy
  obtain ⟨hy', -⟩ := hy
  exact (hγ t ⟨_, hy'⟩ i).trans (le_max_left _ _)

end LambdaDB

/-! ### The homomorphism `λ^db` -/

namespace GradedScissors

universe u

/-- A homomorphism out of a presented semiring lands in a subsemiring if the classes do. -/
theorem mem_of_cls (C : GradedScissors.{u}) {R : Type*} [_root_.Semiring R] (f : C.Semiring →+* R)
    (T : Subsemiring R) (h : ∀ {k : ℕ} (U : C.Obj k), f (C.cls U) ∈ T) (x : C.Semiring) :
    f x ∈ T := by
  obtain ⟨a, rfl⟩ := RingCon.mk'_surjective (c := ringConGen (C.Rel ℕ)) x
  induction a using FreeAlgebra.induction with
  | grade0 r =>
    rw [eq_natCast (algebraMap ℕ (FreeAlgebra ℕ C.Generator)) r, map_natCast, map_natCast]
    exact natCast_mem T r
  | grade1 g' => exact h g'.2
  | mul a b ha hb =>
    rw [map_mul, map_mul]
    exact mul_mem ha hb
  | add a b ha hb =>
    rw [map_add, map_add]
    exact add_mem ha hb

/-- Two homomorphisms out of a presented Grothendieck ring that agree on the classes are equal. -/
theorem ringHom_ext (C : GradedScissors.{u}) {R : Type*} [_root_.Ring R] {f g : C.Ring →+* R}
    (h : ∀ {k : ℕ} (U : C.Obj k), f (C.rcls U) = g (C.rcls U)) : f = g := by
  refine RingHom.ext fun x => ?_
  obtain ⟨a, rfl⟩ := RingCon.mk'_surjective (c := ringConGen (C.Rel ℤ)) x
  induction a using FreeAlgebra.induction with
  | grade0 r =>
    rw [eq_intCast (algebraMap ℤ (FreeAlgebra ℤ C.Generator)) r, map_intCast, map_intCast,
      map_intCast]
  | grade1 g' => exact h g'.2
  | mul a b ha hb => rw [map_mul, map_mul, map_mul, ha, hb]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]

end GradedScissors

section LambdaDBHom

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

omit [LinearOrder K] [IsStrictOrderedRing K] hO [LinearOrder F] [IsStrictOrderedRing F]
  [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] [Nontrivial O.ValueGroupˣ] in
/-- `ι(a) ∈ ℤ|Γ|`. -/
theorem iotaHom_mem_ptRing (a : MonoidAlgebra ℤ (baseSignedGroup F Gm)) :
    iotaHom χ hV a ∈ EulerFn.ptRing χ hV := by
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    rw [MonoidAlgebra.of_apply, iotaHom_single]
    exact Subring.subset_closure ⟨⟨_, g.property⟩, rfl⟩
  | add f g hf hg =>
    rw [map_add]
    exact add_mem hf hg
  | smul r f hf =>
    rw [map_zsmul]
    exact zsmul_mem hf r

include defSharp witness base interpret semi in
/-- The image of a doubly bounded class under `λ` lies in `ℤ|Γ| ⊕ X fn^db(|Γ|, ℤ)[X]`. -/
theorem lambdaHom_snd_mem_dbTarget (x : (muGammaDB (JS := JS) F A).Semiring) :
    ((lambdaHom defSharp witness base hmul χ interpret hV)
      (GradedScissors.fullInclusion (muGamma (J := JS) A F) (fun U => U.IsDoublyBounded) x)).val.2 ∈
      dbTarget χ hV := by
  refine GradedScissors.mem_of_cls (muGammaDB (JS := JS) F A)
    ((RingHom.snd _ _).comp ((lambdaTarget χ hV).subtype.comp
      ((lambdaHom defSharp witness base hmul χ interpret hV).comp
        (GradedScissors.fullInclusion (muGamma (J := JS) A F) (fun U => U.IsDoublyBounded)))))
    (dbTarget χ hV).toSubsemiring (fun {k} U => ?_) x
  change ((lambdaHom defSharp witness base hmul χ interpret hV)
    (GradedScissors.fullInclusion (muGamma (J := JS) A F) (fun U => U.IsDoublyBounded)
      ((muGammaDB (JS := JS) F A).cls U))).val.2 ∈ dbTarget χ hV
  rw [show GradedScissors.fullInclusion (muGamma (J := JS) A F) (fun U => U.IsDoublyBounded)
      ((muGammaDB (JS := JS) F A).cls U) = (muGamma (J := JS) A F).cls U.1 from
    GradedScissors.fullInclusion_cls (muGamma (J := JS) A F) (fun U => MuValueObject.IsDoublyBounded U) U,
    lambdaHom_cls defSharp witness base hmul χ interpret hV U.1]
  change monomial k (U.1.lamE hmul χ interpret hV) ∈ dbTarget χ hV
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [monomial_zero_left]
    refine C_mem_dbTarget χ hV ?_
    have h := U.1.iota_deg0 defSharp witness base hmul χ interpret hV
    rw [coeff_monomial, ite_pos_eq rfl] at h
    rw [← h]
    exact iotaHom_mem_ptRing χ hV _
  · exact monomial_mem_dbTarget χ hV hk.ne' (U.1.lamE_mem_fnDB interpret semi hmul χ hV U.2)

/-- **Notation 3.29: `λ^db : K₊ μΓ^db[*] → ℤ|Γ| ⊕ X fn^db(|Γ|, ℤ)[X]`**, the restriction of `λ`
with the constant term pushed to `ℤ|Γ|`. -/
@[expose]
def lambdaDB : (muGammaDB (JS := JS) F A).Semiring →+* dbTarget χ hV :=
  ((RingHom.snd _ _).comp ((lambdaTarget χ hV).subtype.comp
    ((lambdaHom defSharp witness base hmul χ interpret hV).comp
      (GradedScissors.fullInclusion (muGamma (J := JS) A F) (fun U => U.IsDoublyBounded))))).codRestrict
    (dbTarget χ hV) (lambdaHom_snd_mem_dbTarget defSharp witness base hmul χ interpret hV semi)

theorem lambdaDB_cls {k : ℕ} (U : (muGammaDB (JS := JS) F A).Obj k) :
    (lambdaDB defSharp witness base hmul χ interpret hV semi ((muGammaDB (JS := JS) F A).cls U)).val =
      monomial k (U.1.lamE hmul χ interpret hV) := by
  change ((lambdaHom defSharp witness base hmul χ interpret hV)
    (GradedScissors.fullInclusion (muGamma (J := JS) A F) (fun U => U.IsDoublyBounded)
      ((muGammaDB (JS := JS) F A).cls U))).val.2 = _
  rw [show GradedScissors.fullInclusion (muGamma (J := JS) A F) (fun U => U.IsDoublyBounded)
      ((muGammaDB (JS := JS) F A).cls U) = (muGamma (J := JS) A F).cls U.1 from
    GradedScissors.fullInclusion_cls (muGamma (J := JS) A F) (fun U => MuValueObject.IsDoublyBounded U) U,
    lambdaHom_cls defSharp witness base hmul χ interpret hV U.1]
  rfl

include defSharp witness base interpret semi hmul in
/-- **Notation 3.29: there is only one `λ^db`**: the homomorphisms obtained from two Euler
characteristics have the same coefficients, as functions on `|Γ|`. -/
theorem lambdaDB_indep (x : (muGammaDB (JS := JS) F A).Semiring) (n : ℕ) :
    ((lambdaDB defSharp witness base hmul χ interpret hV semi x).val.coeff n).toFun =
      ((lambdaDB defSharp witness base hmul χ' interpret hV semi x).val.coeff n).toFun := by
  classical
  obtain ⟨a, rfl⟩ := RingCon.mk'_surjective (c := ringConGen ((muGammaDB (JS := JS) F A).Rel ℕ)) x
  induction a using FreeAlgebra.induction generalizing n with
  | grade0 r =>
    rw [eq_natCast (algebraMap ℕ (FreeAlgebra ℕ (muGammaDB (JS := JS) F A).Generator)) r]
    simp only [map_natCast]
    induction r with
    | zero =>
      simp only [Nat.cast_zero, ZeroMemClass.coe_zero, coeff_zero]
      rfl
    | succ r ih =>
      simp only [Nat.cast_succ, Subring.coe_add, Subring.coe_one, coeff_add, coeff_one]
      funext s
      rw [EulerFn.add_toFun, EulerFn.add_toFun, congrFun ih s]
      split_ifs <;> rfl
  | grade1 g' =>
    obtain ⟨k, U⟩ := g'
    change ((lambdaDB defSharp witness base hmul χ interpret hV semi
      ((muGammaDB (JS := JS) F A).cls U)).val.coeff n).toFun =
      ((lambdaDB defSharp witness base hmul χ' interpret hV semi
        ((muGammaDB (JS := JS) F A).cls U)).val.coeff n).toFun
    rw [lambdaDB_cls, lambdaDB_cls, coeff_monomial, coeff_monomial]
    split_ifs
    · funext s
      exact U.1.lamFun_eq_of_isDoublyBounded interpret semi hmul χ χ' hV U.2 s
    · rfl
  | add a b ha hb =>
    rw [map_add, map_add, map_add, Subring.coe_add, Subring.coe_add, coeff_add, coeff_add]
    funext s
    rw [EulerFn.add_toFun, EulerFn.add_toFun, ha, hb]
  | mul a b ha hb =>
    rw [map_mul, map_mul, map_mul, Subring.coe_mul, Subring.coe_mul, coeff_mul, coeff_mul]
    funext s
    rw [EulerFn.sum_toFun, EulerFn.sum_toFun]
    refine Finset.sum_congr rfl fun ij _ => ?_
    have hdb : ((lambdaDB defSharp witness base hmul χ interpret hV semi
        ((ringConGen ((muGammaDB (JS := JS) F A).Rel ℕ)).mk' a)).val.coeff ij.1) ∈
        (EulerFn.fnDB : Subring (EulerFn χ hV)) := (lambdaDB defSharp witness base hmul χ
          interpret hV semi ((ringConGen ((muGammaDB (JS := JS) F A).Rel ℕ)).mk' a)).prop.2 _
    rw [EulerFn.mul_toFun_eq_of_isDB hV χ χ' semi hdb s]
    congr 2
    · exact EulerFn.ext fun t => congrFun (ha ij.1) t
    · exact EulerFn.ext fun t => congrFun (hb ij.2) t

end LambdaDBHom

end IntegrationTCVF.Section3
