module

public import TCVFSection3.Remark35Groupoid
public import TCVFSection3.ProductHoms
public import Mathlib.LinearAlgebra.Matrix.Permutation
import all Section2.Dimension

/-!
# Products and reindexings of essential bijections

The product in the Grothendieck semigroups of `μVF[*]` and `μΓVF[*]` comes from cartesian
product (the paragraph after Definition 3.14). This module gives the underlying constructions on
sets and on essential bijections; the objects are in module `VFProductObjects`.

* The product `mixedProd A B` of `A ⊆ VF^k × RV₀^r` and `B ⊆ VF^l × RV₀^s` lies in
  `VF^(k+l) × RV₀^(r+s)`: the `VF`-coordinates of `A`, then those of `B`, and likewise for the
  `RV`-coordinates (`mixedLeft`, `mixedRight`, `mixedJoin`, `mixedProdEquiv`). It is definable
  (`mixedProd_definable`).
* A small set times anything is small (`vfDimLT_mixedProd_left`, `vfDimLT_mixedProd_right`):
  since the degree is the number of `VF`-coordinates, a set is small exactly when its fibers over
  the `RV`-coordinates have empty interior, and the fibers of a product lie in cylinders over
  those of the factors. Every set in `VF^n × RV₀^r` has `VF`-dimension at most `n`
  (`vfDimension_le_arity`).
* The Jacobian of a block map is the product of the Jacobians (`hasVFJacobianAt_combine`), and a
  permutation `σ` of the `VF`-coordinates has Jacobian `sgn σ` (`hasVFJacobianAt_perm`).
* Essential bijections `F`, `G` give an essential bijection `F × G`
  (`EssentialBijection.prodOfSmall`, and `EssentialBijection.prod` under the finite union law
  of `VF`-dimension) with Jacobian the product of the Jacobians
  (`EssentialBijection.hasVFJacobian_prodOfSmall`); it preserves the product volume forms when
  `F` and `G` preserve the forms (`EssentialBijection.Preserves.prod`).
* A permutation `σ` of the `VF`-coordinates together with a bijection of the `RV`-coordinates is
  an essential bijection defined everywhere (`EssentialBijection.ofReindex`); it preserves volume
  forms that differ by `χ(sgn σ)` (`EssentialBijection.Preserves.ofReindex`, with the generic
  regularity `VFRegularity` of essential bijections, as for the identities of Remark 3.5). In
  degree `0` every definable bijection that carries the forms preserves them
  (`EssentialBijection.Preserves.ofEquiv_zero`).

The statements are written for a homomorphism `χ : K → W` to a commutative group with zero, so
that they apply to `μVF` (`χ = rv`) and to `μΓVF` (`χ` the signed valuation).
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 FirstOrder Set

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]

attribute [local instance] Preorder.topology

/-! ### Mixed products of sets -/

/-- Sets of points of `VF^k × RV₀^r`. -/
abbrev MixedSet (O : ValuationSubring K) (k r : ℕ) :=
  Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r)))

/-- The coordinates of the first factor among those of a product. -/
@[expose]
def leftVars (k l r s : ℕ) :
    ∀ σ, MixedVariables k (Fin r) σ → MixedVariables (k + l) (Fin (r + s)) σ
  | .vf => Fin.castAdd l
  | .rv => Fin.castAdd s

/-- The coordinates of the second factor among those of a product. -/
@[expose]
def rightVars (k l r s : ℕ) :
    ∀ σ, MixedVariables l (Fin s) σ → MixedVariables (k + l) (Fin (r + s)) σ
  | .vf => Fin.natAdd k
  | .rv => Fin.natAdd r

variable {k l r s : ℕ}

/-- The first factor of a point of a product. -/
@[expose]
def mixedLeft (w : SortedAssignment (CanonicalSort O) (MixedVariables (k + l) (Fin (r + s)))) :
    SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r)) :=
  fun σ => w σ ∘ leftVars k l r s σ

/-- The second factor of a point of a product. -/
@[expose]
def mixedRight (w : SortedAssignment (CanonicalSort O) (MixedVariables (k + l) (Fin (r + s)))) :
    SortedAssignment (CanonicalSort O) (MixedVariables l (Fin s)) :=
  fun σ => w σ ∘ rightVars k l r s σ

/-- The point `(x, y)` of a product: the `VF`-coordinates of `x`, then those of `y`, and likewise
for the `RV`-coordinates. -/
@[expose]
def mixedJoin (x : SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r)))
    (y : SortedAssignment (CanonicalSort O) (MixedVariables l (Fin s))) :
    SortedAssignment (CanonicalSort O) (MixedVariables (k + l) (Fin (r + s))) :=
  mixedPoint (combine (x .vf) (y .vf)) (combine (x .rv) (y .rv))

/-- The cartesian product `A × B ⊆ VF^(k+l) × RV₀^(r+s)`: the `VF`-coordinates of `A`, then
those of `B`, and likewise for the `RV`-coordinates. -/
@[expose]
def mixedProd (A : MixedSet O k r) (B : MixedSet O l s) : MixedSet O (k + l) (r + s) :=
  {w | mixedLeft w ∈ A ∧ mixedRight w ∈ B}

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
@[simp]
theorem mixedLeft_join (x : SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r)))
    (y : SortedAssignment (CanonicalSort O) (MixedVariables l (Fin s))) :
    mixedLeft (mixedJoin x y) = x := by
  funext σ i
  cases σ <;> simp [mixedLeft, mixedJoin, leftVars, mixedPoint]

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
@[simp]
theorem mixedRight_join (x : SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r)))
    (y : SortedAssignment (CanonicalSort O) (MixedVariables l (Fin s))) :
    mixedRight (mixedJoin x y) = y := by
  funext σ i
  cases σ <;> simp [mixedRight, mixedJoin, rightVars, mixedPoint]

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem mixedJoin_eta
    (w : SortedAssignment (CanonicalSort O) (MixedVariables (k + l) (Fin (r + s)))) :
    mixedJoin (mixedLeft w) (mixedRight w) = w := by
  funext σ i
  cases σ <;>
  · obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    cases i <;> simp [mixedLeft, mixedRight, mixedJoin, leftVars, rightVars, mixedPoint, combine]

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- The `VF`-part of a point of a product is the tuple of the `VF`-parts of its factors. -/
theorem combine_mixedLeft_mixedRight_vf
    (w : SortedAssignment (CanonicalSort O) (MixedVariables (k + l) (Fin (r + s)))) :
    combine (mixedLeft w .vf) (mixedRight w .vf) = w .vf :=
  congrFun (mixedJoin_eta w) .vf

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
@[simp]
theorem mixedJoin_mem_mixedProd {A : MixedSet O k r} {B : MixedSet O l s}
    {x : SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r))}
    {y : SortedAssignment (CanonicalSort O) (MixedVariables l (Fin s))} :
    mixedJoin x y ∈ mixedProd A B ↔ x ∈ A ∧ y ∈ B := by
  simp [mixedProd]

/-- `mixedProd A B ≃ A × B`. -/
@[expose]
def mixedProdEquiv (A : MixedSet O k r) (B : MixedSet O l s) : mixedProd A B ≃ A × B where
  toFun w := (⟨mixedLeft w.1, w.2.1⟩, ⟨mixedRight w.1, w.2.2⟩)
  invFun p := ⟨mixedJoin p.1.1 p.2.1, mixedJoin_mem_mixedProd.mpr ⟨p.1.2, p.2.2⟩⟩
  left_inv w := Subtype.ext (mixedJoin_eta w.1)
  right_inv p := by ext <;> simp

section General

variable {L : Language} {E : Type*} {M : SortedStructure L E (CanonicalSort O)}
  {S : SortedSubstructure M}

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- The product of definable sets is definable. -/
theorem mixedProd_definable {A : MixedSet O k r} {B : MixedSet O l s}
    (hA : SortedDefinableOver M S.carrier A) (hB : SortedDefinableOver M S.carrier B) :
    SortedDefinableOver M S.carrier (mixedProd A B) :=
  (hA.pullback_relabel (leftVars k l r s)).inter (hB.pullback_relabel (rightVars k l r s))

end General

/-! ### Small sets times anything are small -/

omit [IsStrictOrderedRing K] hO in
/-- A set in `VF^n × RV₀^r` has `VF`-dimension at most `n`. -/
theorem vfDimension_le_arity {n r : ℕ} (D : MixedSet O n r) :
    vfDimension (mixedTuple '' D) ≤ n := by
  classical
  unfold vfDimension
  apply Finset.sup_le
  intro m hm
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hm).1)

omit [IsStrictOrderedRing K] hO in
/-- The fibers over the `RV`-coordinates of a set of `VF`-dimension less than `k` in
`VF^k × RV₀^r` have empty interior. -/
theorem interior_fiber_eq_empty_of_vfDimLT {N : MixedSet O k r} (h : VFDimLT N k)
    (t : Fin r → RV0 O) : interior (sortedFiber (mixedTuple '' N) t) = ∅ := by
  apply dimensionWithBot_lt_arity_iff.mp
  rcases (sortedFiber (mixedTuple '' N) t).eq_empty_or_nonempty with he | hne
  · rw [he]
    simp [projectionDimensionWithBot]
  have hN : (mixedTuple '' N).Nonempty := by
    obtain ⟨a, ha⟩ := hne
    exact ⟨_, ha⟩
  unfold VFDimLT at h
  change dimensionWithBot (mixedTuple '' N) _ < _ at h
  rw [dimensionWithBot_of_nonempty hN] at h
  rw [projectionDimensionWithBot, dimensionWithBot_of_nonempty hne]
  exact lt_of_le_of_lt (WithBot.coe_le_coe.mpr (projectionDimension_fiber_le_vfDimension _ t)) h

omit [IsStrictOrderedRing K] hO in
/-- A small set times anything is small. -/
theorem vfDimLT_mixedProd_left {N : MixedSet O k r} (B : MixedSet O l s) (h : VFDimLT N k) :
    VFDimLT (mixedProd N B) (k + l) := by
  apply vfDimLT_of_interior_fiber
  intro y
  apply Set.eq_empty_of_subset_empty
  refine (interior_mono ?_).trans (interior_cylinder_left_eq_empty (l := l)
    (interior_fiber_eq_empty_of_vfDimLT h (fun i => y (Fin.castAdd s i)))).subset
  rintro v ⟨w, ⟨hwN, -⟩, hw⟩
  refine ⟨mixedLeft w, hwN, ?_⟩
  have h1 : w .vf = v := (Prod.ext_iff.mp hw).1
  have h2 : w .rv = y := (Prod.ext_iff.mp hw).2
  change (mixedLeft w .vf, mixedLeft w .rv) = _
  simp only [mixedLeft, leftVars, h1, h2]
  rfl

omit [IsStrictOrderedRing K] hO in
/-- Anything times a small set is small. -/
theorem vfDimLT_mixedProd_right (A : MixedSet O k r) {N : MixedSet O l s} (h : VFDimLT N l) :
    VFDimLT (mixedProd A N) (k + l) := by
  apply vfDimLT_of_interior_fiber
  intro y
  apply Set.eq_empty_of_subset_empty
  refine (interior_mono ?_).trans (interior_cylinder_right_eq_empty (k := k)
    (interior_fiber_eq_empty_of_vfDimLT h (fun i => y (Fin.natAdd r i)))).subset
  rintro v ⟨w, ⟨-, hwN⟩, hw⟩
  refine ⟨mixedRight w, hwN, ?_⟩
  have h1 : w .vf = v := (Prod.ext_iff.mp hw).1
  have h2 : w .rv = y := (Prod.ext_iff.mp hw).2
  change (mixedRight w .vf, mixedRight w .rv) = _
  simp only [mixedRight, rightVars, h1, h2]
  rfl

/-! ### Jacobians of permutations and of block maps -/

omit hO in
/-- A permutation `a ↦ a ∘ σ` of the coordinates of `VF^k` has Jacobian `sgn σ` everywhere. -/
theorem hasVFJacobianAt_perm (σ : Equiv.Perm (Fin k)) (a : Fin k → K) :
    HasVFJacobianAt (fun b => b ∘ σ) a ((Equiv.Perm.sign σ : ℤ) : K) := by
  refine ⟨σ.permMatrix K, fun i j => ?_, Matrix.det_permutation σ⟩
  simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_def, Option.some.injEq, Function.comp_apply]
  by_cases h : σ i = j
  · subst h
    simpa using hasOrderDerivativeAt_id (a (σ i))
  · simpa [Function.update_of_ne h, h] using hasOrderDerivativeAt_const (a (σ i)) (a j)

theorem update_combine_left {α : Type*} (a : Fin k → α) (b : Fin l → α) (j : Fin k) (x : α) :
    Function.update (combine a b) (Fin.castAdd l j) x = combine (Function.update a j x) b := by
  funext i
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  cases i with
  | inl i =>
    by_cases h : i = j
    · subst h
      simp
    · rw [Function.update_of_ne (by simpa using h)]
      simp [Function.update_of_ne h]
  | inr i =>
    rw [Function.update_of_ne (fun h => by have := congrArg Fin.val h; simp at this; omega)]
    simp

theorem update_combine_right {α : Type*} (a : Fin k → α) (b : Fin l → α) (j : Fin l) (x : α) :
    Function.update (combine a b) (Fin.natAdd k j) x = combine a (Function.update b j x) := by
  funext i
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  cases i with
  | inl i =>
    rw [Function.update_of_ne (fun h => by have := congrArg Fin.val h; simp at this; omega)]
    simp
  | inr i =>
    by_cases h : i = j
    · subst h
      simp
    · rw [Function.update_of_ne (by simpa using h)]
      simp [Function.update_of_ne h]

omit hO in
/-- The Jacobian of a block map `(a, b) ↦ (g a, h b)` is the product of the Jacobians. -/
theorem hasVFJacobianAt_combine {g : (Fin k → K) → Fin k → K} {h : (Fin l → K) → Fin l → K}
    {a : Fin k → K} {b : Fin l → K} {J J' : K} (hg : HasVFJacobianAt g a J)
    (hh : HasVFJacobianAt h b J') :
    HasVFJacobianAt
      (fun w => combine (g (w ∘ finSumFinEquiv ∘ Sum.inl)) (h (w ∘ finSumFinEquiv ∘ Sum.inr)))
      (combine a b) (J * J') := by
  obtain ⟨D, hD, rfl⟩ := hg
  obtain ⟨D', hD', rfl⟩ := hh
  refine ⟨Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks D 0 0 D'), fun i j => ?_,
    by rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]⟩
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      simp only [Matrix.fromBlocks_apply₁₁, finSumFinEquiv_apply_left, update_combine_left,
        combine_comp_inl, combine_comp_inr, combine_castAdd]
      exact hD i j
    | inr j =>
      simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, finSumFinEquiv_apply_left,
        finSumFinEquiv_apply_right, update_combine_right, combine_comp_inl, combine_comp_inr,
        combine_castAdd, combine_natAdd]
      exact hasOrderDerivativeAt_const (g a i) (b j)
  | inr i =>
    cases j with
    | inl j =>
      simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, finSumFinEquiv_apply_left,
        finSumFinEquiv_apply_right, update_combine_left, combine_comp_inl, combine_comp_inr,
        combine_castAdd, combine_natAdd]
      exact hasOrderDerivativeAt_const (h b i) (a j)
    | inr j =>
      simp only [Matrix.fromBlocks_apply₂₂, finSumFinEquiv_apply_right, update_combine_right,
        combine_comp_inl, combine_comp_inr, combine_natAdd]
      exact hD' i j

/-! ### Products of essential bijections -/

section General

variable {L : Language} {E : Type*} {M : SortedStructure L E (CanonicalSort O)}
  {S : SortedSubstructure M} {r' s' : ℕ} {A : MixedSet O k r} {A' : MixedSet O k r'}
  {B : MixedSet O l s} {B' : MixedSet O l s'}

/-- The variables of the graph of the first factor among those of the graph of a product. -/
@[expose]
def leftGraphVars (k l r s r' s' : ℕ) :
    ∀ σ, SumVariables (MixedVariables k (Fin r)) (MixedVariables k (Fin r')) σ →
      SumVariables (MixedVariables (k + l) (Fin (r + s))) (MixedVariables (k + l) (Fin (r' + s'))) σ :=
  fun σ => Sum.map (leftVars k l r s σ) (leftVars k l r' s' σ)

/-- The variables of the graph of the second factor among those of the graph of a product. -/
@[expose]
def rightGraphVars (k l r s r' s' : ℕ) :
    ∀ σ, SumVariables (MixedVariables l (Fin s)) (MixedVariables l (Fin s')) σ →
      SumVariables (MixedVariables (k + l) (Fin (r + s))) (MixedVariables (k + l) (Fin (r' + s'))) σ :=
  fun σ => Sum.map (rightVars k l r s σ) (rightVars k l r' s' σ)

/-- The product `F × G` of two essential bijections, given that the complements of the product
of the domains and of the product of the ranges are small. -/
@[expose]
def EssentialBijection.prodOfSmall (F : EssentialBijection (M := M) (S := S) k A A')
    (G : EssentialBijection (M := M) (S := S) l B B')
    (hd : VFDimLT (mixedProd A B \ mixedProd F.domain G.domain) (k + l))
    (hr : VFDimLT (mixedProd A' B' \ mixedProd F.range G.range) (k + l)) :
    EssentialBijection (M := M) (S := S) (k + l) (mixedProd A B) (mixedProd A' B') where
  domain := mixedProd F.domain G.domain
  range := mixedProd F.range G.range
  domain_subset := fun _ h => ⟨F.domain_subset h.1, G.domain_subset h.2⟩
  range_subset := fun _ h => ⟨F.range_subset h.1, G.range_subset h.2⟩
  domain_definable := mixedProd_definable F.domain_definable G.domain_definable
  range_definable := mixedProd_definable F.range_definable G.range_definable
  domain_small := hd
  range_small := hr
  equiv := (mixedProdEquiv _ _).trans ((F.equiv.prodCongr G.equiv).trans (mixedProdEquiv _ _).symm)
  definable := by
    have h := (F.definable.pullback_relabel (leftGraphVars k l r s r' s')).inter
      (G.definable.pullback_relabel (rightGraphVars k l r s r' s'))
    unfold DefinableRelation at h ⊢
    convert h using 1
    ext a
    have eL : (fun σ => (a σ ∘ leftGraphVars k l r s r' s' σ) ∘ Sum.inl) =
        mixedLeft (fun σ => a σ ∘ Sum.inl) := by
      funext σ i; cases σ <;> rfl
    have eL' : (fun σ => (a σ ∘ leftGraphVars k l r s r' s' σ) ∘ Sum.inr) =
        mixedLeft (fun σ => a σ ∘ Sum.inr) := by
      funext σ i; cases σ <;> rfl
    have eR : (fun σ => (a σ ∘ rightGraphVars k l r s r' s' σ) ∘ Sum.inl) =
        mixedRight (fun σ => a σ ∘ Sum.inl) := by
      funext σ i; cases σ <;> rfl
    have eR' : (fun σ => (a σ ∘ rightGraphVars k l r s r' s' σ) ∘ Sum.inr) =
        mixedRight (fun σ => a σ ∘ Sum.inr) := by
      funext σ i; cases σ <;> rfl
    simp only [mem_ofPred_eq, mem_inter_iff, eL, eL', eR, eR']
    constructor
    · rintro ⟨h, he⟩
      refine ⟨⟨h.1, ?_⟩, ⟨h.2, ?_⟩⟩
      · rw [← he]
        simp [mixedProdEquiv]
      · rw [← he]
        simp [mixedProdEquiv]
    · rintro ⟨⟨h1, he1⟩, ⟨h2, he2⟩⟩
      refine ⟨⟨h1, h2⟩, ?_⟩
      rw [← mixedJoin_eta (fun σ => a σ ∘ Sum.inr), ← he1, ← he2]
      rfl

omit hO in
/-- **The Jacobian of a product of essential bijections** is the product of the Jacobians. -/
theorem EssentialBijection.hasVFJacobian_prodOfSmall
    (F : EssentialBijection (M := M) (S := S) k A A') (G : EssentialBijection (M := M) (S := S) l B B')
    (hd : VFDimLT (mixedProd A B \ mixedProd F.domain G.domain) (k + l))
    (hr : VFDimLT (mixedProd A' B' \ mixedProd F.range G.range) (k + l))
    (x : (F.prodOfSmall G hd hr).domain) {JF JG : K}
    (hF : F.HasVFJacobian ⟨mixedLeft x.1, x.2.1⟩ JF)
    (hG : G.HasVFJacobian ⟨mixedRight x.1, x.2.2⟩ JG) :
    (F.prodOfSmall G hd hr).HasVFJacobian x (JF * JG) := by
  obtain ⟨U, g, hU, hxU, hval, hJ⟩ := hF
  obtain ⟨V, h, hV, hxV, hval', hJ'⟩ := hG
  let pl : (Fin (k + l) → K) → Fin k → K := fun w => w ∘ finSumFinEquiv ∘ Sum.inl
  let pr : (Fin (k + l) → K) → Fin l → K := fun w => w ∘ finSumFinEquiv ∘ Sum.inr
  have hpl : Continuous pl := continuous_pi fun _ => continuous_apply _
  have hpr : Continuous pr := continuous_pi fun _ => continuous_apply _
  have hxl : pl (x.1 .vf) = mixedLeft x.1 .vf := by
    funext i
    simp [pl, mixedLeft, leftVars]
  have hxr : pr (x.1 .vf) = mixedRight x.1 .vf := by
    funext i
    simp [pr, mixedRight, rightVars]
  refine ⟨pl ⁻¹' U ∩ pr ⁻¹' V, fun w => combine (g (pl w)) (h (pr w)),
    (hU.preimage hpl).inter (hV.preimage hpr), ⟨by rw [mem_preimage, hxl]; exact hxU,
      by rw [mem_preimage, hxr]; exact hxV⟩, fun w hw => ?_, ?_⟩
  · obtain ⟨h1, hrv1, hvf1⟩ := hval (pl w) hw.1
    obtain ⟨h2, hrv2, hvf2⟩ := hval' (pr w) hw.2
    have eL : mixedLeft (mixedPoint w (x.1 .rv)) = mixedPoint (pl w) (mixedLeft x.1 .rv) := by
      funext σ i; cases σ <;> rfl
    have eR : mixedRight (mixedPoint w (x.1 .rv)) = mixedPoint (pr w) (mixedRight x.1 .rv) := by
      funext σ i; cases σ <;> rfl
    have k1 : (⟨mixedLeft (mixedPoint w (x.1 .rv)), eL ▸ h1⟩ : F.domain) = ⟨_, h1⟩ :=
      Subtype.ext eL
    have k2 : (⟨mixedRight (mixedPoint w (x.1 .rv)), eR ▸ h2⟩ : G.domain) = ⟨_, h2⟩ :=
      Subtype.ext eR
    refine ⟨⟨eL ▸ h1, eR ▸ h2⟩, ?_, ?_⟩
    · change combine ((F.equiv ⟨mixedLeft (mixedPoint w (x.1 .rv)), eL ▸ h1⟩).val .rv)
          ((G.equiv ⟨mixedRight (mixedPoint w (x.1 .rv)), eR ▸ h2⟩).val .rv) =
        combine ((F.equiv ⟨mixedLeft x.1, x.2.1⟩).val .rv)
          ((G.equiv ⟨mixedRight x.1, x.2.2⟩).val .rv)
      rw [k1, k2, hrv1, hrv2]
    · change combine ((F.equiv ⟨mixedLeft (mixedPoint w (x.1 .rv)), eL ▸ h1⟩).val .vf)
          ((G.equiv ⟨mixedRight (mixedPoint w (x.1 .rv)), eR ▸ h2⟩).val .vf) = _
      rw [k1, k2, hvf1, hvf2]
  · rw [← combine_mixedLeft_mixedRight_vf x.1]
    exact hasVFJacobianAt_combine hJ hJ'

end General

/-! ### Essential bijections defined everywhere -/

section Everywhere

variable {L : Language} {E : Type*} {M : SortedStructure L E (CanonicalSort O)}
  {S : SortedSubstructure M} {r' : ℕ}

/-- A definable bijection between two definable sets, as an essential bijection defined
everywhere. -/
@[expose]
def EssentialBijection.ofEquiv {A : MixedSet O k r} {B : MixedSet O k r'}
    (hA : SortedDefinableOver M S.carrier A) (hB : SortedDefinableOver M S.carrier B) (F : A ≃ B)
    (hF : DefinableRelation M S.carrier (fun a b => ∃ h : a ∈ A, (F ⟨a, h⟩).val = b)) :
    EssentialBijection (M := M) (S := S) k A B where
  domain := A
  range := B
  domain_subset := subset_rfl
  range_subset := subset_rfl
  domain_definable := hA
  range_definable := hB
  domain_small := by
    rw [Set.sdiff_self]
    exact vfDimLT_empty k
  range_small := by
    rw [Set.sdiff_self]
    exact vfDimLT_empty k
  equiv := F
  definable := hF

omit [IsStrictOrderedRing K] hO in
/-- **In degree `0`, a definable bijection that carries the volume forms preserves them**: there
are no `VF`-coordinates, so the Jacobian is `1` everywhere. -/
theorem EssentialBijection.Preserves.ofEquiv_zero {W : Type*} [CommGroupWithZero W] (χ : K → W)
    (hχ : χ 1 = 1) {A : MixedSet O 0 r} {B : MixedSet O 0 r'}
    (hA : SortedDefinableOver M S.carrier A) (hB : SortedDefinableOver M S.carrier B) (F : A ≃ B)
    (hF : DefinableRelation M S.carrier (fun a b => ∃ h : a ∈ A, (F ⟨a, h⟩).val = b))
    (ω : A → W) (ω' : B → W) (hform : ∀ x, ω x = ω' (F x)) :
    (EssentialBijection.ofEquiv (S := S) hA hB F hF).Preserves χ ω ω' := by
  refine ⟨∅, ⟨.falsum, fun _ => by simp [SortedFormula.realize]⟩, vfDimLT_empty 0,
    fun x _ => ⟨1, ?_, ?_⟩⟩
  · refine ⟨univ, id, isOpen_univ, mem_univ _, fun a _ => ?_, 1, fun i => i.elim0, Matrix.det_one⟩
    have e : mixedPoint a (x.1 .rv) = x.1 := by
      rw [← mixedPoint_eta x.1]
      congr 1
      exact Subsingleton.elim _ _
    have e' : (⟨mixedPoint a (x.1 .rv), e ▸ x.2⟩ : A) = ⟨x.1, x.2⟩ := Subtype.ext e
    refine ⟨e ▸ x.2, ?_, Subsingleton.elim _ _⟩
    change (F ⟨_, _⟩).val .rv = (F ⟨x.1, x.2⟩).val .rv
    rw [e']
  · rw [hχ, mul_one]
    exact hform x

/-- The coordinates moved by a reindexing: the `VF`-coordinates by `σ`, the `RV`-coordinates
by `τ`. -/
@[expose]
def reindexVars (σ : Equiv.Perm (Fin k)) (τ : Fin r' ≃ Fin r) :
    ∀ x, MixedVariables k (Fin r') x → MixedVariables k (Fin r) x
  | .vf => σ
  | .rv => τ

/-- A point with its coordinates reindexed: `(a ∘ σ, t ∘ τ)` for `x = (a, t)`. -/
@[expose]
def reindexPoint (σ : Equiv.Perm (Fin k)) (τ : Fin r' ≃ Fin r)
    (x : SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r))) :
    SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r')) :=
  fun t => x t ∘ reindexVars σ τ t

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
@[simp]
theorem reindexPoint_symm (σ : Equiv.Perm (Fin k)) (τ : Fin r' ≃ Fin r)
    (x : SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r))) :
    reindexPoint (O := O) σ.symm τ.symm (reindexPoint σ τ x) = x := by
  funext t i
  cases t <;> simp [reindexPoint, reindexVars]

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
@[simp]
theorem reindexPoint_symm' (σ : Equiv.Perm (Fin k)) (τ : Fin r' ≃ Fin r)
    (y : SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r'))) :
    reindexPoint (O := O) σ τ (reindexPoint σ.symm τ.symm y) = y := by
  funext t i
  cases t <;> simp [reindexPoint, reindexVars]

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
@[simp]
theorem reindexPoint_one (x : SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r))) :
    reindexPoint 1 (Equiv.refl _) x = x := by
  funext t i
  cases t <;> rfl

/-- A reindexing of the coordinates, as an essential bijection defined everywhere. -/
@[expose]
def EssentialBijection.ofReindex {A : MixedSet O k r} {B : MixedSet O k r'}
    (hA : SortedDefinableOver M S.carrier A) (hB : SortedDefinableOver M S.carrier B)
    (σ : Equiv.Perm (Fin k)) (τ : Fin r' ≃ Fin r)
    (hmem : ∀ x, x ∈ A ↔ reindexPoint σ τ x ∈ B) : EssentialBijection (M := M) (S := S) k A B :=
  EssentialBijection.ofEquiv hA hB
    { toFun := fun x => ⟨reindexPoint σ τ x.1, (hmem _).mp x.2⟩
      invFun := fun y => ⟨reindexPoint σ.symm τ.symm y.1,
        (hmem _).mpr (by rw [reindexPoint_symm']; exact y.2)⟩
      left_inv := fun x => Subtype.ext (reindexPoint_symm σ τ x.1)
      right_inv := fun y => Subtype.ext (reindexPoint_symm' σ τ y.1) }
    (by
      let Var := SumVariables (MixedVariables k (Fin r)) (MixedVariables k (Fin r'))
      have hvf := SortedDefinableOver.iInter (fun i : Fin k =>
        SortedDefinableOver.coordinate_eq (M := M) (A := S.carrier) (Var := Var) .vf (.inr i)
          (.inl (σ i)))
      have hrv := SortedDefinableOver.iInter (fun j : Fin r' =>
        SortedDefinableOver.coordinate_eq (M := M) (A := S.carrier) (Var := Var) .rv (.inr j)
          (.inl (τ j)))
      have h := ((hA.pullback_relabel (fun _ => Sum.inl)).inter hvf).inter hrv
      unfold DefinableRelation
      convert h using 1
      ext a
      simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
      constructor
      · rintro ⟨ha, he⟩
        exact ⟨⟨ha, fun i => (congrFun (congrFun he .vf) i).symm⟩,
          fun j => (congrFun (congrFun he .rv) j).symm⟩
      · rintro ⟨⟨ha, hv⟩, hr⟩
        refine ⟨ha, ?_⟩
        funext t i
        cases t
        · exact (hv i).symm
        · exact (hr i).symm)

end Everywhere

/-! ### The canonical structure -/

section Canonical

variable {J : Language} [J.Structure K] [J.Structure (Residue O)] {E : Type*}
  {P : E → RV0 O → RV0 O} {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}
  {r' s' : ℕ} {A : MixedSet O k r} {A' : MixedSet O k r'} {B : MixedSet O l s}
  {B' : MixedSet O l s'}

local notation "M₀" => canonicalStructure (L := J) O hO.out P

/-- The complement of a product of essentially full subsets is small. -/
theorem vfDimLT_mixedProd_sdiff (I : VFDimensionInputs S) {A₀ : MixedSet O k r}
    {B₀ : MixedSet O l s} (hA : SortedDefinableOver M₀ S.carrier A)
    (hB : SortedDefinableOver M₀ S.carrier B) (hA₀ : SortedDefinableOver M₀ S.carrier A₀)
    (hB₀ : SortedDefinableOver M₀ S.carrier B₀) (h₁ : VFDimLT (A \ A₀) k)
    (h₂ : VFDimLT (B \ B₀) l) :
    VFDimLT (mixedProd A B \ mixedProd A₀ B₀) (k + l) := by
  refine (I.union (mixedProd_definable (hA.inter hA₀.compl) hB)
    (mixedProd_definable hA (hB.inter hB₀.compl)) (vfDimLT_mixedProd_left B h₁)
    (vfDimLT_mixedProd_right A h₂)).mono ?_
  rintro w ⟨⟨hwA, hwB⟩, hw⟩
  by_cases h : mixedLeft w ∈ A₀
  · exact Or.inr ⟨hwA, hwB, fun h' => hw ⟨h, h'⟩⟩
  · exact Or.inl ⟨⟨hwA, h⟩, hwB⟩

/-- **The product `F × G` of two essential bijections**, under the finite union law of
`VF`-dimension. -/
@[expose]
def EssentialBijection.prod (I : VFDimensionInputs S) (hA : SortedDefinableOver M₀ S.carrier A)
    (hB : SortedDefinableOver M₀ S.carrier B) (hA' : SortedDefinableOver M₀ S.carrier A')
    (hB' : SortedDefinableOver M₀ S.carrier B')
    (F : EssentialBijection (M := M₀) (S := S) k A A')
    (G : EssentialBijection (M := M₀) (S := S) l B B') :
    EssentialBijection (M := M₀) (S := S) (k + l) (mixedProd A B) (mixedProd A' B') :=
  F.prodOfSmall G
    (vfDimLT_mixedProd_sdiff I hA hB F.domain_definable G.domain_definable F.domain_small
      G.domain_small)
    (vfDimLT_mixedProd_sdiff I hA' hB' F.range_definable G.range_definable F.range_small
      G.range_small)

/-- **A product of form-preserving essential bijections preserves the product forms.** -/
theorem EssentialBijection.Preserves.prod {W : Type*} [CommGroupWithZero W] (χ : K → W)
    (hχ : ∀ a b, χ (a * b) = χ a * χ b) (I : VFDimensionInputs S)
    (hA : SortedDefinableOver M₀ S.carrier A) (hB : SortedDefinableOver M₀ S.carrier B)
    (hA' : SortedDefinableOver M₀ S.carrier A') (hB' : SortedDefinableOver M₀ S.carrier B')
    {F : EssentialBijection (M := M₀) (S := S) k A A'}
    {G : EssentialBijection (M := M₀) (S := S) l B B'}
    {ω : A → W} {ω' : A' → W} {τ : B → W} {τ' : B' → W}
    (hF : F.Preserves χ ω ω') (hG : G.Preserves χ τ τ') :
    (F.prod I hA hB hA' hB' G).Preserves χ
      (fun x => ω ⟨mixedLeft x.1, x.2.1⟩ * τ ⟨mixedRight x.1, x.2.2⟩)
      (fun y => ω' ⟨mixedLeft y.1, y.2.1⟩ * τ' ⟨mixedRight y.1, y.2.2⟩) := by
  obtain ⟨NF, hNF, hNFk, hFp⟩ := hF
  obtain ⟨NG, hNG, hNGk, hGp⟩ := hG
  refine ⟨mixedProd NF B ∪ mixedProd A NG,
    (mixedProd_definable hNF hB).union (mixedProd_definable hA hNG),
    I.union (mixedProd_definable hNF hB) (mixedProd_definable hA hNG)
      (vfDimLT_mixedProd_left B hNFk) (vfDimLT_mixedProd_right A hNGk), fun x hx => ?_⟩
  have hxA : mixedLeft x.1 ∈ A := F.domain_subset x.2.1
  have hxB : mixedRight x.1 ∈ B := G.domain_subset x.2.2
  obtain ⟨JF, hJF, hωF⟩ := hFp ⟨mixedLeft x.1, x.2.1⟩ fun h => hx (Or.inl ⟨h, hxB⟩)
  obtain ⟨JG, hJG, hωG⟩ := hGp ⟨mixedRight x.1, x.2.2⟩ fun h => hx (Or.inr ⟨hxA, h⟩)
  refine ⟨JF * JG, F.hasVFJacobian_prodOfSmall G _ _ x hJF hJG, ?_⟩
  change ω _ * τ _ = (ω' _ * τ' _) * χ (JF * JG)
  rw [hχ, hωF, hωG, mul_mul_mul_comm]
  congr 2
  · exact congrArg ω' (Subtype.ext (mixedLeft_join _ _).symm)
  · exact congrArg τ' (Subtype.ext (mixedRight_join _ _).symm)

/-- **A reindexing that multiplies the volume forms by `χ(sgn σ)` preserves them**, given the
generic regularity of essential bijections. -/
theorem EssentialBijection.Preserves.ofReindex {W : Type*} [CommGroupWithZero W] (χ : K → W)
    (reg : VFRegularity S) {B : MixedSet O k r'} (hA : SortedDefinableOver M₀ S.carrier A)
    (hB : SortedDefinableOver M₀ S.carrier B) (σ : Equiv.Perm (Fin k)) (τ : Fin r' ≃ Fin r)
    (hmem : ∀ x, x ∈ A ↔ reindexPoint σ τ x ∈ B) (ω : A → W) (ω' : B → W)
    (hform : ∀ x : A, ω x =
      ω' ⟨reindexPoint σ τ x.1, (hmem _).mp x.2⟩ * χ ((Equiv.Perm.sign σ : ℤ) : K)) :
    (EssentialBijection.ofReindex (S := S) hA hB σ τ hmem).Preserves χ ω ω' := by
  obtain ⟨N, hN, hNk, hreg⟩ := reg (EssentialBijection.ofReindex (S := S) hA hB σ τ hmem)
  refine ⟨N, hN, hNk, fun x hx => ⟨_, ?_, hform x⟩⟩
  obtain ⟨⟨U, hU, hxU, hval⟩, -⟩ := hreg x hx
  refine ⟨U, fun a => a ∘ σ, hU, hxU, fun a ha => ?_, hasVFJacobianAt_perm σ _⟩
  obtain ⟨h, hrv⟩ := hval a ha
  exact ⟨h, hrv, rfl⟩

end Canonical

end IntegrationTCVF.Section3
