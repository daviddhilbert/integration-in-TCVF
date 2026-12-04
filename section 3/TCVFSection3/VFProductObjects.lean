module

public import TCVFSection3.VFProducts
public import TCVFSection3.Exchange

/-!
# Products, restrictions, points and relabelling in `μVF` and `μΓVF`

The product of two objects `(A, ω)` of `μVF[k]` and `(B, σ)` of `μVF[l]` is
`(A × B, ω σ)` in `μVF[k + l]` (the paragraph after Definition 3.14): the `VF`-coordinates of
`A`, then those of `B`, and likewise for the `RV`-coordinates (`MuVFObject.prod`, with the sets
of module `VFProducts`); the product volume form is definable in the canonical structure
(`definable_product_rvForm_vf`). Morphisms `F`, `G` give a morphism `F × G`
(`MuVFObject.Hom.prod`), under the inputs of Remark 3.5. The same holds for `μΓVF`
(`MuGammaVFObject.prod`, `definable_product_gammaForm_vf`, `MuGammaVFObject.Hom.prod`).

The other constructions used for the Grothendieck semirings:

* `MuVFObject.restrict`: an object restricted to a definable subset of its set;
* `MuVFObject.point t`: the point of degree `0` with the volume form `t`, for a nonzero `t` over
  the base (`MuGammaVFObject.point t` has the volume form `vrv(t)`); `[-1]` is the point with the
  volume form `-1`;
* `MuVFObject.relabel`: an object with its `VF`-coordinates moved by a bijection
  `Fin m ≃ Fin n`; with `finCongr` it identifies degrees that are equal but not definitionally so
  (`MuVFObject.relabel_cast_isomorphic`);
* `MuVFObject.isomorphic_of_reindex`: a permutation `σ` of the `VF`-coordinates with a bijection
  of the `RV`-coordinates that multiplies the volume form by `rv(sgn σ)` is an isomorphism, the
  Jacobian of `σ` being `sgn σ`;
* `MuVFObject.isomorphic_of_degree_zero`: in degree `0`, a definable bijection that carries the
  volume forms is an isomorphism (there are no `VF`-coordinates, so the Jacobian is `1`).

Each has a `μΓVF` version (`MuGammaVFObject.…`), with the signed valuation in place of `rv`.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5 FirstOrder Set

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]

attribute [local instance] Preorder.topology

variable {k l r s : ℕ}

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- The `RV`-fibers of a product of sets with finite `RV`-fibers are finite. -/
theorem mixedProd_finiteFibers {A : MixedSet O k r} {B : MixedSet O l s}
    (hA : ∀ b : Fin k → K, {t : Fin r → RV0 O | (b, t) ∈ mixedTuple '' A}.Finite)
    (hB : ∀ b : Fin l → K, {t : Fin s → RV0 O | (b, t) ∈ mixedTuple '' B}.Finite)
    (c : Fin (k + l) → K) :
    {t : Fin (r + s) → RV0 O | (c, t) ∈ mixedTuple '' mixedProd A B}.Finite := by
  refine (((hA fun i => c (Fin.castAdd l i)).prod (hB fun i => c (Fin.natAdd k i))).image
    fun p => combine p.1 p.2).subset ?_
  rintro t ⟨w, ⟨hwA, hwB⟩, hw⟩
  have h1 : w .vf = c := (Prod.ext_iff.mp hw).1
  have h2 : w .rv = t := (Prod.ext_iff.mp hw).2
  refine ⟨(fun i => t (Fin.castAdd s i), fun i => t (Fin.natAdd r i)),
    ⟨⟨mixedLeft w, hwA, ?_⟩, ⟨mixedRight w, hwB, ?_⟩⟩, ?_⟩
  · change (w .vf ∘ Fin.castAdd l, w .rv ∘ Fin.castAdd s) = _
    rw [h1, h2]
    rfl
  · change (w .vf ∘ Fin.natAdd k, w .rv ∘ Fin.natAdd r) = _
    rw [h1, h2]
    rfl
  · funext i
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    cases i <;> simp

/-! ### Restrictions and relabelling -/

section General

variable {L : Language} {E : Type*} {M : SortedStructure L E (CanonicalSort O)}
  {S : SortedSubstructure M}

/-- An object of `μVF[k]` restricted to a definable subset of its set. -/
@[expose]
def MuVFObject.restrict (U : MuVFObject M S k) (A : MixedSet O k U.rvArity)
    (hA : SortedDefinableOver M S.carrier A) (hAU : A ⊆ U.carrier) : MuVFObject M S k where
  rvArity := U.rvArity
  carrier := A
  definable := hA
  dimension := vfDimension_le_arity _
  finiteFibers b := (U.finiteFibers b).subset fun _ ⟨w, hw, he⟩ => ⟨w, hAU hw, he⟩
  form x := U.form ⟨x.1, hAU x.2⟩
  form_ne_zero _ := U.form_ne_zero _
  form_graph := (U.form_graph.inter_left hA).congr fun _ _ =>
    ⟨fun ⟨⟨_, hb⟩, ha⟩ => ⟨ha, hb⟩, fun ⟨ha, hb⟩ => ⟨⟨hAU ha, hb⟩, ha⟩⟩

/-- An object of `μΓVF[k]` restricted to a definable subset of its set. -/
@[expose]
def MuGammaVFObject.restrict (U : MuGammaVFObject M S k) (A : MixedSet O k U.rvArity)
    (hA : SortedDefinableOver M S.carrier A) (hAU : A ⊆ U.carrier) : MuGammaVFObject M S k where
  rvArity := U.rvArity
  carrier := A
  definable := hA
  dimension := vfDimension_le_arity _
  finiteFibers b := (U.finiteFibers b).subset fun _ ⟨w, hw, he⟩ => ⟨w, hAU hw, he⟩
  form x := U.form ⟨x.1, hAU x.2⟩
  form_graph := (U.form_graph.inter_left hA).congr fun _ _ =>
    ⟨fun ⟨⟨_, hb⟩, ha⟩ => ⟨ha, hb⟩, fun ⟨ha, hb⟩ => ⟨⟨hAU ha, hb⟩, ha⟩⟩

/-- The coordinates of a relabelling of the `VF`-coordinates by `e : Fin m ≃ Fin n`. -/
@[expose]
def relabelVars {m n : ℕ} (e : Fin m ≃ Fin n) :
    ∀ x, MixedVariables m (Fin r) x → MixedVariables n (Fin r) x
  | .vf => e
  | .rv => id

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- The graph of a form, pulled back along a relabelling of the `VF`-coordinates. -/
theorem definable_relabel_form {m n : ℕ} {W : Type*} (e : Fin m ≃ Fin n) {C : MixedSet O m r}
    (f : C → W) (P : RV0 O → W → Prop)
    (hC : DefinableRelation M S.carrier
      (fun (a : SortedAssignment (CanonicalSort O) (MixedVariables m (Fin r)))
        (b : SortedAssignment (CanonicalSort O) (RVVariables (Fin 1))) =>
          ∃ h : a ∈ C, P (b .rv 0) (f ⟨a, h⟩))) :
    DefinableRelation M S.carrier
      (fun (a : SortedAssignment (CanonicalSort O) (MixedVariables n (Fin r)))
        (b : SortedAssignment (CanonicalSort O) (RVVariables (Fin 1))) =>
          ∃ h : (fun x => a x ∘ relabelVars e x) ∈ C, P (b .rv 0) (f ⟨_, h⟩)) := by
  have h := hC.pullback_relabel (fun x => Sum.map (relabelVars (r := r) e x) id)
  unfold DefinableRelation at h ⊢
  convert h using 1
  ext a
  simp only [mem_ofPred_eq]
  have e1 : (fun x => (fun s => a s ∘ Sum.inl) x ∘ relabelVars e x) =
      (fun s => (a s ∘ Sum.map (relabelVars e s) id) ∘ Sum.inl) := by
    funext x i
    cases x <;> rfl
  constructor
  · rintro ⟨h, hb⟩
    exact ⟨e1 ▸ h, (congrArg (P _ ∘ f) (Subtype.ext e1.symm)).mp hb⟩
  · rintro ⟨h, hb⟩
    exact ⟨e1 ▸ h, (congrArg (P _ ∘ f) (Subtype.ext e1)).mp hb⟩

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- The `RV`-fibers of a relabelled set are those of the set, reindexed. -/
theorem mixedRelabel_finiteFibers {m n : ℕ} (e : Fin m ≃ Fin n) {C : MixedSet O m r}
    (hC : ∀ b : Fin m → K, {t : Fin r → RV0 O | (b, t) ∈ mixedTuple '' C}.Finite)
    (b : Fin n → K) :
    {t : Fin r → RV0 O | (b, t) ∈ mixedTuple ''
      {w : SortedAssignment (CanonicalSort O) (MixedVariables n (Fin r)) |
        (fun x => w x ∘ relabelVars e x) ∈ C}}.Finite := by
  refine (hC (b ∘ e)).subset ?_
  rintro t ⟨w, hw, he⟩
  refine ⟨_, hw, ?_⟩
  have h1 : w .vf = b := (Prod.ext_iff.mp he).1
  have h2 : w .rv = t := (Prod.ext_iff.mp he).2
  change (w .vf ∘ e, w .rv ∘ id) = _
  rw [h1, h2]
  rfl

/-- An object of `μVF[m]` with its `VF`-coordinates moved by `e : Fin m ≃ Fin n`, an object of
`μVF[n]`. -/
@[expose]
def MuVFObject.relabel {m n : ℕ} (U : MuVFObject M S m) (e : Fin m ≃ Fin n) :
    MuVFObject M S n where
  rvArity := U.rvArity
  carrier := {w | (fun x => w x ∘ relabelVars e x) ∈ U.carrier}
  definable := U.definable.pullback_relabel _
  dimension := vfDimension_le_arity _
  finiteFibers := mixedRelabel_finiteFibers e U.finiteFibers
  form x := U.form ⟨_, x.2⟩
  form_ne_zero _ := U.form_ne_zero _
  form_graph := definable_relabel_form e U.form (fun c w => c = w) U.form_graph

/-- An object of `μΓVF[m]` with its `VF`-coordinates moved by `e : Fin m ≃ Fin n`, an object of
`μΓVF[n]`. -/
@[expose]
def MuGammaVFObject.relabel {m n : ℕ} (U : MuGammaVFObject M S m) (e : Fin m ≃ Fin n) :
    MuGammaVFObject M S n where
  rvArity := U.rvArity
  carrier := {w | (fun x => w x ∘ relabelVars e x) ∈ U.carrier}
  definable := U.definable.pullback_relabel _
  dimension := vfDimension_le_arity _
  finiteFibers := mixedRelabel_finiteFibers e U.finiteFibers
  form x := U.form ⟨_, x.2⟩
  form_graph := definable_relabel_form e U.form
    (fun c w => signedValue O hO.out c = (w : WithZero (SignedValueGroup O))) U.form_graph

end General

section Canonical

variable {J : Language} [J.Structure K] [J.Structure (Residue O)] {E : Type*}
  {P : E → RV0 O → RV0 O} {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}

local notation "M₀" => canonicalStructure (L := J) O hO.out P

/-! ### Definability of the product forms -/

/-- The product of two `RV`-volume forms on sets of mixed tuples has a definable graph. -/
theorem definable_product_rvForm_vf {A : MixedSet O k r} {B : MixedSet O l s}
    (ω : A → RV0 O) (σ' : B → RV0 O)
    (hω : DefinableRelation M₀ S.carrier
      (fun (a : SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r)))
        (b : SortedAssignment (CanonicalSort O) (RVVariables (Fin 1))) =>
          ∃ h : a ∈ A, b .rv 0 = ω ⟨a, h⟩))
    (hσ : DefinableRelation M₀ S.carrier
      (fun (a : SortedAssignment (CanonicalSort O) (MixedVariables l (Fin s)))
        (b : SortedAssignment (CanonicalSort O) (RVVariables (Fin 1))) =>
          ∃ h : a ∈ B, b .rv 0 = σ' ⟨a, h⟩)) :
    DefinableRelation M₀ S.carrier
      (fun (a : SortedAssignment (CanonicalSort O) (MixedVariables (k + l) (Fin (r + s))))
        (b : SortedAssignment (CanonicalSort O) (RVVariables (Fin 1))) =>
          ∃ h : a ∈ mixedProd A B,
            b .rv 0 = ω ⟨mixedLeft a, h.1⟩ * σ' ⟨mixedRight a, h.2⟩) := by
  -- the coordinates: the point, its form coordinate, and the two forms of the factors
  let W := AddRVBlock (SumVariables (MixedVariables (k + l) (Fin (r + s))) (RVVariables (Fin 1))) 2
  let fA : ∀ σ, SumVariables (MixedVariables k (Fin r)) (RVVariables (Fin 1)) σ → W σ
    | .vf => Sum.elim (fun i => Sum.inl (Fin.castAdd l i)) PEmpty.elim
    | .rv => Sum.elim (fun i => Sum.inl (Sum.inl (Fin.castAdd s i))) (fun _ => Sum.inr 0)
  let fB : ∀ σ, SumVariables (MixedVariables l (Fin s)) (RVVariables (Fin 1)) σ → W σ
    | .vf => Sum.elim (fun i => Sum.inl (Fin.natAdd k i)) PEmpty.elim
    | .rv => Sum.elim (fun i => Sum.inl (Sum.inl (Fin.natAdd r i))) (fun _ => Sum.inr 1)
  let fM : ∀ σ, RVVariables (Fin 3) σ → W σ
    | .vf => PEmpty.elim
    | .rv => ![Sum.inr 0, Sum.inr 1, Sum.inl (Sum.inr 0)]
  have hP := (((hω.pullback_relabel fA).inter (hσ.pullback_relabel fB)).inter
    ((isRVSet_mul (S := S) (I := Fin 3) 0 1 2).pullback_relabel fM)).project_rv_block
  unfold DefinableRelation
  convert hP using 1
  ext a
  have eA : ∀ y : Fin 2 → RV0 O, (fun σ => (appendRVAssignment a y σ ∘ fA σ) ∘ Sum.inl) =
      mixedLeft (fun σ => a σ ∘ Sum.inl) := fun y => by funext σ i; cases σ <;> rfl
  have eB : ∀ y : Fin 2 → RV0 O, (fun σ => (appendRVAssignment a y σ ∘ fB σ) ∘ Sum.inl) =
      mixedRight (fun σ => a σ ∘ Sum.inl) := fun y => by funext σ i; cases σ <;> rfl
  simp only [mem_ofPred_eq, mem_inter_iff]
  constructor
  · rintro ⟨h, hb⟩
    let y : Fin 2 → RV0 O := ![ω ⟨_, h.1⟩, σ' ⟨_, h.2⟩]
    refine ⟨y, ⟨⟨(eA y).symm ▸ h.1, ?_⟩, ⟨(eB y).symm ▸ h.2, ?_⟩⟩, hb⟩
    · exact congrArg ω (Subtype.ext (eA y).symm)
    · exact congrArg σ' (Subtype.ext (eB y).symm)
  · rintro ⟨y, ⟨⟨hA, hy0⟩, ⟨hB, hy1⟩⟩, hm⟩
    refine ⟨⟨eA y ▸ hA, eB y ▸ hB⟩, ?_⟩
    have hm' : a .rv (Sum.inr 0) = y 0 * y 1 := hm
    have hy0' : y 0 = _ := hy0
    have hy1' : y 1 = _ := hy1
    change a .rv (Sum.inr 0) = _
    rw [hm', hy0', hy1']
    exact congrArg₂ (· * ·) (congrArg ω (Subtype.ext (eA y)))
      (congrArg σ' (Subtype.ext (eB y)))

/-- The product of two `Γ`-volume forms on sets of mixed tuples has a definable graph. -/
theorem definable_product_gammaForm_vf {A : MixedSet O k r} {B : MixedSet O l s}
    (ω : A → SignedValueGroup O) (σ' : B → SignedValueGroup O)
    (hω : DefinableRelation M₀ S.carrier
      (fun (a : SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r)))
        (b : SortedAssignment (CanonicalSort O) (RVVariables (Fin 1))) =>
          ∃ h : a ∈ A, signedValue O hO.out (b .rv 0) =
            (ω ⟨a, h⟩ : WithZero (SignedValueGroup O))))
    (hσ : DefinableRelation M₀ S.carrier
      (fun (a : SortedAssignment (CanonicalSort O) (MixedVariables l (Fin s)))
        (b : SortedAssignment (CanonicalSort O) (RVVariables (Fin 1))) =>
          ∃ h : a ∈ B, signedValue O hO.out (b .rv 0) =
            (σ' ⟨a, h⟩ : WithZero (SignedValueGroup O)))) :
    DefinableRelation M₀ S.carrier
      (fun (a : SortedAssignment (CanonicalSort O) (MixedVariables (k + l) (Fin (r + s))))
        (b : SortedAssignment (CanonicalSort O) (RVVariables (Fin 1))) =>
          ∃ h : a ∈ mixedProd A B, signedValue O hO.out (b .rv 0) =
            ((ω ⟨mixedLeft a, h.1⟩ * σ' ⟨mixedRight a, h.2⟩ : SignedValueGroup O) :
              WithZero (SignedValueGroup O))) := by
  -- the coordinates: the point, its form coordinate, and `u`, `v`, `u v` with `vrv(u)`, `vrv(v)`
  -- the forms of the factors
  let W := AddRVBlock (SumVariables (MixedVariables (k + l) (Fin (r + s))) (RVVariables (Fin 1))) 3
  let fA : ∀ σ, SumVariables (MixedVariables k (Fin r)) (RVVariables (Fin 1)) σ → W σ
    | .vf => Sum.elim (fun i => Sum.inl (Fin.castAdd l i)) PEmpty.elim
    | .rv => Sum.elim (fun i => Sum.inl (Sum.inl (Fin.castAdd s i))) (fun _ => Sum.inr 0)
  let fB : ∀ σ, SumVariables (MixedVariables l (Fin s)) (RVVariables (Fin 1)) σ → W σ
    | .vf => Sum.elim (fun i => Sum.inl (Fin.natAdd k i)) PEmpty.elim
    | .rv => Sum.elim (fun i => Sum.inl (Sum.inl (Fin.natAdd r i))) (fun _ => Sum.inr 1)
  let fM : ∀ σ, RVVariables (Fin 3) σ → W σ
    | .vf => PEmpty.elim
    | .rv => ![Sum.inr 0, Sum.inr 1, Sum.inr 2]
  let fV : ∀ σ, RVVariables (Fin 2) σ → W σ
    | .vf => PEmpty.elim
    | .rv => ![Sum.inl (Sum.inr 0), Sum.inr 2]
  have hP := (((hω.pullback_relabel fA).inter (hσ.pullback_relabel fB)).inter
    (((isRVSet_mul (S := S) (I := Fin 3) 0 1 2).pullback_relabel fM).inter
      ((isRVSet_signedValue_eq (S := S) (I := Fin 2) 0 1).pullback_relabel fV))).project_rv_block
  unfold DefinableRelation
  convert hP using 1
  ext a
  have eA : ∀ y : Fin 3 → RV0 O, (fun σ => (appendRVAssignment a y σ ∘ fA σ) ∘ Sum.inl) =
      mixedLeft (fun σ => a σ ∘ Sum.inl) := fun y => by funext σ i; cases σ <;> rfl
  have eB : ∀ y : Fin 3 → RV0 O, (fun σ => (appendRVAssignment a y σ ∘ fB σ) ∘ Sum.inl) =
      mixedRight (fun σ => a σ ∘ Sum.inl) := fun y => by funext σ i; cases σ <;> rfl
  simp only [mem_ofPred_eq, mem_inter_iff]
  constructor
  · rintro ⟨h, hb⟩
    obtain ⟨u, hu⟩ := exists_signedValue_eq (ω ⟨_, h.1⟩)
    obtain ⟨v, hv⟩ := exists_signedValue_eq (σ' ⟨_, h.2⟩)
    let y : Fin 3 → RV0 O := ![u, v, u * v]
    refine ⟨y, ⟨⟨(eA y).symm ▸ h.1, ?_⟩, ⟨(eB y).symm ▸ h.2, ?_⟩⟩, rfl, ?_⟩
    · change signedValue O hO.out u = _
      rw [hu]
      exact congrArg (fun z => (ω z : WithZero (SignedValueGroup O))) (Subtype.ext (eA y).symm)
    · change signedValue O hO.out v = _
      rw [hv]
      exact congrArg (fun z => (σ' z : WithZero (SignedValueGroup O))) (Subtype.ext (eB y).symm)
    · change signedValue O hO.out (a .rv (Sum.inr 0)) = signedValue O hO.out (u * v)
      rw [map_mul, hu, hv, ← WithZero.coe_mul]
      exact hb
  · rintro ⟨y, ⟨⟨hA, hy0⟩, ⟨hB, hy1⟩⟩, hm, hsv⟩
    refine ⟨⟨eA y ▸ hA, eB y ▸ hB⟩, ?_⟩
    have hsv' : signedValue O hO.out (a .rv (Sum.inr 0)) = signedValue O hO.out (y 2) := hsv
    have hm' : y 2 = y 0 * y 1 := hm
    have hy0' : signedValue O hO.out (y 0) = _ := hy0
    have hy1' : signedValue O hO.out (y 1) = _ := hy1
    change signedValue O hO.out (a .rv (Sum.inr 0)) = _
    rw [hsv', hm', map_mul, hy0', hy1', ← WithZero.coe_mul]
    exact congrArg (fun z : SignedValueGroup O => (z : WithZero (SignedValueGroup O)))
      (congrArg₂ (· * ·) (congrArg ω (Subtype.ext (eA y))) (congrArg σ' (Subtype.ext (eB y))))

/-! ### Products -/

/-- **The product `(A × B, ω σ)` of two objects of `μVF`** (the paragraph after
Definition 3.14): the `VF`-coordinates of `A`, then those of `B`, and likewise for the
`RV`-coordinates. -/
@[expose]
def MuVFObject.prod (A : MuVFObject M₀ S k) (B : MuVFObject M₀ S l) : MuVFObject M₀ S (k + l) where
  rvArity := A.rvArity + B.rvArity
  carrier := mixedProd A.carrier B.carrier
  definable := mixedProd_definable A.definable B.definable
  dimension := vfDimension_le_arity _
  finiteFibers := mixedProd_finiteFibers A.finiteFibers B.finiteFibers
  form x := A.form ⟨mixedLeft x.val, x.2.1⟩ * B.form ⟨mixedRight x.val, x.2.2⟩
  form_ne_zero _ := mul_ne_zero (A.form_ne_zero _) (B.form_ne_zero _)
  form_graph := definable_product_rvForm_vf A.form B.form A.form_graph B.form_graph

/-- **The product `(A × B, ω σ)` of two objects of `μΓVF`**. -/
@[expose]
def MuGammaVFObject.prod (A : MuGammaVFObject M₀ S k) (B : MuGammaVFObject M₀ S l) :
    MuGammaVFObject M₀ S (k + l) where
  rvArity := A.rvArity + B.rvArity
  carrier := mixedProd A.carrier B.carrier
  definable := mixedProd_definable A.definable B.definable
  dimension := vfDimension_le_arity _
  finiteFibers := mixedProd_finiteFibers A.finiteFibers B.finiteFibers
  form x := A.form ⟨mixedLeft x.val, x.2.1⟩ * B.form ⟨mixedRight x.val, x.2.2⟩
  form_graph := definable_product_gammaForm_vf A.form B.form A.form_graph B.form_graph

@[simp]
theorem MuVFObject.prod_rvArity (A : MuVFObject M₀ S k) (B : MuVFObject M₀ S l) :
    (A.prod B).rvArity = A.rvArity + B.rvArity := rfl

@[simp]
theorem MuVFObject.prod_carrier (A : MuVFObject M₀ S k) (B : MuVFObject M₀ S l) :
    (A.prod B).carrier = mixedProd A.carrier B.carrier := rfl

theorem MuVFObject.prod_form (A : MuVFObject M₀ S k) (B : MuVFObject M₀ S l)
    (x : (A.prod B).carrier) :
    (A.prod B).form x = A.form ⟨mixedLeft x.val, x.2.1⟩ * B.form ⟨mixedRight x.val, x.2.2⟩ := rfl

@[simp]
theorem MuGammaVFObject.prod_rvArity (A : MuGammaVFObject M₀ S k) (B : MuGammaVFObject M₀ S l) :
    (A.prod B).rvArity = A.rvArity + B.rvArity := rfl

@[simp]
theorem MuGammaVFObject.prod_carrier (A : MuGammaVFObject M₀ S k) (B : MuGammaVFObject M₀ S l) :
    (A.prod B).carrier = mixedProd A.carrier B.carrier := rfl

theorem MuGammaVFObject.prod_form (A : MuGammaVFObject M₀ S k) (B : MuGammaVFObject M₀ S l)
    (x : (A.prod B).carrier) :
    (A.prod B).form x = A.form ⟨mixedLeft x.val, x.2.1⟩ * B.form ⟨mixedRight x.val, x.2.2⟩ := rfl

/-- **The product `F × G` of morphisms of `μVF`**, under the inputs of Remark 3.5. -/
@[expose]
def MuVFObject.Hom.prod (I : MuVFInputs S) {A A' : MuVFObject M₀ S k}
    {B B' : MuVFObject M₀ S l} (F : A.Hom A') (G : B.Hom B') : (A.prod B).Hom (A'.prod B') :=
  ⟨EssentialBijection.prod I.toVFDimensionInputs A.definable B.definable A'.definable B'.definable
      F.toEssential G.toEssential,
    EssentialBijection.Preserves.prod (W := RV0 O) (rv O) (rv O).map_mul I.toVFDimensionInputs
      A.definable B.definable A'.definable B'.definable F.preserves G.preserves⟩

/-- **The product `F × G` of morphisms of `μΓVF`**, under the inputs of Remark 3.5. -/
@[expose]
def MuGammaVFObject.Hom.prod (I : MuVFInputs S) {A A' : MuGammaVFObject M₀ S k}
    {B B' : MuGammaVFObject M₀ S l} (F : A.Hom A') (G : B.Hom B') :
    (A.prod B).Hom (A'.prod B') :=
  ⟨EssentialBijection.prod I.toVFDimensionInputs A.definable B.definable A'.definable B'.definable
      F.toEssential G.toEssential,
    EssentialBijection.Preserves.prod (W := WithZero (SignedValueGroup O))
      (signedValuation O hO.out) (signedValuation O hO.out).map_mul I.toVFDimensionInputs
      A.definable B.definable A'.definable B'.definable F.preserves G.preserves⟩

/-- Products of isomorphic objects of `μVF` are isomorphic. -/
theorem MuVFObject.Isomorphic.prod (I : MuVFInputs S) {A A' : MuVFObject M₀ S k}
    {B B' : MuVFObject M₀ S l} (hA : A.Isomorphic A') (hB : B.Isomorphic B') :
    (A.prod B).Isomorphic (A'.prod B') :=
  let ⟨F⟩ := hA
  let ⟨G⟩ := hB
  ⟨F.prod I G⟩

/-- Products of isomorphic objects of `μΓVF` are isomorphic. -/
theorem MuGammaVFObject.Isomorphic.prod (I : MuVFInputs S) {A A' : MuGammaVFObject M₀ S k}
    {B B' : MuGammaVFObject M₀ S l} (hA : A.Isomorphic A') (hB : B.Isomorphic B') :
    (A.prod B).Isomorphic (A'.prod B') :=
  let ⟨F⟩ := hA
  let ⟨G⟩ := hB
  ⟨F.prod I G⟩

/-! ### Points of degree `0` -/

/-- The whole space of mixed tuples is definable. -/
theorem mixedSet_univ_definable {n m : ℕ} :
    SortedDefinableOver M₀ S.carrier (univ : MixedSet O n m) :=
  ⟨.imp .falsum .falsum, fun _ => by simp [SortedFormula.realize]⟩

/-- The point of degree `0` with the volume form `t`, for a nonzero `t` over the base. -/
@[expose]
def MuVFObject.point (t : RV0 O) (ht : t ∈ S.carrier .rv) (ht0 : t ≠ 0) : MuVFObject M₀ S 0 where
  rvArity := 0
  carrier := univ
  definable := mixedSet_univ_definable
  dimension := vfDimension_le_arity _
  finiteFibers _ := Set.toFinite _
  form _ := t
  form_ne_zero _ := ht0
  form_graph := by
    unfold DefinableRelation
    convert SortedDefinableOver.coordinate_eq_parameter (M := M₀) (A := S.carrier)
      (Var := SumVariables (MixedVariables 0 (Fin 0)) (RVVariables (Fin 1))) .rv (.inr 0)
      ⟨t, ht⟩ using 1
    ext a
    simp only [mem_ofPred_eq, mem_univ, exists_true_left]
    rfl

/-- The point of degree `0` with the volume form `vrv(t)`, for a nonzero `t` over the base. -/
@[expose]
def MuGammaVFObject.point (t : RV0 O) (ht : t ∈ S.carrier .rv) (ht0 : t ≠ 0) :
    MuGammaVFObject M₀ S 0 where
  rvArity := 0
  carrier := univ
  definable := mixedSet_univ_definable
  dimension := vfDimension_le_arity _
  finiteFibers _ := Set.toFinite _
  form _ := signedLabel O hO.out t
  form_graph := by
    have h := (isRVSet_signedValue_eq_param (S := S) (I := Fin 1) 0 t ht).pullback_relabel
      (W := SumVariables (MixedVariables 0 (Fin 0)) (RVVariables (Fin 1)))
      (fun | .vf => PEmpty.elim | .rv => fun _ => Sum.inr 0)
    unfold DefinableRelation
    convert h using 1
    ext a
    change (∃ _ : _ ∈ univ, signedValue O hO.out (a .rv (Sum.inr 0)) =
        (signedLabel O hO.out t : WithZero (SignedValueGroup O))) ↔
      signedValue O hO.out (a .rv (Sum.inr 0)) = signedValue O hO.out t
    rw [signedLabel_coe O hO.out ht0]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨mem_univ _, h⟩⟩

/-! ### Isomorphisms that reindex the coordinates -/

/-- **Reindexing isomorphisms of `μVF`**: a permutation `σ` of the `VF`-coordinates and a
bijection `τ` of the `RV`-coordinates that multiply the volume form by `rv(sgn σ)`. -/
theorem MuVFObject.isomorphic_of_reindex (I : MuVFInputs S) (U V : MuVFObject M₀ S k)
    (σ : Equiv.Perm (Fin k)) (τ : Fin V.rvArity ≃ Fin U.rvArity)
    (hmem : ∀ x, x ∈ U.carrier ↔ reindexPoint σ τ x ∈ V.carrier)
    (hform : ∀ x : U.carrier, U.form x =
      V.form ⟨reindexPoint σ τ x.1, (hmem _).mp x.2⟩ * rv O ((Equiv.Perm.sign σ : ℤ) : K)) :
    U.Isomorphic V :=
  ⟨⟨EssentialBijection.ofReindex U.definable V.definable σ τ hmem,
    EssentialBijection.Preserves.ofReindex (W := RV0 O) (rv O) I.reg U.definable V.definable σ τ
      hmem U.form V.form hform⟩⟩

/-- **Reindexing isomorphisms of `μΓVF`**: a permutation `σ` of the `VF`-coordinates and a
bijection `τ` of the `RV`-coordinates that multiply the volume form by `vv(sgn σ)`. -/
theorem MuGammaVFObject.isomorphic_of_reindex (I : MuVFInputs S) (U V : MuGammaVFObject M₀ S k)
    (σ : Equiv.Perm (Fin k)) (τ : Fin V.rvArity ≃ Fin U.rvArity)
    (hmem : ∀ x, x ∈ U.carrier ↔ reindexPoint σ τ x ∈ V.carrier)
    (hform : ∀ x : U.carrier, (U.form x : WithZero (SignedValueGroup O)) =
      V.form ⟨reindexPoint σ τ x.1, (hmem _).mp x.2⟩ *
        signedValuation O hO.out ((Equiv.Perm.sign σ : ℤ) : K)) :
    U.Isomorphic V :=
  ⟨⟨EssentialBijection.ofReindex U.definable V.definable σ τ hmem,
    EssentialBijection.Preserves.ofReindex (W := WithZero (SignedValueGroup O))
      (signedValuation O hO.out) I.reg U.definable V.definable σ τ hmem
      (fun x => (U.form x : WithZero (SignedValueGroup O)))
      (fun y => (V.form y : WithZero (SignedValueGroup O))) hform⟩⟩

/-- In degree `0`, a definable bijection that carries the volume forms is an isomorphism of
`μVF[0]`. -/
theorem MuVFObject.isomorphic_of_degree_zero (U V : MuVFObject M₀ S 0) (F : U.carrier ≃ V.carrier)
    (hF : DefinableRelation M₀ S.carrier (fun a b => ∃ h : a ∈ U.carrier, (F ⟨a, h⟩).val = b))
    (hform : ∀ x, U.form x = V.form (F x)) : U.Isomorphic V :=
  ⟨⟨EssentialBijection.ofEquiv U.definable V.definable F hF,
    EssentialBijection.Preserves.ofEquiv_zero (W := RV0 O) (rv O) (rv O).map_one U.definable
      V.definable F hF U.form V.form hform⟩⟩

/-- In degree `0`, a definable bijection that carries the volume forms is an isomorphism of
`μΓVF[0]`. -/
theorem MuGammaVFObject.isomorphic_of_degree_zero (U V : MuGammaVFObject M₀ S 0)
    (F : U.carrier ≃ V.carrier)
    (hF : DefinableRelation M₀ S.carrier (fun a b => ∃ h : a ∈ U.carrier, (F ⟨a, h⟩).val = b))
    (hform : ∀ x, U.form x = V.form (F x)) : U.Isomorphic V :=
  ⟨⟨EssentialBijection.ofEquiv U.definable V.definable F hF,
    EssentialBijection.Preserves.ofEquiv_zero (W := WithZero (SignedValueGroup O))
      (signedValuation O hO.out) (signedValuation O hO.out).map_one U.definable V.definable F hF
      (fun x => (U.form x : WithZero (SignedValueGroup O)))
      (fun y => (V.form y : WithZero (SignedValueGroup O))) fun x => congrArg _ (hform x)⟩⟩

/-- Moving the `VF`-coordinates by a cast between equal degrees gives an isomorphic object. -/
theorem MuVFObject.relabel_cast_isomorphic (I : MuVFInputs S) {m : ℕ} (U : MuVFObject M₀ S m) :
    (U.relabel (finCongr (rfl : m = m))).Isomorphic U := by
  refine MuVFObject.isomorphic_of_reindex I _ _ 1 (Equiv.refl _) (fun x => ?_) (fun x => ?_)
  · exact Iff.of_eq (congrArg (· ∈ U.carrier) (by funext s i; cases s <;> rfl))
  · rw [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, map_one, mul_one (M := RV0 O)]
    exact congrArg U.form (Subtype.ext (by funext s i; cases s <;> rfl))

/-- Moving the `VF`-coordinates by a cast between equal degrees gives an isomorphic object. -/
theorem MuGammaVFObject.relabel_cast_isomorphic (I : MuVFInputs S) {m : ℕ}
    (U : MuGammaVFObject M₀ S m) : (U.relabel (finCongr (rfl : m = m))).Isomorphic U := by
  refine MuGammaVFObject.isomorphic_of_reindex I _ _ 1 (Equiv.refl _) (fun x => ?_) (fun x => ?_)
  · exact Iff.of_eq (congrArg (· ∈ U.carrier) (by funext s i; cases s <;> rfl))
  · rw [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, map_one, mul_one]
    exact congrArg (fun z => (U.form z : WithZero (SignedValueGroup O)))
      (Subtype.ext (by funext s i; cases s <;> rfl))

end Canonical

end IntegrationTCVF.Section3
