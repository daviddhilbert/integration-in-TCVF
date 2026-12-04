module

public import TCVFSection3.MonomialJacobians
public import Section4.PiecewiseValueLift
import all Section4.SignedValueGeneration
import all Section2.LeadingTerm
import all Section4.ValuePullback
import all Section4.RectangleClasses
import all Section4.CanonicalChartMaps
import all Section4.AffineLifts
import all Section4.SignedRectangleFactors
import all Section2.SortedStructure
import all Section2.RVMonomials
import all Section4.ValuePadding

/-!
# Explicit lifts of piecewise affine bijections of `Γ^k`

The first paper's Lemma 4.12 (`lemma_4_12`) lifts a bijection `g : D → C` between definable sets
in `Γ^k`, given by a signed affine partition, to a definable bijection `D^♯ → C^♯` in `RV`. On a
piece with input signs `b`, output signs `c`, matrix `T` and intercept `δ` the lift is
`t ↦ r_c · m(t / r_b)`, where `r_b`, `r_c` are tuples over the base with signs `b`, `c` and unsigned
value `1`, and `m` is the monomial map `y ↦ (s(δ_i) Π_j y_j^{T_ij})_i`. Its statement keeps only
the existence of the lift; this module repeats the construction (`restore_sign_explicit`,
`positive_affine_explicit`, `cell_lift_explicit`, `piecewise_lift_explicit`) and records the
formula: on each piece the lift is the monomial map `scaledMonomial`, whose normalized Jacobian
is computed in `TCVFSection3.MonomialJacobians`.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open FirstOrder GeneralizedEuler.Section2 GeneralizedEuler.Section4 ValueObject

set_option backward.isDefEq.respectTransparency false

variable {F K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Field F]
  (O : ValuationSubring K) (hO : IsOrderConvex O) {J : Language}
  [J.Structure K] [J.Structure (Residue O)] (P : F → RV0 O → RV0 O)
  (S : SortedSubstructure (canonicalStructure (L := J) O hO P))
local notation "model" => canonicalStructure (L := J) O hO P
local notation "lab" => signedLabel O hO
local notation "V" => Additive O.ValueGroupˣ

omit [Field F] in
/-- The first paper's `restore_sign_lift`, with the formula of the lift. -/
theorem restore_sign_explicit {k} (b : Fin k → SignTypeˣ) (D : Set (Fin k → V))
    (u : Fin k → S.carrier .rv) (nz : ∀ i, (u i).val ≠ 0)
    (hu : ∀ i, lab (u i).val = (b i,1))
    (hd : isRVSet model S (sharp model lab (signInsert (fun _ => (1 : SignTypeˣ)) '' D))) :
    ∃ e : sharp model lab (signInsert (fun _ => (1 : SignTypeˣ)) '' D) ≃ sharp model lab (signInsert b '' D),
      SortedDefinableOver model S.carrier (rvGraph (fun x => (e x).val)) ∧
      (∀ x i, lab ((e x).val i) = (b i,(lab (x.val i)).2)) ∧
      ∀ x, (e x).val = fun i => (u i).val * x.val i := by
  let H := sharp model lab (signInsert (fun _ => (1 : SignTypeˣ)) '' D)
  let f (x : Fin k → RV0 O) (i : Fin k) : RV0 O := (u i).val * x i
  have law (x : H) (i : Fin k) : lab (f x.val i) = (b i,(lab (x.val i)).2) := by
    obtain ⟨a,_,ha⟩ := x.property.2
    have sgn := congrArg Prod.fst (congrFun ha i)
    change 1 = (lab (x.val i)).1 at sgn
    change lab ((u i).val * x.val i) = _
    rw [signedLabel_mul O hO (nz i) (x.property.1 i),hu]
    exact Prod.ext (by simp [← sgn]) (one_mul _)
  have image_eq : f '' H = sharp model lab (signInsert b '' D) := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨a,ha,eq⟩ := hx.2
      refine ⟨fun i => mul_ne_zero (nz i) (hx.1 i),a,ha,funext fun i => ?_⟩
      change (b i,a i) = lab (f x i)
      rw [law ⟨x,hx⟩ i]
      exact congrArg (Prod.mk (b i)) (congrArg Prod.snd (congrFun eq i))
    · rintro ⟨ny,a,ha,eq⟩
      let x (i : Fin k) : RV0 O := y i / (u i).val
      have nx i : x i ≠ 0 := div_ne_zero (G₀ := RV0 O) (ny i) (nz i)
      have fx : f x = y := funext fun i => mul_div_cancel₀ (G₀ := RV0 O) _ (nz i)
      refine ⟨x,⟨nx,a,ha,funext fun i => ?_⟩,fx⟩
      have h := congrFun eq i
      rw [← fx] at h
      change (b i,a i) = lab ((u i).val * x i) at h
      rw [signedLabel_mul O hO (nz i) (nx i),hu] at h
      apply mul_left_cancel (a := (b i,(1 : O.ValueGroupˣ)))
      exact (show (b i,(1 : O.ValueGroupˣ)) * signInsert (fun _ => (1 : SignTypeˣ)) a i =
        (b i,a i) by ext <;> simp [signInsert]).trans h
  have inj : Function.Injective f := fun x y h => funext fun i => rv_mul_left_cancel O (nz i) (congrFun h i)
  let e := (Equiv.Set.imageOfInjOn f H inj.injOn).trans (Set.equivOfEq image_eq)
  refine ⟨e,?_,law,fun _ => rfl⟩
  let Var := RVVariables (Fin k ⊕ Fin k)
  let vars := fun t => (S.carrier t : Type _) ⊕ Var t
  let row (i : Fin k) : SortedTerm J F vars .rv := rvMulTerm (.var (.inl (u i))) (.var (.inr (.inl i)))
  have dom : isRVSet model S {w : Fin k ⊕ Fin k → RV0 O | w ∘ Sum.inl ∈ H} := isRVSet_precomp Sum.inl hd
  have graph := dom.inter (SortedDefinableOver.iInter fun i : Fin k =>
    SortedDefinableOver.coordinate_eq_term (M := model) (A := S.carrier) (Var := Var) .rv (.inr i) (row i))
  convert graph using 1
  ext w
  change (∃ x : H, x.val = w .rv ∘ Sum.inl ∧ f x.val = w .rv ∘ Sum.inr) ↔
    _ ∧ w ∈ ⋂ i : Fin k, {t | t .rv (.inr i) = (row i).realize model (fun s => Sum.elim Subtype.val (t s))}
  simp only [Set.mem_iInter,Set.mem_ofPred_eq,row,realize_rvMulTerm,SortedTerm.realize]
  change (∃ x : H, x.val = w .rv ∘ Sum.inl ∧ f x.val = w .rv ∘ Sum.inr) ↔
    _ ∧ ∀ i, w .rv (.inr i) = f (w .rv ∘ Sum.inl) i
  exact ⟨fun ⟨x,h,h'⟩ => ⟨h ▸ x.property,fun i => h ▸ (congrFun h' i).symm⟩,
    fun ⟨hx,h⟩ => ⟨⟨_,hx⟩,rfl,funext fun i => (h i).symm⟩⟩

variable [Module F (Additive (PositiveRV O))] [Module F (Additive O.ValueGroupˣ)]
  (v : Additive (PositiveRV O) →ₗ[F] Additive O.ValueGroupˣ)
  (hv : ∀ x, v x = Additive.ofMul (positiveValueMap O x.toMul))
  (powers : ∀ e (x : Additive (PositiveRV O)), positiveRVToRV0 O (e • x).toMul =
    P e (positiveRVToRV0 O x.toMul))

include hv powers in
/-- The first paper's `positive_affine_lift`, with the formula of the lift. -/
theorem positive_affine_explicit {k} (A : (Matrix (Fin k) (Fin k) F)ˣ) (u : Fin k → Additive (PositiveRV O))
    (old : ∀ i, codeTuple O u i ∈ S.carrier .rv) (D : Set (Fin k → V))
    (hd : isRVSet model S (positiveSharp O v D)) :
    ∃ e : positiveSharp O v D ≃ positiveSharp O v (affineLift A (v ∘ u) '' D),
      SortedDefinableOver model S.carrier (rvGraph (fun x => (e x).val)) ∧
      (∀ x, (fun i => Additive.ofMul (lab ((e x).val i)).2) =
        affineLift A (v ∘ u) (fun i => Additive.ofMul (lab (x.val i)).2)) ∧
      ∀ x, (e x).val = rvAffineMonomial O P A.val (codeTuple O u) x.val := by
  let f := rvAffineMonomial O P A.val (codeTuple O u)
  have law (x : Fin k → Additive (PositiveRV O)) : f (codeTuple O x) = codeTuple O (affineLift A u x) :=
    code_affine O P powers A.val u x
  have image_eq : f '' positiveSharp O v D = positiveSharp O v (affineLift A (v ∘ u) '' D) := by
    ext y
    constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨_,⟨_,hx,(affineLift_value v A u x).symm⟩,(law x).symm⟩
    · rintro ⟨y,⟨a,ha,eq⟩,rfl⟩
      let x := (affineLift A u).symm y
      have ex : affineLift A u x = y := Equiv.apply_symm_apply _ _
      have vx : v ∘ x = a := (affineLift A (v ∘ u)).injective
        ((affineLift_value v A u x).symm.trans ((congrArg (v ∘ ·) ex).trans eq.symm))
      exact ⟨_,⟨x,show v ∘ x ∈ D by rwa [vx],rfl⟩,(law x).trans (congrArg (codeTuple O) ex)⟩
  have inj : Set.InjOn f (positiveSharp O v D) := by
    rintro _ ⟨x,_,rfl⟩ _ ⟨y,_,rfl⟩ eq
    exact congrArg (codeTuple O) ((affineLift A u).injective
      (codeTuple_injective O ((law x).symm.trans (eq.trans (law y)))))
  let e := (Equiv.Set.imageOfInjOn f _ inj).trans (Set.equivOfEq image_eq)
  refine ⟨e,definable_monomial_map O hO P S _ hd A.val (fun i => ⟨_,old i⟩),?_,fun _ => rfl⟩
  have codeval (x : Fin k → Additive (PositiveRV O)) :
      (fun i => Additive.ofMul (lab (codeTuple O x i)).2) = v ∘ x := by
    funext i
    rw [codeTuple,signedLabel_code]; exact (hv (x i)).symm
  rintro ⟨_,x,hx,rfl⟩
  change (fun i => Additive.ofMul (lab (f (codeTuple O x) i)).2) = _
  rw [law,codeval,codeval]; exact affineLift_value v A u x

section Cells

variable {JG JS : Language} [JG.Structure O.ValueGroupˣ] [JS.Structure (SignedValueGroup O)]
  (s : Additive O.ValueGroupˣ →ₗ[F] Additive (PositiveRV O)) (hs : v.comp s = LinearMap.id)
  (G : Submodule F (Additive O.ValueGroupˣ)) (A : Set (SignedValueGroup O))
  (reps : ∀ γ : G, positiveRVToRV0 O (s γ.val).toMul ∈ S.carrier .rv)

local instance valueLiftAdditiveStructure : JG.Structure (Additive O.ValueGroupˣ) :=
  inferInstanceAs (JG.Structure O.ValueGroupˣ)

local instance valueLiftSignedStructure : JS.Structure (SignTypeˣ × Additive O.ValueGroupˣ) :=
  inferInstanceAs (JS.Structure (SignedValueGroup O))

variable (interpret : SignedInterpretation (J := JG) (H := JS) (G : Set (Additive O.ValueGroupˣ)) A)
  (defSharp : ∀ {k} {D : Set (Fin k → SignedValueGroup O)}, A.Definable JS D →
    isRVSet _ S (sharp (canonicalStructure (L := J) O hO P) (signedLabel O hO) D))
  (witness : ∀ {n} (D : Set (Fin n → RV0 O)), isRVSet _ S D → D.Nonempty →
    ∃ x ∈ D, ∀ i, x i ∈ S.carrier .rv)

local notation "sh" => sharp model lab

/-- The label of a quotient of nonzero elements of `RV`. -/
theorem signedLabel_mul_inv {t r : RV0 O} (ht : t ≠ 0) (hr : r ≠ 0) :
    lab (t * r⁻¹) = lab t * (lab r)⁻¹ := by
  apply WithZero.coe_injective
  rw [signedLabel_coe O hO (mul_ne_zero ht (inv_ne_zero (G₀ := RV0 O) hr)), map_mul, map_inv₀,
    WithZero.coe_mul, WithZero.coe_inv, signedLabel_coe O hO ht, signedLabel_coe O hO hr]

include hv hs reps powers interpret defSharp witness in
/-- The first paper's `signed_affine_cell_lift`, with the formula of the lift: a monomial map
`t ↦ (c_i Π_j P(T_ij)(t_j d_j))_i` whose arguments `t_j d_j` are positive on the source. -/
theorem cell_lift_explicit {k} (b c : Fin k → SignTypeˣ)
    (T : (Matrix (Fin k) (Fin k) F)ˣ) (δ : Fin k → G)
    (D : Set (Fin k → V)) (hd : (G : Set V).Definable JG D) :
    ∃ (e : sh (signInsert b '' D) ≃ sh (signInsert c '' (affineLift T (Subtype.val ∘ δ) '' D)))
      (cc dd : Fin k → RV0 O),
      SortedDefinableOver model S.carrier (rvGraph (fun x => (e x).val)) ∧
      (∀ x, lab ∘ (e x).val = signInsert c (affineLift T (Subtype.val ∘ δ)
        (fun i => Additive.ofMul (lab (x.val i)).2))) ∧
      (∀ i, cc i ≠ 0) ∧
      (∀ t : Fin k → RV0 O, (∀ j, t j ≠ 0) → (∀ j, (lab (t j)).1 = b j) →
        ∀ j, IsPositiveRV O (t j * dd j)) ∧
      ∀ x, (e x).val = scaledMonomial O P cc T.val dd x.val := by
  let oneSign : Fin k → SignTypeˣ := fun _ => 1
  let W := affineLift T (Subtype.val ∘ δ) '' D
  have eqPos (B : Set (Fin k → V)) : sh (signInsert oneSign '' B) = positiveSharp O v B :=
    signed_sharp_positive O hO v hv P B
  have hd' : isRVSet model S (sh (signInsert oneSign '' D)) :=
    defSharp (signed_stratum_definable _ _ @interpret oneSign D hd)
  let u i := s (δ i).val
  have vu : v ∘ u = Subtype.val ∘ δ := funext fun i => DFunLike.congr_fun hs (δ i).val
  have pos : ∃ e : sh (signInsert oneSign '' D) ≃ sh (signInsert oneSign '' W),
      SortedDefinableOver model S.carrier (rvGraph fun x => (e x).val) ∧
      (∀ x, (fun i => Additive.ofMul (lab ((e x).val i)).2) =
        affineLift T (Subtype.val ∘ δ) (fun i => Additive.ofMul (lab (x.val i)).2)) ∧
      ∀ x, (e x).val = rvAffineMonomial O P T.val (codeTuple O u) x.val := by
    rw [eqPos D, eqPos W]
    have h := positive_affine_explicit O hO P S v hv powers T u
      (fun i => reps (δ i)) D ((eqPos D) ▸ hd')
    rw [vu] at h
    exact h
  obtain ⟨f, hf, lf, ff⟩ := pos
  obtain ⟨rb, nrb, hrb⟩ := old_sign_tuple O hO P S G A @interpret @defSharp @witness b
  obtain ⟨rc, nrc, hrc⟩ := old_sign_tuple O hO P S G A @interpret @defSharp @witness c
  obtain ⟨p, hp, lp, fp⟩ := restore_sign_explicit O hO P S b D rb nrb hrb hd'
  obtain ⟨q, hq, lq, fq⟩ := restore_sign_explicit O hO P S c W rc nrc hrc
    (rv_equivalent_target_definable ⟨f, hf⟩)
  let cc : Fin k → RV0 O := fun i => (rc i).val * codeTuple O u i
  let dd : Fin k → RV0 O := fun j => ((rb j).val)⁻¹
  refine ⟨(p.symm.trans f).trans q, cc, dd,
    definable_rvGraph_comp (p.symm.trans f) q
      (definable_rvGraph_comp p.symm f (definable_rvGraph_inverse p hp) hf) hq, ?_, ?_, ?_, ?_⟩
  · intro x
    let z := p.symm x
    have same (i : Fin k) : (lab (z.val i)).2 = (lab (x.val i)).2 := by
      have h := congrArg Prod.snd (lp z i)
      rw [show p z = x from p.apply_symm_apply x] at h
      exact h.symm
    funext i
    change lab ((q (f z)).val i) = _
    rw [lq]
    apply congrArg (Prod.mk (c i))
    exact (congrFun (lf z) i).trans
      (congrFun (congrArg (affineLift T (Subtype.val ∘ δ)) (funext same)) i)
  · intro i
    exact mul_ne_zero (nrc i) (IsPositiveRV.ne_zero O (positiveRVToRV0_pos O _))
  · intro t ht hsign j
    have hr : (rb j).val ≠ 0 := nrb j
    rw [← signedLabel_pos O hO (mul_ne_zero (ht j) (inv_ne_zero (G₀ := RV0 O) hr)),
      signedLabel_mul_inv O hO (ht j) hr, Prod.fst_mul, Prod.fst_inv, hsign j, hrb j]
    exact mul_inv_cancel (b j)
  · intro x
    have hz : (p.symm x).val = fun j => ((rb j).val)⁻¹ * x.val j := by
      have h := fp (p.symm x)
      rw [p.apply_symm_apply] at h
      funext j
      rw [h]
      exact (inv_mul_cancel_left₀ (G₀ := RV0 O) (nrb j) _).symm
    funext i
    change (q (f (p.symm x))).val i = _
    rw [fq, ff, hz]
    simp only [scaledMonomial, rvAffineMonomial, cc, dd]
    rw [Finset.prod_map_toList (M := RV0 O) (Finset.univ : Finset (Fin k)),
      mul_assoc (G := RV0 O)]
    congr 2
    exact Finset.prod_congr rfl fun j _ => by rw [mul_comm (G := RV0 O)]

include hv hs reps powers interpret defSharp witness in
/-- The first paper's `lemma_4_12`, with the formula of the lift on each piece of the partition. -/
theorem piecewise_lift_explicit {k} {D C : Set (Fin k → SignedValueGroup O)} (e : D ≃ C)
    (p : SignedAffinePartition (JG := JG) G e) :
    ∃ f : sh D ≃ sh C, SortedDefinableOver model S.carrier (rvGraph fun x => (f x).val) ∧
      (∀ x : sh D, lab ∘ (f x).val = (e ⟨lab ∘ x.val,by
        have hx : (∀ i, x.val i ≠ 0) ∧ lab ∘ x.val ∈ D := x.property
        exact hx.2⟩).val) ∧
      ∃ cc dd : Fin p.count → Fin k → RV0 O, (∀ r i, cc r i ≠ 0) ∧
        (∀ r (t : Fin k → RV0 O), (∀ j, t j ≠ 0) → (∀ j, (lab (t j)).1 = p.inputSign r j) →
          ∀ j, IsPositiveRV O (t j * dd r j)) ∧
        ∀ r (x : sh D), lab ∘ x.val ∈ signInsert (p.inputSign r) '' p.domain r →
          (f x).val = scaledMonomial O P (cc r) (p.matrix r).val (dd r) x.val := by
  let U i := signInsert (p.inputSign i) '' p.domain i
  let W i := signInsert (p.outputSign i) '' (affineLift (p.matrix i) (Subtype.val ∘ p.intercept i) '' p.domain i)
  have inc (i) : U i ⊆ D := p.cover ▸ Set.subset_iUnion U i
  have image (i) (y : Fin k → SignedValueGroup O) : y ∈ W i ↔ ∃ x : D, x.val ∈ U i ∧ (e x).val = y := by
    constructor
    · rintro ⟨_,⟨a,ha,rfl⟩,rfl⟩
      have h : signInsert (p.inputSign i) a ∈ U i := ⟨a,ha,rfl⟩
      exact ⟨⟨_,inc i h⟩,h,p.action i a ha _ rfl⟩
    · rintro ⟨x,⟨a,ha,hx⟩,rfl⟩
      exact ⟨_,⟨a,ha,rfl⟩,(p.action i a ha x hx).symm⟩
  have dst : (⋃ i, W i) = C := by
    ext y
    constructor
    · intro hy
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hy
      obtain ⟨x,_,rfl⟩ := (image i y).mp hi
      exact (e x).property
    · intro hy
      let x := e.symm ⟨y,hy⟩
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (p.cover.ge x.property)
      exact Set.mem_iUnion.mpr ⟨i,(image i y).mpr ⟨x,hi,congrArg Subtype.val (e.apply_symm_apply _)⟩⟩
  have disj : Pairwise fun i j => Disjoint (W i) (W j) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro y hi hj
    obtain ⟨x,hx,ex⟩ := (image i y).mp hi
    obtain ⟨z,hz,ez⟩ := (image j y).mp hj
    have eq := e.injective (Subtype.ext (ex.trans ez.symm))
    exact Set.disjoint_left.mp (p.disjoint hij) hx (eq ▸ hz)
  have unionSharp (B : Fin p.count → Set (Fin k → SignedValueGroup O)) :
      (⋃ i, sh (B i)) = sh (⋃ i, B i) := by
    ext x
    simp only [Set.mem_iUnion,sharp,Set.mem_ofPred_eq]
    exact ⟨fun ⟨i,hn,hi⟩ => ⟨hn,i,hi⟩,fun ⟨hn,i,hi⟩ => ⟨i,hn,hi⟩⟩
  have disjSharp (B : Fin p.count → Set (Fin k → SignedValueGroup O)) (h : Pairwise fun i j => Disjoint (B i) (B j)) :
      Pairwise fun i j => Disjoint (sh (B i)) (sh (B j)) :=
    fun _ _ hij => Set.disjoint_left.mpr fun _ hx hy => Set.disjoint_left.mp (h hij) hx.2 hy.2
  choose f cc dd hf lf hcc hdd ff using fun i => cell_lift_explicit O hO P S v hv powers s hs G A reps
    @interpret @defSharp @witness (p.inputSign i) (p.outputSign i) (p.matrix i) (p.intercept i)
    (p.domain i) (p.definable i)
  obtain ⟨g,hg,lg⟩ := glue_rv_equivalences (fun i => sh (U i)) (fun i => sh (W i))
    ((unionSharp U).trans (congrArg sh p.cover)) ((unionSharp W).trans (congrArg sh dst))
    (disjSharp U p.disjoint) (disjSharp W disj) f hf
  refine ⟨g,hg,?_,cc,dd,hcc,hdd,?_⟩
  swap
  · intro r x hx
    let t : sh (U r) := ⟨x.val,x.property.1,hx⟩
    rw [lg r t x rfl, ff]
  intro x
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (p.cover.ge x.property.2)
  let t : sh (U i) := ⟨x.val,x.property.1,hi⟩
  obtain ⟨a,ha,eq⟩ := hi
  rw [lg i t x rfl,lf]
  have same : (fun j => Additive.ofMul (lab (t.val j)).2) = a :=
    funext fun j => (congrArg Prod.snd (congrFun eq j)).symm
  rw [same]
  exact (p.action i a ha _ eq).symm

end Cells

end IntegrationTCVF.Section3
