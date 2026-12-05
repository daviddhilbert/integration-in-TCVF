module

public import TCVFSection5.IntegralsGammaBaseLifts
public import TCVFSection5.IntegralsGammaClass
public import TCVFSection5.MainTheorems
public import TCVFSection4.GammaDiamond
public import Section5.UniformGeneratedBijections
public import Section5.DefinableBijectionSchemes
public import TCVFSection5.Integrals
public import TCVFSection5.Lemma516FinalBases
import TCVFSection5.Lemma516Jacobian
import all TCVFSection4.GammaDiamond
import TCVFSection4.Proposition413
import TCVFSection4.Lifting

/-!
# Fiberwise comparison of signed VF objects

Definable fiberwise bijections and their Jacobians compare ordinary signed sharp charts.
An RV history indexes proper invariant field families and controls the continuity
of maps whose tail behavior depends on the history.
-/

public section
noncomputable section

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2
  IntegrationTCVF.Section3 IntegrationTCVF.Section4 FirstOrder Set Topology

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}

local instance instPreorderTopologyGammaFieldwise : TopologicalSpace K := Preorder.topology K

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Pt[" k ", " r "]" => (Fin k → K) × (Fin r → RV0 O)
local notation "Mix[" k ", " r "]" =>
  SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r))

variable {S : SortedSubstructure M₀} {n k r : ℕ}

/-- The determinant of a map fixing the retained coordinates is its fiber determinant. -/
theorem hasVFJacobianAt_tail {f : (Fin (n + k) → K) → Fin (n + k) → K}
    (keep : ∀ x, f x ∘ Fin.castAdd k = x ∘ Fin.castAdd k)
    {a : Fin n → K} {v : Fin k → K} {J : K}
    (hJ : HasVFJacobianAt f (combine a v) J) :
    HasVFJacobianAt (fun w => f (combine a w) ∘ Fin.natAdd n) v J := by
  obtain ⟨D, hD, rfl⟩ := hJ
  let B := D.submatrix (Fin.natAdd n) (Fin.natAdd n)
  refine ⟨B, fun i j => ?_, ?_⟩
  · simpa only [B, Matrix.submatrix_apply, Function.comp_apply, combine_natAdd, update_combine_right]
      using hD (Fin.natAdd n i) (Fin.natAdd n j)
  · let C := D.submatrix (Fin.natAdd n) (Fin.castAdd k)
    have he : D.submatrix finSumFinEquiv finSumFinEquiv = Matrix.fromBlocks 1 0 C B := by
      ext (i | i) (j | j)
      · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, finSumFinEquiv_apply_left]
        have h := hD (Fin.castAdd k i) (Fin.castAdd k j)
        have hg (x : Fin (n+k) → K) : f x (Fin.castAdd k i) = x (Fin.castAdd k i) :=
          congrFun (keep x) i
        simp only [hg, update_combine_left, combine_castAdd] at h
        by_cases e : i = j
        · subst j
          simp only [Function.update_self] at h
          simpa only [Matrix.one_apply_eq] using h.unique (hasOrderDerivativeAt_id (a i))
        · simp only [Function.update_of_ne e] at h
          simpa only [Matrix.one_apply_ne e] using h.unique (hasOrderDerivativeAt_const (a i) (a j))
      · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
          finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
        have h := hD (Fin.castAdd k i) (Fin.natAdd n j)
        have hg (x : Fin (n+k) → K) : f x (Fin.castAdd k i) = x (Fin.castAdd k i) :=
          congrFun (keep x) i
        simp only [hg, update_combine_right, combine_castAdd, combine_natAdd] at h
        exact h.unique (hasOrderDerivativeAt_const (a i) (v j))
      · rfl
      · rfl
    rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv D, he,
      Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]

/-- Smallness of all field slices implies smallness in the full field block. -/
theorem vfDimLT_of_small_field_slices {D : Set Mix[n + k, r]}
    (h : ∀ a : Fin n → K, VFDimLT
      {x : Mix[k, r] | mixedPoint (combine a (x .vf)) (x .rv) ∈ D} k) :
    VFDimLT D (n + k) := by
  apply vfDimLT_of_interior_fiber
  intro t
  apply interior_eq_empty_of_retained_slices
  intro a
  have he : (combine a) ⁻¹' sortedFiber (mixedTuple '' D) t =
      sortedFiber (mixedTuple '' {x : Mix[k, r] | mixedPoint (combine a (x .vf)) (x .rv) ∈ D}) t := by
    ext v
    constructor
    · rintro ⟨x, hx, he⟩
      have he' : x = mixedPoint (combine a v) t := by
        rw [← mixedPoint_eta x]
        exact congrArg₂ mixedPoint (congrArg Prod.fst he) (congrArg Prod.snd he)
      exact ⟨mixedPoint v t, show mixedPoint (combine a v) t ∈ D from he' ▸ hx, rfl⟩
    · rintro ⟨x, hx, he⟩
      change mixedPoint (combine a (x .vf)) (x .rv) ∈ D at hx
      have hv : x .vf = v := congrArg Prod.fst he
      have ht : x .rv = t := congrArg Prod.snd he
      exact ⟨mixedPoint (combine a (x .vf)) (x .rv), hx, Prod.ext (congrArg (combine a) hv) ht⟩
  rw [he]
  exact IntegrationTCVF.Section3.interior_fiber_eq_empty_of_vfDimLT (h a) t

/-- Smallness of a field slice is first-order in the retained VF tuple. -/
theorem mixedPred_small_field_slice {S : SortedSubstructure M₀} {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := K) F) {Q : Pt[n + k, r] → Prop}
    (hQ : MixedPred (O := O) (J := L) (P := P) S (fun v t => Q (v, t))) :
    MixedPred (O := O) (J := L) (P := P) S (R := Empty)
      (fun a _ => VFDimLT {x : Mix[k, r] | Q (combine a (x .vf), x .rv)} k) := by
  have hp := gammaDiamond_mixedPred_nonempty_interior (I := Fin n) (R := Fin r)
    hF (hQ.comap finSumFinEquiv.symm id)
  have hp' := (DefFnRep.mixedExistsRV
    (hp.comap id (Sum.inr : Fin r → Empty ⊕ Fin r))).not
  refine hp'.congr fun a _ => ?_
  have he (t : Fin r → RV0 O) :
      sortedFiber (mixedTuple '' {x : Mix[k, r] | Q (combine a (x .vf), x .rv)}) t =
      {v | Q (combine a v, t)} := by
    ext v
    constructor
    · rintro ⟨x, hx, h⟩
      have hv : x .vf = v := congrArg Prod.fst h
      have ht : x .rv = t := congrArg Prod.snd h
      rwa [← hv, ← ht]
    · intro h
      exact ⟨mixedPoint v t, h, rfl⟩
  change (¬ ∃ t : Fin r → RV0 O, (interior {v | Q (combine a v, t)}).Nonempty) ↔ _
  simp only [not_exists, Set.not_nonempty_iff_eq_empty, ← he]
  exact ⟨vfDimLT_of_interior_fiber, fun h t =>
    IntegrationTCVF.Section3.interior_fiber_eq_empty_of_vfDimLT h t⟩

/-- A definable bijection fixing the base preserves signed forms if it does so on every
field slice outside fiberwise lower-dimensional sets. -/
theorem gammaVF_isomorphic_of_fieldwise_bijection {S : SortedSubstructure M₀}
    (I : MuVFInputs (O := O) (J := L) (P := P) S)
    {A B : MuGammaVFObject M₀ S (n + k)}
    {f : Pt[n + k, A.rvArity] → Pt[n + k, B.rvArity]}
    (hf : BijOn f (fromSorted A.carrier) (fromSorted B.carrier))
    (hg : MixedPred (O := O) (J := L) (P := P) S (GraphOn (fromSorted A.carrier) f))
    (keep : ∀ p, (f p).1 ∘ Fin.castAdd k = p.1 ∘ Fin.castAdd k)
    (N : Set Mix[n + k, A.rvArity]) (hN : SortedDefinableOver M₀ S.carrier N)
    (hsmall : ∀ a : Fin n → K, VFDimLT
      {x : Mix[k, A.rvArity] | mixedPoint (combine a (x .vf)) (x .rv) ∈ N} k)
    (hform : ∀ a : Fin n → K, ∀ v : Fin k → K, ∀ t,
      mixedPoint (combine a v) t ∈ A.carrier → mixedPoint (combine a v) t ∉ N →
      ∀ J : K, HasVFJacobianAt (fun w => (f (combine a w, t)).1 ∘ Fin.natAdd n) v J →
      (IntegrationTCVF.Section4.MuGammaVFObject.formExt A) (combine a v, t) = (IntegrationTCVF.Section4.MuGammaVFObject.formExt B) (f (combine a v, t)) * signedValuation O hO.out J) :
    A.Isomorphic B := by
  have hj : DiamondJacobianOn (S := S) (A := A.carrier) (f := f)
      (signedValuation O hO.out) (IntegrationTCVF.Section4.MuGammaVFObject.formExt A) (IntegrationTCVF.Section4.MuGammaVFObject.formExt B) := by
    refine ⟨N, hN, vfDimLT_of_small_field_slices hsmall, fun x hx hxN J hJ => ?_⟩
    let a := x .vf ∘ Fin.castAdd k
    let v := x .vf ∘ Fin.natAdd n
    have e : combine a v = x .vf := combine_eta _
    have hex : mixedPoint (combine a v) (x .rv) = x := by rw [e, mixedPoint_eta]
    have hj' : HasVFJacobianAt (fun w => (f (w, x .rv)).1) (combine a v) J := e.symm ▸ hJ
    have h := hform a v (x .rv) (hex.symm ▸ hx) (hex.symm ▸ hxN) J
      (hasVFJacobianAt_tail (fun w => keep (w, x .rv)) hj')
    simpa only [e] using h
  obtain ⟨R, hR, hRk, hJ⟩ := diamond_regular_jacobian I (signedValuation O hO.out)
    A.definable B.definable hf.injOn hf.image_eq hg hj
  let e := EssentialBijection.ofInjOn mem_fromSorted_iff mem_fromSorted_iff A.definable B.definable
    hf.injOn hf.image_eq hg
  refine ⟨⟨e, R, hR, hRk, fun x hx => ?_⟩⟩
  obtain ⟨J, hJx, _, hw⟩ := hJ x hx
  refine ⟨J, hJx, ?_⟩
  change (IntegrationTCVF.Section4.MuGammaVFObject.formExt A) (x.val .vf, x.val .rv) =
    (IntegrationTCVF.Section4.MuGammaVFObject.formExt B) ((e.equiv x).val .vf, (e.equiv x).val .rv) * signedValuation O hO.out J at hw
  exact (gammaFormExt_eq A x.val (e.domain_subset x.property)).symm.trans (hw.trans
    (congrArg (· * signedValuation O hO.out J)
      (gammaFormExt_eq B (e.equiv x).val (e.range_subset (e.equiv x).property))))

/-- A relatively unary family of signed bijections gives a diamond step when its matched
field fibers are open and the maps are continuous on those fibers. -/
def gammaDiamondStep_of_fieldwise_bijection {F : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P F)
    {A B : MuGammaVFObject M₀ S (n + k)}
    (hA : MuGammaVFObject.IsProperInvariantObject A)
    (hB : MuGammaVFObject.IsProperInvariantObject B)
    {f : Pt[n + k, A.rvArity] → Pt[n + k, B.rvArity]}
    (hf : BijOn f (fromSorted A.carrier) (fromSorted B.carrier))
    (hg : MixedPred (O := O) (J := L) (P := P) S (GraphOn (fromSorted A.carrier) f))
    (hdef : MapDefinable (L := L) (P := P) f)
    (keep : ∀ p, (f p).1 ∘ Fin.castAdd k = p.1 ∘ Fin.castAdd k)
    (unary : IsUnaryStepOn (O := O) (fromSorted A.carrier) f)
    (hcont : ∀ s t, ContinuousOn (fiberMap f s) (fiberDom (fromSorted A.carrier) f s t))
    (hdom : ∀ s t, IsOpen (fiberDom (fromSorted A.carrier) f s t))
    (hran : ∀ s t, IsOpen (fiberRan (fromSorted A.carrier) f s t))
    (N : Set Mix[n + k, A.rvArity]) (hN : SortedDefinableOver M₀ S.carrier N)
    (hsmall : ∀ a : Fin n → K, VFDimLT
      {x : Mix[k, A.rvArity] | mixedPoint (combine a (x .vf)) (x .rv) ∈ N} k)
    (hform : ∀ a : Fin n → K, ∀ v : Fin k → K, ∀ t,
      mixedPoint (combine a v) t ∈ A.carrier → mixedPoint (combine a v) t ∉ N →
      ∀ J : K, HasVFJacobianAt (fun w => (f (combine a w, t)).1 ∘ Fin.natAdd n) v J →
      MuGammaVFObject.formExt A (combine a v, t) =
        MuGammaVFObject.formExt B (f (combine a v, t)) * signedValuation O hO.out J) :
    GammaDiamondStep A B where
  map := f
  unary := unary
  injOn := hf.injOn
  image := hf.image_eq
  graph := hg
  cont := hcont
  covariant := isProperCovariant_of_bijective I
    (MixedPred.toTop (mixedPred_of_sorted mem_fromSorted_iff A.definable))
    hdef hA.1 hB.1 hf.image_eq hf.injOn hcont hdom hran
  jacobian := by
    refine ⟨N, hN, vfDimLT_of_small_field_slices hsmall, fun x hx hxN J hJ => ?_⟩
    let a := x .vf ∘ Fin.castAdd k
    let v := x .vf ∘ Fin.natAdd n
    have e : combine a v = x .vf := combine_eta _
    have hex : mixedPoint (combine a v) (x .rv) = x := by rw [e, mixedPoint_eta]
    have hj : HasVFJacobianAt (fun w => (f (w, x .rv)).1) (combine a v) J := e.symm ▸ hJ
    have h := hform a v (x .rv) (hex.symm ▸ hx) (hex.symm ▸ hxN) J
      (hasVFJacobianAt_tail (fun w => keep (w, x .rv)) hj)
    simpa only [e] using h

/-- A finite definable partition selects a whole family of predicates at each retained tuple. -/
theorem uniform_field_schemes {S : SortedSubstructure M₀} (H : IntegrationBaseInputs S)
    {W : Type*} {D : Set (Fin n → K)}
    (hD : MixedPred (O := O) (J := L) (P := P) S (R := Empty) (fun a _ => a ∈ D))
    (good : W → (Fin n → K) → Prop)
    (hgood : ∀ w, MixedPred (O := O) (J := L) (P := P) S (R := Empty) (fun a _ => good w a))
    (cover : ∀ a ∈ D, ∃ w, good w a) :
    ∃ (C : Finset W) (part : {w // w ∈ C} → Set (Fin n → K)),
      (∀ i, MixedPred (O := O) (J := L) (P := P) S (R := Empty) (fun a _ => a ∈ part i)) ∧
      (∀ i a, a ∈ part i → good i.val a) ∧
      Pairwise (fun i j => Disjoint (part i) (part j)) ∧ (⋃ i, part i) = D := by
  let V := MixedVariables n Empty
  let U : Set (SortedAssignment (CanonicalSort O) V) := {p | p .vf ∈ D}
  let B (w : W) : Set (SortedAssignment (CanonicalSort O) V) := {p | good w (p .vf)}
  have hd : SortedDefinableOver M₀ S.carrier U := hD
  have hb : ∀ w, SortedDefinableOver M₀ S.carrier (B w) := hgood
  obtain ⟨C, parts, defParts, sub, disj, hcover⟩ :=
    finite_definable_partition_of_cover (H.lift.satVF n) U hd B hb (fun _ h => cover _ h)
  let part (i : {w // w ∈ C}) := {a | fieldTupleAssignment (X := CanonicalSort O) a ∈ parts i}
  have hp (i) : MixedPred (O := O) (J := L) (P := P) S (R := Empty)
      (fun a _ => a ∈ part i) := by
    obtain ⟨φ, hφ⟩ := defParts i
    refine ⟨φ, fun p => ?_⟩
    have he : fieldTupleAssignment (X := CanonicalSort O) (p .vf) = p := by
      funext s j
      cases s with
      | vf => rfl
      | rv => exact j.elim
    exact (show fieldTupleAssignment (p .vf) ∈ parts i ↔ p ∈ parts i from by rw [he]).trans (hφ p)
  refine ⟨C, part, hp, fun i a ha => sub i ha, ?_, ?_⟩
  · intro i j hij
    exact Set.disjoint_left.mpr fun _ hi hj => (Set.disjoint_left.mp (disj hij)) hi hj
  · ext a
    have h : fieldTupleAssignment (X := CanonicalSort O) a ∈ (⋃ i, parts i) ↔ a ∈ D := by
      rw [hcover]
      rfl
    simpa only [part, mem_iUnion, mem_setOf_eq] using h

local notation "MP" => MixedPred (O := O) (J := L) (P := P)

abbrev retainedField (w : Fin (n + k) → K) : Fin n → K := w ∘ Fin.castAdd k

abbrev inFieldSlice {m : ℕ} (D : Set Mix[n + k, m]) (a : Fin n → K) :
    Set Mix[k, m] := {x | mixedPoint (combine a (x .vf)) (x .rv) ∈ D}

abbrev embedFieldSlice {m : ℕ} (a : Fin n → K) (x : Pt[k, m]) : Pt[n + k, m] :=
  (combine a x.1, x.2)

private theorem retainedField_combine (a : Fin n → K) (v : Fin k → K) :
    retainedField (combine a v) = a := funext (combine_castAdd a v)

/-- A comparison scheme specifies an essential bijection and its Jacobian test on
each tuple in a definable validity locus. -/
structure GammaFieldwiseScheme {S : SortedSubstructure M₀}
    (A B : MuGammaVFObject M₀ S (n + k)) where
  domain : Set Mix[n + k, A.rvArity]
  range : Set Mix[n + k, B.rvArity]
  exceptional : Set Mix[n + k, A.rvArity]
  domain_def : SortedDefinableOver M₀ S.carrier domain
  range_def : SortedDefinableOver M₀ S.carrier range
  exceptional_def : SortedDefinableOver M₀ S.carrier exceptional
  domain_sub : domain ⊆ A.carrier
  range_sub : range ⊆ B.carrier
  map : Pt[n + k, A.rvArity] → Pt[n + k, B.rvArity]
  graph : MP S (GraphOn (fromSorted domain) map)
  keep : ∀ p, retainedField (map p).1 = retainedField p.1
  good : Set (Fin n → K)
  good_def : MP S (R := Empty) (fun a _ => a ∈ good)
  bijective : ∀ a ∈ good,
    BijOn map {x ∈ fromSorted domain | retainedField x.1 = a}
      {x ∈ fromSorted range | retainedField x.1 = a}
  missing_source : ∀ a ∈ good, VFDimLT (inFieldSlice (A.carrier \ domain) a) k
  missing_target : ∀ a ∈ good, VFDimLT (inFieldSlice (B.carrier \ range) a) k
  small_exceptional : ∀ a ∈ good, VFDimLT (inFieldSlice exceptional a) k
  preserves : ∀ a ∈ good, ∀ x : Pt[k, A.rvArity],
    embedFieldSlice a x ∈ fromSorted domain → embedFieldSlice a x ∉ fromSorted exceptional →
    ∀ J, HasVFJacobianAt (fun w => (map (combine a w, x.2)).1 ∘ Fin.natAdd n) x.1 J →
    (IntegrationTCVF.Section4.MuGammaVFObject.formExt A) (embedFieldSlice a x) = (IntegrationTCVF.Section4.MuGammaVFObject.formExt B) (map (embedFieldSlice a x)) * signedValuation O hO.out J

private theorem mixedPred_by_field_scheme {S : SortedSubstructure M₀}
    {I R : Type} {ι : Type*} [Finite ι]
    (part : ι → Set (Fin n → K))
    (hpart : ∀ i, MP S (R := Empty) (fun a _ => a ∈ part i))
    (choosePart : (Fin n → K) → ι) (hchoose : ∀ a i, choosePart a = i ↔ a ∈ part i)
    (f : Fin n → I) (Q : ι → (I → K) → (R → RV0 O) → Prop)
    (hQ : ∀ i, MP S (Q i)) :
    MP S (fun v t => Q (choosePart (v ∘ f)) v t) := by
  have h := (MixedPred.iInter fun i : ι =>
    (((hpart i).comap f Empty.elim).and (hQ i)).not).not
  refine h.congr fun v t => ?_
  simp only [not_forall, not_not, ← hchoose]
  exact ⟨fun ⟨i, e, hi⟩ => e.symm ▸ hi, fun h => ⟨_, rfl, h⟩⟩

/-- Uniformly valid fiber schemes glue to an ordinary signed VF isomorphism. -/
theorem GammaFieldwiseScheme.isomorphic_of_cover {S : SortedSubstructure M₀}
    (H : IntegrationBaseInputs S)
    {A B : MuGammaVFObject M₀ S (n + k)}
    (cover : ∀ a, ∃ W : GammaFieldwiseScheme A B, a ∈ W.good) : A.Isomorphic B := by
  classical
  have hU : MP S (I := Fin n) (R := Empty) (fun _ _ => True) :=
    ⟨.imp .falsum .falsum, fun _ => ⟨fun _ h => h, fun _ => trivial⟩⟩
  obtain ⟨C, part, hpart, hgood, hdisj, he⟩ := uniform_field_schemes H
    (D := Set.univ) (hU.congr fun _ _ => iff_of_true trivial (mem_univ _))
    (fun W : GammaFieldwiseScheme A B => (· ∈ W.good)) GammaFieldwiseScheme.good_def
    (fun a _ => cover a)
  have hp (a : Fin n → K) : ∃ i, a ∈ part i := Set.mem_iUnion.mp (he.symm ▸ mem_univ a)
  let i (a : Fin n → K) := (hp a).choose
  have hi (a : Fin n → K) (j : {w // w ∈ C}) : i a = j ↔ a ∈ part j := by
    refine ⟨fun e => e ▸ (hp a).choose_spec, fun hj => ?_⟩
    by_contra hn
    exact Set.disjoint_left.mp (hdisj hn) (hp a).choose_spec hj
  let W (a : Fin n → K) := (i a).val
  have hv (a : Fin n → K) : a ∈ (W a).good := hgood _ _ ((hi a _).mp rfl)
  let D : Set Mix[n + k, A.rvArity] := {x | x ∈ (W (retainedField (x .vf))).domain}
  let R : Set Mix[n + k, B.rvArity] := {x | x ∈ (W (retainedField (x .vf))).range}
  let N : Set Mix[n + k, A.rvArity] := {x | x ∈ (W (retainedField (x .vf))).exceptional}
  let f (x : Pt[n + k, A.rvArity]) := (W (retainedField x.1)).map x
  have hD : SortedDefinableOver M₀ S.carrier D := by
    convert
      (mixedPred_by_field_scheme (ι := {w // w ∈ C}) part hpart i hi (Fin.castAdd k)
      (fun j v t => mixedPoint v t ∈ j.val.domain)
      (fun j => MixedPred.of_set j.val.domain_def)).to_set using 1
    ext x
    change (x ∈ (W (retainedField (x .vf))).domain) ↔
      mixedPoint (x .vf) (x .rv) ∈ (W (retainedField (x .vf))).domain
    rw [mixedPoint_eta]
  have hR : SortedDefinableOver M₀ S.carrier R := by
    convert
      (mixedPred_by_field_scheme (ι := {w // w ∈ C}) part hpart i hi (Fin.castAdd k)
      (fun j v t => mixedPoint v t ∈ j.val.range)
      (fun j => MixedPred.of_set j.val.range_def)).to_set using 1
    ext x
    change (x ∈ (W (retainedField (x .vf))).range) ↔
      mixedPoint (x .vf) (x .rv) ∈ (W (retainedField (x .vf))).range
    rw [mixedPoint_eta]
  have hN : SortedDefinableOver M₀ S.carrier N := by
    convert
      (mixedPred_by_field_scheme (ι := {w // w ∈ C}) part hpart i hi (Fin.castAdd k)
      (fun j v t => mixedPoint v t ∈ j.val.exceptional)
      (fun j => MixedPred.of_set j.val.exceptional_def)).to_set using 1
    ext x
    change (x ∈ (W (retainedField (x .vf))).exceptional) ↔
      mixedPoint (x .vf) (x .rv) ∈ (W (retainedField (x .vf))).exceptional
    rw [mixedPoint_eta]
  have hDA : D ⊆ A.carrier := fun _ h => (W _).domain_sub h
  have hRB : R ⊆ B.carrier := fun _ h => (W _).range_sub h
  have hkeep (x) : retainedField (f x).1 = retainedField x.1 := (W _).keep x
  have hd (a : Fin n → K) : inFieldSlice (A.carrier \ D) a = inFieldSlice
      (A.carrier \ (W a).domain) a := by
    ext x
    simp only [inFieldSlice, mem_setOf_eq, mem_diff]
    change (_ ∧ mixedPoint (combine a (x .vf)) (x .rv) ∉
      (W (retainedField (combine a (x .vf)))).domain) ↔ _
    rw [retainedField_combine]
  have hr (a : Fin n → K) : inFieldSlice (B.carrier \ R) a = inFieldSlice
      (B.carrier \ (W a).range) a := by
    ext x
    simp only [inFieldSlice, mem_setOf_eq, mem_diff]
    change (_ ∧ mixedPoint (combine a (x .vf)) (x .rv) ∉
      (W (retainedField (combine a (x .vf)))).range) ↔ _
    rw [retainedField_combine]
  have hsmallD : VFDimLT (A.carrier \ D) (n + k) := by
    apply vfDimLT_of_small_field_slices
    intro a
    change VFDimLT (inFieldSlice (A.carrier \ D) a) k
    rw [hd]
    exact (W a).missing_source a (hv a)
  have hsmallR : VFDimLT (B.carrier \ R) (n + k) := by
    apply vfDimLT_of_small_field_slices
    intro a
    change VFDimLT (inFieldSlice (B.carrier \ R) a) k
    rw [hr]
    exact (W a).missing_target a (hv a)
  have hsmallN (a : Fin n → K) : VFDimLT (inFieldSlice N a) k := by
    convert (W a).small_exceptional a (hv a) using 1
    ext x
    change (mixedPoint (combine a (x .vf)) (x .rv) ∈
      (W (retainedField (combine a (x .vf)))).exceptional) ↔ _
    rw [retainedField_combine]
    rfl
  have hG : MP S (GraphOn (fromSorted D) f) :=
    (mixedPred_by_field_scheme (ι := {w // w ∈ C}) part hpart i hi (Sum.inl ∘ Fin.castAdd k)
      (fun j => GraphOn (fromSorted j.val.domain) j.val.map) (fun j => j.val.graph)).congr
      fun _ _ => Iff.rfl
  have hf : BijOn f (fromSorted D) (fromSorted R) := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      let a := retainedField x.1
      have hb := (W a).bijective a (hv a)
      have h := hb.mapsTo (show x ∈ {p ∈ fromSorted (W a).domain | retainedField p.1 = a}
        from ⟨hx, rfl⟩)
      change mixedPoint (f x).1 (f x).2 ∈ (W (retainedField (f x).1)).range
      rw [hkeep]
      exact h.1
    · intro x hx y hy eq
      let a := retainedField x.1
      have hya : retainedField y.1 = a := (hkeep y).symm.trans
        ((congrArg (fun p => retainedField p.1) eq).symm.trans (hkeep x))
      have hb := (W a).bijective a (hv a)
      have hy' : y ∈ fromSorted (W a).domain := hya ▸ hy
      have he' : (W a).map x = (W a).map y := by
        change (W a).map x = (W (retainedField y.1)).map y at eq
        rwa [hya] at eq
      exact hb.injOn ⟨hx, rfl⟩ ⟨hy', hya⟩ he'
    · intro y hy
      let a := retainedField y.1
      obtain ⟨x, hx, he⟩ := ((W a).bijective a (hv a)).surjOn ⟨hy, rfl⟩
      refine ⟨x, ?_, ?_⟩
      · change x ∈ fromSorted (W (retainedField x.1)).domain
        rw [hx.2]
        exact hx.1
      · change (W (retainedField x.1)).map x = y
        rwa [hx.2]
  let A' := IntegrationTCVF.Section4.MuGammaVFObject.restrict A D hD hDA
  let B' := IntegrationTCVF.Section4.MuGammaVFObject.restrict B R hR hRB
  have hA' : A.Isomorphic A' :=
    ⟨IntegrationTCVF.Section4.MuGammaVFObject.restrictHom H.dim.reg A D hD hDA hsmallD⟩
  have hB' : B.Isomorphic B' :=
    ⟨IntegrationTCVF.Section4.MuGammaVFObject.restrictHom H.dim.reg B R hR hRB hsmallR⟩
  have hAB : A'.Isomorphic B' := by
    refine gammaVF_isomorphic_of_fieldwise_bijection H.dim (A := A') (B := B')
      hf hG hkeep N hN hsmallN ?_
    intro a v t hx hxN J hj
    let p : Pt[n + k, A.rvArity] := (combine a v, t)
    have hp : retainedField p.1 = a := retainedField_combine a v
    have heval (w : Fin k → K) : f (combine a w, t) = (W a).map (combine a w, t) :=
      congrArg (fun b => (W b).map (combine a w, t)) (retainedField_combine a w)
    have hx' : p ∈ fromSorted (W a).domain := hp ▸ hx
    have hn' : p ∉ fromSorted (W a).exceptional := hp ▸ hxN
    have hJ' : HasVFJacobianAt (fun w => ((W a).map (combine a w, t)).1 ∘ Fin.natAdd n) v J := by
      have heq : (fun w => (f (combine a w, t)).1 ∘ Fin.natAdd n) =
          fun w => ((W a).map (combine a w, t)).1 ∘ Fin.natAdd n :=
        funext fun w => congrArg (fun p => p.1 ∘ Fin.natAdd n) (heval w)
      exact heq ▸ hj
    have he' := (W a).preserves a (hv a) (v, t) hx' hn' J hJ'
    rw [← heval v] at he'
    have hy : f p ∈ fromSorted R := hf.mapsTo hx
    have hformA : (IntegrationTCVF.Section4.MuGammaVFObject.formExt A') p = (IntegrationTCVF.Section4.MuGammaVFObject.formExt A) p :=
      (gammaFormExt_eq A' (mixedPoint p.1 p.2) hx).trans
        (gammaFormExt_eq A (mixedPoint p.1 p.2) (hDA hx)).symm
    have hformB : (IntegrationTCVF.Section4.MuGammaVFObject.formExt B') (f p) = (IntegrationTCVF.Section4.MuGammaVFObject.formExt B) (f p) :=
      (gammaFormExt_eq B' (mixedPoint (f p).1 (f p).2) hy).trans
        (gammaFormExt_eq B (mixedPoint (f p).1 (f p).2) (hRB hy)).symm
    exact hformA.trans (he'.trans (congrArg (· * signedValuation O hO.out J) hformB.symm))
  exact (MuGammaVFObject.isomorphic_equivalence H.dim).trans hA'
    ((MuGammaVFObject.isomorphic_equivalence H.dim).trans hAB
      ((MuGammaVFObject.isomorphic_equivalence H.dim).symm hB'))

private def fieldSliceVariables (m : ℕ) :
    ∀ s, SumVariables (MixedVariables n Empty) (MixedVariables k (Fin m)) s →
      MixedVariables (n + k) (Fin m) s
  | .vf => finSumFinEquiv
  | .rv => Sum.elim Empty.elim id

private theorem named_field_slice_extension {S : SortedSubstructure M₀} {m : ℕ} (a : Fin n → K)
    (D : Set Mix[k, m]) (hD : SortedDefinableOver M₀ (baseAt (L := L) (O := O) (P := P) S a).carrier D) :
    ∃ D' : Set Mix[n + k, m], SortedDefinableOver M₀ S.carrier D' ∧ inFieldSlice D' a = D := by
  obtain ⟨Q, hQ, h⟩ := definable_fiber_as_scheme
    (fieldTupleAssignment (X := CanonicalSort O) a) D hD
  refine ⟨_, hQ.pullback_relabel (fieldSliceVariables m), Set.ext fun x => ?_⟩
  have he : (fun s => (mixedPoint (combine a (x .vf)) (x .rv)) s ∘ fieldSliceVariables m s) =
      appendAssignments (fieldTupleAssignment (X := CanonicalSort O) a) x := by
    funext s j
    cases s
    · rcases j with i | i
      · exact combine_castAdd a (x .vf) i
      · exact combine_natAdd a (x .vf) i
    · rcases j with i | i
      · exact i.elim
      · rfl
  change (fun s => (mixedPoint (combine a (x .vf)) (x .rv)) s ∘ fieldSliceVariables m s) ∈ Q ↔ _
  rw [he, h]

private theorem named_field_graph_extension {S : SortedSubstructure M₀} {m q : ℕ} (a : Fin n → K)
    {D : Mix[k, m] → Mix[k, q] → Prop}
    (hD : DefinableRelation M₀ (baseAt (L := L) (O := O) (P := P) S a).carrier D) :
    ∃ G : Pt[n + k, m] → Pt[n + k, q] → Prop,
      MP S (I := Fin (n+k) ⊕ Fin (n+k)) (R := Fin m ⊕ Fin q)
        (fun v t => G (v ∘ Sum.inl, t ∘ Sum.inl) (v ∘ Sum.inr, t ∘ Sum.inr)) ∧
      (∀ p q, G p q → retainedField q.1 = retainedField p.1) ∧
      ∀ p q, G (embedFieldSlice a p) (embedFieldSlice a q) ↔
        D (mixedPoint p.1 p.2) (mixedPoint q.1 q.2) := by
  obtain ⟨V, hV, hVa⟩ := definable_relation_fiber_as_scheme
    (fieldTupleAssignment (X := CanonicalSort O) a) D hD
  let ρ : ∀ s, SumVariables (SumVariables (MixedVariables n Empty) (MixedVariables k (Fin m)))
      (MixedVariables k (Fin q)) s → VRVars (Fin (n+k) ⊕ Fin (n+k)) (Fin m ⊕ Fin q) s
    | .vf => Sum.elim (Sum.inl ∘ finSumFinEquiv) (Sum.inr ∘ Fin.natAdd n)
    | .rv => Sum.elim (Sum.inl ∘ Sum.elim Empty.elim id) Sum.inr
  let G (p : Pt[n + k, m]) (q : Pt[n + k, q]) :=
    retainedField q.1 = retainedField p.1 ∧
      appendAssignments
        (appendAssignments (fieldTupleAssignment (X := CanonicalSort O) (retainedField p.1))
          (mixedPoint (p.1 ∘ Fin.natAdd n) p.2))
        (mixedPoint (q.1 ∘ Fin.natAdd n) q.2) ∈ V
  refine ⟨G, ?_, fun _ _ h => h.1, ?_⟩
  · have hg : MP S (I := Fin (n+k) ⊕ Fin (n+k)) (R := Fin m ⊕ Fin q) (fun v t =>
        appendAssignments
          (appendAssignments (fieldTupleAssignment (X := CanonicalSort O) (v ∘ Sum.inl ∘ Fin.castAdd k))
            (mixedPoint (v ∘ Sum.inl ∘ Fin.natAdd n) (t ∘ Sum.inl)))
          (mixedPoint (v ∘ Sum.inr ∘ Fin.natAdd n) (t ∘ Sum.inr)) ∈ V) := by
      obtain ⟨φ, hφ⟩ := hV.pullback_relabel ρ
      refine ⟨φ, fun x => ?_⟩
      have he : (fun s => x s ∘ ρ s) =
          appendAssignments (appendAssignments (fieldTupleAssignment (X := CanonicalSort O)
            (x .vf ∘ Sum.inl ∘ Fin.castAdd k))
            (mixedPoint (x .vf ∘ Sum.inl ∘ Fin.natAdd n) (x .rv ∘ Sum.inl)))
            (mixedPoint (x .vf ∘ Sum.inr ∘ Fin.natAdd n) (x .rv ∘ Sum.inr)) := by
        funext s i
        cases s
        · rcases i with (i | i) | i <;> rfl
        · rcases i with (i | i) | i
          · exact i.elim
          · rfl
          · rfl
      change (appendAssignments
        (appendAssignments (fieldTupleAssignment (X := CanonicalSort O) (x .vf ∘ Sum.inl ∘ Fin.castAdd k))
          (mixedPoint (x .vf ∘ Sum.inl ∘ Fin.natAdd n) (x .rv ∘ Sum.inl)))
        (mixedPoint (x .vf ∘ Sum.inr ∘ Fin.natAdd n) (x .rv ∘ Sum.inr)) ∈ V) ↔ _
      rw [← he]
      exact hφ x
    exact ((MixedPred.iInter fun i : Fin n => MixedPred.eq_vf (S := S)
      (.inr (Fin.castAdd k i)) (.inl (Fin.castAdd k i))).and hg).congr
      fun _ _ => and_congr_left fun _ => funext_iff.symm
  · intro p q
    simp only [G, embedFieldSlice, retainedField_combine, combine_comp_natAdd,
      true_and, hVa]

private theorem totalize_retained_field_graph {S : SortedSubstructure M₀} {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := K) F) {m q : ℕ}
    {G : Pt[n+k, m] → Pt[n+k, q] → Prop}
    (hG : MP S (I := Fin (n+k) ⊕ Fin (n+k)) (R := Fin m ⊕ Fin q)
      (fun v t => G (v ∘ Sum.inl, t ∘ Sum.inl) (v ∘ Sum.inr, t ∘ Sum.inr)))
    (keep : ∀ p q, G p q → retainedField q.1 = retainedField p.1) :
    ∃ f : Pt[n+k, m] → Pt[n+k, q], MP S (GraphOn univ f) ∧
      (∀ p, retainedField (f p).1 = retainedField p.1) ∧
      ∀ p q, G p q → (∀ z, G p z → z = q) → f p = q := by
  obtain ⟨g, hg, eval⟩ := totalize_definable_functional_part hF hG
  let f (p : Pt[n+k, m]) : Pt[n+k, q] :=
    (combine (retainedField p.1) ((g p).1 ∘ Fin.natAdd n), (g p).2)
  refine ⟨f, ?_, fun p => retainedField_combine _ _, ?_⟩
  · let I := Fin (n+k) ⊕ Fin (n+k)
    let J := I ⊕ Fin (n+k)
    let R := Fin m ⊕ Fin q
    let ρ : I → J := Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr
    have hh := MixedPred.iInter fun i : Fin n =>
      MixedPred.eq_vf (S := S) (R := R)
        (.inl (.inl (Fin.castAdd k i)) : J) (.inl (.inr (Fin.castAdd k i)))
    have ht := MixedPred.iInter fun i : Fin k =>
      MixedPred.eq_vf (S := S) (R := R)
        (.inr (Fin.natAdd n i) : J) (.inl (.inr (Fin.natAdd n i)))
    refine (((hg.comap ρ id).and hh).and ht).exists_vf.congr fun v t => ?_
    let p := (v ∘ Sum.inl, t ∘ Sum.inl)
    change (∃ y : Fin (n+k) → K, (((_, _) ∈ (univ : Set Pt[n+k,m]) ∧
      g p = (y, t ∘ Sum.inr)) ∧ (∀ i : Fin n, p.1 (Fin.castAdd k i) = v (.inr (Fin.castAdd k i)))) ∧
      (∀ i : Fin k, y (Fin.natAdd n i) = v (.inr (Fin.natAdd n i)))) ↔
      p ∈ (univ : Set Pt[n+k,m]) ∧ f p = (v ∘ Sum.inr, t ∘ Sum.inr)
    constructor
    · rintro ⟨y, ⟨⟨_, he⟩, hh⟩, ht⟩
      have hs : (g p).2 = t ∘ Sum.inr := congrArg Prod.snd he
      refine ⟨mem_univ _, Prod.ext ?_ hs⟩
      change combine (retainedField p.1) ((g p).1 ∘ Fin.natAdd n) = v ∘ Sum.inr
      rw [congrArg Prod.fst he]
      funext i
      refine Fin.addCases (fun j => (combine_castAdd _ _ j).trans (hh j))
        (fun j => (combine_natAdd _ _ j).trans (ht j)) i
    · rintro ⟨_, he⟩
      have hs : (g p).2 = t ∘ Sum.inr := congrArg Prod.snd he
      refine ⟨(g p).1, ⟨⟨mem_univ _, Prod.ext rfl hs⟩, ?_⟩, ?_⟩
      · intro i
        exact (combine_castAdd _ _ i).symm.trans (congrFun (congrArg Prod.fst he) (Fin.castAdd k i))
      · intro i
        exact (combine_natAdd _ _ i).symm.trans (congrFun (congrArg Prod.fst he) (Fin.natAdd n i))
  · intro p q hp hq
    change (combine (retainedField p.1) ((g p).1 ∘ Fin.natAdd n), (g p).2) = q
    rw [eval p q hp hq, ← keep p q hp, combine_eta]

private theorem named_field_bijection {S : SortedSubstructure M₀} {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := K) F) {m q : ℕ} (a : Fin n → K)
    {D : Set Mix[k, m]} {R : Set Mix[k, q]} (e : D ≃ R)
    (hg : DefinableRelation M₀ (baseAt (L := L) (O := O) (P := P) S a).carrier
      (fun x y => ∃ hx : x ∈ D, (e ⟨x, hx⟩).val = y)) :
    ∃ f : Pt[n+k, m] → Pt[n+k, q], MP S (GraphOn univ f) ∧
      (∀ p, retainedField (f p).1 = retainedField p.1) ∧
      ∀ x : D, f (embedFieldSlice a (mixedTuple x.val)) = embedFieldSlice a (mixedTuple (e x).val) := by
  obtain ⟨G, hG, hkeep, h⟩ := named_field_graph_extension a hg
  obtain ⟨f, hf, keep, eval⟩ := totalize_retained_field_graph hF hG hkeep
  refine ⟨f, hf, keep, fun x => ?_⟩
  apply eval
  · apply (h (mixedTuple x.val) (mixedTuple (e x).val)).mpr
    have heq : mixedPoint (mixedTuple x.val).1 (mixedTuple x.val).2 = x.val := mixedPoint_eta _
    let y : D := ⟨_, heq.symm ▸ x.property⟩
    refine ⟨y.property, ?_⟩
    have he' : (e y).val = (e x).val :=
      congrArg (fun z : D => (e z).val) (Subtype.ext heq)
    exact he'.trans (mixedPoint_eta _).symm
  · intro z hz
    have hz' : retainedField z.1 = a :=
      (hkeep _ _ hz).trans (retainedField_combine _ _)
    have hez : embedFieldSlice a (z.1 ∘ Fin.natAdd n, z.2) = z := by
      exact Prod.ext ((congrArg (fun p => combine p (z.1 ∘ Fin.natAdd n)) hz'.symm).trans
        (combine_eta z.1)) rfl
    rw [← hez] at hz
    obtain ⟨hx, hg'⟩ := (h _ _).mp hz
    have heq : (⟨_, hx⟩ : D) = x := Subtype.ext (mixedPoint_eta _)
    rw [heq] at hg'
    exact hez.symm.trans (congrArg (embedFieldSlice a) (congrArg mixedTuple hg'.symm))

end IntegrationTCVF.Section5

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section5 IntegrationTCVF.Section2
  IntegrationTCVF.Section3 IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}

local instance instPreorderTopologyGammaScheme : TopologicalSpace K := Preorder.topology K

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Pt[" k ", " r "]" => (Fin k → K) × (Fin r → RV0 O)
local notation "Mix[" k ", " r "]" =>
  SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r))
local notation "MP" => MixedPred (O := O) (J := L) (P := P)
local notation "formExt" => IntegrationTCVF.Section4.MuGammaVFObject.formExt

variable {S : SortedSubstructure M₀} {n k r s : ℕ}

/-- Bijectivity of a definable map between the named slices is first-order. -/
theorem mixedPred_bijOn_fieldSlices
    {S : SortedSubstructure M₀} {D : Set Mix[n + k, r]} {R : Set Mix[n + k, s]}
    (hD : SortedDefinableOver M₀ S.carrier D) (hR : SortedDefinableOver M₀ S.carrier R)
    {f : Pt[n + k, r] → Pt[n + k, s]} (hf : MP S (GraphOn univ f))
    (keep : ∀ x, retainedField (f x).1 = retainedField x.1) :
    MP S (R := Empty) (fun (a : Fin n → K) _ =>
      BijOn f {x ∈ fromSorted D | retainedField x.1 = a}
        {y ∈ fromSorted R | retainedField y.1 = a}) := by
  let W := MixedVariables n Empty
  let U := MixedVariables k (Fin r)
  let V := MixedVariables k (Fin s)
  let select (m : ℕ) : ∀ c, MixedVariables (n + k) (Fin m) c →
      SumVariables W (MixedVariables k (Fin m)) c
    | .vf => finSumFinEquiv.symm
    | .rv => Sum.inr
  let left : Set (SortedAssignment (CanonicalSort O) (SumVariables W U)) :=
    {z | (fun c => z c ∘ select r c) ∈ D}
  let right : Set (SortedAssignment (CanonicalSort O) (SumVariables W V)) :=
    {z | (fun c => z c ∘ select s c) ∈ R}
  let target : ∀ c, SumVariables W V c → SumVariables (SumVariables W U) V c :=
    fun _ => Sum.map Sum.inl id
  let rel : ∀ c, VRVars (Fin (n+k) ⊕ Fin (n+k)) (Fin r ⊕ Fin s) c →
      SumVariables (SumVariables W U) V c
    | .vf => Sum.elim (Sum.inl ∘ finSumFinEquiv.symm)
        (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr ∘ finSumFinEquiv.symm)
    | .rv => Sum.map Sum.inr id
  let G : Set (SortedAssignment (CanonicalSort O) (SumVariables (SumVariables W U) V)) :=
    {z | (fun c => z c ∘ Sum.inl) ∈ left ∧ (fun c => z c ∘ target c) ∈ right ∧
      GraphOn univ f (z .vf ∘ rel .vf) (z .rv ∘ rel .rv)}
  have hleft : SortedDefinableOver M₀ S.carrier left := hD.pullback_relabel (select r)
  have hright : SortedDefinableOver M₀ S.carrier right := hR.pullback_relabel (select s)
  have hG : SortedDefinableOver M₀ S.carrier G :=
    (hleft.pullback_relabel (fun _ => Sum.inl)).inter
      ((hright.pullback_relabel target).inter (hf.pullback_relabel rel))
  obtain ⟨φ, hφ⟩ := fiberBijectionScheme_definable hleft hright hG
  refine ⟨φ, fun p => Iff.trans ?_ (hφ p)⟩
  let a := p .vf
  let enc {m : ℕ} (z : Mix[k, m]) := embedFieldSlice a (mixedTuple z)
  have hhead {m : ℕ} (z : Mix[k, m]) : retainedField (enc z).1 = a :=
    funext (combine_castAdd a (z .vf))
  have henc {m : ℕ} : Function.Injective (enc (m := m)) := by
    intro x y he
    apply mixedTuple_injective
    have hs : x .rv = y .rv := congrArg Prod.snd he
    refine Prod.ext (funext fun i => ?_) hs
    simpa only [enc, embedFieldSlice, combine_natAdd] using
      congrFun (congrArg Prod.fst he) (Fin.natAdd n i)
  have hsurj {m : ℕ} {x : Pt[n+k, m]} (hx : retainedField x.1 = a) :
      ∃ z : Mix[k, m], enc z = x := by
    refine ⟨mixedPoint (x.1 ∘ Fin.natAdd n) x.2, Prod.ext ?_ rfl⟩
    change combine a (x.1 ∘ Fin.natAdd n) = x.1
    rw [← hx, combine_eta]
  have hselect {m : ℕ} (z : Mix[k, m]) :
      (fun c => appendAssignments p z c ∘ select m c) = mixedPoint (enc z).1 (enc z).2 := by
    funext c i
    cases c with
    | vf => rfl
    | rv => rfl
  have hl (z : Mix[k, r]) : appendAssignments p z ∈ left ↔ enc z ∈ fromSorted D := by
    change (fun c => appendAssignments p z c ∘ select r c) ∈ D ↔ _
    rw [hselect]
    rfl
  have hr (z : Mix[k, s]) : appendAssignments p z ∈ right ↔ enc z ∈ fromSorted R := by
    change (fun c => appendAssignments p z c ∘ select s c) ∈ R ↔ _
    rw [hselect]
    rfl
  have hg (x : Mix[k, r]) (y : Mix[k, s]) :
      appendAssignments (appendAssignments p x) y ∈ G ↔
        enc x ∈ fromSorted D ∧ enc y ∈ fromSorted R ∧ f (enc x) = enc y := by
    have he : (fun c => appendAssignments (appendAssignments p x) y c ∘ target c) =
        appendAssignments p y := by
      funext c i
      rcases i with i | i <;> rfl
    change appendAssignments p x ∈ left ∧ _ ↔ _
    rw [he, hl, hr]
    simp only [GraphOn, mem_univ, true_and]
    let w := appendAssignments (appendAssignments p x) y
    have hx : ((w .vf ∘ rel .vf) ∘ Sum.inl, (w .rv ∘ rel .rv) ∘ Sum.inl) = enc x := by
      apply Prod.ext <;> funext i
      · simp [w, rel, a, enc, combine, mixedTuple, Function.comp_def]
      · rfl
    have hy : ((w .vf ∘ rel .vf) ∘ Sum.inr, (w .rv ∘ rel .rv) ∘ Sum.inr) = enc y := by
      apply Prod.ext <;> funext i
      · cases h : finSumFinEquiv.symm i <;>
          simp [w, rel, a, enc, combine, mixedTuple, Function.comp_def, h]
      · rfl
    change (_ ∧ _ ∧ f _ = _) ↔ _
    rw [show ((appendAssignments (appendAssignments p x) y .vf ∘ rel .vf) ∘ Sum.inl,
      (appendAssignments (appendAssignments p x) y .rv ∘ rel .rv) ∘ Sum.inl) = enc x from hx,
      show ((appendAssignments (appendAssignments p x) y .vf ∘ rel .vf) ∘ Sum.inr,
      (appendAssignments (appendAssignments p x) y .rv ∘ rel .rv) ∘ Sum.inr) = enc y from hy]
  change BijOn f {x ∈ fromSorted D | retainedField x.1 = a}
      {y ∈ fromSorted R | retainedField y.1 = a} ↔ FiberBijectionScheme left right G p
  constructor
  · intro h
    refine ⟨fun x => ?_, fun y => ?_, fun x y z hy hz => ?_, fun y x z hx hz => ?_⟩
    · rw [hl]
      constructor
      · intro hx
        have hy := h.mapsTo (show enc x ∈ {x ∈ fromSorted D | retainedField x.1 = a} from ⟨hx, hhead x⟩)
        obtain ⟨y, ey⟩ := hsurj hy.2
        exact ⟨y, (hg x y).mpr ⟨hx, ey ▸ hy.1, ey.symm⟩⟩
      · rintro ⟨y, hy⟩
        exact ((hg x y).mp hy).1
    · rw [hr]
      constructor
      · intro hy
        obtain ⟨x, hx, hxy⟩ := h.surjOn (show enc y ∈ {y ∈ fromSorted R | retainedField y.1 = a} from
          ⟨hy, hhead y⟩)
        obtain ⟨u, rfl⟩ := hsurj hx.2
        exact ⟨u, (hg u y).mpr ⟨hx.1, hy, hxy⟩⟩
      · rintro ⟨x, hx⟩
        exact ((hg x y).mp hx).2.1
    · exact henc (((hg x y).mp hy).2.2.symm.trans ((hg x z).mp hz).2.2)
    · exact henc (h.injOn ⟨((hg x y).mp hx).1, hhead x⟩ ⟨((hg z y).mp hz).1, hhead z⟩
        (((hg x y).mp hx).2.2.trans ((hg z y).mp hz).2.2.symm))
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨x, rfl⟩ := hsurj hp.2
      obtain ⟨y, hy⟩ := (h.1 x).mp ((hl x).mpr hp.1)
      obtain ⟨_, hR, hxy⟩ := (hg x y).mp hy
      exact ⟨hxy.symm ▸ hR, (keep _).trans (hhead x)⟩
    · intro p hp q hq hpq
      obtain ⟨x, rfl⟩ := hsurj hp.2
      obtain ⟨z, rfl⟩ := hsurj hq.2
      obtain ⟨y, hxy⟩ := (h.1 x).mp ((hl x).mpr hp.1)
      obtain ⟨_, hy, he⟩ := (hg x y).mp hxy
      exact congrArg enc (h.2.2.2 y x z hxy ((hg z y).mpr ⟨hq.1, hy, hpq.symm.trans he⟩))
    · intro q hq
      obtain ⟨y, rfl⟩ := hsurj hq.2
      obtain ⟨x, hx⟩ := (h.2.1 y).mp ((hr y).mpr hq.1)
      exact ⟨enc x, ⟨((hg x y).mp hx).1, hhead x⟩, ((hg x y).mp hx).2.2⟩

/-- Points where an existing fiber Jacobian fails to preserve the signed forms. -/
@[expose] def signedJacobianBad {S : SortedSubstructure M₀} (A B : MuGammaVFObject M₀ S (n + k))
    (f : Pt[n + k, A.rvArity] → Pt[n + k, B.rvArity]) : Set Mix[n + k, A.rvArity] :=
  {x | mixedTuple x ∈ fromSorted A.carrier ∧ f (mixedTuple x) ∈ fromSorted B.carrier ∧
    ∃ J : K, HasVFJacobianAt (fun w => (f (combine (retainedField (x .vf)) w, x .rv)).1 ∘ Fin.natAdd n)
      (x .vf ∘ Fin.natAdd n) J ∧ formExt A (mixedTuple x) ≠ formExt B (f (mixedTuple x)) *
        signedValuation O hO.out J}

/-- A definable map and definable cuts determine a scheme on their validity locus. -/
@[expose] def GammaFieldwiseScheme.of_definable_map {S : SortedSubstructure M₀} {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := K) F) (A B : MuGammaVFObject M₀ S (n + k))
    (D : Set Mix[n + k, A.rvArity]) (R : Set Mix[n + k, B.rvArity])
    (hD : SortedDefinableOver M₀ S.carrier D) (hR : SortedDefinableOver M₀ S.carrier R)
    (hDA : D ⊆ A.carrier) (hRB : R ⊆ B.carrier)
    (f : Pt[n + k, A.rvArity] → Pt[n + k, B.rvArity])
    (hf : MP S (GraphOn univ f)) (keep : ∀ p, retainedField (f p).1 = retainedField p.1) :
    GammaFieldwiseScheme A B := by
  let N := signedJacobianBad A B f
  have hN : SortedDefinableOver M₀ S.carrier N := (mixedPred_signedJacobianBad hF A B hf).to_set
  let good := {a | BijOn f {x ∈ fromSorted D | retainedField x.1 = a}
      {y ∈ fromSorted R | retainedField y.1 = a} ∧
    VFDimLT (inFieldSlice (A.carrier \ D) a) k ∧
    VFDimLT (inFieldSlice (B.carrier \ R) a) k ∧ VFDimLT (inFieldSlice N a) k}
  have hg : MP S (R := Empty) (fun a _ => a ∈ good) :=
    (mixedPred_bijOn_fieldSlices hD hR hf keep).and
      ((mixedPred_small_field_slice (n := n) (k := k) (r := A.rvArity)
        (Q := fun p => mixedPoint p.1 p.2 ∈ A.carrier \ D) hF
        (MixedPred.of_set (A.definable.inter hD.compl))).and
        ((mixedPred_small_field_slice (n := n) (k := k) (r := B.rvArity)
          (Q := fun p => mixedPoint p.1 p.2 ∈ B.carrier \ R) hF
          (MixedPred.of_set (B.definable.inter hR.compl))).and
          (mixedPred_small_field_slice (n := n) (k := k) (r := A.rvArity)
            (Q := fun p => mixedPoint p.1 p.2 ∈ N) hF (MixedPred.of_set hN))))
  refine ⟨D, R, N, hD, hR, hN, hDA, hRB, f, ?_, keep, good, hg,
    fun _ ha => ha.1, fun _ ha => ha.2.1, fun _ ha => ha.2.2.1, fun _ ha => ha.2.2.2, ?_⟩
  · exact (((MixedPred.of_set hD).comap Sum.inl Sum.inl).and hf).congr fun _ _ => by
      simp only [GraphOn, mem_univ, true_and]
      rfl
  · intro a ha x hx hN J hJ
    have he : retainedField (embedFieldSlice a x).1 = a := funext (combine_castAdd a x.1)
    have hm := ha.1.mapsTo (show embedFieldSlice a x ∈ {x ∈ fromSorted D | retainedField x.1 = a} from
      ⟨hx, he⟩)
    by_contra hne
    apply hN
    change mixedPoint (combine a x.1) x.2 ∈ signedJacobianBad A B f
    refine ⟨hDA hx, hRB hm.1, J, ?_, hne⟩
    simpa only [mixedPoint_vf, mixedPoint_rv, retainedField, embedFieldSlice, combine_natAdd,
      Function.comp_apply, show (combine a x.1 ∘ Fin.natAdd n) = x.1 from funext (combine_natAdd a x.1),
      show (combine a x.1 ∘ Fin.castAdd k) = a from funext (combine_castAdd a x.1)] using hJ

end IntegrationTCVF.Section5

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}

local instance instPreorderTopologyGammaFiberComparison : TopologicalSpace K := Preorder.topology K

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "formExt" => IntegrationTCVF.Section4.MuGammaVFObject.formExt
local notation "Mix[" k ", " r "]" =>
  SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r))

variable {S : SortedSubstructure M₀} {n k m q : ℕ}

/-- Signed sharp charts with isomorphic lifts in every named field fiber are isomorphic. -/
theorem ContractionPair.gammaSharp_isomorphic_of_fibers {S : SortedSubstructure M₀}
    (H : IntegrationBaseInputs S)
    (fibers : ∀ a : Fin n → K, IntegrationBaseInputs (baseAt (L := L) (O := O) (P := P) S a))
    (Q : ContractionPair S n m k) (V : ContractionPair S n q k)
    (h : ∀ a, (MuGammaRVObject.lift (Q.fiberComponent a k).toGamma).Isomorphic
      (MuGammaRVObject.lift (V.fiberComponent a k).toGamma)) :
    (MuVFObject.toGamma Q.sharp).Isomorphic (MuVFObject.toGamma V.sharp) := by
  let A := MuVFObject.toGamma Q.sharp
  let B := MuVFObject.toGamma V.sharp
  apply GammaFieldwiseScheme.isomorphic_of_cover H (A := A) (B := B)
  intro a
  let U := MuGammaRVObject.lift (Q.fiberComponent a k).toGamma
  let W := MuGammaRVObject.lift (V.fiberComponent a k).toGamma
  obtain ⟨e⟩ := h a
  let g := e.toEssential
  obtain ⟨D₀, d₀, hd₀⟩ := named_field_slice_extension (S := S) a g.domain g.domain_definable
  obtain ⟨R₀, r₀, hr₀⟩ := named_field_slice_extension (S := S) a g.range g.range_definable
  obtain ⟨f, hf, hkeep, heval⟩ := named_field_bijection (S := S) H.rv.interpret a g.equiv g.definable
  let D := D₀ ∩ A.carrier
  let R := R₀ ∩ B.carrier
  have dD := d₀.inter A.definable
  have dR := r₀.inter B.definable
  have hA : inFieldSlice A.carrier a = U.carrier := by
    ext x
    change mixedPoint (combine a (x .vf)) (x .rv) ∈ A.carrier ↔ x ∈ U.carrier
    have hx := (Q.mem_topFiber_gammaLift_iff a (x .vf) (x .rv)).symm
    exact hx.trans (Iff.of_eq (congrArg (· ∈ U.carrier) (mixedPoint_eta x)))
  have hB : inFieldSlice B.carrier a = W.carrier := by
    ext x
    change mixedPoint (combine a (x .vf)) (x .rv) ∈ B.carrier ↔ x ∈ W.carrier
    have hx := (V.mem_topFiber_gammaLift_iff a (x .vf) (x .rv)).symm
    exact hx.trans (Iff.of_eq (congrArg (· ∈ W.carrier) (mixedPoint_eta x)))
  have hD : inFieldSlice D a = g.domain := by
    exact (congrArg₂ (· ∩ ·) hd₀ hA).trans (Set.inter_eq_left.mpr g.domain_subset)
  have hR : inFieldSlice R a = g.range := by
    exact (congrArg₂ (· ∩ ·) hr₀ hB).trans (Set.inter_eq_left.mpr g.range_subset)
  let F := GammaFieldwiseScheme.of_definable_map H.rv.interpret A B D R dD dR
    inter_subset_right inter_subset_right f hf hkeep
  refine ⟨F, ?_⟩
  change BijOn f {x ∈ fromSorted D | retainedField x.1 = a}
      {x ∈ fromSorted R | retainedField x.1 = a} ∧
    VFDimLT (inFieldSlice (A.carrier \ D) a) k ∧
    VFDimLT (inFieldSlice (B.carrier \ R) a) k ∧
    VFDimLT (inFieldSlice (signedJacobianBad A B f) a) k
  have ha (x : Mix[k, m + 1]) :
      embedFieldSlice a (mixedTuple x) ∈ fromSorted D ↔ x ∈ g.domain :=
    Iff.of_eq (congrArg (x ∈ ·) hD)
  have hb (x : Mix[k, q + 1]) :
      embedFieldSlice a (mixedTuple x) ∈ fromSorted R ↔ x ∈ g.range :=
    Iff.of_eq (congrArg (x ∈ ·) hR)
  have recover {r : ℕ} (p : (Fin (n+k) → K) × (Fin r → RV0 O))
      (hp : retainedField p.1 = a) : embedFieldSlice a (p.1 ∘ Fin.natAdd n, p.2) = p :=
    Prod.ext ((congrArg (fun b => combine b (p.1 ∘ Fin.natAdd n)) hp.symm).trans
      (combine_eta _)) rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · rintro p ⟨hp, hpa⟩
      let x := mixedPoint (p.1 ∘ Fin.natAdd n) p.2
      have hs : embedFieldSlice a (mixedTuple x) = p := recover p hpa
      have hx := (ha x).mp (hs.symm ▸ hp)
      rw [← hs, heval ⟨x, hx⟩]
      exact ⟨(hb _).mpr (g.equiv ⟨x, hx⟩).property, retainedField_combine _ _⟩
    · rintro p ⟨hp, hpa⟩ t ⟨ht, hta⟩ he
      let x := mixedPoint (p.1 ∘ Fin.natAdd n) p.2
      let y := mixedPoint (t.1 ∘ Fin.natAdd n) t.2
      have hs : embedFieldSlice a (mixedTuple x) = p := recover p hpa
      have ht' : embedFieldSlice a (mixedTuple y) = t := recover t hta
      let u : g.domain := ⟨x, (ha x).mp (hs.symm ▸ hp)⟩
      let v : g.domain := ⟨y, (ha y).mp (ht'.symm ▸ ht)⟩
      have e' : embedFieldSlice a (mixedTuple (g.equiv u).val) =
          embedFieldSlice a (mixedTuple (g.equiv v).val) :=
        (heval u).symm.trans ((congrArg f hs).trans
          (he.trans ((congrArg f ht').symm.trans (heval v))))
      have hEq : g.equiv u = g.equiv v := by
        apply Subtype.ext
        have e₁ := congrArg (fun p => p.1 ∘ Fin.natAdd n) e'
        have e₂ := congrArg Prod.snd e'
        change combine a ((g.equiv u).val .vf) ∘ Fin.natAdd n =
          combine a ((g.equiv v).val .vf) ∘ Fin.natAdd n at e₁
        rw [combine_comp_natAdd, combine_comp_natAdd] at e₁
        funext s
        cases s <;> assumption
      exact hs.symm.trans ((congrArg (fun w : g.domain => embedFieldSlice a (mixedTuple w.val))
        (g.equiv.injective hEq)).trans ht')
    · rintro p ⟨hp, hpa⟩
      let y := mixedPoint (p.1 ∘ Fin.natAdd n) p.2
      have ht : embedFieldSlice a (mixedTuple y) = p := recover p hpa
      let v : g.range := ⟨y, (hb y).mp (ht.symm ▸ hp)⟩
      obtain ⟨x, hx⟩ := g.equiv.surjective v
      refine ⟨embedFieldSlice a (mixedTuple x.val), ⟨(ha _).mpr x.property,
        retainedField_combine _ _⟩, ?_⟩
      exact (heval x).trans ((congrArg (fun w : g.range => embedFieldSlice a (mixedTuple w.val)) hx).trans ht)
  · change VFDimLT (inFieldSlice A.carrier a \ inFieldSlice D a) k
    exact (congrArg₂ (fun X Y : Set Mix[k, m + 1] => X \ Y) hA hD).symm ▸ g.domain_small
  · change VFDimLT (inFieldSlice B.carrier a \ inFieldSlice R a) k
    exact (congrArg₂ (fun X Y : Set Mix[k, q + 1] => X \ Y) hB hR).symm ▸ g.range_small
  · obtain ⟨N, hN, hNk, hNreg⟩ := e.generic
    apply VFDimLT.mono ((fibers a).dim.union hN (U.definable.inter g.domain_definable.compl)
      hNk g.domain_small)
    intro x hx
    have hbad := hx
    have hxU : x ∈ U.carrier := (Iff.of_eq (congrArg (x ∈ ·) hA)).mp hbad.1
    by_cases hxd : x ∈ g.domain
    · left
      by_contra hxN
      let p : g.domain := ⟨x, hxd⟩
      obtain ⟨J, ⟨Y, l, hY, hpY, hval, M, hM, hdet⟩, hw⟩ := hNreg p hxN
      have hl : EqOn l (fun v => (f (combine a v, x .rv)).1 ∘ Fin.natAdd n) Y := by
        intro v hv
        obtain ⟨hvd, _, hvf⟩ := hval v hv
        have he := heval ⟨mixedPoint v (x .rv), hvd⟩
        change f (combine a v, x .rv) =
          (combine a ((g.equiv ⟨mixedPoint v (x .rv), hvd⟩).val .vf),
            (g.equiv ⟨mixedPoint v (x .rv), hvd⟩).val .rv) at he
        change l v = (f (combine a v, x .rv)).1 ∘ Fin.natAdd n
        rw [he, combine_comp_natAdd, hvf]
      have hj : HasVFJacobianAt (fun v => (f (combine a v, x .rv)).1 ∘ Fin.natAdd n) (x .vf) J :=
        ⟨M, fun i j => hasOrderDerivativeAt_partial_congr hY hpY hl (hM i j), hdet⟩
      obtain ⟨J', hJ', hne⟩ := hbad.2.2
      change HasVFJacobianAt (fun w => (f (combine (retainedField (combine a (x .vf))) w,
        x .rv)).1 ∘ Fin.natAdd n) (combine a (x .vf) ∘ Fin.natAdd n) J' at hJ'
      rw [retainedField_combine, combine_comp_natAdd] at hJ'
      have hJJ : J' = J := hasVFJacobianAt_unique hJ' hj
      apply hne
      rw [hJJ]
      have hs := Q.topFiber_gammaLift_formExt a (x .vf) (x .rv)
      have ht := V.topFiber_gammaLift_formExt a ((g.equiv p).val .vf) ((g.equiv p).val .rv)
      have he' := heval p
      change f (combine a (x .vf), x .rv) =
        (combine a ((g.equiv p).val .vf), (g.equiv p).val .rv) at he'
      change formExt A (combine a (x .vf), x .rv) =
        formExt B (f (combine a (x .vf), x .rv)) * signedValuation O hO.out J
      have hs' := hs.symm.trans (gammaFormExt_eq U x hxU)
      have ht' := (gammaFormExt_eq W (g.equiv p).val (g.range_subset (g.equiv p).property)).symm.trans
        (ht.trans (congrArg (formExt B) he'.symm))
      exact hs'.trans (hw.trans (congrArg (· * signedValuation O hO.out J) ht'))
    · exact Or.inr ⟨hxU, hxd⟩

end IntegrationTCVF.Section5

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder Set Filter Topology

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}

local instance instPreorderTopologyGammaHistory : TopologicalSpace K := Preorder.topology K
local instance instOrderTopologyGammaHistory : OrderTopology K := ⟨rfl⟩

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "MP" => MixedPred (O := O) (J := L) (P := P)

variable {n : ℕ}

/-- Finitely many invariant families over one field domain have a common proper RV indexing. -/
theorem exists_proper_rv_history {F : OrderedFieldTerms L}
    {S : SortedSubstructure M₀}
    (I : CovarianceInputs (L := L) O P F)
    (Pin : PreparationInputs (L := L) (P := P) S)
    (pts : BaseVFPoints (L := L) (O := O) (P := P) S)
    {C : Set (Fin n → K)}
    (hC : MP S (R := Fin 0) (fun v _ => v ∈ C))
    (hCp : IsProperInvariant O {p : (Fin n → K) × (Fin 0 → RV0 O) | p.1 ∈ C})
    {ι : Type} [Finite ι] {r : ι → ℕ}
    (W : ∀ i, Set ((Fin n → K) × (Fin (r i) → RV0 O)))
    (hW : ∀ i, MP S (fun v t => (v, t) ∈ W i))
    (hWC : ∀ i x, x ∈ W i → x.1 ∈ C)
    (hRad : ∀ i, ∃ γ : O.ValueGroup, γ ≠ 0 ∧ ∀ t,
      IsInvariant O (fun _ => γ) (vfFiber (W i) t)) :
    ∃ (q : ℕ) (label : (Fin n → K) → (Fin q → RV0 O)),
      MP S (fun v t => v ∈ C ∧ label v = t) ∧
      IsProperInvariant O {p | p.1 ∈ C ∧ label p.1 = p.2} ∧
      ∀ a ∈ C, ∀ b ∈ C, label a = label b → ∀ i t, (a,t) ∈ W i ↔ (b,t) ∈ W i := by
  cases n with
  | zero =>
    refine ⟨0, fun _ => Fin.elim0,
      hC.congr (fun _ _ => ⟨fun h => ⟨h, Subsingleton.elim _ _⟩, And.left⟩), ?_, ?_⟩
    · convert hCp using 1
      ext p
      exact ⟨And.left, fun h => ⟨h, Subsingleton.elim _ _⟩⟩
    · intro a _ b _ _ i t
      rw [Subsingleton.elim a b]
  | succ n =>
    let hF := I.section2.terms
    let C₀ : Set ((Fin (n + 1) → K) × (Fin 0 → RV0 O)) := {x | x.1 ∈ C}
    let H := rvHull O C₀
    have hH : MP S (fun v t => (v, t) ∈ H) :=
      IntegrationTCVF.Section4.mixedPred_rvHull (S := S) (A := C₀) hC
    have hHi := IntegrationTCVF.Section4.isProperInvariant_rvHull hCp
    obtain ⟨b, hbS, hb0, hbH, hbW⟩ := IntegrationTCVF.Section4.exists_base_point_ne_zero pts hF
      (Φ := fun b => (∀ t, IsInvariant O (fun _ => O.valuation b) (vfFiber H t)) ∧
        ∀ i t, IsInvariant O (fun _ => O.valuation b) (vfFiber (W i) t))
      ((IntegrationTCVF.Section4.mixedPred_isInvariant_radius hF hH).and
        (MixedPred.iInter fun i => IntegrationTCVF.Section4.mixedPred_isInvariant_radius hF (hW i))) (by
      obtain ⟨γ, hγ, hγH⟩ := hHi.radius
      choose δ hδ hδW using hRad
      obtain ⟨ε, hε, hεδ⟩ := IntegrationTCVF.Section4.exists_common_radius δ hδ
      obtain ⟨e, he⟩ := O.valuation_surjective (min γ ε)
      have hm : min γ ε ≠ 0 := (lt_min (zero_lt_iff.mpr hγ) (zero_lt_iff.mpr hε)).ne'
      refine ⟨e, fun h => hm (he.symm.trans (h ▸ map_zero _)), ?_⟩
      rw [he]
      exact ⟨fun t => (hγH t).mono fun _ => min_le_left _ _,
        fun i t => (hδW i t).mono fun _ => (min_le_right _ _).trans (hεδ i)⟩)
    let p := IntegrationTCVF.Section4.boundedPreparation O (n := n + 1) (r := 0) b
    let J (i : ι) (w : Fin (r i) → RV0 O) :
        Set ((Fin (n + 1) → K) × (Fin 0 → RV0 O)) := {x | (x.1, w) ∈ W i}
    let B (i : ι) (w : Fin (r i) → RV0 O) := p '' J i w
    have hp := (hH.comap Sum.inl Sum.inl).and
      (IntegrationTCVF.Section4.mixedPred_boundedPreparation_graph hF hbS)
    have hH' := IntegrationTCVF.Section4.mixedPred_image hp
    have hHi' := IntegrationTCVF.Section4.isProperInvariant_boundedPreparation_image hb0 hHi hbH
    have hHdb := IntegrationTCVF.Section4.isDoublyBoundedVF_boundedPreparation_image hb0 hHi.bounded
    have hpb := IntegrationTCVF.Section4.rvHull_boundedPreparation_image hb0 (rvHull_idem O C₀) hbH
    have hbJ (i) (w : Fin (r i) → RV0 O) (t) :
        IsInvariant O (fun _ : Fin (n + 1) => O.valuation b) (vfFiber (J i w) t) :=
      hbW i w
    have hCsub : C₀ ⊆ H := subset_rvHull O C₀
    have hJB (i) (w : Fin (r i) → RV0 O) : J i w ⊆ H := fun x hx =>
      hCsub (hWC i (x.1, w) hx)
    have hBdef (i : ι) : MP S (I := Fin (n + 1))
        (R := Fin (0 + (n + 1)) ⊕ Fin (r i))
        (fun v t => (v, t ∘ Sum.inl) ∈ B i (t ∘ Sum.inr)) := by
      let R := (Fin (0 + (n + 1)) ⊕ Fin (r i)) ⊕ Fin 0
      have h1 := (IntegrationTCVF.Section4.mixedPred_boundedPreparation_graph hF
        (n := n + 1) (r := 0) hbS).comap (R' := R)
        (Sum.elim Sum.inr Sum.inl) (Sum.elim Sum.inr (Sum.inl ∘ Sum.inl))
      have h2 := (hW i).comap (I' := Fin (n + 1) ⊕ Fin (n + 1)) (R' := R) Sum.inr
        (Sum.inl ∘ Sum.inr)
      refine (h1.and h2).exists_mixed.congr fun v t => ?_
      change (∃ a s, p (a, s) = (v, t ∘ Sum.inl) ∧ (a, t ∘ Sum.inr) ∈ W i) ↔ _
      exact ⟨fun ⟨a, s, he, hw⟩ => ⟨(a,s), hw, he⟩,
        fun ⟨x, hx, he⟩ => ⟨x.1, x.2, he, hx⟩⟩
    obtain ⟨q, g, _, _, _, _, hg, _, _, _, hBp, _⟩ :=
      IntegrationTCVF.Section4.exists_frozen_chain I Pin pts hH' hHi' hHdb hpb (n + 1) 0
        (by simp) b hbS hb0
        (IntegrationTCVF.Section4.isInvariant_boundedPreparation_image hb0 hbH)
        (by
          rintro _ ⟨y, _, rfl⟩ j
          exact IntegrationTCVF.Section4.le_valuation_boundedPreparation b y j)
        B hBdef (fun i w => ⟨image_mono (hJB i w),
          IntegrationTCVF.Section4.isInvariant_boundedPreparation_image hb0 (hbJ i w)⟩)
        (fun _ _ y hy z _ he ht => (Prod.ext (funext fun i => he i (Nat.zero_le _)) ht) ▸ hy)
    have hgCont := IsSpecialCovariantFor.toCont hg (fun _ _ _ hi => hi.2)
    have ⟨hgInv, hgDb⟩ := IsSpecialCovariant.isProperInvariant_image I
      (IsSpecialCovariantFor.toSpecial hg) hHi' hHdb
    let f := (IntegrationTCVF.Section4.regularize O ∘ g) ∘ p
    have hfCont := hgCont.comp (IsContSpecialCovariant.regularize _
      ⟨hgInv, hgDb, hgInv.doublyBounded⟩)
    have hf := IsContProperSpecialCovariant.prepared b hbS hb0 hHi hbH hfCont
    have hfGraph := (hf.toProper.mixedPred_graph hF hH).and (hC.comap Sum.inl Sum.inl)
    let label (a : Fin (n + 1) → K) := (f (a, Fin.elim0)).2
    have hlabelGraph : MP S (R := Fin 0 ⊕ Fin (n + 1 + q))
        (fun v t => v ∈ C ∧ label v = t ∘ Sum.inr) := by
      refine hfGraph.exists_vf.congr fun v t => ?_
      change (∃ a, ((v, t ∘ Sum.inl) ∈ H ∧ f (v, t ∘ Sum.inl) = (a, t ∘ Sum.inr)) ∧ v ∈ C) ↔
        v ∈ C ∧ label v = t ∘ Sum.inr
      have he : t ∘ Sum.inl = (Fin.elim0 : Fin 0 → RV0 O) := Subsingleton.elim _ _
      rw [he]
      exact ⟨fun ⟨_, ⟨_, hf⟩, hv⟩ => ⟨hv, congrArg Prod.snd hf⟩,
        fun ⟨hv, he⟩ => ⟨(f (v, Fin.elim0)).1, ⟨hCsub hv, Prod.ext rfl he⟩, hv⟩⟩
    have hlabel : MP S (fun v t => v ∈ C ∧ label v = t) :=
      hlabelGraph.comap id (Sum.elim Fin.elim0 id)
    refine ⟨n + 1 + q, label, hlabel, ?_, ?_⟩
    · have ⟨c, hc0, hc⟩ := I.section2.nontrivial
      have hb := (map_ne_zero O.valuation).mpr hb0
      have hloc (a) (ha : a ∈ C) : ∀ᶠ a' in 𝓝 a, label a' = label a := by
        have h := (IntegrationTCVF.Section4.continuousOn_fiber_prepared I hb0 hHi hbH hfCont
          Fin.elim0).2 a (hCsub ha)
        rwa [((hbH Fin.elim0).isOpen hO.out hc0 hc hb).nhdsWithin_eq (hCsub ha)] at h
      obtain ⟨γ, hγ, hCinv⟩ := hCp.radius
      have hCo : IsOpen C := (hCinv Fin.elim0).isOpen hO.out hc0 hc hγ
      have hCc : IsClosed C := (hCinv Fin.elim0).isClosed hO.out hc0 hc hγ
      obtain ⟨hfInv, _⟩ := IsSpecialCovariant.isProperInvariant_image I hfCont.toSpecial hHi' hHdb
      let G : Set ((Fin (n + 1) → K) × (Fin (n + 1 + q) → RV0 O)) :=
        {x | x.1 ∈ C ∧ label x.1 = x.2}
      have hGF : Prod.fst '' G = Prod.fst '' C₀ := by
        ext a
        exact ⟨fun ⟨x, hx, he⟩ => ⟨(x.1, Fin.elim0), hx.1, he⟩,
          fun ⟨x, hx, he⟩ => ⟨(x.1, label x.1), ⟨hx, rfl⟩, he⟩⟩
      refine (IntegrationTCVF.Section4.isProperInvariant_iff_isClopen I
        (MixedPred.toTop hlabel)
        (hGF.symm ▸ hCp.bounded)
        (IntegrationTCVF.Section4.isDoublyBoundedRV_mono hfInv.doublyBounded (fun t ht => ?_))).2 ?_
      · obtain ⟨x, hx, rfl⟩ := ht
        exact ⟨f (x.1, Fin.elim0), ⟨p (x.1, Fin.elim0),
          ⟨(x.1, Fin.elim0), hCsub hx.1, rfl⟩, rfl⟩, hx.2⟩
      · intro t
        refine ⟨isOpen_compl_iff.mp ?_, ?_⟩
        · rw [isOpen_iff_mem_nhds]
          intro a ha
          by_cases h : a ∈ C
          · have hne : label a ≠ t := fun he => ha ⟨h, he⟩
            filter_upwards [hloc a h] with a' ha'
            exact fun h' => hne (ha'.symm.trans h'.2)
          · exact Filter.mem_of_superset (hCc.isOpen_compl.mem_nhds h) (fun _ h' hG => h' hG.1)
        · rw [isOpen_iff_mem_nhds]
          intro a ha
          filter_upwards [hCo.mem_nhds ha.1, hloc a ha.1] with a' ha' he
          exact ⟨ha', he.trans ha.2⟩
    · intro a ha d hd he i w
      suffices himp : ∀ x ∈ C, ∀ y ∈ C, label x = label y →
          (x,w) ∈ W i → (y,w) ∈ W i from
        ⟨himp a ha d hd he, himp d hd a ha he.symm⟩
      intro x hx y hy he' hxW
      let a₀ : (Fin (n + 1) → K) × (Fin 0 → RV0 O) := (x, Fin.elim0)
      let b₀ : (Fin (n + 1) → K) × (Fin 0 → RV0 O) := (y, Fin.elim0)
      have hgy : g (p b₀) ∈ g '' B i w := by
        rw [← hBp i w]
        refine ⟨g (p a₀), ⟨p a₀, ⟨a₀, hxW, rfl⟩, rfl⟩, Prod.ext ?_ ?_⟩
        · funext j
          change rv O ((g (p a₀)).1 j) = rv O ((g (p b₀)).1 j)
          simpa only [label, f, a₀, b₀, Function.comp_apply, IntegrationTCVF.Section4.regularize,
            Fin.append_left] using congrFun he' (Fin.castAdd q j)
        · funext j
          change (g (p a₀)).2 j = (g (p b₀)).2 j
          simpa only [label, f, a₀, b₀, Function.comp_apply, IntegrationTCVF.Section4.regularize,
            Fin.append_right] using congrFun he' (Fin.natAdd (n + 1) j)
      obtain ⟨_, ⟨z, hz, rfl⟩, hzy⟩ := hgy
      have hpz : p z ∈ p '' H := ⟨z, hJB i w hz, rfl⟩
      have hpy : p b₀ ∈ p '' H := ⟨b₀, hCsub hy, rfl⟩
      have e := IsSpecialCovariant.injOn (IsSpecialCovariantFor.toSpecial hg) hpz hpy hzy
      have e := IntegrationTCVF.Section4.boundedPreparation_injective b e
      have h : b₀ ∈ J i w := e ▸ hz
      exact h

/-- A field tuple can be chosen over an RV label so that every RV definition over the tuple
descends to the base generated by the label. -/
theorem exists_named_point_of_rv_history
    {S : SortedSubstructure M₀}
    (fibers : ∀ {m : ℕ} (a : Fin m → K), IntegrationBaseInputs (baseAt S a))
    {F : OrderedFieldTerms L} (cov : CovarianceInputs (L := L) O P F)
    {C : Set (Fin n → K)} {h : ℕ} {label : (Fin n → K) → Fin h → RV0 O}
    (hlabel : MP S (fun v t => v ∈ C ∧ label v = t))
    {q : Fin h → RV0 O} (hq : q ∈ label '' C) :
    ∃ a ∈ C, label a = q ∧
      (∀ s, (S.adjoinRV (range q)).carrier s ⊆ (baseAt S a).carrier s) ∧
      RVDefinitionsDescend (S.adjoinRV (range q)) (baseAt S a) := by
  let Ia {m : ℕ} (a : Fin m → K) : ContractionComparisonInputs (baseAt S a) :=
    (fibers a).toComparisonInputs cov
  obtain ⟨c, _, hBc, down⟩ := exists_baseAt_rv_definition_descent (S := S) (@Ia) (b := q)
  have hqcoord (i : Fin h) : q i ∈ (baseAt S c).carrier .rv :=
    hBc .rv (S.subset_adjoinRV_rv _ (mem_range_self i))
  have hparam : MP (baseAt S c) (I := Fin n) (R := Fin h) (fun _ t => t = q) :=
    (MixedPred.iInter fun i => mixedPred_rv_eq_param i (q i) (hqcoord i)).congr
      fun _ _ => ⟨funext, congrFun⟩
  have hlabelc : MP (baseAt S c) (fun v t => v ∈ C ∧ label v = t) :=
    hlabel.mono (le_baseAt c)
  let ι : Fin h → Empty ⊕ Fin h := Sum.inr
  have hdef : MP (baseAt S c) (R := Empty) (fun v _ => v ∈ C ∧ label v = q) := by
    refine (DefFnRep.mixedExistsRV ((hlabelc.and hparam).comap id ι)).congr
      fun v t => ?_
    change (∃ w, (v ∈ C ∧ label v = w) ∧ w = q) ↔ _
    exact ⟨fun ⟨_, ⟨hv, hh⟩, he⟩ => ⟨hv, hh.trans he⟩, fun hv => ⟨q, hv, rfl⟩⟩
  obtain ⟨a, hac, ha, hal⟩ := IntegrationTCVF.Section4.exists_base_point (fibers c).lift.baseVFPoints
    hdef (by
      obtain ⟨a, ha, he⟩ := hq
      exact ⟨a, ha, he⟩)
  have hbase : ∀ s, (baseAt S a).carrier s ⊆ (baseAt S c).carrier s := by
    apply termGenerated_carrier_subset_of_generators (baseAt S c) (namedTuple S (fieldTupleAssignment a))
    intro s j
    rcases j with x | i
    · exact le_baseAt c s x.property
    · cases s with
      | vf => exact hac i
      | rv => exact i.elim
  have hacoord (i : Fin n) : a i ∈ (baseAt S a).carrier .vf :=
    ((M₀).termGeneratedAssignment (namedTuple S (fieldTupleAssignment a)) .vf (.inr i)).property
  have hpoint : MP (baseAt S a) (I := Fin n) (R := Fin h) (fun v _ => v = a) := by
    have hp (i : Fin n) : MP (baseAt S a) (I := Fin n) (R := Fin h) (fun v _ => v i = a i) :=
      SortedDefinableOver.coordinate_eq_parameter (M := M₀) (A := (baseAt S a).carrier)
        (Var := VRVars (Fin n) (Fin h)) .vf i ⟨a i, hacoord i⟩
    exact (MixedPred.iInter hp).congr fun _ _ => ⟨funext, congrFun⟩
  have hsingle : isRVSet M₀ (baseAt S a) ({q} : Set (Fin h → RV0 O)) := by
    have hlabela : MP (baseAt S a) (fun v t => v ∈ C ∧ label v = t) := hlabel.mono (le_baseAt a)
    have hgraph := (hlabela.and hpoint).comap (Sum.inr : Fin n → Empty ⊕ Fin n) id
    refine IntegrationTCVF.Section4.isRVSet_of_mixedPred (hgraph.exists_vf.congr fun _ t => ?_)
    change (∃ v, (v ∈ C ∧ label v = t) ∧ v = a) ↔ t ∈ ({q} : Set (Fin h → RV0 O))
    simp only [mem_singleton_iff]
    exact ⟨fun ⟨_, ⟨_, he⟩, rfl⟩ => he.symm.trans hal, fun he => ⟨a, ⟨ha, hal.trans he.symm⟩, rfl⟩⟩
  have hqa := rv_tuple_mem_of_definable_singleton (fibers a).lift.elemBase q hsingle
  refine ⟨a, ha, hal, SortedSubstructure.adjoinRV_le (le_baseAt a) ?_,
    fun {_} {_} hD => down (hD.mono hbase)⟩
  rintro _ ⟨i, rfl⟩
  exact hqa i

omit [IsStrictOrderedRing K] hO in
/-- A family of field maps constant along open history classes has open matched domain and
range fibers, and is continuous on each matched domain fiber. -/
theorem proper_history_fiber_geometry {k r s : ℕ} {ι : Type*}
    {C : Set (Fin n → K)} (label : (Fin n → K) → ι)
    (hlabel : ∀ i, IsOpen {a | a ∈ C ∧ label a = i})
    (D : Set ((Fin (n + k) → K) × (Fin r → RV0 O)))
    (A : ι → Set ((Fin k → K) × (Fin r → RV0 O)))
    (f : ((Fin (n + k) → K) × (Fin r → RV0 O)) → (Fin (n + k) → K) × (Fin s → RV0 O))
    (g : ι → ((Fin k → K) × (Fin r → RV0 O)) → (Fin k → K) × (Fin s → RV0 O))
    (hD : ∀ a v t, (combine a v, t) ∈ D ↔ a ∈ C ∧ (v, t) ∈ A (label a))
    (hmap : ∀ a v t, (combine a v, t) ∈ D →
      f (combine a v, t) = (combine a ((g (label a)) (v, t)).1, ((g (label a)) (v, t)).2))
    (hdom : ∀ i u v, IsOpen (fiberDom (A i) (g i) u v))
    (hran : ∀ i u v, IsOpen (fiberRan (A i) (g i) u v))
    (hcont : ∀ i u v, ContinuousOn (fiberMap (g i) u) (fiberDom (A i) (g i) u v)) :
    (∀ u v, IsOpen (fiberDom D f u v)) ∧
    (∀ u v, IsOpen (fiberRan D f u v)) ∧
    (∀ u v, ContinuousOn (fiberMap f u) (fiberDom D f u v)) := by
  let head (x : Fin (n + k) → K) := x ∘ Fin.castAdd k
  let tail (x : Fin (n + k) → K) := x ∘ Fin.natAdd n
  have head_cont : Continuous head := continuous_pi fun j => continuous_apply (Fin.castAdd k j)
  have tail_cont : Continuous tail := continuous_pi fun j => continuous_apply (Fin.natAdd n j)
  have combine_head (a : Fin n → K) (x : Fin k → K) : head (combine a x) = a :=
    funext (combine_castAdd a x)
  have combine_tail (a : Fin n → K) (x : Fin k → K) : tail (combine a x) = x :=
    combine_comp_natAdd a x
  let U (u : Fin r → RV0 O) (v : Fin s → RV0 O) (i : ι) :=
    head ⁻¹' {a | a ∈ C ∧ label a = i} ∩ tail ⁻¹' fiberDom (A i) (g i) u v
  let V (u : Fin r → RV0 O) (v : Fin s → RV0 O) (i : ι) :=
    head ⁻¹' {a | a ∈ C ∧ label a = i} ∩ tail ⁻¹' fiberRan (A i) (g i) u v
  have hU (u v i) : IsOpen (U u v i) :=
    ((hlabel i).preimage head_cont).inter ((hdom i u v).preimage tail_cont)
  have hV (u v i) : IsOpen (V u v i) :=
    ((hlabel i).preimage head_cont).inter ((hran i u v).preimage tail_cont)
  have hUF (u v i) (x : Fin (n + k) → K) (hx : x ∈ U u v i) :
      f (x, u) = (combine (head x) (fiberMap (g i) u (tail x)), v) := by
    have e : combine (head x) (tail x) = x := combine_eta x
    have ha : head x ∈ C := hx.1.1
    have hi : label (head x) = i := hx.1.2
    have ht : (tail x, u) ∈ A i := hx.2.1
    have he : ((g i) (tail x, u)).2 = v := hx.2.2
    have hxD := (hD (head x) (tail x) u).2 ⟨ha, hi.symm ▸ ht⟩
    simpa only [e, hi, he, fiberMap] using hmap (head x) (tail x) u hxD
  have hUi (u v i) : U u v i ⊆ fiberDom D f u v := by
    intro x hx
    have e : combine (head x) (tail x) = x := combine_eta x
    change (x, u) ∈ D ∧ (f (x, u)).2 = v
    refine ⟨e ▸ (hD _ _ _).2 ⟨hx.1.1, hx.1.2.symm ▸ hx.2.1⟩, ?_⟩
    rw [hUF u v i x hx]
  have hUcov (u v) (x : Fin (n + k) → K) (hx : x ∈ fiberDom D f u v) :
      x ∈ U u v (label (head x)) := by
    have e : combine (head x) (tail x) = x := combine_eta x
    have hx' := (hD (head x) (tail x) u).1 (e.symm ▸ hx.1)
    have hf := hmap (head x) (tail x) u (e.symm ▸ hx.1)
    rw [e] at hf
    exact ⟨⟨hx'.1, rfl⟩, hx'.2, (congrArg Prod.snd hf).symm.trans hx.2⟩
  refine ⟨fun u v => ?_, fun u v => ?_, fun u v x hx => ?_⟩
  · rw [isOpen_iff_mem_nhds]
    intro x hx
    exact Filter.mem_of_superset ((hU u v _).mem_nhds (hUcov u v x hx)) (hUi u v _)
  · have he : fiberRan D f u v = ⋃ i, V u v i := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        have h := hUcov u v y hy
        apply mem_iUnion.mpr
        refine ⟨label (head y), ?_⟩
        have hyf := congrArg Prod.fst (hUF u v (label (head y)) y h)
        change fiberMap f u y = _ at hyf
        rw [hyf]
        exact ⟨by simpa only [mem_preimage, mem_ofPred_eq, combine_head] using h.1,
          ⟨tail y, h.2, (combine_tail _ _).symm⟩⟩
      · intro hx
        obtain ⟨i, ⟨ha, ⟨w, hw, he⟩⟩⟩ := mem_iUnion.mp hx
        let y := combine (head x) w
        have hy : y ∈ U u v i := by
          exact ⟨by simpa only [mem_preimage, y, combine_head] using ha,
            by simpa only [mem_preimage, y, combine_tail] using hw⟩
        refine ⟨y, hUi u v i hy, ?_⟩
        have hyf := congrArg Prod.fst (hUF u v i y hy)
        change (f (y, u)).1 = x
        rw [hyf]
        change combine (head (combine (head x) w)) (fiberMap (g i) u (tail (combine (head x) w))) = x
        rw [combine_head, combine_tail, he]
        exact combine_eta x
    rw [he]
    exact isOpen_iUnion (hV u v)
  · let i := label (head x)
    have hxi := hUcov u v x hx
    have ht : ContinuousOn (fun y => fiberMap (g i) u (tail y)) (U u v i) :=
      (hcont i u v).comp tail_cont.continuousOn (fun _ hy => hy.2)
    have hpiece : ContinuousOn (fun y => combine (head y) (fiberMap (g i) u (tail y))) (U u v i) := by
      apply continuousOn_pi.2
      intro j
      obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective j
      · have hj : ContinuousOn (fun y => head y j) (U u v i) :=
          ((continuous_apply j).comp head_cont).continuousOn
        simpa only [finSumFinEquiv_apply_left, combine_castAdd] using hj
      · have hj : ContinuousOn (fun y => fiberMap (g i) u (tail y) j) (U u v i) :=
          (continuous_apply j).comp_continuousOn ht
        simpa only [finSumFinEquiv_apply_right, combine_natAdd] using hj
    have hEq : EqOn (fiberMap f u) (fun y => combine (head y) (fiberMap (g i) u (tail y))) (U u v i) :=
      fun y hy => congrArg Prod.fst (hUF u v i y hy)
    exact ((hpiece.congr hEq) x hxi).mono_of_mem_nhdsWithin
      (nhdsWithin_le_nhds ((hU u v i).mem_nhds hxi))

end IntegrationTCVF.Section5
