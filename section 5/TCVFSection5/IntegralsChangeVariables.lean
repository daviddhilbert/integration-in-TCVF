module

public import TCVFSection5.MainTheorems
public import TCVFSection5.GeneratedBaseClosure
public import Section5.NestedGeneratedBases
public import TCVFSection5.MainTheoremsAux
public import TCVFSection3.VFProducts
public import TCVFSection5.StandardContractions
public import TCVFSection5.DefinableFunctions
public import TCVFSection4.DiamondCategories
public import TCVFSection4.LiftMorphisms
import TCVFSection5.IntegralsRepresentatives
import all TCVFSection4.DiamondIsoLift
import all TCVFSection4.DiamondCategories
import all TCVFSection4.DiamondComposition
import all TCVFSection4.GammaDiamond

/-!
# Coordinate changes for definable functions

Definable bijections, coordinate permutations and Jacobian weights act on
representatives and on the classes of their lifts.
-/

public section
noncomputable section

/-! ## Definable bijections and weights -/

section

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
variable {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)} {n : ℕ} {A B : Set (Fin n → K)}

attribute [local instance] Preorder.topology

variable (H : IntegrationBaseInputs S)
  (fibers : ∀ {r : ℕ} (a : Fin r → K), IntegrationBaseInputs (baseAt S a))
  (cov : CovarianceInputs (L := L) O P H.rv.terms)

/-! ## Jacobian transformations -/

/-- An ambient extension of the VF map lets us use Section 3's Jacobian at interior
points of B. Definability and bijectivity concern its restriction to B. -/
structure DefFnBijection (S : SortedSubstructure M₀) (B A : Set (Fin n → K)) where
  map : (Fin n → K) → Fin n → K
  bijOn : BijOn map B A
  graph : MixedPred S (R := Empty) (fun (v : Fin n ⊕ Fin n → K) _ =>
    v ∘ Sum.inl ∈ B ∧ map (v ∘ Sum.inl) = v ∘ Sum.inr)

/-- The coordinate hypothesis for comparing the two generated parameter bases. It
follows from definable closure in the canonical language naming the parameter-free
definable functions, applied to the bijection and its inverse. -/
@[expose] def MutuallyGeneratedAt (φ : DefFnBijection S B A) : Prop :=
  ∀ b ∈ B, (∀ i, φ.map b i ∈ (baseAt S b).carrier .vf) ∧
    (∀ i, b i ∈ (baseAt S (φ.map b)).carrier .vf)

theorem mutuallyGeneratedAt_of_inputs (H : IntegrationBaseInputs S) (φ : DefFnBijection S B A) :
    MutuallyGeneratedAt φ := by
  intro b hb
  have hElem (a : Fin n → K) : BaseAtElementary S a :=
    H.lift.elem n (fieldTupleAssignment a)
  have e := baseAt_eq_of_definable_bijection φ.bijOn φ.graph hb (hElem b) (hElem (φ.map b))
  exact ⟨definable_map_mem_baseAt φ.graph hb (hElem b), fun i =>
    e ▸ (show b i ∈ (baseAt S b).carrier .vf from
      ((M₀).termGeneratedAssignment (namedTuple S (fieldTupleAssignment b)) .vf (.inr i)).property)⟩

theorem MutuallyGeneratedAt.base_eq (H : IntegrationBaseInputs S) (φ : DefFnBijection S B A)
    {b} (hb : b ∈ B) : baseAt S (φ.map b) = baseAt S b := by
  obtain ⟨h₁, h₂⟩ := mutuallyGeneratedAt_of_inputs H φ b hb
  exact baseAt_eq_of_mutual_mem h₁ h₂

/-- A definable nonvanishing weight on B. -/
structure DefFnWeight (S : SortedSubstructure M₀) (B : Set (Fin n → K)) where
  val : (Fin n → K) → RV0 O
  nonzero : ∀ b ∈ B, val b ≠ 0
  graph : MixedPred S (fun v (t : Fin 1 → RV0 O) => v ∈ B ∧ val v = t 0)

/-- Definition 5.33. The exceptional set is definable over S. -/
@[expose] def RepresentsVFJacobian (φ : DefFnBijection S B A) (σ : DefFnWeight S B) : Prop :=
  ∃ N : Set (Fin n → K), MixedPred S (R := Empty) (fun v _ => v ∈ N) ∧
    VFDimLT (O := O) {x : SortedAssignment (CanonicalSort O) (MixedVariables n (Fin 0)) |
      x .vf ∈ N} n ∧ ∀ b ∈ B, b ∉ N → ∃ J : K, HasVFJacobianAt φ.map b J ∧ σ.val b = rv O J

theorem DefFnBijection.pullback_pred (φ : DefFnBijection S B A)
    {T : Type} {Q : (Fin n → K) → (T → RV0 O) → Prop} (hQ : MixedPred S Q) :
    MixedPred S (fun b t => b ∈ B ∧ Q (φ.map b) t) := by
  refine (((φ.graph.comap id (Empty.elim : Empty → T)).and
    (hQ.comap Sum.inr id)).exists_vf).congr ?_
  intro b t
  change (∃ a, (b ∈ B ∧ φ.map b = a) ∧ Q a t) ↔ _
  constructor
  · rintro ⟨_, ⟨hb, rfl⟩, h⟩
    exact ⟨hb, h⟩
  · exact fun ⟨hb, h⟩ => ⟨_, ⟨hb, rfl⟩, h⟩

/-- The unweighted family on B with fiber F at φ(b). -/
@[expose] def DefFnRep.reindex (φ : DefFnBijection S B A) (R : DefFnRep S A) : DefFnRep S B where
  m := R.m
  l := R.l
  carrier := {p | p.1 ∈ B ∧ (φ.map p.1, p.2) ∈ R.carrier}
  subset _ h := h.1
  definable := DefFnBijection.pullback_pred φ R.definable
  tag_ne_zero p h := R.tag_ne_zero (φ.map p.1, p.2) h.2
  finiteFibers b y := (R.finiteFibers (φ.map b) y).subset fun _ h => ⟨h.1.2, h.2⟩
  form p := R.form ⟨_, p.property.2⟩
  form_ne_zero _ := R.form_ne_zero _
  form_graph := (DefFnBijection.pullback_pred φ R.form_graph).congr fun _ _ => by
    constructor
    · rintro ⟨hb, h, hw⟩
      exact ⟨⟨hb, h⟩, hw⟩
    · rintro ⟨⟨hb, h⟩, hw⟩
      exact ⟨hb, h, hw⟩

private theorem muRVObject_eq_of_data {T : SortedSubstructure M₀} {k : ℕ}
    {U V : MuRVObject M₀ T k} (ha : U.arity = V.arity) (hc : HEq U.carrier V.carrier)
    (hl : ∀ (x : U.carrier) (y : V.carrier), HEq x.val y.val → U.label x = V.label y)
    (hf : ∀ (x : U.carrier) (y : V.carrier), HEq x.val y.val → U.form x = V.form y) : U = V := by
  cases U with | mk U f hf₀ hfg =>
  cases V with | mk V g hg₀ hgg =>
  cases U
  cases V
  cases ha
  cases eq_of_heq hc
  have hl' := funext fun x => hl x x HEq.rfl
  dsimp at hl'
  cases hl'
  have hf' := funext fun x => hf x x HEq.rfl
  cases hf'
  rfl

private theorem transport_isp_sum {T T' : SortedSubstructure M₀} {m : ℕ} (e : T = T')
    (h : ∀ s, T.carrier s ⊆ T'.carrier s) (U : (i : Fin m) → MuRVObject M₀ T i) :
    (e ▸ (ispRingCon T).mk' (∑ i, (muRV M₀ T).cls (U i)) : IspQuotient T') =
      (ispRingCon T').mk' (∑ i, (muRV M₀ T').cls (baseChangeObj h (U i))) := by
  subst T'
  rfl

include H in
/-- Comparison of the unweighted fiber classes, with transport along the equality of bases. -/
theorem DefFnRep.value_reindex (φ : DefFnBijection S B A)
    (R : DefFnRep S A) (b : Fin n → K) (hb : b ∈ B) :
    (R.reindex φ).value b = (MutuallyGeneratedAt.base_eq H φ hb ▸ R.value (φ.map b)) := by
  have e := MutuallyGeneratedAt.base_eq H φ hb
  have h : ∀ s, (baseAt S (φ.map b)).carrier s ⊆ (baseAt S b).carrier s := e ▸ fun _ => Subset.rfl
  unfold DefFnRep.value
  rw [transport_isp_sum e h]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  refine muRVObject_eq_of_data rfl ?_ ?_ ?_
  · apply heq_of_eq
    ext t
    change (∃ _ : b ∈ B ∧ (φ.map b, t) ∈ R.carrier,
      (RVLeObject.support (t ∘ Fin.castAdd R.l)).card = i.val) ↔
        ∃ _ : (φ.map b, t) ∈ R.carrier, (RVLeObject.support (t ∘ Fin.castAdd R.l)).card = i.val
    simp only [hb, true_and]
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ he
    have he' : x = y := eq_of_heq he
    subst y
    rfl
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ he
    have he' : x = y := eq_of_heq he
    subst y
    rfl

/-- Definition 5.33. The induced volume form at (b,t) is ω(φ(b),t) · σ(b). -/
@[expose] def DefFnRep.jacobianTransform (φ : DefFnBijection S B A) (σ : DefFnWeight S B)
    (R : DefFnRep S A) : DefFnRep S B :=
  { R.reindex φ with
    form := fun p => (R.reindex φ).form p * σ.val p.val.1
    form_ne_zero := fun p => mul_ne_zero ((R.reindex φ).form_ne_zero p)
      (σ.nonzero p.val.1 ((R.reindex φ).subset _ p.property))
    form_graph := by
      let T := Fin (R.m + R.l) ⊕ Fin 1
      let i : T ⊕ Fin 2 := .inr 0
      let j : T ⊕ Fin 2 := .inr 1
      have hR := (R.reindex φ).form_graph.comap id (Sum.elim (Sum.inl ∘ Sum.inl) fun _ => i)
      have hσ := σ.graph.comap id (fun _ => j)
      have hm := DefFnRep.mixedOfRV (I := Fin n) (isRVSet_mul (S := S) i j (.inl (.inr 0)))
      refine (DefFnRep.mixedExistsRV (hR.and (hσ.and hm))).congr ?_
      intro b t
      constructor
      · rintro ⟨z, ⟨hr, her⟩, ⟨_, hes⟩, hm⟩
        exact ⟨hr, (congrArg₂ (· * ·) her hes).trans hm.symm⟩
      · rintro ⟨hr, hw⟩
        exact ⟨![(R.reindex φ).form ⟨_, hr⟩, σ.val b], ⟨hr, rfl⟩, ⟨hr.1, rfl⟩, hw.symm⟩ }

/-- The inverse of the field bijection on its designated domains. -/
@[expose] def DefFnBijection.inverse (φ : DefFnBijection S B A) : DefFnBijection S A B where
  map := Function.invFunOn φ.map B
  bijOn := by
    have hinv := φ.bijOn.invOn_invFunOn
    refine ⟨φ.bijOn.surjOn.mapsTo_invFunOn, ?_, ?_⟩
    · intro a ha a' ha' he
      exact (hinv.2 ha).symm.trans ((congrArg φ.map he).trans (hinv.2 ha'))
    · intro b hb
      exact ⟨φ.map b, φ.bijOn.mapsTo hb, hinv.1 hb⟩
  graph := (φ.graph.comap (Sum.swap : Fin n ⊕ Fin n → _) id).congr fun v _ => by
    have hinv := φ.bijOn.invOn_invFunOn
    change (v ∘ Sum.inr ∈ B ∧ φ.map (v ∘ Sum.inr) = v ∘ Sum.inl) ↔
      v ∘ Sum.inl ∈ A ∧ Function.invFunOn φ.map B (v ∘ Sum.inl) = v ∘ Sum.inr
    constructor
    · rintro ⟨hb, h⟩
      exact ⟨h ▸ φ.bijOn.mapsTo hb, h ▸ hinv.1 hb⟩
    · rintro ⟨ha, h⟩
      exact ⟨h ▸ φ.bijOn.surjOn.mapsTo_invFunOn ha, h ▸ hinv.2 ha⟩

theorem DefFnBijection.inverse_left (φ : DefFnBijection S B A) :
    LeftInvOn φ.inverse.map φ.map B :=
  φ.bijOn.invOn_invFunOn.1

theorem DefFnBijection.inverse_right (φ : DefFnBijection S B A) :
    RightInvOn φ.inverse.map φ.map A :=
  φ.bijOn.invOn_invFunOn.2

theorem MutuallyGeneratedAt.inverse (H : IntegrationBaseInputs S) (φ : DefFnBijection S B A) :
    MutuallyGeneratedAt φ.inverse :=
  mutuallyGeneratedAt_of_inputs H φ.inverse

/-- The reciprocal volume factor, pulled back along the inverse bijection. -/
@[expose] def DefFnBijection.inverseWeight (φ : DefFnBijection S B A) (σ : DefFnWeight S B) :
    DefFnWeight S A where
  val a := (σ.val (φ.inverse.map a))⁻¹
  nonzero a ha := inv_ne_zero (G₀ := RV0 O) (σ.nonzero _ (φ.inverse.bijOn.mapsTo ha))
  graph := by
    let i : Fin 1 ⊕ Fin 2 := .inr 0
    let j : Fin 1 ⊕ Fin 2 := .inr 1
    have h := (φ.inverse.pullback_pred σ.graph).comap id (fun _ => i)
    have hm := DefFnRep.mixedOfRV (I := Fin n) (isRVSet_mul (S := S) i (.inl 0) j)
    have h1 := DefFnRep.mixedRVOne (S := S) (I := Fin n) j
    refine (DefFnRep.mixedExistsRV (h.and (hm.and h1))).congr fun a t => ?_
    change (∃ z : Fin 2 → RV0 O, (a ∈ A ∧ φ.inverse.map a ∈ B ∧ σ.val (φ.inverse.map a) = z 0) ∧
      z 1 = z 0 * t 0 ∧ z 1 = 1) ↔ a ∈ A ∧ (σ.val (φ.inverse.map a))⁻¹ = t 0
    constructor
    · rintro ⟨z, ⟨ha, hb, hw⟩, hm, h1⟩
      have e : σ.val (φ.inverse.map a) * t 0 = 1 := by rw [hw, ← hm, h1]
      have hn := σ.nonzero _ hb
      exact ⟨ha, mul_left_cancel₀ hn ((mul_inv_cancel₀ (G₀ := RV0 O) hn).trans e.symm)⟩
    · rintro ⟨ha, hw⟩
      have hb := φ.inverse.bijOn.mapsTo ha
      exact ⟨![σ.val (φ.inverse.map a), 1], ⟨ha, hb, rfl⟩,
        hw ▸ (mul_inv_cancel₀ (G₀ := RV0 O) (σ.nonzero _ hb)).symm, rfl⟩

/-- Two reciprocal changes of variables recover the original formed fiber. -/
theorem DefFnRep.value_jacobianTransform_cancel (φ : DefFnBijection S B A) (ψ : DefFnBijection S A B)
    (hl : LeftInvOn ψ.map φ.map B) (σ : DefFnWeight S B) (τ : DefFnWeight S A)
    (hw : ∀ b ∈ B, τ.val (φ.map b) * σ.val b = 1) (R : DefFnRep S B) {b : Fin n → K} (hb : b ∈ B) :
    ((R.jacobianTransform ψ τ).jacobianTransform φ σ).value b = R.value b := by
  have ha := φ.bijOn.mapsTo hb
  have he := hl hb
  unfold DefFnRep.value
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  refine muRVObject_eq_of_data rfl ?_ ?_ ?_
  · apply heq_of_eq
    ext t
    change (∃ _ : b ∈ B ∧ φ.map b ∈ A ∧ (ψ.map (φ.map b), t) ∈ R.carrier,
      (RVLeObject.support (t ∘ Fin.castAdd R.l)).card = i.val) ↔
      ∃ _ : (b, t) ∈ R.carrier, (RVLeObject.support (t ∘ Fin.castAdd R.l)).card = i.val
    rw [he]
    simp only [hb, ha, true_and]
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ he
    change Fin (R.m + R.l) → RV0 O at x y
    have hxy : x = y := eq_of_heq he
    subst y
    rfl
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ ht
    change Fin (R.m + R.l) → RV0 O at x y
    have hxy : x = y := eq_of_heq ht
    subst y
    have hx' : (ψ.map (φ.map b), x) ∈ R.carrier := hx.1.2.2
    have hpt : (⟨(ψ.map (φ.map b), x), hx'⟩ : R.carrier) = ⟨(b, x), hy.1⟩ :=
      Subtype.ext (Prod.ext he rfl)
    change R.form ⟨_, hx'⟩ * τ.val (φ.map b) * σ.val b = R.form ⟨_, hy.1⟩
    rw [hpt]
    exact (mul_assoc (R.form ⟨(b, x), hy.1⟩) (τ.val (φ.map b)) (σ.val b)).trans
      (by rw [hw b hb, mul_one (M := RV0 O)])


/-- A pure VF set carrying a specified RV-valued form has no auxiliary RV coordinates. -/
@[expose] def DefFnWeight.object (σ : DefFnWeight S B) : MuVFObject M₀ S n where
  rvArity := 0
  carrier := {x | x .vf ∈ B}
  definable := MixedPred.to_set (Q := fun v (_ : Fin 0 → RV0 O) => v ∈ B)
    ((DefFnRep.mixedExistsRV (σ.graph.comap id (Sum.inr : Fin 1 → Fin 0 ⊕ Fin 1))).congr fun v _ =>
      ⟨fun ⟨_, hv, _⟩ => hv, fun hv => ⟨fun _ => σ.val v, hv, rfl⟩⟩)
  dimension := vfDimension_le_arity _
  finiteFibers _ := Set.toFinite _
  form x := σ.val (x.val .vf)
  form_ne_zero x := σ.nonzero _ x.property
  form_graph := (definableRelation_of_mixedPred_rv (Q := fun v (_ : Fin 0 → RV0 O) t =>
    v ∈ B ∧ σ.val v = t) (σ.graph.comap id Sum.inr)).congr fun _ _ =>
      ⟨fun ⟨hb, h⟩ => ⟨hb, h.symm⟩, fun ⟨hb, h⟩ => ⟨hb, h.symm⟩⟩

@[expose] def DefFnBijection.targetWeight (φ : DefFnBijection S B A) : DefFnWeight S A where
  val _ := 1
  nonzero _ _ := rv_one_ne_zero
  graph := ((φ.graph.comap (Sum.swap : Fin n ⊕ Fin n → _) (Empty.elim : Empty → Fin 1)).exists_vf.and
    (DefFnRep.mixedRVOne 0)).congr fun a t => by
    change ((∃ b, b ∈ B ∧ φ.map b = a) ∧ t 0 = 1) ↔ a ∈ A ∧ 1 = t 0
    exact and_congr (⟨fun ⟨b, hb, h⟩ => h ▸ φ.bijOn.mapsTo hb,
      fun ha => φ.bijOn.surjOn ha⟩) eq_comm

/-- The composite in Section 4's diamond category has underlying VF map φ on B.
The endpoints are exactly (B,σ) and (A,1). -/
@[expose] def IsDiamondChange (φ : DefFnBijection S B A) (σ : DefFnWeight S B) : Prop :=
  ∃ f : DiamondHom σ.object φ.targetWeight.object,
    ∀ b ∈ B, (f.map (b, Fin.elim0)).1 = φ.map b

end IntegrationTCVF.Section5

end

/-! ## Coordinate permutations -/

section

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
variable {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)} {k : ℕ}

attribute [local instance] Preorder.topology

/-- Extend a field permutation by the identity on the final coordinates. -/
@[expose] def blockPerm {k : ℕ} (σ : Equiv.Perm (Fin k)) (l : ℕ) : Equiv.Perm (Fin (k + l)) :=
  finSumFinEquiv.permCongr (Equiv.sumCongr σ (Equiv.refl (Fin l)))

@[simp] theorem blockPerm_castAdd {k l : ℕ} (σ : Equiv.Perm (Fin k)) (i : Fin k) :
    blockPerm σ l (Fin.castAdd l i) = Fin.castAdd l (σ i) := by
  simp [blockPerm, Equiv.permCongr_apply]

@[simp] theorem blockPerm_natAdd {k l : ℕ} (σ : Equiv.Perm (Fin k)) (i : Fin l) :
    blockPerm σ l (Fin.natAdd k i) = Fin.natAdd k i := by
  simp [blockPerm, Equiv.permCongr_apply]

@[simp] theorem sign_blockPerm {k : ℕ} (σ : Equiv.Perm (Fin k)) (l : ℕ) :
    Equiv.Perm.sign (blockPerm σ l) = Equiv.Perm.sign σ := by
  rw [blockPerm, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr, Equiv.Perm.sign_refl, mul_one]

abbrev permuteTagPoint {r s : ℕ} (σ : Equiv.Perm (Fin k))
    (ψ : (Fin r → RV0 O) → Fin s → RV0 O) (x : (Fin k → K) × (Fin r → RV0 O)) :=
  (x.1 ∘ σ, ψ x.2)

theorem permutation_liftClass_eq (A B : MuVFObject M₀ S k) (σ : Equiv.Perm (Fin k))
    (ψ : (Fin A.rvArity → RV0 O) → Fin B.rvArity → RV0 O)
    (I : MuVFInputs (J := L) (O := O) (P := P) S)
    (hb : BijOn (permuteTagPoint σ ψ) (fromSorted A.carrier) (fromSorted B.carrier))
    (hd : MixedPred S (GraphOn (fromSorted A.carrier) (permuteTagPoint σ ψ)))
    (hw : ∀ x ∈ fromSorted A.carrier,
      MuVFObject.formExt A x = MuVFObject.formExt B (permuteTagPoint σ ψ x) *
        rv O ((Equiv.Perm.sign σ : ℤ) : K)) :
    (muVF S).cls A = (muVF S).cls B := by
  apply GradedScissors.cls_eq_of_iso (C := muVF S)
  let e := EssentialBijection.ofInjOn mem_fromSorted_iff mem_fromSorted_iff
    A.definable B.definable hb.injOn hb.image_eq hd
  have hpres : DiamondJacobianOn (S := S) (A := A.carrier) (f := permuteTagPoint σ ψ) (rv O)
      (MuVFObject.formExt A) (MuVFObject.formExt B) := by
    refine ⟨∅, sortedDefinableOver_empty, vfDimLT_empty k, fun x hx _ J hJ => ?_⟩
    rw [hasVFJacobianAt_unique hJ (hasVFJacobianAt_perm σ (x .vf))]
    exact hw _ ((mem_fromSorted_iff x).mp hx)
  obtain ⟨N, hN, hNk, hreg⟩ :=
    diamond_regular_jacobian I (rv O) A.definable B.definable hb.injOn hb.image_eq hd hpres
  refine ⟨⟨e, N, hN, hNk, fun x hx => ?_⟩⟩
  obtain ⟨J, hJ, _, he⟩ := hreg x hx
  exact ⟨J, hJ, by
    rw [MuVFObject.formExt_eq A x.val x.property] at he
    rw [MuVFObject.formExt_of_mem B (hb.mapsTo ((mem_fromSorted_iff x.val).mp x.property))] at he
    exact he⟩

theorem permutation_liftClass_eq_diamond {F : OrderedFieldTerms L}
    (A B : MuVFObject M₀ S k) (σ : Equiv.Perm (Fin k))
    (ψ : (Fin A.rvArity → RV0 O) → Fin B.rvArity → RV0 O)
    (I : CovarianceInputs (L := L) O P F) (Pin : PreparationInputs (L := L) (O := O) (P := P) S)
    (hA : MuVFObject.IsProperInvariantObject A) (hB : MuVFObject.IsProperInvariantObject B)
    (hb : BijOn (permuteTagPoint σ ψ) (fromSorted A.carrier) (fromSorted B.carrier))
    (hd : MixedPred S (GraphOn (fromSorted A.carrier) (permuteTagPoint σ ψ)))
    (hw : ∀ x ∈ fromSorted A.carrier,
      MuVFObject.formExt A x = MuVFObject.formExt B (permuteTagPoint σ ψ x) *
        rv O ((Equiv.Perm.sign σ : ℤ) : K)) :
    (muVFDiamond S).cls ⟨A, hA⟩ = (muVFDiamond S).cls ⟨B, hB⟩ := by
  let D := Prod.fst '' fromSorted A.carrier
  have hD : IsClopen D := by
    have : OrderTopology K := ⟨rfl⟩
    obtain ⟨b, hb₀, hb₁⟩ := I.section2.nontrivial
    obtain ⟨γ, hγ, hs⟩ := hA.1.radius
    have hinv : IsInvariant O (fun _ => γ) D := (isInvariant_const_iff hγ).mpr (by
      rintro a ⟨⟨a', t⟩, ha, rfl⟩ b hab
      exact ⟨(b, t), (isInvariant_const_iff hγ).mp (hs t) a' ha hab, rfl⟩)
    exact ⟨hinv.isClosed hO.out hb₀ hb₁ hγ, hinv.isOpen hO.out hb₀ hb₁ hγ⟩
  let e : (Fin k → K) ≃ (Fin k → K) := Equiv.refl _
  have he : PureFieldGraph S (PureFieldGraph.equivGraph (O := O) e) := by
    apply PureFieldGraph.of_equiv
    have hdiag : DefinableRelation M₀ S.carrier
        (fun a b : fieldAssignment k (CanonicalSort O) => a = b) := DefinableRelation.diagonal
    refine hdiag.congr fun a b => ?_
    change (a = b) ↔ a .vf = b .vf
    exact ⟨fun h => congrArg (fun x => x .vf) h, fun h => fieldAssignment_ext (congrFun h)⟩
  have hbase : RegularPureUnaryPath S D (PureFieldGraph.equivGraph (O := O) e) :=
    .base he (fun a _ => congrFun he.toFun_equiv a) fun a _ =>
      he.regularAt_equiv (hasStrictPartialsAt_id a) (hasStrictPartialsAt_id a)
  obtain ⟨Q, hQ, heq⟩ := diamond_path_perm Pin hbase σ
  have hperm : EqOn (PureFieldGraph.toFun Q) (fun a => a ∘ σ) D := fun a ha => by
    rw [heq a ha, he.toFun_equiv]
    rfl
  obtain ⟨T, g, hpath, _⟩ := diamond_path_of_regular_path I A hA hD rfl hQ
  let p (x : (Fin k → K) × (Fin A.rvArity → RV0 O)) := (x.1 ∘ σ, x.2)
  let q (y : (Fin k → K) × (Fin A.rvArity → RV0 O)) := (y.1, ψ y.2)
  have hp : p '' fromSorted A.carrier = fromSorted T.object.carrier := by
    rw [T.carrier]
    exact image_congr fun x hx => Prod.ext (hperm (mem_image_of_mem _ hx)).symm rfl
  have hqb : BijOn q (fromSorted T.object.carrier) (fromSorted B.carrier) := by
    rw [← hp]
    refine ⟨fun _ ⟨x, hx, h⟩ => h ▸ hb.mapsTo hx, ?_, ?_⟩
    · rintro a ⟨x, hx, hxa⟩ b ⟨y, hy, hyb⟩ hab
      rw [← hxa, ← hyb] at hab ⊢
      exact congrArg p (hb.injOn hx hy hab)
    · intro y hy
      obtain ⟨x, hx, hxy⟩ := hb.surjOn hy
      exact ⟨p x, mem_image_of_mem _ hx, hxy⟩
  have hqd : MixedPred S (GraphOn (fromSorted T.object.carrier) q) := by
    refine (hd.comap (Sum.map (σ.symm : Fin k → Fin k) id) id).congr fun v t => ?_
    have hx : (v ∘ Sum.inl ∘ σ.symm, t ∘ Sum.inl) ∈ fromSorted A.carrier ↔
        (v ∘ Sum.inl, t ∘ Sum.inl) ∈ fromSorted T.object.carrier := by
      rw [← hp]
      constructor
      · intro h
        exact ⟨_, h, Prod.ext (funext fun i => congrArg (v ∘ Sum.inl) (σ.symm_apply_apply i)) rfl⟩
      · rintro ⟨x, hx, h⟩
        have h' : x = (v ∘ Sum.inl ∘ σ.symm, t ∘ Sum.inl) := Prod.ext
          (funext fun i => by simpa [p] using congrFun (congrArg Prod.fst h) (σ.symm i))
          (show (p x).2 = (v ∘ Sum.inl, t ∘ Sum.inl).2 from congrArg Prod.snd h)
        exact h' ▸ hx
    change ((v ∘ Sum.inl ∘ σ.symm, t ∘ Sum.inl) ∈ fromSorted A.carrier ∧
      permuteTagPoint σ ψ (v ∘ Sum.inl ∘ σ.symm, t ∘ Sum.inl) =
      (v ∘ Sum.inr, t ∘ Sum.inr)) ↔
      ((v ∘ Sum.inl, t ∘ Sum.inl) ∈ fromSorted T.object.carrier ∧
        q (v ∘ Sum.inl, t ∘ Sum.inl) = (v ∘ Sum.inr, t ∘ Sum.inr))
    rw [hx, show permuteTagPoint σ ψ (v ∘ Sum.inl ∘ σ.symm, t ∘ Sum.inl) =
      q (v ∘ Sum.inl, t ∘ Sum.inl) from
      Prod.ext (funext fun i => congrArg (v ∘ Sum.inl) (σ.symm_apply_apply i)) rfl]
  have hqw : ∀ y ∈ fromSorted T.object.carrier, MuVFObject.formExt T.object y =
      MuVFObject.formExt B (q y) := by
    rw [← hp]
    rintro _ ⟨x, hx, rfl⟩
    have hxD : x.1 ∈ D := mem_image_of_mem _ hx
    have hJ := diamond_hasVFJacobian_congr hD.isOpen hxD hperm.symm (hasVFJacobianAt_perm σ x.1)
    have ht := (T.formExt (mem_image_of_mem _ hx)).trans (T.transport x hx _ hJ)
    rw [hperm hxD, hw x hx] at ht
    let c := rv O ((Equiv.Perm.sign σ : ℤ) : K)
    have hc : c ≠ 0 := (map_ne_zero (rv O)).mpr <| Int.cast_ne_zero.mpr (Units.ne_zero _)
    exact ht.trans ((congrArg (· / c) (mul_comm _ _)).trans (rv_mul_div_cancel_left O hc _))
  obtain ⟨r, hr, _⟩ := diamondRecodingPath (T.isProper I) hB ψ hqd hqb.injOn hqb.image_eq hqw
  have cls_eq {U V : MuVFObject M₀ S k} {g : _ → _} (h : RegularDiamondPath U V g)
      (hU : MuVFObject.IsProperInvariantObject U) (hV : MuVFObject.IsProperInvariantObject V) :
      (muVFDiamond S).cls ⟨U, hU⟩ = (muVFDiamond S).cls ⟨V, hV⟩ := by
    induction h with
    | refl => rfl
    | cons hU s _ path ih =>
      have hM := by cases path <;> assumption
      exact (GradedScissors.cls_eq_of_iso (C := muVFDiamond S) (U := ⟨_, hU⟩) (V := ⟨_, hM⟩)
        ⟨s⟩).trans (ih hM hV)
  exact (cls_eq hpath hA (T.isProper I)).trans (cls_eq hr (T.isProper I) hB)

end IntegrationTCVF.Section5

end

/-! ## Jacobian transformations -/

section

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
variable {n m k : ℕ}

attribute [local instance] Preorder.topology

omit [IsStrictOrderedRing K] hO in
/-- The exceptional set for a change of variables stays small after adjoining the lifted head. -/
theorem vfDimLT_extendedHead {N : Set (Fin n → K)}
    (hN : VFDimLT (O := O) {x : SortedAssignment (CanonicalSort O) (MixedVariables n (Fin 0)) |
      x .vf ∈ N} n) (m k : ℕ) :
    VFDimLT (O := O) {x : SortedAssignment (CanonicalSort O) (MixedVariables (n + k) (Fin m)) |
      x .vf ∘ Fin.castAdd k ∈ N} (n + k) := by
  apply vfDimLT_of_interior_fiber
  intro t
  apply Set.eq_empty_of_subset_empty
  let N₀ : MixedSet O n 0 := {x | x .vf ∈ N}
  have h := interior_fiber_eq_empty_of_vfDimLT (N := N₀) hN Fin.elim0
  refine (interior_mono ?_).trans (interior_cylinder_left_eq_empty (l := k) h).subset
  rintro v ⟨x, hx, he⟩
  have hv : x .vf = v := congrArg Prod.fst he
  have hNv : v ∘ Fin.castAdd k ∈ N := hv ▸ hx
  refine ⟨mixedPoint (v ∘ Fin.castAdd k) Fin.elim0, hNv, Prod.ext ?_ rfl⟩
  exact funext fun j => congrArg v (finSumFinEquiv_apply_left j).symm


/-- Adding fixed coordinates to a field map leaves its VF-Jacobian unchanged. -/
theorem hasVFJacobianAt_extendedHead {f : (Fin n → K) → Fin n → K} {v : Fin (n + k) → K}
    {J : K} (hJ : HasVFJacobianAt f (v ∘ Fin.castAdd k) J) :
    HasVFJacobianAt (fun w => Fin.append (f (w ∘ Fin.castAdd k)) (w ∘ Fin.natAdd n)) v J := by
  have hId : HasVFJacobianAt (fun b => b) (v ∘ Fin.natAdd n) 1 := by
    simpa using hasVFJacobianAt_perm (1 : Equiv.Perm (Fin k)) (v ∘ Fin.natAdd n)
  have h := hasVFJacobianAt_combine hJ hId
  rw [mul_one] at h
  have hv : combine (v ∘ Fin.castAdd k) (v ∘ Fin.natAdd n) = v := by
    funext i
    exact Fin.addCases (fun j => by simp only [combine_castAdd, Function.comp_apply])
      (fun j => by simp only [combine_natAdd, Function.comp_apply]) i
  rw [hv] at h
  convert h using 1
  funext w i
  exact Fin.addCases
    (fun j => by simp only [Fin.append_left, combine_castAdd, finSumFinEquiv_apply_left,
      Function.comp_def])
    (fun j => by simp only [Fin.append_right, combine_natAdd, finSumFinEquiv_apply_right,
      Function.comp_def]) i

/-- Pulling back a definable exceptional set along a field bijection preserves smallness. -/
theorem vfDimLT_pure_preimage (I : VFDimensionInputs (J := L) (P := P) S)
    {B A : Set (Fin n → K)} (f : (Fin n → K) → Fin n → K) (hf : BijOn f B A)
    (hg : MixedPred (J := L) (P := P) S (R := Empty) (fun (v : Fin n ⊕ Fin n → K) _ =>
      v ∘ Sum.inl ∈ B ∧ f (v ∘ Sum.inl) = v ∘ Sum.inr))
    {N : Set (Fin n → K)} (hN : MixedPred (J := L) (P := P) S (R := Empty) (fun v _ => v ∈ N))
    (hdim : VFDimLT (O := O) {x : SortedAssignment (CanonicalSort O) (MixedVariables n (Fin 0)) |
      x .vf ∈ N} n) :
    MixedPred (J := L) (P := P) S (R := Empty) (fun v _ => v ∈ B ∧ f v ∈ N) ∧
    VFDimLT (O := O) {x : SortedAssignment (CanonicalSort O) (MixedVariables n (Fin 0)) |
      x .vf ∈ B ∧ f (x .vf) ∈ N} n := by
  let U : MixedSet O n 0 := {x | x .vf ∈ B}
  let V : MixedSet O n 0 := {x | x .vf ∈ A}
  let g (p : (Fin n → K) × (Fin 0 → RV0 O)) : (Fin n → K) × (Fin 0 → RV0 O) :=
    (f p.1, p.2)
  have hgraph : MixedPred (J := L) (P := P) S (GraphOn (fromSorted U) g) :=
    (hg.comap id Empty.elim).congr fun v t => by
      change (v ∘ Sum.inl ∈ B ∧ f (v ∘ Sum.inl) = v ∘ Sum.inr) ↔
        v ∘ Sum.inl ∈ B ∧ (f (v ∘ Sum.inl), t ∘ Sum.inl) = (v ∘ Sum.inr, t ∘ Sum.inr)
      exact and_congr_right fun _ =>
        ⟨fun h => Prod.ext h (funext fun i => i.elim0), congrArg Prod.fst⟩
  have hbij : BijOn g (fromSorted U) (fromSorted V) := by
    refine ⟨fun p hp => hf.mapsTo hp, fun p hp q hq h =>
      Prod.ext (hf.injOn hp hq (congrArg Prod.fst h)) (funext fun i => i.elim0), ?_⟩
    intro q hq
    obtain ⟨b, hb, he⟩ := hf.surjOn hq
    exact ⟨(b, q.2), hb, Prod.ext he rfl⟩
  have hU : SortedDefinableOver M₀ S.carrier U := (mixedPred_graph_domain hgraph).to_set
  have hV : SortedDefinableOver M₀ S.carrier V :=
    (show MixedPred (J := L) (P := P) S (fun v t => (v, t) ∈ fromSorted V) from
      hbij.image_eq ▸ mixedPred_image hgraph).to_set
  let e := EssentialBijection.ofInjOn mem_fromSorted_iff mem_fromSorted_iff
    hU hV hbij.injOn hbij.image_eq hgraph
  have hNd : SortedDefinableOver M₀ S.carrier {x : SortedAssignment (CanonicalSort O)
      (MixedVariables n (Fin 0)) | x .vf ∈ N} := (hN.comap id Empty.elim).to_set
  have he : {x | ∃ h : x ∈ e.domain, (e.equiv ⟨x, h⟩).val ∈
        {y : SortedAssignment (CanonicalSort O) (MixedVariables n (Fin 0)) | y .vf ∈ N}} =
      {x | x .vf ∈ B ∧ f (x .vf) ∈ N} := by
    ext x
    exact ⟨fun ⟨h, hn⟩ => ⟨h, hn⟩, fun ⟨h, hn⟩ => ⟨h, hn⟩⟩
  obtain ⟨hdef, hsmall⟩ := e.vfDimLT_preimage I hNd hdim
  rw [he] at hdef hsmall
  exact ⟨(MixedPred.of_set hdef).comap id Fin.elim0, hsmall⟩

namespace ContractionPair

private abbrev Pairs (n m : ℕ) := (Fin n → K) × (Fin m → RV0 O)

private theorem mem_sharp_change (Q : ContractionPair (L := L) (P := P) S n m k) (v : Fin (n + k) → K)
    (t : Fin (m + 1) → RV0 O) :
    (v, t) ∈ fromSorted Q.sharp.carrier ↔
      (v ∘ Fin.castAdd k, Fin.init t) ∈ Q.carrier ∧
        (∀ i : Fin k, rv O (v (Fin.natAdd n i)) = Fin.init t (Fin.castLE Q.head.le i)) ∧
        t (Fin.last m) = Q.form (v ∘ Fin.castAdd k, Fin.init t) := by
  change ((v ∘ Fin.castAdd k, t) ∈ IntegrationTCVF.Section4.formGraph Q.form '' Q.carrier ∧
      rv O ∘ v ∘ Fin.natAdd n = t ∘ Q.graphFamily.select) ↔ _
  constructor
  · rintro ⟨⟨p, hp, he⟩, ht⟩
    have hp' : p = (v ∘ Fin.castAdd k, Fin.init t) := by
      have h := congrArg dropLast he
      rw [dropLast_formGraph] at h
      exact h
    subst p
    refine ⟨hp, fun i => congrFun ht i, ?_⟩
    have h := congrFun (congrArg Prod.snd he) (Fin.last m)
    simpa only [IntegrationTCVF.Section4.formGraph, Fin.snoc_last] using h.symm
  · rintro ⟨hp, hh, hform⟩
    refine ⟨⟨_, hp, Prod.ext rfl ?_⟩, funext hh⟩
    change Fin.snoc (Fin.init t) (Q.form (v ∘ Fin.castAdd k, Fin.init t)) = t
    rw [← hform, Fin.snoc_init_self]

private theorem eq_of_sharp_coords (Q : ContractionPair (L := L) (P := P) S n m k)
    {p q : Pairs (O := O) (n + k) (m + 1)} (hp : p ∈ fromSorted Q.sharp.carrier)
    (hq : q ∈ fromSorted Q.sharp.carrier) (hv : p.1 = q.1) (ht : Fin.init p.2 = Fin.init q.2) :
    p = q := by
  refine Prod.ext hv ?_
  have hpf := ((mem_sharp_change Q p.1 p.2).mp hp).2.2
  have hqf := ((mem_sharp_change Q q.1 q.2).mp hq).2.2
  rw [hv, ht, ← hqf] at hpf
  rw [← Fin.snoc_init_self p.2, ← Fin.snoc_init_self q.2, ht, hpf]

/-- Changing the base variables of a formed pair changes the measure on its lift by the
Jacobian of the base map. The original RV labels and the lifted VF head are preserved. -/
theorem sharp_isomorphic_of_change (I : MuVFInputs (J := L) (P := P) S) (U V : ContractionPair (L := L) (P := P) S n m k)
    {B A : Set (Fin n → K)} (f : (Fin n → K) → Fin n → K) (hf : BijOn f B A)
    (hgraph : MixedPred (J := L) (P := P) S (R := Empty) (fun (v : Fin n ⊕ Fin n → K) _ =>
      v ∘ Sum.inl ∈ B ∧ f (v ∘ Sum.inl) = v ∘ Sum.inr))
    (hV : ∀ p ∈ V.carrier, p.1 ∈ A)
    (hU : ∀ b t, (b, t) ∈ U.carrier ↔ b ∈ B ∧ (f b, t) ∈ V.carrier)
    {N : Set (Fin n → K)} (hN : MixedPred (J := L) (P := P) S (R := Empty) (fun v _ => v ∈ N))
    (hdim : VFDimLT (O := O) {x : SortedAssignment (CanonicalSort O) (MixedVariables n (Fin 0)) |
      x .vf ∈ N} n)
    (hjac : ∀ p ∈ U.carrier, p.1 ∉ N →
      ∃ J, HasVFJacobianAt f p.1 J ∧ U.form p = V.form (f p.1, p.2) * rv O J) :
    U.sharp.Isomorphic V.sharp := by
  let src (v : Fin (n + k) → K) := v ∘ Fin.castAdd k
  let tail (v : Fin (n + k) → K) := v ∘ Fin.natAdd n
  let F (p : Pairs (O := O) (n + k) (m + 1)) : Pairs (O := O) (n + k) (m + 1) :=
    (Fin.append (f (src p.1)) (tail p.1), Fin.snoc (Fin.init p.2) (V.form (f (src p.1), Fin.init p.2)))
  have hsrc p : src (F p).1 = f (src p.1) := funext (Fin.append_left _ _)
  have htail p : tail (F p).1 = tail p.1 := funext (Fin.append_right _ _)
  have htags p : Fin.init (F p).2 = Fin.init p.2 := Fin.init_snoc _ _
  have hto : MapsTo F (fromSorted U.sharp.carrier) (fromSorted V.sharp.carrier) := by
    intro p hp
    obtain ⟨hp', ht, _⟩ := (mem_sharp_change U p.1 p.2).mp hp
    refine (mem_sharp_change V (F p).1 (F p).2).mpr ⟨?_, ?_, ?_⟩
    · change (src (F p).1, Fin.init (F p).2) ∈ V.carrier
      rw [hsrc, htags]
      exact ((hU _ _).mp hp').2
    · intro i
      change rv O (tail (F p).1 i) = _
      have hi : rv O (tail p.1 i) = Fin.init p.2 (Fin.castLE U.head.le i) := ht i
      rw [htail, htags]
      exact hi
    · change (F p).2 (Fin.last m) = V.form (src (F p).1, Fin.init (F p).2)
      rw [hsrc, htags]
      exact Fin.snoc_last (α := fun _ => RV0 O) (V.form (f (src p.1), Fin.init p.2)) (Fin.init p.2)
  have hinj : InjOn F (fromSorted U.sharp.carrier) := by
    intro p hp q hq he
    apply eq_of_sharp_coords U hp hq
    · have he₁ := congrArg (fun z => src z.1) he
      have he₂ := congrArg (fun z => tail z.1) he
      rw [hsrc, hsrc] at he₁
      rw [htail, htail] at he₂
      have hb s (hs : s ∈ fromSorted U.sharp.carrier) : src s.1 ∈ B :=
        ((hU _ _).mp ((mem_sharp_change U s.1 s.2).mp hs).1).1
      have he₁' := hf.injOn (hb p hp) (hb q hq) he₁
      funext i
      exact Fin.addCases (congrFun he₁') (congrFun he₂) i
    · have ht := congrArg (fun z => Fin.init z.2) he
      simpa only [htags] using ht
  have himage : F '' fromSorted U.sharp.carrier = fromSorted V.sharp.carrier := by
    refine subset_antisymm (image_subset_iff.mpr hto) ?_
    intro q hq
    obtain ⟨hq', ht, _⟩ := (mem_sharp_change V q.1 q.2).mp hq
    obtain ⟨b, hb, he⟩ := hf.surjOn (hV _ hq')
    let p : Pairs (O := O) (n + k) (m + 1) :=
      (Fin.append b (tail q.1), Fin.snoc (Fin.init q.2) (U.form (b, Fin.init q.2)))
    have hs : src p.1 = b := funext (Fin.append_left _ _)
    have hr : tail p.1 = tail q.1 := funext (Fin.append_right _ _)
    have hv : Fin.init p.2 = Fin.init q.2 := Fin.init_snoc _ _
    have hp : p ∈ fromSorted U.sharp.carrier := by
      refine (mem_sharp_change U _ _).mpr ⟨?_, fun i => ?_, ?_⟩
      · rw [show p.1 ∘ Fin.castAdd k = b from hs, hv, hU, he]
        exact ⟨hb, hq'⟩
      · change rv O (tail p.1 i) = Fin.init p.2 (Fin.castLE U.head.le i)
        have hi : rv O (tail q.1 i) = Fin.init q.2 (Fin.castLE V.head.le i) := ht i
        rw [hr, hv]
        exact hi
      · rw [show p.1 ∘ Fin.castAdd k = b from hs, hv]
        exact Fin.snoc_last (α := fun _ => RV0 O) (U.form (b, Fin.init q.2)) (Fin.init q.2)
    refine ⟨p, hp, eq_of_sharp_coords V (hto hp) hq ?_ ?_⟩
    · funext i
      exact Fin.addCases (congrFun ((hsrc p).trans ((congrArg f hs).trans he)))
        (congrFun ((htail p).trans hr)) i
    · exact (htags p).trans hv
  have hF : MixedPred (J := L) (P := P) S (GraphOn (fromSorted U.sharp.carrier) F) := by
    let N₀ := n + k
    have h₁ := (MixedPred.of_set U.sharp.definable).comap
      (Sum.inl : Fin N₀ → Fin N₀ ⊕ Fin N₀) (Sum.inl : Fin (m + 1) → Fin (m + 1) ⊕ Fin (m + 1))
    have h₂ := (MixedPred.of_set V.sharp.definable).comap
      (Sum.inr : Fin N₀ → Fin N₀ ⊕ Fin N₀) (Sum.inr : Fin (m + 1) → Fin (m + 1) ⊕ Fin (m + 1))
    have h₃ := hgraph.comap (Sum.map (Fin.castAdd k) (Fin.castAdd k)) (Empty.elim :
      Empty → Fin (m + 1) ⊕ Fin (m + 1))
    have h₄ : MixedPred (J := L) (P := P) S (I := Fin N₀ ⊕ Fin N₀) (R := Fin (m + 1) ⊕ Fin (m + 1))
        (fun v _ => ∀ i : Fin k, v (.inl (Fin.natAdd n i)) = v (.inr (Fin.natAdd n i))) :=
      MixedPred.iInter fun _ => MixedPred.eq_vf _ _
    have h₅ : MixedPred (J := L) (P := P) S (I := Fin N₀ ⊕ Fin N₀) (R := Fin (m + 1) ⊕ Fin (m + 1))
        (fun _ t => ∀ i : Fin m, t (.inl (Fin.castSucc i)) = t (.inr (Fin.castSucc i))) :=
      MixedPred.iInter fun _ => MixedPred.eq_rv _ _
    refine (h₁.and (h₂.and (h₃.and (h₄.and h₅)))).congr fun v t => ?_
    let p : Pairs (O := O) N₀ (m + 1) := (v ∘ Sum.inl, t ∘ Sum.inl)
    let q : Pairs (O := O) N₀ (m + 1) := (v ∘ Sum.inr, t ∘ Sum.inr)
    change (p ∈ fromSorted U.sharp.carrier ∧ q ∈ fromSorted V.sharp.carrier ∧
      (src p.1 ∈ B ∧ f (src p.1) = src q.1) ∧
      (∀ i, tail p.1 i = tail q.1 i) ∧ (∀ i, Fin.init p.2 i = Fin.init q.2 i)) ↔
      p ∈ fromSorted U.sharp.carrier ∧ F p = q
    constructor
    · rintro ⟨hp, hq, ⟨_, he⟩, hr, ht⟩
      refine ⟨hp, eq_of_sharp_coords V (hto hp) hq ?_ ((htags p).trans (funext ht))⟩
      funext i
      exact Fin.addCases (congrFun ((hsrc p).trans he))
        (fun j => (congrFun (htail p) j).trans (hr j)) i
    · rintro ⟨hp, he⟩
      refine ⟨hp, he ▸ hto hp, ⟨?_, ?_⟩, ?_, ?_⟩
      · exact ((hU _ _).mp ((mem_sharp_change U p.1 p.2).mp hp).1).1
      · exact (hsrc p).symm.trans (congrArg (fun z => src z.1) he)
      · exact congrFun ((htail p).symm.trans (congrArg (fun z => tail z.1) he))
      · exact congrFun ((htags p).symm.trans (congrArg (fun z => Fin.init z.2) he))
  let e := EssentialBijection.ofInjOn mem_fromSorted_iff mem_fromSorted_iff
    U.sharp.definable V.sharp.definable hinj himage hF
  have hpres : DiamondJacobianOn (L := L) (P := P) (S := S) (A := U.sharp.carrier) (f := F) (rv O)
      (MuVFObject.formExt U.sharp) (MuVFObject.formExt V.sharp) := by
    refine ⟨{x | src (x .vf) ∈ N}, (hN.comap (Fin.castAdd k) Empty.elim).to_set,
      vfDimLT_extendedHead hdim _ _, ?_⟩
    intro x hx hnx J hJ
    let p := (x .vf, x .rv)
    have hp : p ∈ fromSorted U.sharp.carrier := (mem_fromSorted_iff x).mp hx
    have hq := hto hp
    obtain ⟨hc, _, hw⟩ := (mem_sharp_change U p.1 p.2).mp hp
    obtain ⟨J₀, hJ₀, hweight⟩ := hjac _ hc hnx
    have hJ₀' : HasVFJacobianAt (fun a => (F (a, p.2)).1) p.1 J₀ :=
      hasVFJacobianAt_extendedHead hJ₀
    change MuVFObject.formExt U.sharp (p.1, p.2) =
      MuVFObject.formExt V.sharp ((F p).1, (F p).2) * rv O J
    rw [hasVFJacobianAt_unique hJ hJ₀', MuVFObject.formExt_of_mem U.sharp hp,
      MuVFObject.formExt_of_mem V.sharp hq]
    change p.2 (Fin.last m) = (F p).2 (Fin.last m) * rv O J₀
    rw [hw, show (F p).2 (Fin.last m) = V.form (f (src p.1), Fin.init p.2) from
      Fin.snoc_last (α := fun _ => RV0 O) (V.form (f (src p.1), Fin.init p.2)) (Fin.init p.2)]
    exact hweight
  obtain ⟨N', hd', hk', hf'⟩ :=
    diamond_regular_jacobian (L := L) (P := P) I (rv O) U.sharp.definable V.sharp.definable hinj himage hF hpres
  refine ⟨⟨e, N', hd', hk', fun x hx => ?_⟩⟩
  obtain ⟨J, hJ, _, hw⟩ := hf' x hx
  refine ⟨J, hJ, ?_⟩
  rw [MuVFObject.formExt_eq U.sharp x.val x.property] at hw
  let q := F (x.val .vf, x.val .rv)
  have hq : (q.1, q.2) ∈ fromSorted V.sharp.carrier :=
    hto ((mem_fromSorted_iff x.val).mp x.property)
  change U.sharp.form ⟨x.val, x.property⟩ =
    MuVFObject.formExt V.sharp (q.1, q.2) * rv O J at hw
  rw [MuVFObject.formExt_of_mem V.sharp hq] at hw
  exact hw

end ContractionPair

theorem isRVSet_weightAt {B : Set (Fin n → K)} {w : (Fin n → K) → RV0 O}
    (hg : MixedPred (J := L) (P := P) S (fun v (t : Fin 1 → RV0 O) => v ∈ B ∧ w v = t 0))
    {b : Fin n → K} (hb : b ∈ B) :
    isRVSet M₀ (baseAt (L := L) (P := P) S b) {t : Fin 1 → RV0 O | t 0 = w b} := by
  let p := fieldTupleAssignment (X := CanonicalSort O) b
  let ρ : ∀ s, VRVars (Fin n) (Fin 1) s →
      SumVariables (MixedVariables n Empty) (RVVariables (Fin 1)) s
    | .vf => Sum.inl
    | .rv => Sum.inr
  have h := definable_scheme_at_fiber p _ (SortedDefinableOver.pullback_relabel hg ρ)
  change isRVSet M₀ (baseAt (L := L) (P := P) S b) {t : Fin 1 → RV0 O | b ∈ B ∧ w b = t 0} at h
  have he : {t : Fin 1 → RV0 O | b ∈ B ∧ w b = t 0} = {t : Fin 1 → RV0 O | t 0 = w b} :=
    Set.ext fun _ => ⟨fun e => e.2.symm, fun e => ⟨hb, e.symm⟩⟩
  exact he ▸ h

/-- A definable nonzero RV constant is the volume form of a point. -/
@[expose] def weightPoint (w : RV0 O) (h0 : w ≠ 0)
    (hw : isRVSet M₀ S {t : Fin 1 → RV0 O | t 0 = w}) : MuRVObject M₀ S 0 where
  toRVObject := pointRVObject
  form _ := w
  form_ne_zero _ := h0
  form_graph := by
    have h := isRVSet_precomp (Sum.inr : Fin 1 → Fin 0 ⊕ Fin 1) hw
    unfold isRVSet at h
    have he : rvGraph (X := CanonicalSort O)
        (fun _ : (univ : Set (Fin 0 → RV0 O)) => fun _ : Fin 1 => (w : CanonicalSort O .rv)) =
        {a | a .rv (.inr 0) = w} := by
      apply Set.ext
      intro a
      change (∃ x : (univ : Set (Fin 0 → RV0 O)), x.val = a .rv ∘ Sum.inl ∧
        (fun _ : Fin 1 => w) = a .rv ∘ Sum.inr) ↔ a .rv (.inr 0) = w
      constructor
      · rintro ⟨_, _, h⟩
        exact (congrFun h 0).symm
      · intro h
        refine ⟨⟨a .rv ∘ Sum.inl, mem_univ _⟩, rfl, funext fun j => ?_⟩
        rw [Fin.fin_one_eq_zero j]
        exact h.symm
    exact he.symm ▸ h

namespace WeightPoint

private theorem prod_carrier {i : ℕ} (U : MuRVObject M₀ S i) (w : RV0 O) (h0 : w ≠ 0)
    (hw : isRVSet M₀ S {t : Fin 1 → RV0 O | t 0 = w}) :
    (U.prod (weightPoint w h0 hw)).carrier = U.carrier := by
  ext t
  change (t ∘ finSumFinEquiv ∘ Sum.inl ∈ U.carrier ∧
    t ∘ finSumFinEquiv ∘ Sum.inr ∈ (univ : Set (Fin 0 → RV0 O))) ↔ t ∈ U.carrier
  have ht : t ∘ finSumFinEquiv ∘ Sum.inl = t := by
    funext j
    exact congrArg t (Fin.ext rfl)
  rw [ht]
  exact ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩

/-- Multiplication of the forms by a definable constant is realized by a product with a point. -/
theorem prod_isomorphic {i : ℕ} (I : RVRegularityInputs (L := L) (P := P) S) (U V : MuRVObject M₀ S i)
    (e : U.toRVObject = V.toRVObject) (w : RV0 O) (h0 : w ≠ 0)
    (hw : isRVSet M₀ S {t : Fin 1 → RV0 O | t 0 = w})
    (hform : ∀ (x : U.carrier) (y : V.carrier), HEq x.val y.val → U.form x * w = V.form y) :
    (U.prod (weightPoint w h0 hw)).Isomorphic V := by
  cases U with
  | mk U formU nzU graphU =>
    cases V with
    | mk V formV nzV graphV =>
      change U = V at e
      subst V
      let U' : MuRVObject M₀ S i := ⟨U, formU, nzU, graphU⟩
      let V' : MuRVObject M₀ S i := ⟨U, formV, nzV, graphV⟩
      let W := weightPoint w h0 hw
      change (U'.prod W).Isomorphic V'
      have he : ∀ t, t ∈ (U'.prod W).carrier ↔ t ∈ V'.carrier := by
        intro t
        rw [show (U'.prod W).carrier = U'.carrier from prod_carrier U' w h0 hw]
        rfl
      refine MuRVObject.isomorphic_of_reindex I.laws I.sat (U'.prod W) V' (Equiv.refl _) he 1
        (fun x => ?_) (fun x => ?_)
      · let y : U'.carrier := RVObject.productLeft U'.toRVObject W.toRVObject x
        have hy : y.val = x.val := by
          funext j
          exact congrArg x.val (Fin.ext rfl)
        have he' : (⟨x.val ∘ Equiv.refl _, (he _).mp x.property⟩ : V'.carrier) = y :=
          Subtype.ext hy.symm
        change U.label ⟨x.val ∘ Equiv.refl _, (he _).mp x.property⟩ =
          combine (U.label y) (W.label (RVObject.productRight U'.toRVObject W.toRVObject x))
        calc
          _ = U.label y := congrArg U.label he'
          _ = _ := funext fun j => (combine_castAdd (U.label y) (W.label _) j).symm
      · let y : U'.carrier := RVObject.productLeft U'.toRVObject W.toRVObject x
        have hy : y.val = x.val := by
          funext j
          exact congrArg x.val (Fin.ext rfl)
        rw [residueRV_sign_one]
        change formU y * w = formV ⟨_, (he _).mp x.property⟩ * (1 : RV0 O)
        rw [mul_one (M := RV0 O)]
        exact hform y ⟨_, (he _).mp x.property⟩ (heq_of_eq hy)

/-- The class identity for multiplication of the forms by a definable constant. -/
theorem cls_eq_mul {i : ℕ} (I : RVRegularityInputs (L := L) (P := P) S) (U V : MuRVObject M₀ S i)
    (e : U.toRVObject = V.toRVObject) (w : RV0 O) (h0 : w ≠ 0)
    (hw : isRVSet M₀ S {t : Fin 1 → RV0 O | t 0 = w})
    (hform : ∀ (x : U.carrier) (y : V.carrier), HEq x.val y.val → U.form x * w = V.form y) :
    (muRV M₀ S).cls V = (muRV M₀ S).cls U * (muRV M₀ S).cls (weightPoint w h0 hw) := by
  rw [← cls_prod_rv I.laws I.sat]
  exact (GradedScissors.cls_eq_of_iso (C := muRV M₀ S)
    (prod_isomorphic I U V e w h0 hw hform)).symm

end WeightPoint

namespace IsDiamondChange

private theorem chain_target_proper {U V : MuVFObject M₀ S n} {f} (p : DiamondChain U V f) :
    MuVFObject.IsProperInvariantObject V := by
  induction p with
  | refl _ h => exact h
  | cons _ _ _ ih => exact ih

private theorem chain_geometry {F : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P F)
    {U V : MuVFObject M₀ S n} {f} (p : DiamondChain U V f) :
    MixedPred S (GraphOn (fromSorted U.carrier) f) ∧
    (∀ t u, ContinuousOn (fiberMap f t) (fiberDom (fromSorted U.carrier) f t u)) ∧
    IsProperCovariant (L := L) O P (fromSorted U.carrier) f := by
  induction p with
  | refl U hU =>
    let s := DiamondStep.refl U hU
    have he : s.map = id := rfl
    exact he ▸ ⟨s.graph, s.cont, s.covariant⟩
  | @cons U V W g hU s p ih =>
    have hW := chain_target_proper p
    let h : DiamondHom V W := ⟨g, p⟩
    obtain ⟨hi, himg, hgraph⟩ :=
      IntegrationTCVF.Section4.diamond_graph_comp s.injOn h.bijOn.injOn s.image
        h.bijOn.image_eq s.graph ih.1
    exact ⟨hgraph, IntegrationTCVF.Section4.diamond_fibers_comp I (MixedPred.of_set U.definable)
      hU.1 hW.1 s.image himg ih.1 hgraph h.bijOn.injOn hi s.cont ih.2.1 s.covariant ih.2.2⟩

theorem source_target_proper {A B : Set (Fin n → K)} {φ : DefFnBijection S B A}
    {σ : DefFnWeight S B} (hd : IsDiamondChange φ σ) :
    MuVFObject.IsProperInvariantObject σ.object ∧
      MuVFObject.IsProperInvariantObject φ.targetWeight.object := by
  obtain ⟨f, _⟩ := hd
  exact ⟨f.source_isProperInvariantObject, chain_target_proper f.chain⟩

theorem continuousOn {F : OrderedFieldTerms L} (I : CovarianceInputs (L := L) O P F)
    {A B : Set (Fin n → K)} {φ : DefFnBijection S B A}
    {σ : DefFnWeight S B} (hd : IsDiamondChange φ σ) :
    ContinuousOn φ.map B := by
  obtain ⟨f, hf⟩ := hd
  have hc := (chain_geometry I f.chain).2.1 Fin.elim0 Fin.elim0
  have hD : fiberDom (fromSorted σ.object.carrier) f.map Fin.elim0 Fin.elim0 = B :=
    Set.ext fun _ => ⟨fun h => h.1, fun h => ⟨h, funext fun j => Fin.elim0 j⟩⟩
  rw [hD] at hc
  exact hc.congr fun a ha => (hf a ha).symm

theorem continuousOn_inverse {F : OrderedFieldTerms L} (I : CovarianceInputs (L := L) O P F)
    (Idim : MuVFInputs S) {A B : Set (Fin n → K)} {φ : DefFnBijection S B A}
    {σ : DefFnWeight S B} (hd : IsDiamondChange φ σ) :
    ContinuousOn φ.inverse.map A := by
  have htarget := hd.source_target_proper.2
  obtain ⟨f, hf⟩ := hd
  let g := f.symm I Idim htarget
  have hc := (chain_geometry I g.chain).2.1 Fin.elim0 Fin.elim0
  have hD : fiberDom (fromSorted φ.targetWeight.object.carrier) g.map Fin.elim0 Fin.elim0 = A :=
    Set.ext fun _ => ⟨fun h => h.1, fun h => ⟨h, funext fun j => Fin.elim0 j⟩⟩
  rw [hD] at hc
  refine hc.congr fun a ha => ?_
  have he := (DiamondHom.symm_map I Idim htarget f).2 (a, Fin.elim0) ha
  have hb : (g.map (a, Fin.elim0)).1 ∈ B := g.bijOn.mapsTo ha
  have ht : (g.map (a, Fin.elim0)).2 = Fin.elim0 := funext fun j => Fin.elim0 j
  have hpair : ((g.map (a, Fin.elim0)).1, Fin.elim0) = g.map (a, Fin.elim0) :=
    Prod.ext rfl ht.symm
  have he' : φ.map (g.map (a, Fin.elim0)).1 = a :=
    (hf _ hb).symm.trans ((congrArg (fun x => (f.map x).1) hpair).trans (congrArg Prod.fst he))
  exact φ.bijOn.injOn (φ.inverse.bijOn.mapsTo ha) hb ((φ.inverse_right ha).trans he'.symm)

theorem representsVFJacobian {A B : Set (Fin n → K)} {φ : DefFnBijection S B A}
    {σ : DefFnWeight S B} (h : IsDiamondChange φ σ) (I : MuVFInputs S) :
    RepresentsVFJacobian φ σ := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨F, hF⟩ := f.exists_hom I
  obtain ⟨N, hN, hdim, hJ⟩ := F.generic
  let D := σ.object.carrier \ F.toEssential.domain
  let U := D ∪ N
  have hD := σ.object.definable.inter F.toEssential.domain_definable.compl
  have hU := hD.union hN
  have hUDim := I.union hD
    hN F.toEssential.domain_small hdim
  let e (a : Fin n → K) : SortedAssignment (CanonicalSort O) (MixedVariables n (Fin 0)) :=
    mixedPoint a Fin.elim0
  have he (x : SortedAssignment (CanonicalSort O) (MixedVariables n (Fin 0))) : e (x .vf) = x := by
    funext s i
    cases s with
    | vf => rfl
    | rv => exact i.elim0
  refine ⟨{a | e a ∈ U}, ?_, ?_, ?_⟩
  · refine ((MixedPred.of_set hU).comap id (Fin.elim0 : Fin 0 → Empty)).congr fun v t => ?_
    change mixedPoint v (t ∘ Fin.elim0) ∈ U ↔ e v ∈ U
    rw [show t ∘ Fin.elim0 = (Fin.elim0 : Fin 0 → RV0 O) from Subsingleton.elim _ _]
  · have hEq : {x : SortedAssignment (CanonicalSort O) (MixedVariables n (Fin 0)) |
        x .vf ∈ {a | e a ∈ U}} = U := Set.ext fun x => by
      change e (x .vf) ∈ U ↔ x ∈ U
      rw [he]
    exact hEq.symm ▸ hUDim
  · intro b hb hbU
    have hx : e b ∈ F.toEssential.domain := by
      by_contra hh
      exact hbU (Or.inl ⟨hb, hh⟩)
    obtain ⟨J, ⟨W, g, hW, hbW, hmap, D', hD', rfl⟩, hweight⟩ :=
      hJ ⟨e b, hx⟩ (fun hbN => hbU (Or.inr hbN))
    refine ⟨D'.det, ⟨D', fun i j => ?_, rfl⟩, ?_⟩
    · refine hasOrderDerivativeAt_partial_congr hW hbW (fun a ha => ?_) (hD' i j)
      obtain ⟨hdom, _, hg⟩ := hmap a ha
      have haB : a ∈ B := F.toEssential.domain_subset hdom
      rw [← hg]
      exact (congrArg Prod.fst (hF _ hdom)).trans (hf a haB)
    · change σ.val b = 1 * rv O D'.det at hweight
      exact hweight.trans (one_mul (M := RV0 O) _)

end IsDiamondChange

namespace WeightPoint

/-- A degree-zero weight is doubly bounded, since it has no structural labels. -/
@[expose] def db (w : RV0 O) (h₀ : w ≠ 0)
    (hw : isRVSet M₀ S {t : Fin 1 → RV0 O | t 0 = w}) : (muRVdb M₀ S).Obj 0 :=
  ⟨weightPoint w h₀ hw, ⟨0, fun _ i => i.elim0⟩⟩

theorem mem_graphFiber (Q : ContractionPair S n m k) (a : Fin n → K)
    (t : Fin (m + 1) → RV0 O) :
    t ∈ (Q.fiberLe a).carrier ↔
      (a, Fin.init t) ∈ Q.carrier ∧ t (Fin.last m) = Q.form (a, Fin.init t) := by
  change (a, t) ∈ formGraph Q.form '' Q.carrier ↔ _
  constructor
  · rintro ⟨⟨b, z⟩, hz, h⟩
    obtain ⟨rfl, rfl⟩ : b = a ∧ Fin.snoc z (Q.form (b, z)) = t :=
      ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    exact ⟨by simpa only [Fin.init_snoc] using hz, by simp⟩
  · rintro ⟨ht, hform⟩
    refine ⟨_, ht, Prod.ext rfl ?_⟩
    change Fin.snoc (Fin.init t) (Q.form (a, Fin.init t)) = t
    rw [← hform]
    exact Fin.snoc_init_self t

/-- Pulling back a fiber and multiplying its form by a constant realizes multiplication
by the class of a degree-zero point. -/
theorem cls_fiberComponent_db {a b : Fin n → K}
    (hbase : ∀ s, (baseAt S a).carrier s ⊆ (baseAt S b).carrier s)
    (I : RVRegularityInputs (baseAt S b)) (U V : ContractionPair S n m k)
    (hU : IsProperInvariantPair (L := L) (P := P) U.carrier U.form)
    (hV : IsProperInvariantPair (L := L) (P := P) V.carrier V.form)
    (w : RV0 O) (h₀ : w ≠ 0)
    (hw : isRVSet M₀ (baseAt S b) {t : Fin 1 → RV0 O | t 0 = w})
    (hcar : ∀ t, (b, t) ∈ V.carrier ↔ (a, t) ∈ U.carrier)
    (hform : ∀ t, (a, t) ∈ U.carrier → V.form (b, t) = U.form (a, t) * w)
    (i : ℕ) :
    (muRVdb M₀ (baseAt S b)).cls ⟨V.fiberComponent b i, V.proper_fiberComponent_doublyBounded b hV i⟩ =
       (muRVdb M₀ (baseAt S b)).cls
         ⟨baseChangeObj hbase (U.fiberComponent a i), U.proper_fiberComponent_doublyBounded a hU i⟩ *
       (muRVdb M₀ (baseAt S b)).cls (db w h₀ hw) := by
  let C := muRVdb M₀ (baseAt S b)
  let X : C.Obj i := ⟨baseChangeObj hbase (U.fiberComponent a i),
    U.proper_fiberComponent_doublyBounded a hU i⟩
  let Y : C.Obj i := ⟨V.fiberComponent b i, V.proper_fiberComponent_doublyBounded b hV i⟩
  let W := db w h₀ hw
  let Q := muRVdbPlusProducts I.laws I.sat
  change C.cls Y = C.cls X * C.cls W
  rw [← GradedScissors.cls_eq_mul (Q.isProduct X W)]
  symm
  apply GradedScissors.cls_eq_of_iso (C := C)
  change (X.1.prod W.1).Isomorphic Y.1
  have hX : (X.1.prod W.1).carrier = X.1.carrier := prod_carrier X.1 w h₀ hw
  let f (t : Fin (m + 1) → RV0 O) := Fin.snoc (Fin.init t) (V.form (b, Fin.init t))
  let g (t : Fin (m + 1) → RV0 O) := Fin.snoc (Fin.init t) (U.form (a, Fin.init t))
  have hfini (t : Fin (m + 1) → RV0 O) : Fin.init (f t) = Fin.init t := by
    unfold f
    exact Fin.init_snoc (α := fun _ => RV0 O) _ _
  have hgini (t : Fin (m + 1) → RV0 O) : Fin.init (g t) = Fin.init t := by
    unfold g
    exact Fin.init_snoc (α := fun _ => RV0 O) _ _
  have hlabel (t s : Fin (m + 1) → RV0 O) (e : Fin.init t = Fin.init s) :
      t ∘ Fin.castLE (Nat.le.step U.head.le) = s ∘ Fin.castLE (Nat.le.step V.head.le) :=
    funext fun j => congrFun e (Fin.castLE U.head.le j)
  have hmaps : MapsTo f (X.1.prod W.1).carrier Y.1.carrier := by
    intro t ht
    rw [hX] at ht
    change t ∈ (U.fiberLe a).degreeSet i at ht
    have h := (mem_graphFiber U a t).mp ht.1
    refine ⟨(mem_graphFiber V b (f t)).mpr ?_, ?_⟩
    · exact ⟨by simpa only [f, Fin.init_snoc] using (hcar _).mpr h.1, by simp [f]⟩
    · change (RVLeObject.support (f t ∘ Fin.castLE (Nat.le.step V.head.le))).card = i
      rw [← hlabel t (f t) (hfini t).symm]
      exact ht.2
  have hinv : MapsTo g Y.1.carrier (X.1.prod W.1).carrier := by
    intro t ht
    rw [hX]
    have h := (mem_graphFiber V b t).mp ht.1
    refine ⟨(mem_graphFiber U a (g t)).mpr ?_, ?_⟩
    · exact ⟨by simpa only [g, Fin.init_snoc] using (hcar _).mp h.1, by simp [g]⟩
    · change (RVLeObject.support (g t ∘ Fin.castLE (Nat.le.step U.head.le))).card = i
      rw [hlabel (g t) t (hgini t)]
      exact ht.2
  have hsX (t : (X.1.prod W.1).carrier) :
      t.val (Fin.last m) = U.form (a, Fin.init t.val) := by
    have ht := (show t.val ∈ X.1.carrier from hX ▸ t.property)
    exact ((mem_graphFiber U a t.val).mp ht.1).2
  let e : (X.1.prod W.1).carrier ≃ Y.1.carrier :=
    { toFun := fun t => ⟨f t.val, hmaps t.property⟩
      invFun := fun t => ⟨g t.val, hinv t.property⟩
      left_inv := fun t => Subtype.ext (by
        change g (f t.val) = t.val
        simp only [g, f, Fin.init_snoc, ← hsX t]
        exact Fin.snoc_init_self t.val)
      right_inv := fun t => Subtype.ext (by
        have he := ((mem_graphFiber V b t.val).mp t.property.1).2
        change f (g t.val) = t.val
        simp only [f, g, Fin.init_snoc, ← he]
        exact Fin.snoc_init_self t.val) }
  have hg : isRVSet M₀ (baseAt S b)
      {s : Fin (m + 1) ⊕ Fin (m + 1) → RV0 O |
        s ∘ Sum.inl ∈ (X.1.prod W.1).carrier ∧ s ∘ Sum.inr ∈ Y.1.carrier ∧
        ∀ j : Fin m, s (.inl j.castSucc) = s (.inr j.castSucc)} :=
    isRVSet_inter (isRVSet_precomp Sum.inl (X.1.prod W.1).definable)
      (isRVSet_inter (isRVSet_precomp Sum.inr Y.1.definable) (by
        have heq : {s : Fin (m + 1) ⊕ Fin (m + 1) → RV0 O |
            ∀ j : Fin m, s (.inl j.castSucc) = s (.inr j.castSucc)} =
            ⋂ j : Fin m, {s | s (.inl j.castSucc) = s (.inr j.castSucc)} :=
          Set.ext fun _ => by simp only [mem_iInter, mem_setOf_eq]
        change isRVSet M₀ (baseAt S b) {s : Fin (m + 1) ⊕ Fin (m + 1) → RV0 O |
          ∀ j : Fin m, s (Sum.inl j.castSucc) = s (Sum.inr j.castSucc)}
        rw [heq]
        exact isRVSet_iInter fun j => isRVSet_eq (Sum.inl j.castSucc) (Sum.inr j.castSucc)))
  refine rvHom_of_perm I.laws I.sat _ _ e ?_ 1 ?_ ?_
  · have heq : (rvGraph (X := CanonicalSort O) fun x : (X.1.prod W.1).carrier => (e x).val) =
        {s | s .rv ∘ Sum.inl ∈ (X.1.prod W.1).carrier ∧ s .rv ∘ Sum.inr ∈ Y.1.carrier ∧
          ∀ j : Fin m, s .rv (.inl j.castSucc) = s .rv (.inr j.castSucc)} := by
      apply Set.ext
      intro s
      change (∃ x : (X.1.prod W.1).carrier, x.val = s .rv ∘ Sum.inl ∧
        (e x).val = s .rv ∘ Sum.inr) ↔ _
      constructor
      · rintro ⟨x, hx, he⟩
        refine ⟨hx ▸ x.property, he ▸ (e x).property, fun j => ?_⟩
        change (s .rv ∘ Sum.inl) j.castSucc = (s .rv ∘ Sum.inr) j.castSucc
        rw [← congrFun hx j.castSucc, ← congrFun he j.castSucc]
        change x.val j.castSucc = (f x.val) j.castSucc
        unfold f
        exact (Fin.snoc_castSucc (α := fun _ => RV0 O) (V.form (b, Fin.init x.val)) (Fin.init x.val) j).symm
      · rintro ⟨hx, hy, hh⟩
        refine ⟨⟨_, hx⟩, rfl, ?_⟩
        have hinit : Fin.init (s .rv ∘ Sum.inl) = Fin.init (s .rv ∘ Sum.inr) := funext hh
        change f (s .rv ∘ Sum.inl) = s .rv ∘ Sum.inr
        have hv := ((mem_graphFiber V b _).mp hy.1).2
        unfold f
        rw [hinit]
        exact (congrArg (Fin.snoc (α := fun _ => RV0 O) _) hv.symm).trans (Fin.snoc_init_self _)
    rw [heq]
    exact hg
  · intro t
    let x := RVObject.productLeft X.1.toRVObject W.1.toRVObject t
    have hx : x.val = t.val := funext fun j => congrArg t.val (Fin.ext rfl)
    have hl := hlabel x.val (e t).val ((congrArg Fin.init hx).trans (hfini t.val).symm)
    have hc (p q : Fin k → RV0 O) (hp : (RVLeObject.support p).card = i)
        (hq : (RVLeObject.support q).card = i) (h : p = q) :
        q ∘ (RVLeObject.support q).orderEmbOfFin hq =
          p ∘ (RVLeObject.support p).orderEmbOfFin hp := by subst q; rfl
    have hlabels : Y.1.label (e t) = X.1.label x := by
      exact hc _ _ x.property.2 (e t).property.2 hl
    rw [hlabels]
    exact funext fun j => (combine_castAdd (X.1.label x) (W.1.label _) j).symm
  · intro t
    rw [residueRV_sign_one, mul_one (M := RV0 O)]
    let x := RVObject.productLeft X.1.toRVObject W.1.toRVObject t
    have hx : x.val = t.val := funext fun j => congrArg t.val (Fin.ext rfl)
    change x.val (Fin.last m) * w = (f t.val) (Fin.last m)
    have ht : t.val ∈ X.1.carrier := hX ▸ t.property
    rw [hx, hsX t, show (f t.val) (Fin.last m) = V.form (b, Fin.init t.val) from Fin.snoc_last _ _]
    exact (hform _ ((mem_graphFiber U a _).mp ht.1).1).symm

end WeightPoint

section ProperPullback

variable {F : OrderedFieldTerms L} (I : CovarianceInputs (L := L) O P F)
local notation "Pt[" n ", " m "]" => (Fin n → K) × (Fin m → RV0 O)

include I in
/-- The form and carrier of a proper pair are constant along balls of one common radius. -/
theorem IsProperInvariantPair.exists_form_radius
    {C : Set Pt[n, m]} {w : Pt[n, m] → RV0 O}
    (h : IsProperInvariantPair (L := L) (P := P) C w) :
    ∃ γ : O.ValueGroup, γ ≠ 0 ∧ ∀ x ∈ C, ∀ b ∈ openPolydisc O x.1 γ,
      (b, x.2) ∈ C ∧ w (b, x.2) = w x := by
  obtain ⟨γ, hγ, hu⟩ := h.2.exists_uniform I
  refine ⟨γ, hγ, fun ⟨a, t⟩ ha b hb => ?_⟩
  let u : Fin 1 → RV0 O := fun _ => w (a, t)
  have hx : a ∈ fiberDom C (formValue w) t u := ⟨ha, rfl⟩
  obtain ⟨_, _, _, hD, _⟩ := hu t u ⟨a, hx⟩
  have hy := (isInvariant_const_iff hγ).mp hD a hx hb
  exact ⟨hy.1, congrFun hy.2 0⟩

include I in
theorem DefFnWeight.exists_form_radius {B : Set (Fin n → K)} (σ : DefFnWeight S B)
    (h : MuVFObject.IsProperInvariantObject σ.object) :
    ∃ γ : O.ValueGroup, γ ≠ 0 ∧ ∀ a ∈ B, ∀ b ∈ openPolydisc O a γ,
      b ∈ B ∧ σ.val b = σ.val a := by
  obtain ⟨γ, hγ, h⟩ := IsProperInvariantPair.exists_form_radius I h
  refine ⟨γ, hγ, fun a ha b hb => ?_⟩
  have h' := h (a, Fin.elim0) ha b hb
  exact ⟨h'.1, (MuVFObject.formExt_of_mem σ.object h'.1).symm.trans
    (h'.2.trans (MuVFObject.formExt_of_mem σ.object ha))⟩

theorem DefFnWeight.bounded_of_proper {B : Set (Fin n → K)} (σ : DefFnWeight S B)
    (hp : MuVFObject.IsProperInvariantObject σ.object) : IsBoundedVF O B := by
  obtain ⟨γ, hγ, hb⟩ := (isBoundedVF_iff _).mp hp.1.bounded
  exact (isBoundedVF_iff _).mpr ⟨γ, hγ, fun a ha i => hb a ⟨(a, Fin.elim0), ha, rfl⟩ i⟩

include I in
theorem DefFnBijection.exists_radius {A B : Set (Fin n → K)} (φ : DefFnBijection S B A)
    (σ : DefFnWeight S B) (hp : MuVFObject.IsProperInvariantObject σ.object)
    (hc : ContinuousOn φ.map B) {γ : O.ValueGroup} (hγ : γ ≠ 0) :
    ∃ δ : O.ValueGroup, δ ≠ 0 ∧ ∀ a ∈ B, ∀ b ∈ openPolydisc O a δ,
      φ.map b ∈ openPolydisc O (φ.map a) γ := by
  classical
  letI : OrderTopology K := ⟨rfl⟩
  let C := fromSorted σ.object.carrier
  have hC : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ C) :=
    MixedPred.of_set σ.object.definable
  let f (x : Pt[n, 0]) : Pt[n, 0] := (φ.map x.1, Fin.elim0)
  have hf : MixedPred S (GraphOn C f) :=
    (φ.graph.comap id (Empty.elim : Empty → Fin 0 ⊕ Fin 0)).congr fun v t => by
      change (v ∘ Sum.inl ∈ B ∧ φ.map (v ∘ Sum.inl) = v ∘ Sum.inr) ↔
        v ∘ Sum.inl ∈ B ∧ f (v ∘ Sum.inl, t ∘ Sum.inl) = (v ∘ Sum.inr, t ∘ Sum.inr)
      exact and_congr_right fun _ => ⟨fun h => Prod.ext h (Subsingleton.elim _ _), congrArg Prod.fst⟩
  obtain ⟨g, hg, _, hgdef⟩ := gammaDiamond_total_map I.section2.terms hf
  obtain ⟨ε, hε, hi⟩ := hp.1.radius
  obtain ⟨c, hc₀, hcv⟩ := I.section2.nontrivial
  have hcov (j : Fin n) : ∃ δ : O.ValueGroup, δ ≠ 0 ∧ ∀ a ∈ B,
      ∀ b ∈ openPolydisc O a δ, b ∈ B ∧ SameClass O γ (φ.map a j) (φ.map b j) := by
    letI : NeZero n := ⟨Nat.ne_of_gt j.pos⟩
    have hj : MixedPred (O := O) (J := L) (P := P) (topSubstructure (L := L) (O := O)
        (hO := hO.out) (power := P)) (I := Fin n ⊕ Unit) (R := Fin 0)
        (fun v t => v (Sum.inr ()) = (g (v ∘ Sum.inl, t)).1 j) := by
      let ρ : Fin n ⊕ Fin n → (Fin n ⊕ Unit) ⊕ Fin n := Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr
      have h := ((hgdef.comap ρ (Sum.elim id Fin.elim0)).and
        (MixedPred.eq_vf (Sum.inl (Sum.inr ())) (Sum.inr j))).exists_vf
      refine h.congr fun v t => ?_
      change (∃ y : Fin n → K, (g (v ∘ Sum.inl, _)) = (y, _) ∧ v (Sum.inr ()) = y j) ↔ _
      constructor
      · rintro ⟨y, he, hj⟩
        exact hj.trans (congrFun (congrArg Prod.fst he) j).symm
      · intro h
        exact ⟨(g (v ∘ Sum.inl, t)).1, Prod.ext rfl (Subsingleton.elim _ _), h⟩
    have hcont (t : Fin 0 → RV0 O) : ContinuousOn (fun a => (g (a, t)).1 j) (vfFiber C t) :=
      ((continuous_apply j).comp_continuousOn hc).congr fun a ha =>
        congrFun (congrArg Prod.fst (hg ha)) j
    obtain ⟨δ, hδ, hd⟩ := exists_covariance_radius_of_continuousOn I (MixedPred.toTop hC)
      (fun t => (hi t).isClosed hO.out hc₀ hcv hε) (fun t => (hi t).isOpen hO.out hc₀ hcv hε)
      hp.1.bounded hp.1.doublyBounded (g := fun x => (g x).1 j) hj hcont hγ
    refine ⟨δ, hδ, fun a ha b hb => ?_⟩
    obtain ⟨hb, hd⟩ := hd Fin.elim0 a ha b hb
    have ha' : (g (a, Fin.elim0)).1 j = φ.map a j :=
      congrFun (congrArg Prod.fst (hg (show (a, Fin.elim0) ∈ C from ha))) j
    have hb' : (g (b, Fin.elim0)).1 j = φ.map b j :=
      congrFun (congrArg Prod.fst (hg (show (b, Fin.elim0) ∈ C from hb))) j
    exact ⟨hb, ha' ▸ hb' ▸ hd⟩
  choose δ hδ hcov using hcov
  let T := insert ε (Finset.univ.image δ)
  have ht : T.Nonempty := Finset.insert_nonempty _ _
  refine ⟨T.min' ht, ?_, fun a ha b hb => mem_openPolydisc.mpr fun j => ?_⟩
  · rcases Finset.mem_insert.mp (T.min'_mem ht) with he | he
    · exact he ▸ hε
    · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp he
      exact hj ▸ hδ j
  · have hm : T.min' ht ≤ δ j := T.min'_le _ (by simp [T])
    exact (sameClass_iff hγ).mp (hcov j a ha b (openPolydisc_mono a hm hb)).2.symm

include I in
private theorem ContractionPair.proper_of_form_radius (Q : ContractionPair S n m k)
    (hbounded : IsBoundedVF O (Prod.fst '' Q.carrier))
    (hdb : IsDoublyBoundedRV O (Prod.snd '' Q.carrier))
    (hr : ∃ γ : O.ValueGroup, γ ≠ 0 ∧ ∀ x ∈ Q.carrier, ∀ b ∈ openPolydisc O x.1 γ,
      (b, x.2) ∈ Q.carrier ∧ Q.form (b, x.2) = Q.form x) :
    IsProperInvariantPair (L := L) (P := P) Q.carrier Q.form := by
  obtain ⟨γ, hγ, hr⟩ := hr
  let f := formValue Q.form
  have hg : MixedPred S (GraphOn Q.carrier f) := by
    refine ((MixedPred.of_set Q.graph).comap Sum.inl
      (Fin.lastCases (Sum.inr (0 : Fin 1)) (Sum.inl ∘ id))).congr fun v t => ?_
    let z : Fin (m + 1) → RV0 O := Fin.snoc (t ∘ Sum.inl) (t (Sum.inr 0))
    have hz : t ∘ Fin.lastCases (Sum.inr (0 : Fin 1)) (Sum.inl ∘ id) = z := by
      funext j
      exact Fin.lastCases (by simp [z]) (fun j => by simp [z]) j
    change (v ∘ Sum.inl, t ∘ _) ∈ Q.graphFamily.carrier ↔
      (v ∘ Sum.inl, t ∘ Sum.inl) ∈ Q.carrier ∧ f (v ∘ Sum.inl, t ∘ Sum.inl) = (v ∘ Sum.inr, t ∘ Sum.inr)
    refine (show (v ∘ Sum.inl, _) ∈ Q.graphFamily.carrier ↔
      (v ∘ Sum.inl, z) ∈ Q.graphFamily.carrier from
        iff_of_eq (congrArg (fun t => (v ∘ Sum.inl, t) ∈ Q.graphFamily.carrier) hz)).trans ?_
    have hm := WeightPoint.mem_graphFiber Q (v ∘ Sum.inl) z
    change (v ∘ Sum.inl, z) ∈ Q.graphFamily.carrier ↔ _ at hm
    rw [hm]
    simp only [z, Fin.init_snoc, Fin.snoc_last]
    exact and_congr_right fun _ => ⟨fun h => Prod.ext (Subsingleton.elim _ _)
      (funext fun j => by rw [Fin.fin_one_eq_zero j]; exact h.symm), fun h =>
        (congrFun (congrArg Prod.snd h) 0).symm⟩
  obtain ⟨g, hfg, _, hgdef⟩ := gammaDiamond_total_map I.section2.terms hg
  have hprop : IsProperInvariant O Q.carrier := ⟨hbounded, hdb, γ, hγ, fun t =>
    (isInvariant_const_iff hγ).mpr fun a ha b hb => (hr (a, t) ha b hb).1⟩
  let w (x : Pt[n, m]) := (g x).2 0
  have he : ∀ x ∈ Q.carrier, w x = Q.form x := fun _ hx => congrFun (congrArg Prod.snd (hfg hx)) 0
  have hge : formValue w = g := by
    funext x
    exact Prod.ext (Subsingleton.elim _ _) (funext fun j => by rw [Fin.fin_one_eq_zero j]; rfl)
  apply properInvariantPair_congr_form (w := w) _ he
  refine ⟨hprop, ?_⟩
  rw [← hge] at hgdef
  have hC := MixedPred.toTop (MixedPred.of_set Q.definable)
  refine isProperCovariant_formValue I hC hgdef hprop (fun x hx => he x hx ▸ Q.nonzero x hx) ?_
  refine ⟨fun _ => γ, fun _ => 1, valueGraphDefinable_const hC hgdef _,
    valueGraphDefinable_const hC hgdef _, fun u _ =>
    ⟨hγ, one_ne_zero, fun _ _ _ _ _ j => j.elim0, ?_, ?_⟩⟩
  · refine (isInvariant_const_iff hγ).mpr ?_
    rintro a ⟨ha, hw⟩ b hb
    obtain ⟨hb, h⟩ := hr (a, leftPart u) ha b hb
    exact ⟨hb, funext fun j => by
      change w (b, leftPart u) = rightPart u j
      rw [he _ hb, h, ← he _ ha]
      exact congrFun hw j⟩
  · exact isInvariant_iff.mpr fun a b _ => by rw [Subsingleton.elim a b]

include I in
theorem DefFnBijection.proper_pullback_pair {A B : Set (Fin n → K)}
    (φ : DefFnBijection S B A) (σ : DefFnWeight S B)
    (hB : IsBoundedVF O B)
    (hσ : ∃ γ : O.ValueGroup, γ ≠ 0 ∧ ∀ a ∈ B, ∀ b ∈ openPolydisc O a γ,
      b ∈ B ∧ σ.val b = σ.val a)
    (hφ : ∀ γ : O.ValueGroup, γ ≠ 0 → ∃ δ : O.ValueGroup, δ ≠ 0 ∧ ∀ a ∈ B,
      ∀ b ∈ openPolydisc O a δ, φ.map b ∈ openPolydisc O (φ.map a) γ)
    (U V : ContractionPair S n m k)
    (hU : IsProperInvariantPair (L := L) (P := P) U.carrier U.form)
    (hcar : ∀ b t, (b, t) ∈ V.carrier ↔ b ∈ B ∧ (φ.map b, t) ∈ U.carrier)
    (hform : ∀ b t, b ∈ B → (φ.map b, t) ∈ U.carrier →
      V.form (b, t) = U.form (φ.map b, t) * σ.val b) :
    IsProperInvariantPair (L := L) (P := P) V.carrier V.form := by
  refine V.proper_of_form_radius I ?_ ?_ ?_
  · obtain ⟨γ, hγ, hb⟩ := (isBoundedVF_iff _).mp hB
    exact (isBoundedVF_iff _).mpr ⟨γ, hγ, by
      rintro b ⟨⟨_, t⟩, ht, rfl⟩ j
      exact hb _ ((hcar _ t).mp ht).1 j⟩
  · exact isDoublyBoundedRV_mono hU.1.doublyBounded (by
      rintro t ⟨⟨b, z⟩, ht, rfl⟩
      exact ⟨(φ.map b, z), ((hcar _ _).mp ht).2, rfl⟩)
  · obtain ⟨γ, hγ, hU⟩ := IsProperInvariantPair.exists_form_radius I hU
    obtain ⟨δ, hδ, hφ⟩ := hφ γ hγ
    obtain ⟨ε, hε, hσ⟩ := hσ
    refine ⟨min δ ε, (lt_min (zero_lt_iff.mpr hδ) (zero_lt_iff.mpr hε)).ne', ?_⟩
    rintro ⟨a, t⟩ ha b hb
    obtain ⟨haB, haU⟩ := (hcar a t).mp ha
    obtain ⟨hbB, hσb⟩ := hσ a haB b (openPolydisc_mono a (min_le_right _ _) hb)
    obtain ⟨hbU, hUb⟩ := hU (φ.map a, t) haU (φ.map b)
      (hφ a haB b (openPolydisc_mono a (min_le_left _ _) hb))
    exact ⟨(hcar b t).mpr ⟨hbB, hbU⟩, by rw [hform b t hbB hbU, hform a t haB haU, hUb, hσb]⟩

end ProperPullback

end IntegrationTCVF.Section5

end
