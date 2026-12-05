module

public import TCVFSection4.PaperForms
public import TCVFSection3.DegreeZeroCategories
public import TCVFSection3.ZeroPatterns
import all TCVFSection4.RelativelyUnaryChains
import all TCVFSection4.SimultaneousSpecial
import all TCVFSection4.CenterPreparation
import all Section4.RVTaggedEquivalence
import Section5.PaddedFieldLift

/-!
# Unmeasured factorization and prepared labels

Lemma 4.22 for definable bijections of `VF[k]`, and the induced morphism of `RV[≤1]` in
Lemma 4.31.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section4

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3 FirstOrder
  FirstOrder.Language Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

attribute [local instance] Preorder.topology

/-- **Definition 4.21 for `VF[k]`**: a definable bijection at one field arity fixes all field
coordinates except possibly one. Field-fixed bijections are included, also at arity zero. -/
@[expose]
def VFCat.Hom.IsRelativelyUnary {S : SortedSubstructure M₀} {k : ℕ}
    {A B : FieldObject M₀ S k} (f : VFCat.Hom M₀ S A B) : Prop :=
  ∃ h : A.vfArity = B.vfArity,
    (∃ i : Fin A.vfArity, ∀ (x : A.carrier) (j : Fin A.vfArity), j ≠ i →
      (f.toEquiv x).val .vf (Fin.cast h j) = x.val .vf j) ∨
    ∀ (x : A.carrier) (j : Fin A.vfArity),
      (f.toEquiv x).val .vf (Fin.cast h j) = x.val .vf j

/-- **Lemma 4.22 for `VF[k]`** uses composites of relatively unary definable bijections through
objects of `VF[k]`, with equality on the entire carrier. -/
inductive VFCat.Hom.UnaryChain {S : SortedSubstructure M₀} {k : ℕ} :
    {A B : FieldObject M₀ S k} → VFCat.Hom M₀ S A B → Prop
  | step {A B : FieldObject M₀ S k} (f : VFCat.Hom M₀ S A B)
      (hf : VFCat.Hom.IsRelativelyUnary f) : VFCat.Hom.UnaryChain f
  | comp {A B C : FieldObject M₀ S k} {f : VFCat.Hom M₀ S A B} {g : VFCat.Hom M₀ S B C} :
      VFCat.Hom.UnaryChain f → VFCat.Hom.UnaryChain g →
        VFCat.Hom.UnaryChain
          (⟨f.toEquiv.trans g.toEquiv,
            VFCat.definable_trans f.toEquiv g.toEquiv f.definable g.definable⟩ :
              VFCat.Hom M₀ S A C)

/-- **Definition 4.21** gives a common ambient field arity for the endpoints of any such
composite. -/
theorem VFCat.Hom.UnaryChain.vfArity_eq {S : SortedSubstructure M₀} {k : ℕ}
    {A B : FieldObject M₀ S k} {f : VFCat.Hom M₀ S A B}
    (hf : VFCat.Hom.UnaryChain f) : A.vfArity = B.vfArity := by
  induction hf with
  | step _ h => exact h.choose
  | comp _ _ ihf ihg => exact ihf.trans ihg

private def fieldObjectOn {S : SortedSubstructure M₀} {k n r : ℕ}
    (A : MixedCarrier (CanonicalSort O) n (Fin r))
    (hA : SortedDefinableOver M₀ S.carrier A) (hdim : vfDimension (mixedTuple '' A) ≤ k)
    (hfin : ∀ a, {t | (a, t) ∈ mixedTuple '' A}.Finite) : FieldObject M₀ S k :=
  ⟨n, r, A, hA, hdim, hfin⟩

private theorem dimension_le_of_graphIso {S : SortedSubstructure M₀} (I : VFDimensionInputs S)
    {k n m r s : ℕ} {A : MixedCarrier (CanonicalSort O) n (Fin r)}
    {B : MixedCarrier (CanonicalSort O) m (Fin s)} (f : MixedGraphIso M₀ S A B)
    (hA : SortedDefinableOver M₀ S.carrier A) (hB : SortedDefinableOver M₀ S.carrier B)
    (h : vfDimension (mixedTuple '' A) ≤ k) : vfDimension (mixedTuple '' B) ≤ k := by
  rw [← mixedVFDimensionInvariant_of_vfProjectionRank S I.recovery I.rank I.sat
    hA hB f.equivalent]
  exact h

private theorem vfGraphChain_to_unaryChain {S : SortedSubstructure M₀} (I : MuVFInputs S)
    (Pin : PreparationInputs S) {k n r s : ℕ} {A : MixedCarrier (CanonicalSort O) n (Fin r)}
    {B : MixedCarrier (CanonicalSort O) n (Fin s)} {f : MixedGraphIso M₀ S A B}
    (hf : VFGraphChain f) (hA : SortedDefinableOver M₀ S.carrier A)
    (hB : SortedDefinableOver M₀ S.carrier B) (dA : vfDimension (mixedTuple '' A) ≤ k)
    (dB : vfDimension (mixedTuple '' B) ≤ k)
    (finA : ∀ a, {t | (a, t) ∈ mixedTuple '' A}.Finite)
    (finB : ∀ b, {t | (b, t) ∈ mixedTuple '' B}.Finite) :
    VFCat.Hom.UnaryChain
      (⟨f.equiv, f.definable⟩ : VFCat.Hom M₀ S
        (fieldObjectOn A hA dA finA) (fieldObjectOn B hB dB finB)) := by
  induction hf with
  | step f hu =>
    refine .step _ ⟨rfl, ?_⟩
    exact hu.imp
      (fun ⟨i, hi⟩ => ⟨i, fun x j hj => hi x j (fun h => hj (Finset.mem_singleton.mp h))⟩)
      (fun h x j => h x j (Finset.notMem_empty j))
  | trans hf hg ihf ihg =>
    rename_i r s t A B C f g
    have hB' := f.target_definable hA
    have dB' := dimension_le_of_graphIso I.toVFDimensionInputs f hA hB' dA
    have finB' := finiteFibers_graphImage I Pin f finA
    exact .comp (ihf hA hB' dA dB' finA finB') (ihg hB' hB dB' dB finB' finB)

/-- **Lemma 4.22 for `VF[k]` at common field arity**: every definable bijection is a composite of
relatively unary definable bijections in `VF[k]`. The field arity can exceed `k`. -/
theorem lemma_4_22_vf_unmeasured {S : SortedSubstructure M₀} {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := K) F) (I : MuVFInputs S) (Pin : PreparationInputs S)
    {k : ℕ} {A B : FieldObject M₀ S k} (f : VFCat.Hom M₀ S A B)
    (h : A.vfArity = B.vfArity) : VFCat.Hom.UnaryChain f := by
  cases A with
  | mk n r A hA dA finA =>
    cases B with
    | mk m s B hB dB finB =>
      change n = m at h
      subst m
      cases f with
      | mk e he =>
        let f : MixedGraphIso M₀ S A B := ⟨e, he⟩
        exact vfGraphChain_to_unaryChain I Pin (mixedGraphIso_vfGraphChain hF I Pin f hA)
          hA hB dA dB finA finB

set_option quotPrecheck false in
local notation "PadVFCarrier[" O ", " n ", " r ", " p ", " A "]" =>
  Set.ofPred (fun x : SortedAssignment (CanonicalSort O) (MixedVariables n (Fin r)) =>
    mixedAssignment (x TCsort.vf ∘ p) (x TCsort.rv) ∈ A ∧
      ∀ i ∉ Set.range p, x TCsort.vf i = 0)

private def padVFGraphIso {S : SortedSubstructure M₀} {m n r : ℕ}
    {A : MixedCarrier (CanonicalSort O) m (Fin r)}
    (hA : SortedDefinableOver M₀ S.carrier A) (p : Fin m ↪ Fin n) :
    MixedGraphIso M₀ S A (PadVFCarrier[O, n, r, p, A]) := by
  classical
  let I := MixedVariables m (Fin r)
  let J := MixedVariables n (Fin r)
  let B := PadVFCarrier[O, n, r, p, A]
  let coords : ∀ s, I s → J s
    | .vf => p
    | .rv => id
  let project (x : SortedAssignment (CanonicalSort O) J) :
      SortedAssignment (CanonicalSort O) I := mixedAssignment (x .vf ∘ p) (x .rv)
  have project_eq (x : SortedAssignment (CanonicalSort O) J) :
      project x = fun s => x s ∘ coords s := by
    funext s
    cases s <;> rfl
  have hB : SortedDefinableOver M₀ S.carrier B := by
    convert (hA.pullback_relabel coords).inter (SortedDefinableOver.iInter
      (fun i : {i : Fin n // i ∉ Set.range p} =>
        field_eq_zero_definable O hO.out P S (V := J) i.val)) using 1
    ext x
    simp only [B, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Subtype.forall]
    change (project x ∈ A ∧ _) ↔ ((fun s => x s ∘ coords s) ∈ A ∧ _)
    rw [project_eq x]
    rfl
  let f (x : B) : A := ⟨project x.val, x.property.1⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      apply Subtype.ext
      funext s i
      have eq := congrArg Subtype.val h
      cases s with
      | vf =>
        by_cases hi : i ∈ Set.range p
        · obtain ⟨j, rfl⟩ := hi
          exact congrFun (congrFun eq .vf) j
        · exact (x.property.2 i hi).trans (y.property.2 i hi).symm
      | rv => exact congrFun (congrFun eq .rv) i
    · intro x
      let padded : SortedAssignment (CanonicalSort O) J :=
        mixedAssignment (Function.extend p (x.val .vf) (fun _ => 0)) (x.val .rv)
      have eq : project padded = x.val := by
        funext s i
        cases s with
        | vf =>
          change Function.extend p (x.val .vf) (fun _ => 0) (p i) = x.val .vf i
          exact p.injective.extend_apply _ _ i
        | rv => rfl
      have hpadded : padded ∈ B := by
        refine ⟨show project padded ∈ A from eq.symm ▸ x.property, ?_⟩
        intro i hi
        change Function.extend p (x.val .vf) (fun _ => 0) i = 0
        exact Function.extend_apply' _ _ _ hi
      exact ⟨⟨padded, hpadded⟩, Subtype.ext eq⟩
  let iso : MixedGraphIso M₀ S B A :=
    ⟨Equiv.ofBijective f hf, ((mixed_projection_graph coords).inter_left hB).congr fun x y =>
      ⟨fun ⟨he, ha⟩ => ⟨ha, (project_eq x).trans he⟩,
        fun ⟨ha, he⟩ => ⟨(project_eq x).symm.trans he, ha⟩⟩⟩
  exact iso.symm

private theorem padVFGraphIso_coords {S : SortedSubstructure M₀} {m n r : ℕ}
    {A : MixedCarrier (CanonicalSort O) m (Fin r)}
    (hA : SortedDefinableOver M₀ S.carrier A) (p : Fin m ↪ Fin n) (x : A) :
    let y := (padVFGraphIso hA p).equiv x
    y.val .vf ∘ p = x.val .vf ∧ ∀ i ∉ Set.range p, y.val .vf i = 0 := by
  dsimp only
  refine ⟨?_, ((padVFGraphIso hA p).equiv x).property.2⟩
  have h := (padVFGraphIso hA p).equiv.symm_apply_apply x
  exact congrArg (fun z : A => z.val .vf) h

private theorem padVFGraphIso_finiteFibers {S : SortedSubstructure M₀} {k n : ℕ}
    (A : FieldObject M₀ S k) (p : Fin A.vfArity ↪ Fin n) :
    ∀ b, {t | (b, t) ∈ mixedTuple '' PadVFCarrier[O, n, A.rvArity, p, A.carrier]}.Finite := by
  intro b
  refine (A.finiteFibers (b ∘ p)).subset ?_
  rintro t ⟨x, hx, he⟩
  have hproj : mixedAssignment (x .vf ∘ p) (x .rv) ∈ A.carrier := hx.1
  have ht : x .rv = t := congrArg Prod.snd he
  refine ⟨mixedAssignment (x .vf ∘ p) (x .rv), hproj, ?_⟩
  exact Prod.ext (congrArg (fun a => a ∘ p) (congrArg Prod.fst he)) ht

/-- **Lemma 4.22 for `VF[k]` in a common ambient presentation**: insert zero field coordinates
at both endpoints of a definable bijection. In the resulting coordinates the whole bijection
is a composite of relatively unary morphisms of `VF[k]`. -/
theorem lemma_4_22_vf_unmeasured_padded {S : SortedSubstructure M₀} {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := K) F) (I : MuVFInputs S) (Pin : PreparationInputs S)
    {k n : ℕ} {A B : FieldObject M₀ S k} (f : VFCat.Hom M₀ S A B)
    (i : Fin A.vfArity ↪ Fin n) (j : Fin B.vfArity ↪ Fin n) :
    ∃ (A' B' : FieldObject M₀ S k) (ha : A'.vfArity = n) (hb : B'.vfArity = n)
      (p : VFCat.Hom M₀ S A A') (q : VFCat.Hom M₀ S B B') (g : VFCat.Hom M₀ S A' B'),
      VFCat.Hom.UnaryChain g ∧ p.toEquiv.trans g.toEquiv = f.toEquiv.trans q.toEquiv ∧
      (∀ x : A.carrier, let a := (p.toEquiv x).val .vf ∘ Fin.cast ha.symm
        a ∘ i = x.val .vf ∧ ∀ l ∉ Set.range i, a l = 0) ∧
      (∀ y : B.carrier, let b := (q.toEquiv y).val .vf ∘ Fin.cast hb.symm
        b ∘ j = y.val .vf ∧ ∀ l ∉ Set.range j, b l = 0) := by
  let p := padVFGraphIso A.definable i
  let q := padVFGraphIso B.definable j
  have hA := p.target_definable A.definable
  have hB := q.target_definable B.definable
  let A' := fieldObjectOn _ hA
    (dimension_le_of_graphIso I.toVFDimensionInputs p A.definable hA A.dimension)
    (padVFGraphIso_finiteFibers A i)
  let B' := fieldObjectOn _ hB
    (dimension_le_of_graphIso I.toVFDimensionInputs q B.definable hB B.dimension)
    (padVFGraphIso_finiteFibers B j)
  let f' : MixedGraphIso M₀ S A.carrier B.carrier := ⟨f.toEquiv, f.definable⟩
  let g := p.symm.trans (f'.trans q)
  refine ⟨A', B', rfl, rfl, ⟨p.equiv, p.definable⟩, ⟨q.equiv, q.definable⟩,
    ⟨g.equiv, g.definable⟩,
    IntegrationTCVF.Section4.lemma_4_22_vf_unmeasured hF I Pin _ rfl, ?_,
    padVFGraphIso_coords A.definable i, padVFGraphIso_coords B.definable j⟩
  apply Equiv.ext
  intro x
  change q.equiv (f.toEquiv (p.equiv.symm (p.equiv x))) = q.equiv (f.toEquiv x)
  rw [Equiv.symm_apply_apply]

private theorem mixedPred_polydiscTuple_eq {S : SortedSubstructure M₀} {k r : ℕ} :
    MixedPred (O := O) (J := L) (P := P) S (I := Fin k) (R := Fin (k + r) ⊕ Fin r)
      (fun v t => polydiscTuple (v, t ∘ Sum.inr) = t ∘ Sum.inl) :=
  (IntegrationTCVF.Section4.mixedPred_regularize_graph.comap (Sum.elim id id)
    (Sum.elim Sum.inr Sum.inl)).congr fun v t => by
      change regularize O (v, t ∘ Sum.inr) = (v, t ∘ Sum.inl) ↔ _
      exact ⟨congrArg Prod.snd, fun h => Prod.ext rfl h⟩

private theorem isRVSet_polydiscTuple_image {S : SortedSubstructure M₀} {k r : ℕ}
    {D : Set ((Fin k → K) × (Fin r → RV0 O))}
    (hD : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ D)) :
    isRVSet M₀ S (polydiscTuple '' D) := by
  refine IntegrationTCVF.Section4.isRVSet_of_mixedPred
    (((hD.comap Sum.inr Sum.inr).and
      ((mixedPred_polydiscTuple_eq (k := k) (r := r)).comap Sum.inr id)).exists_mixed.congr
      fun _ t => ?_)
  rw [Set.mem_image, Prod.exists]
  rfl

private theorem definable_polydiscTuple_graph {S : SortedSubstructure M₀} {k l r q : ℕ}
    {D : Set ((Fin k → K) × (Fin r → RV0 O))}
    {D' : Set ((Fin l → K) × (Fin q → RV0 O))}
    {g : (Fin k → K) × (Fin r → RV0 O) → (Fin l → K) × (Fin q → RV0 O)}
    (hg : MixedPred (O := O) (J := L) (P := P) S (GraphOn D g))
    (φ : polydiscTuple '' D → polydiscTuple '' D')
    (hφ : ∀ x (hx : x ∈ D),
      (φ ⟨polydiscTuple x, x, hx, rfl⟩).val = polydiscTuple (g x)) :
    SortedDefinableOver M₀ S.carrier (rvGraph (fun x => (φ x).val)) := by
  let R := (Fin (k + r) ⊕ Fin (l + q)) ⊕ (Fin r ⊕ Fin q)
  have hA := (mixedPred_polydiscTuple_eq (S := S) (k := k) (r := r)).comap
    (Sum.inr ∘ Sum.inl : Fin k → Empty ⊕ (Fin k ⊕ Fin l))
    (Sum.elim (Sum.inl ∘ Sum.inl) (Sum.inr ∘ Sum.inl) : _ → R)
  have hB := (mixedPred_polydiscTuple_eq (S := S) (k := l) (r := q)).comap
    (Sum.inr ∘ Sum.inr : Fin l → Empty ⊕ (Fin k ⊕ Fin l))
    (Sum.elim (Sum.inl ∘ Sum.inr) (Sum.inr ∘ Sum.inr) : _ → R)
  refine IntegrationTCVF.Section4.isRVSet_of_mixedPred
    ((((hg.comap Sum.inr Sum.inr).and (hA.and hB)).exists_mixed.congr fun _ w => ?_) :
      MixedPred (O := O) (J := L) (P := P) S (I := Empty)
        (fun _ w => ∃ x : polydiscTuple '' D,
          x.val = w ∘ Sum.inl ∧ (φ x).val = w ∘ Sum.inr))
  change (∃ v : Fin k ⊕ Fin l → K, ∃ t : Fin r ⊕ Fin q → RV0 O,
    GraphOn D g v t ∧ polydiscTuple (v ∘ Sum.inl, t ∘ Sum.inl) = w ∘ Sum.inl ∧
      polydiscTuple (v ∘ Sum.inr, t ∘ Sum.inr) = w ∘ Sum.inr) ↔ _
  constructor
  · rintro ⟨v, t, ⟨hx, h₁⟩, h₂, h₃⟩
    exact ⟨⟨_, _, hx, rfl⟩, h₂, (hφ _ hx).trans (h₁ ▸ h₃)⟩
  · rintro ⟨⟨_, x, hx, rfl⟩, h₁, h₂⟩
    exact ⟨Sum.elim x.1 (g x).1, Sum.elim x.2 (g x).2, ⟨hx, rfl⟩,
      h₁, (hφ x hx).symm.trans h₂⟩

/-- With injective `rv`, a pseudo centripetal step sends a finite definable locus to field zero
after regularization. The retained RV coordinates distinguish the original points. -/
private theorem prepareTrivialZeroMismatch {S : SortedSubstructure M₀} {r : ℕ}
    (rvInj : Function.Injective (rv O)) (hz : (0 : K) ∈ S.carrier .vf)
    {A C : Set ((Fin 1 → K) × (Fin r → RV0 O))} (hCA : C ⊆ A) (hCfin : C.Finite)
    (hC : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ C))
    (hAfin : ∀ a : Fin 1 → K, {t | (a, t) ∈ A}.Finite) :
    ∃ (q : ℕ) (T : (Fin 1 → K) × (Fin r → RV0 O) → (Fin 1 → K) × (Fin q → RV0 O)),
      IsSpecialCovariant S .pseudo A T ∧
      (∀ a : Fin 1 → K, {t | (a, t) ∈ T '' A}.Finite) ∧
      ∀ x ∈ A, (T x).1 0 = 0 ↔ x.1 0 = 0 ∨ x ∈ C := by
  classical
  by_cases hEmpty : C = ∅
  · exact ⟨r, id, .id A trivial, by simpa only [image_id] using hAfin,
      fun x _ => by simp [hEmpty]⟩
  let rvEquiv := Equiv.ofBijective (rv O) ⟨rvInj, rv_surjective O⟩
  let lead := Fin.castAdd r (0 : Fin 1)
  let locus := polydiscRVMap O '' (regularize O '' C)
  let step : Centripetal O 0 (1 + r) :=
    ⟨0, lead, locus, fun x => rvEquiv.symm (x.2 lead), fun _ => 0, fun _ => 0, 0, 0, 0⟩
  have hlead (x : (Fin 1 → K) × (Fin r → RV0 O)) :
      (regularize O x).2 lead = rv O (x.1 0) := by simp [lead, regularize]
  have hfocus (x : (Fin 1 → K) × (Fin r → RV0 O)) :
      step.focus (regularize O x) = x.1 0 := by
    change rvEquiv.symm ((regularize O x).2 lead) = x.1 0
    rw [hlead]
    exact rvEquiv.symm_apply_apply (x.1 0)
  have hvalid : step.Valid .pseudo (regularize O '' A) := by
    refine ⟨?_, Set.image_mono (Set.image_mono hCA), fun _ _ => rfl, ?_, ?_, ?_,
      by simp [step], by simp [step], by simp [step], by simp [step], by simp [step]⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact hlead x
    · rintro _ ⟨x, hx, rfl⟩ _
      rw [hfocus]
      rfl
    · intro p hp
      simpa [step] using IntegrationTCVF.Section4.isInvariant_infty (O := O)
        {a : Fin 1 → K | (a, p.2) ∈ regularize O '' A ∧ rv O ∘ a = p.1}
    · intro p hp
      simpa [step] using IntegrationTCVF.Section4.isCovariant_infty (O := O) (fun _ : Unit => 0)
        {a : Fin 1 → K | (a, p.2) ∈ regularize O '' A ∧ rv O ∘ a = p.1}
        (fun _ (_ : Unit) => rvEquiv.symm (p.2 lead))
  have hlocus := IntegrationTCVF.Section4.simultaneous_locus_definable
    (IntegrationTCVF.Section4.mixedPred_image
      ((hC.comap Sum.inl Sum.inl).and IntegrationTCVF.Section4.mixedPred_regularize_graph))
  have hrad := IntegrationTCVF.Section4.mixedPred_centerStep_radius (n := 0) hlocus hz
  rw [map_zero] at hrad
  have hdef : CentripetalDefinable S step := by
    refine ⟨hlocus, ?_, hrad, hrad, ?_, hz⟩
    · refine (IntegrationTCVF.Section4.mixedPred_rv_eq (Sum.inr ()) lead).congr fun v t => ?_
      change t lead = rv O (v (Sum.inr ())) ↔ v (Sum.inr ()) = rvEquiv.symm (t lead)
      exact ⟨fun h => rvInj (h.symm.trans (rvEquiv.apply_symm_apply (t lead)).symm),
        fun h => (congrArg (rv O) h |>.trans (rvEquiv.apply_symm_apply (t lead))).symm⟩
    · exact S.closed .rvZero (fun i => i.elim0) (fun i => i.elim0)
  let T := step.lift ∘ regularize O
  have hloc (x : (Fin 1 → K) × (Fin r → RV0 O)) :
      step.InLocus (regularize O x) ↔ x ∈ C := by
    refine ⟨?_, fun hx => ⟨regularize O x, mem_image_of_mem _ hx, rfl⟩⟩
    rintro ⟨_, ⟨y, hy, rfl⟩, he⟩
    have h := IntegrationTCVF.Section4.unaryRegularize_label_iff.mp he
    have hxy : y = x := IntegrationTCVF.Section4.unaryProd_ext
      (rvInj (congrFun (congrArg Prod.fst h) 0))
      (congrArg (fun z : (Fin 1 → RV0 O) × (Fin r → RV0 O) => z.2) h)
    exact hxy ▸ hy
  have hval (x : (Fin 1 → K) × (Fin r → RV0 O)) :
      (T x).1 0 = if x ∈ C then 0 else x.1 0 := by
    have hfield : (regularize O x).1 step.coord = x.1 0 := rfl
    have hcollapsed : step.Collapsed (regularize O x) ↔ x ∈ C := by
      simp [Centripetal.Collapsed, Centripetal.collapseRadius, show step.aperture = 0 from rfl,
        IntegrationTCVF.Section4.sameClass_zero, hfocus, hloc, hfield]
    change (step.lift (regularize O x)).1 step.coord = _
    simp only [Centripetal.lift, Function.update_self, hcollapsed, hloc, hfocus, hfield,
      show step.liftPoint = 0 from rfl, sub_zero, mul_one]
    split_ifs <;> simp
  refine ⟨_, T, IntegrationTCVF.Section4.IsSpecialCovariant.comp
    (.regularize A trivial) (.centripetal _ step hvalid hdef trivial), ?_, fun x _ => ?_⟩
  · apply IntegrationTCVF.Section4.unaryFiniteTagFibers_image hAfin
    intro a
    refine ⟨insert (a 0) ((fun x => x.1 0) '' C), (hCfin.image _).insert _, ?_⟩
    intro x _ hxa
    by_cases hx : x ∈ C
    · exact mem_insert_of_mem _ (mem_image_of_mem _ hx)
    · exact mem_insert_iff.mpr (Or.inl (by simpa [hval, hx] using congrFun hxa 0))
  · by_cases hx : x ∈ C <;> simp [hval, hx]

private theorem unaryZeroMismatch {S : SortedSubstructure M₀} {r q : ℕ}
    (hz : (0 : K) ∈ S.carrier .vf) {A : Set ((Fin 1 → K) × (Fin r → RV0 O))}
    {B : Set ((Fin 1 → K) × (Fin q → RV0 O))}
    {f : (Fin 1 → K) × (Fin r → RV0 O) → (Fin 1 → K) × (Fin q → RV0 O)}
    (hf : MixedPred (O := O) (J := L) (P := P) S (GraphOn A f)) (hbij : BijOn f A B)
    (hBfin : ∀ b : Fin 1 → K, {t | (b, t) ∈ B}.Finite) :
    let C := {x ∈ A | x.1 0 ≠ 0 ∧ (f x).1 0 = 0}
    C ⊆ A ∧ C.Finite ∧ MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ C) := by
  dsimp only
  have hBzero : {x ∈ B | x.1 0 = 0}.Finite := by
    refine ((hBfin (fun _ => 0)).image (fun t => ((fun _ => 0), t))).subset ?_
    rintro x ⟨hx, h0⟩
    have he : ((fun _ => 0), x.2) = x :=
      IntegrationTCVF.Section4.unaryProd_ext h0.symm rfl
    exact ⟨x.2, he.symm ▸ hx, he⟩
  have hsub : {x ∈ A | x.1 0 ≠ 0 ∧ (f x).1 0 = 0} ⊆ A := fun _ hx => hx.1
  refine ⟨hsub, Set.Finite.of_injOn (t := {x ∈ B | x.1 0 = 0})
    (fun _ hx => ⟨hbij.mapsTo hx.1, hx.2.2⟩) (hbij.injOn.mono hsub) hBzero, ?_⟩
  have hsrc := IntegrationTCVF.Section4.simultaneous_zero_definable hz
    (R := Fin r ⊕ Fin q) (Sum.inl 0 : Fin 1 ⊕ Fin 1)
  have htgt := IntegrationTCVF.Section4.simultaneous_zero_definable hz
    (R := Fin r ⊕ Fin q) (Sum.inr 0 : Fin 1 ⊕ Fin 1)
  refine ((hf.and (hsrc.not.and htgt)).exists_mixed).congr fun v t => ?_
  change (∃ a b, GraphOn A f (Sum.elim v a) (Sum.elim t b) ∧ v 0 ≠ 0 ∧ a 0 = 0) ↔ _
  exact ⟨fun ⟨a, b, ⟨hx, he⟩, ha, hb⟩ => ⟨hx, ha, he ▸ hb⟩,
    fun ⟨hx, ha, hb⟩ => ⟨(f (v, t)).1, (f (v, t)).2, ⟨hx, rfl⟩, ha, hb⟩⟩

private theorem prepareUnaryFiniteLabels {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := K) F) {S : SortedSubstructure M₀}
    (Pin : PreparationInputs (L := L) (P := P) S) (charts : PositioningChartHypotheses S)
    {r q : ℕ} {A : Set ((Fin 1 → K) × (Fin r → RV0 O))}
    {B : Set ((Fin 1 → K) × (Fin q → RV0 O))}
    (hAfin : ∀ a : Fin 1 → K, {t | (a, t) ∈ A}.Finite)
    (hBfin : ∀ b : Fin 1 → K, {t | (b, t) ∈ B}.Finite)
    {f : (Fin 1 → K) × (Fin r → RV0 O) → (Fin 1 → K) × (Fin q → RV0 O)}
    (hinj : InjOn f A) (himg : f '' A = B)
    (hf : MixedPred (O := O) (J := L) (P := P) S (GraphOn A f)) :
    ∃ (ra rb : ℕ)
      (TA : (Fin 1 → K) × (Fin r → RV0 O) → (Fin 1 → K) × (Fin ra → RV0 O))
      (TB : (Fin 1 → K) × (Fin q → RV0 O) → (Fin 1 → K) × (Fin rb → RV0 O)),
      IsSpecialCovariant S .pseudo A TA ∧ IsSpecialCovariant S .pseudo B TB ∧
      rvHull O (TA '' A) = TA '' A ∧ rvHull O (TB '' B) = TB '' B ∧
      (∀ a : Fin 1 → K, {t | (a, t) ∈ TA '' A}.Finite) ∧
      (∀ b : Fin 1 → K, {t | (b, t) ∈ TB '' B}.Finite) ∧
      ∃ φ : polydiscTuple '' (TA '' A) ≃ polydiscTuple '' (TB '' B),
        (∀ x ∈ A, (TA x).1 0 = 0 ↔ (TB (f x)).1 0 = 0) ∧
        ∀ x (hx : x ∈ A),
          (φ ⟨polydiscTuple (TA x), TA x, mem_image_of_mem TA hx, rfl⟩).val =
            polydiscTuple (TB (f x)) := by
  have bij : BijOn f A B := himg ▸ hinj.bijOn_image
  by_cases small : ∃ e : K, e ≠ 0 ∧ O.valuation e < 1
  · obtain ⟨e, he, hv⟩ := small
    obtain ⟨ra, rb, TA, TB, hTA, hTB, hApb, hBpb, ψ, hψ⟩ :=
      IntegrationTCVF.Section4.lemma_4_31_labels Pin charts hinj himg hf
    have hzero := IntegrationTCVF.Section4.unaryMatchedZero he hv bij
      (IntegrationTCVF.Section4.IsSpecialCovariant.injOn hTA)
      (IntegrationTCVF.Section4.IsSpecialCovariant.injOn hTB) hApb hBpb (by
        intro x hx y hy
        let a : polydiscRVMap O '' (TA '' A) :=
          ⟨polydiscRVMap O (TA x), TA x, mem_image_of_mem TA hx, rfl⟩
        let b : polydiscRVMap O '' (TA '' A) :=
          ⟨polydiscRVMap O (TA y), TA y, mem_image_of_mem TA hy, rfl⟩
        change a.val = b.val ↔ _
        rw [← hψ x hx, ← hψ y hy]
        exact ⟨fun h => congrArg Subtype.val (congrArg ψ (Subtype.ext h : a = b)),
          fun h => congrArg Subtype.val (ψ.injective (Subtype.ext h))⟩)
    let flatten {n : ℕ} (D : Set ((Fin 1 → K) × (Fin n → RV0 O))) :
        polydiscRVMap O '' D ≃ polydiscTuple '' D :=
      ((Fin.appendEquiv 1 n).image (polydiscRVMap O '' D)).trans
        (Set.equivOfEq (Set.image_comp (Fin.appendEquiv 1 n) (polydiscRVMap O) D).symm)
    let flatA := flatten (TA '' A)
    let flatB := flatten (TB '' B)
    refine ⟨ra, rb, TA, TB, hTA, hTB, hApb, hBpb,
      IntegrationTCVF.Section4.unarySpecial_finiteTags hF Pin he hv hTA
        (IntegrationTCVF.Section4.mixedPred_graph_domain hf) hAfin,
      IntegrationTCVF.Section4.unarySpecial_finiteTags hF Pin he hv hTB
        (himg ▸ IntegrationTCVF.Section4.mixedPred_image hf) hBfin,
      flatA.symm.trans (ψ.trans flatB), hzero, fun x hx => ?_⟩
    let a : polydiscRVMap O '' (TA '' A) :=
      ⟨polydiscRVMap O (TA x), TA x, mem_image_of_mem TA hx, rfl⟩
    change (flatB (ψ (flatA.symm (flatA a)))).val = polydiscTuple (TB (f x))
    rw [Equiv.symm_apply_apply]
    exact congrArg (Fin.appendEquiv 1 rb) (hψ x hx)
  · have rvInj : Function.Injective (rv O) := by
      intro x y h
      by_cases hy : y = 0
      · subst y
        exact (rv_eq_zero_iff O).mp (h.trans (map_zero _))
      by_contra hxy
      have hl := (rv_eq_rv_iff_valuation O hy).mp h
      refine small ⟨(x - y) / y, div_ne_zero (sub_ne_zero.mpr hxy) hy, ?_⟩
      rw [map_div₀]
      exact (div_lt_one₀ (zero_lt_iff.mpr ((map_ne_zero _).mpr hy))).2 hl
    have inj {n : ℕ} : Function.Injective
        (polydiscRVMap O : (Fin 1 → K) × (Fin n → RV0 O) → _) := fun x y h =>
      Prod.ext (funext fun i => rvInj (congrFun (congrArg Prod.fst h) i))
        (congrArg (fun s : (Fin 1 → RV0 O) × (Fin n → RV0 O) => s.2) h)
    have fixed {n : ℕ} (D : Set ((Fin 1 → K) × (Fin n → RV0 O))) : rvHull O D = D := by
      refine subset_antisymm ?_ (subset_rvHull O _)
      rintro x ⟨y, hy, he⟩
      exact (inj he).symm ▸ hy
    have injTuple {n : ℕ} : Function.Injective
        (polydiscTuple (O := O) (k := 1) (r := n)) := fun x y h => by
      obtain ⟨h₁, h₂⟩ := (IntegrationTCVF.Section4.polydiscTuple_eq_iff y x).mp h
      exact inj (Prod.ext h₁ h₂)
    obtain ⟨m, hm⟩ := Pin.minusOne
    obtain ⟨Fv, hFv⟩ := Pin.fieldTerms
    obtain ⟨hz, -, -, -⟩ := IntegrationTCVF.Section4.simultaneous_constants Fv m hm hFv
      (S := S)
    let g := Function.invFunOn f A
    have hg : MixedPred (O := O) (J := L) (P := P) S (GraphOn B g) :=
      himg ▸ IntegrationTCVF.Section4.mixedPredInverseGraph hf hinj
    have gbij : BijOn g B A :=
      bij.invOn_invFunOn.symm.bijOn bij.surjOn.mapsTo_invFunOn bij.mapsTo
    obtain ⟨hCA, hCAfin, hCAdef⟩ := unaryZeroMismatch hz hf bij hBfin
    obtain ⟨hCB, hCBfin, hCBdef⟩ := unaryZeroMismatch hz hg gbij hAfin
    obtain ⟨ra, TA, hTA, hAfin', hA0⟩ := prepareTrivialZeroMismatch rvInj hz
      hCA hCAfin hCAdef hAfin
    obtain ⟨rb, TB, hTB, hBfin', hB0⟩ := prepareTrivialZeroMismatch rvInj hz
      hCB hCBfin hCBdef hBfin
    let prepA := (IntegrationTCVF.Section4.IsSpecialCovariant.injOn hTA).bijOn_image.equiv TA
    let prepB := (IntegrationTCVF.Section4.IsSpecialCovariant.injOn hTB).bijOn_image.equiv TB
    let labelA := Equiv.Set.image polydiscTuple (TA '' A) injTuple
    let labelB := Equiv.Set.image polydiscTuple (TB '' B) injTuple
    let φ := labelA.symm.trans (prepA.symm.trans ((bij.equiv f).trans (prepB.trans labelB)))
    refine ⟨ra, rb, TA, TB, hTA, hTB, fixed _, fixed _, hAfin', hBfin', φ, ?_, ?_⟩
    · intro x hx
      have hfx := bij.mapsTo hx
      rw [hA0 x hx, hB0 (f x) hfx]
      change (x.1 0 = 0 ∨ (x ∈ A ∧ x.1 0 ≠ 0 ∧ (f x).1 0 = 0)) ↔
        ((f x).1 0 = 0 ∨ (f x ∈ B ∧ (f x).1 0 ≠ 0 ∧ (g (f x)).1 0 = 0))
      rw [show g (f x) = x from hinj.leftInvOn_invFunOn hx]
      by_cases ha : x.1 0 = 0 <;> by_cases hb : (f x).1 0 = 0 <;> simp [ha, hb, hx, hfx]
    · intro x hx
      let a : A := ⟨x, hx⟩
      change (labelB (prepB (bij.equiv f (prepA.symm (labelA.symm (labelA (prepA a))))))).val =
        polydiscTuple (TB (f x))
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      rfl

private theorem taggedIsoOfZeroPreserving {S : SortedSubstructure M₀}
    {U V : RVLeObject M₀ S 1} (φ : U.carrier ≃ V.carrier)
    (hg : SortedDefinableOver M₀ S.carrier (rvGraph (fun x => (φ x).val)))
    (hz : ∀ x, U.label x 0 = 0 ↔ V.label (φ x) 0 = 0) :
    RVTaggedObject.Iso U.toTagged V.toTagged := by
  let Points (W : RVLeObject M₀ S 1) := Σ i : Fin 2, W.degreeSet i
  let forget (W : RVLeObject M₀ S 1) (x : Points W) : W.carrier :=
    ⟨x.2.val, x.2.property.1⟩
  have deg (W : RVLeObject M₀ S 1) (x : Points W) :
      (RVLeObject.support (W.label (forget W x))).card = (x.1 : ℕ) := x.2.property.2
  have inj (W : RVLeObject M₀ S 1) : Function.Injective (forget W) := by
    rintro ⟨i, x⟩ ⟨j, y⟩ h
    have hij : i = j := Fin.ext (calc
      (i : ℕ) = (RVLeObject.support (W.label (forget W ⟨i, x⟩))).card :=
        (deg W ⟨i, x⟩).symm
      _ = (RVLeObject.support (W.label (forget W ⟨j, y⟩))).card :=
        congrArg (fun z : W.carrier => (RVLeObject.support (W.label z)).card) h
      _ = (j : ℕ) := deg W ⟨j, y⟩)
    subst j
    exact congrArg (fun p : W.degreeSet i => (⟨i, p⟩ : Points W))
      (Subtype.ext (congrArg (fun z : W.carrier => z.val) h))
  let untag (W : RVLeObject M₀ S 1) : Points W ≃ W.carrier :=
    Equiv.ofBijective (forget W) ⟨inj W, fun x =>
      ⟨⟨⟨_, Nat.lt_succ_of_le (RVLeObject.card_support_le (W.label x))⟩,
        ⟨x.val, x.property, rfl⟩⟩, Subtype.ext rfl⟩⟩
  let e := (untag U).trans (φ.trans (untag V).symm)
  have he (x : Points U) : forget V (e x) = φ (forget U x) :=
    (untag V).apply_symm_apply _
  have hdeg (x : U.carrier) : (RVLeObject.support (V.label (φ x))).card =
      (RVLeObject.support (U.label x)).card := by
    apply congrArg Finset.card
    apply Finset.ext
    intro i
    simpa only [Fin.eq_zero i, RVLeObject.mem_support] using not_congr (hz x).symm
  refine ⟨e, ?_, ?_⟩
  · intro x
    change Points U at x
    change ((e x).1 : ℕ) = (x.1 : ℕ)
    rw [← deg V (e x), ← deg U x, he]
    exact hdeg _
  · intro i j
    change Fin 2 at i j
    have hgraph : isRVSet M₀ S {w : Fin U.arity ⊕ Fin V.arity → RV0 O |
        ∃ x : U.carrier, x.val = w ∘ Sum.inl ∧ (φ x).val = w ∘ Sum.inr} := hg
    have hleft := isRVSet_precomp (M := M₀) (S := S)
      (Sum.inl : Fin U.arity → Fin U.arity ⊕ Fin V.arity) (RVLeObject.isRVSet_degreeSet U i)
    have hright := isRVSet_precomp (M := M₀) (S := S)
      (Sum.inr : Fin V.arity → Fin U.arity ⊕ Fin V.arity) (RVLeObject.isRVSet_degreeSet V j)
    have hpieces : RVFamily.graphPiece (taggedGradedFamily M₀ S U.toTagged.2)
        (taggedGradedFamily M₀ S V.toTagged.2) e i j =
        {w : Fin U.arity ⊕ Fin V.arity → RV0 O |
          ((∃ x : U.carrier, x.val = w ∘ Sum.inl ∧ (φ x).val = w ∘ Sum.inr) ∧
            w ∘ Sum.inl ∈ U.degreeSet i) ∧ w ∘ Sum.inr ∈ V.degreeSet j} := by
      ext w
      change (∃ (x : U.degreeSet i) (y : V.degreeSet j),
          x.val = w ∘ Sum.inl ∧ y.val = w ∘ Sum.inr ∧ e ⟨i, x⟩ = ⟨j, y⟩) ↔ _
      constructor
      · rintro ⟨x, y, hx, hy, hab⟩
        have he' : φ (forget U ⟨i, x⟩) = forget V ⟨j, y⟩ := by rw [← he, hab]
        exact ⟨⟨⟨forget U ⟨i, x⟩, hx, (congrArg Subtype.val he').trans hy⟩,
          hx ▸ x.property⟩, hy ▸ y.property⟩
      · rintro ⟨⟨⟨x, hx, hy⟩, hi⟩, hj⟩
        let a : Points U := ⟨i, ⟨x.val, hx.symm ▸ hi⟩⟩
        let b : Points V := ⟨j, ⟨(φ x).val, hy.symm ▸ hj⟩⟩
        have hab : e a = b := (inj V) (he a)
        exact ⟨a.2, b.2, hx, hy, hab⟩
    exact hpieces.symm ▸ isRVSet_inter (isRVSet_inter hgraph hleft) hright

/-- In **Lemma 4.31**, assume the source and target each have finite `RV`-fibers over their
single field coordinate. The pseudo preparations yield `RV`-pullbacks. The induced definable
bijection `φ` of their polydisc labels commutes with preparation and passage to labels and has
finite label correspondences in both directions. It preserves degree
(`∀ x, U.label x 0 = 0 ↔ V.label (φ x) 0 = 0`) and induces
`RVTaggedObject.Iso U.toTagged V.toTagged` between the tagged objects of `RV[≤1]`. -/
theorem lemma_4_31_rvLabels {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := K) F) {S : SortedSubstructure M₀}
    (Pin : PreparationInputs (L := L) (P := P) S) (charts : PositioningChartHypotheses S)
    {r q : ℕ} {A : Set ((Fin 1 → K) × (Fin r → RV0 O))}
    {B : Set ((Fin 1 → K) × (Fin q → RV0 O))}
    (hAfin : ∀ a : Fin 1 → K, {t | (a, t) ∈ A}.Finite)
    (hBfin : ∀ b : Fin 1 → K, {t | (b, t) ∈ B}.Finite)
    {f : (Fin 1 → K) × (Fin r → RV0 O) → (Fin 1 → K) × (Fin q → RV0 O)}
    (hinj : InjOn f A) (himg : f '' A = B)
    (hf : MixedPred (O := O) (J := L) (P := P) S (GraphOn A f)) :
    ∃ (ra rb : ℕ)
      (TA : (Fin 1 → K) × (Fin r → RV0 O) → (Fin 1 → K) × (Fin ra → RV0 O))
      (TB : (Fin 1 → K) × (Fin q → RV0 O) → (Fin 1 → K) × (Fin rb → RV0 O)),
      IsSpecialCovariant S .pseudo A TA ∧ IsSpecialCovariant S .pseudo B TB ∧
      rvHull O (TA '' A) = TA '' A ∧ rvHull O (TB '' B) = TB '' B ∧
      ∃ (hU : isRVSet M₀ S (polydiscTuple '' (TA '' A)))
        (hV : isRVSet M₀ S (polydiscTuple '' (TB '' B)))
        (hUfin : ∀ s : Fin 1 → RV0 O,
          {z ∈ polydiscTuple '' (TA '' A) | z ∘ Fin.castAdd ra = s}.Finite)
        (hVfin : ∀ s : Fin 1 → RV0 O,
          {z ∈ polydiscTuple '' (TB '' B) | z ∘ Fin.castAdd rb = s}.Finite),
        let U := RVLeObject.ofProj (Nat.le_add_right 1 ra) _ hU hUfin
        let V := RVLeObject.ofProj (Nat.le_add_right 1 rb) _ hV hVfin
        ∃ φ : U.carrier ≃ V.carrier,
          SortedDefinableOver M₀ S.carrier (rvGraph (fun x => (φ x).val)) ∧
          (∀ u, {v | ∃ x : U.carrier, U.label x = u ∧ V.label (φ x) = v}.Finite) ∧
          (∀ v, {u | ∃ x : U.carrier, U.label x = u ∧ V.label (φ x) = v}.Finite) ∧
          (∀ x, U.label x 0 = 0 ↔ V.label (φ x) 0 = 0) ∧
          RVTaggedObject.Iso U.toTagged V.toTagged ∧
          ∀ x (hx : x ∈ A),
            (φ ⟨polydiscTuple (TA x), TA x, mem_image_of_mem TA hx, rfl⟩).val =
              polydiscTuple (TB (f x)) := by
  obtain ⟨ra, rb, TA, TB, hTA, hTB, hApb, hBpb, hAfin', hBfin', φ, hzero, commutes⟩ :=
    prepareUnaryFiniteLabels hF Pin charts hAfin hBfin hinj himg hf
  have gA := IntegrationTCVF.Section4.IsSpecialCovariant.mixedPred_graph hF hTA
    (IntegrationTCVF.Section4.mixedPred_graph_domain hf)
  have gB := IntegrationTCVF.Section4.IsSpecialCovariant.mixedPred_graph hF hTB
    (himg ▸ IntegrationTCVF.Section4.mixedPred_image hf)
  have iA := IntegrationTCVF.Section4.IsSpecialCovariant.injOn hTA
  let inv := Function.invFunOn TA A
  have invImage : inv '' (TA '' A) = A := iA.invFunOn_image subset_rfl
  have fImage : (f ∘ inv) '' (TA '' A) = B := by rw [image_comp, invImage, himg]
  have gInv := IntegrationTCVF.Section4.mixedPredInverseGraph gA iA
  have gComp := IntegrationTCVF.Section4.mixedPred_graph_comp
    (IntegrationTCVF.Section4.mixedPred_graph_comp gInv (invImage.symm ▸ hf)) (fImage.symm ▸ gB)
  have polydiscTuple_finiteFibers {r : ℕ}
      {D : Set ((Fin 1 → K) × (Fin r → RV0 O))} (hD : rvHull O D = D)
      (hfin : ∀ a : Fin 1 → K, {t | (a, t) ∈ D}.Finite) (s : Fin 1 → RV0 O) :
      {z ∈ polydiscTuple '' D | z ∘ Fin.castAdd r = s}.Finite := by
    choose a ha using fun i => rv_surjective O (s i)
    refine ((hfin a).image (fun t => polydiscTuple (a, t))).subset ?_
    rintro z ⟨⟨p, hp, rfl⟩, hproj⟩
    have he : rv O ∘ a = rv O ∘ p.1 := funext fun i =>
      (ha i).trans (by simpa [IntegrationTCVF.Section4.polydiscTuple_castAdd] using
        (congrFun hproj i).symm)
    exact ⟨p.2, hD ▸ ⟨p, hp, Prod.ext he.symm rfl⟩,
      (IntegrationTCVF.Section4.polydiscTuple_eq_iff p (a, p.2)).mpr ⟨he, rfl⟩⟩
  have hU := isRVSet_polydiscTuple_image (IntegrationTCVF.Section4.mixedPred_image gA)
  have hV := isRVSet_polydiscTuple_image (IntegrationTCVF.Section4.mixedPred_image gB)
  have hUfin := polydiscTuple_finiteFibers hApb hAfin'
  have hVfin := polydiscTuple_finiteFibers hBpb hBfin'
  let U := RVLeObject.ofProj (Nat.le_add_right 1 ra) _ hU hUfin
  let V := RVLeObject.ofProj (Nat.le_add_right 1 rb) _ hV hVfin
  have hgraph : SortedDefinableOver M₀ S.carrier (rvGraph (fun x => (φ x).val)) := by
    refine definable_polydiscTuple_graph gComp φ ?_
    rintro _ ⟨x, hx, rfl⟩
    change (φ ⟨polydiscTuple (TA x), TA x, mem_image_of_mem TA hx, rfl⟩).val =
      polydiscTuple (TB (f (inv (TA x))))
    rw [show inv (TA x) = x from iA.leftInvOn_invFunOn hx]
    exact commutes x hx
  have hzero' (x : U.carrier) : U.label x 0 = 0 ↔ V.label (φ x) 0 = 0 := by
    rcases x with ⟨_, _, ⟨x, hx, rfl⟩, rfl⟩
    change polydiscTuple (TA x) (Fin.castAdd ra 0) = 0 ↔
      (φ ⟨polydiscTuple (TA x), TA x, mem_image_of_mem TA hx, rfl⟩).val (Fin.castAdd rb 0) = 0
    rw [commutes x hx, IntegrationTCVF.Section4.polydiscTuple_castAdd,
      IntegrationTCVF.Section4.polydiscTuple_castAdd]
    simpa only [rv_eq_zero_iff] using hzero x hx
  refine ⟨ra, rb, TA, TB, hTA, hTB, hApb, hBpb, hU, hV, hUfin, hVfin, φ,
    hgraph, ?_, ?_, hzero', taggedIsoOfZeroPreserving φ hgraph hzero', commutes⟩
  · intro u
    refine ((U.finiteFibers u).image (fun x => V.label (φ x))).subset ?_
    rintro v ⟨x, hx, hv⟩
    exact ⟨x, hx, hv⟩
  · intro v
    refine ((V.finiteFibers v).image (fun y => U.label (φ.symm y))).subset ?_
    rintro u ⟨x, hu, hx⟩
    refine ⟨φ x, hx, ?_⟩
    let a : polydiscTuple '' (TA '' A) := x
    exact (congrArg U.label (φ.symm_apply_apply a)).trans hu

end IntegrationTCVF.Section4
