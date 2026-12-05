module

public import TCVFSection5.Realization
public import TCVFSection4.Lifting
import all TCVFSection4.RelativelyUnaryChains

/-!
# Realization of degree-wise classes of measured VF objects

Tagged sums realize the cut and empty-set relations, so equality of classes
in the positive measured VF presentation is equivalent to essential isomorphism.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section5
  IntegrationTCVF.Section3 IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Obj" => MuVFObject M₀ S
local notation "μVF" => muVFLevels O L P S

variable {k : ℕ}

private abbrev pair (A B : Obj k) : Obj k := tagPairObject A B

private abbrev pairEquiv (A B : Obj k) : A.carrier ⊕ B.carrier ≃ (pair A B).carrier :=
  tagPairEquiv A.carrier B.carrier

private abbrev leftTag (A B : Obj k) (x : A.carrier) : (pair A B).carrier :=
  pairEquiv A B (.inl x)

private abbrev rightTag (A B : Obj k) (x : B.carrier) : (pair A B).carrier :=
  pairEquiv A B (.inr x)

private def carrierGraph {A B : Obj k} (f : A.carrier → B.carrier)
    (x : SortedAssignment (CanonicalSort O) (MixedVariables k (Fin A.rvArity)))
    (y : SortedAssignment (CanonicalSort O) (MixedVariables k (Fin B.rvArity))) : Prop :=
  ∃ hx : x ∈ A.carrier, (f ⟨x, hx⟩).val = y

private theorem leftTag_graph (A B : Obj k) :
    DefinableRelation M₀ S.carrier (carrierGraph (leftTag A B)) :=
  (tagLeft_graph.inter_left A.definable).congr fun _ _ => and_comm.trans exists_prop.symm

private theorem rightTag_graph (A B : Obj k) :
    DefinableRelation M₀ S.carrier (carrierGraph (rightTag A B)) :=
  (tagRight_graph.inter_left B.definable).congr fun _ _ => and_comm.trans exists_prop.symm

private theorem leftTag_form (A B : Obj k) (x : A.carrier) :
    (pair A B).form (leftTag A B x) = A.form x := by
  change Sum.elim A.form B.form ((pairEquiv A B).symm (pairEquiv A B (.inl x))) = _
  rw [Equiv.symm_apply_apply]
  rfl

private theorem rightTag_form (A B : Obj k) (x : B.carrier) :
    (pair A B).form (rightTag A B x) = B.form x := by
  change Sum.elim A.form B.form ((pairEquiv A B).symm (pairEquiv A B (.inr x))) = _
  rw [Equiv.symm_apply_apply]
  rfl

private theorem carrierGraph_comp {A B C : Obj k} {f : A.carrier → B.carrier}
    {g : B.carrier → C.carrier} (hf : DefinableRelation M₀ S.carrier (carrierGraph f))
    (hg : DefinableRelation M₀ S.carrier (carrierGraph g)) :
    DefinableRelation M₀ S.carrier (carrierGraph (g ∘ f)) :=
  (hf.comp hg).congr fun x z => by
    constructor
    · rintro ⟨_, ⟨hx, rfl⟩, _, h⟩
      exact ⟨hx, h⟩
    · rintro ⟨hx, h⟩
      exact ⟨_, ⟨hx, rfl⟩, (f ⟨x, hx⟩).property, h⟩

private theorem carrierGraph_match {A B C : Obj k} {f : A.carrier → B.carrier}
    {g : A.carrier → C.carrier} (hf : DefinableRelation M₀ S.carrier (carrierGraph f))
    (hg : DefinableRelation M₀ S.carrier (carrierGraph g)) :
    DefinableRelation M₀ S.carrier (fun x y =>
      ∃ a : A.carrier, (f a).val = x ∧ (g a).val = y) :=
  (hf.transpose.comp hg).congr fun _ _ => by
    constructor
    · rintro ⟨a, ⟨ha, h₁⟩, _, h₂⟩
      exact ⟨⟨a, ha⟩, h₁, h₂⟩
    · rintro ⟨a, h₁, h₂⟩
      exact ⟨a.val, ⟨a.property, h₁⟩, a.property, h₂⟩

private theorem iso_of_tag_equiv (I : MuVFInputs S) {A B : Obj k}
    (e : A.carrier ≃ B.carrier)
    (hg : DefinableRelation M₀ S.carrier (carrierGraph e))
    (hv : ∀ x : A.carrier, (e x).val .vf = x.val .vf)
    (hf : ∀ x : A.carrier, A.form x = B.form (e x)) : A.Isomorphic B :=
  ⟨MuVFObject.Hom.of_fieldFixed I (EssentialBijection.ofEquiv A.definable B.definable e hg) hv hf⟩

private theorem pair_comm (I : MuVFInputs S) (A B : Obj k) : (pair A B).Isomorphic (pair B A) := by
  let e := (pairEquiv A B).symm.trans ((Equiv.sumComm _ _).trans (pairEquiv B A))
  have h₁ (a : A.carrier) : e (leftTag A B a) = rightTag B A a := by
    simp [e, leftTag, rightTag]
  have h₂ (b : B.carrier) : e (rightTag A B b) = leftTag B A b := by
    simp [e, leftTag, rightTag]
  refine iso_of_tag_equiv I e ?_ ?_ ?_
  · refine ((carrierGraph_match (leftTag_graph A B) (rightTag_graph B A)).union
      (carrierGraph_match (rightTag_graph A B) (leftTag_graph B A))).congr fun _ _ => ?_
    constructor
    · rintro (⟨a, rfl, rfl⟩ | ⟨b, rfl, rfl⟩)
      · exact ⟨_, congrArg Subtype.val (h₁ a)⟩
      · exact ⟨_, congrArg Subtype.val (h₂ b)⟩
    · rintro ⟨hx, rfl⟩
      obtain ⟨a | b, he⟩ := (pairEquiv A B).surjective ⟨_, hx⟩
      · exact Or.inl ⟨a, congrArg Subtype.val he, congrArg Subtype.val ((h₁ a).symm.trans (congrArg e he))⟩
      · exact Or.inr ⟨b, congrArg Subtype.val he, congrArg Subtype.val ((h₂ b).symm.trans (congrArg e he))⟩
  · intro x
    obtain ⟨a | b, rfl⟩ := (pairEquiv A B).surjective x
    · rw [show pairEquiv A B (.inl a) = leftTag A B a from rfl, h₁]
      rfl
    · rw [show pairEquiv A B (.inr b) = rightTag A B b from rfl, h₂]
      rfl
  · intro x
    obtain ⟨a | b, rfl⟩ := (pairEquiv A B).surjective x
    · exact (leftTag_form A B a).trans ((rightTag_form B A a).symm.trans
        (congrArg (pair B A).form (h₁ a).symm))
    · exact (rightTag_form A B b).trans ((leftTag_form B A b).symm.trans
        (congrArg (pair B A).form (h₂ b).symm))

private theorem pair_assoc (I : MuVFInputs S) (A B C : Obj k) :
    (pair (pair A B) C).Isomorphic (pair A (pair B C)) := by
  let toLeft := (Equiv.sumCongr (pairEquiv A B) (Equiv.refl C.carrier)).trans
    (pairEquiv (pair A B) C)
  let toRight := (Equiv.sumCongr (Equiv.refl A.carrier) (pairEquiv B C)).trans
    (pairEquiv A (pair B C))
  let e := toLeft.symm.trans ((Equiv.sumAssoc _ _ _).trans toRight)
  let f₁ := leftTag (pair A B) C ∘ leftTag A B
  let f₂ := leftTag (pair A B) C ∘ rightTag A B
  let f₃ := rightTag (pair A B) C
  let g₁ := leftTag A (pair B C)
  let g₂ := rightTag A (pair B C) ∘ leftTag B C
  let g₃ := rightTag A (pair B C) ∘ rightTag B C
  have h₁ (a : A.carrier) : e (f₁ a) = g₁ a := by
    change e (toLeft (.inl (.inl a))) = _
    simp [e]
    rfl
  have h₂ (b : B.carrier) : e (f₂ b) = g₂ b := by
    change e (toLeft (.inl (.inr b))) = _
    simp [e]
    rfl
  have h₃ (c : C.carrier) : e (f₃ c) = g₃ c := by
    change e (toLeft (.inr c)) = _
    simp [e]
    rfl
  refine iso_of_tag_equiv I e ?_ ?_ ?_
  · have hf₁ := carrierGraph_comp (leftTag_graph A B) (leftTag_graph (pair A B) C)
    have hf₂ := carrierGraph_comp (rightTag_graph A B) (leftTag_graph (pair A B) C)
    have hg₂ := carrierGraph_comp (leftTag_graph B C) (rightTag_graph A (pair B C))
    have hg₃ := carrierGraph_comp (rightTag_graph B C) (rightTag_graph A (pair B C))
    refine ((carrierGraph_match hf₁ (leftTag_graph A (pair B C))).union
      ((carrierGraph_match hf₂ hg₂).union
        (carrierGraph_match (rightTag_graph (pair A B) C) hg₃))).congr fun _ _ => ?_
    change ((∃ a, (f₁ a).val = _ ∧ (g₁ a).val = _) ∨
      (∃ b, (f₂ b).val = _ ∧ (g₂ b).val = _) ∨
      (∃ c, (f₃ c).val = _ ∧ (g₃ c).val = _)) ↔ _
    constructor
    · rintro (⟨a, rfl, rfl⟩ | ⟨b, rfl, rfl⟩ | ⟨c, rfl, rfl⟩)
      · exact ⟨_, congrArg Subtype.val (h₁ a)⟩
      · exact ⟨_, congrArg Subtype.val (h₂ b)⟩
      · exact ⟨_, congrArg Subtype.val (h₃ c)⟩
    · rintro ⟨hx, rfl⟩
      obtain ⟨(a | b) | c, he⟩ := toLeft.surjective ⟨_, hx⟩
      · exact Or.inl ⟨a, congrArg Subtype.val he, congrArg Subtype.val ((h₁ a).symm.trans (congrArg e he))⟩
      · exact Or.inr (Or.inl ⟨b, congrArg Subtype.val he,
          congrArg Subtype.val ((h₂ b).symm.trans (congrArg e he))⟩)
      · exact Or.inr (Or.inr ⟨c, congrArg Subtype.val he,
          congrArg Subtype.val ((h₃ c).symm.trans (congrArg e he))⟩)
  · intro x
    obtain ⟨(a | b) | c, rfl⟩ := toLeft.surjective x
    · change (e (f₁ a)).val .vf = (f₁ a).val .vf
      rw [h₁]
      rfl
    · change (e (f₂ b)).val .vf = (f₂ b).val .vf
      rw [h₂]
      rfl
    · change (e (f₃ c)).val .vf = (f₃ c).val .vf
      rw [h₃]
      rfl
  · intro x
    obtain ⟨(a | b) | c, rfl⟩ := toLeft.surjective x
    · change (pair (pair A B) C).form (f₁ a) = (pair A (pair B C)).form (e (f₁ a))
      rw [h₁]
      simp only [f₁, g₁, Function.comp_apply, leftTag_form]
    · change (pair (pair A B) C).form (f₂ b) = (pair A (pair B C)).form (e (f₂ b))
      rw [h₂]
      simp only [f₂, g₂, Function.comp_apply, leftTag_form, rightTag_form]
    · change (pair (pair A B) C).form (f₃ c) = (pair A (pair B C)).form (e (f₃ c))
      rw [h₃]
      simp only [f₃, g₃, Function.comp_apply, rightTag_form]

private theorem emptyRelation {U V : TCsort → Type} :
    DefinableRelation M₀ S.carrier
      (fun (_ : SortedAssignment (CanonicalSort O) U) (_ : SortedAssignment (CanonicalSort O) V) =>
        False) := by
  simpa [DefinableRelation] using SortedDefinableOver.iUnion (M := M₀) (A := S.carrier)
    (B := fun (_ : Empty) => (∅ : Set (SortedAssignment (CanonicalSort O) (SumVariables U V))))
    (fun i => i.elim)

private def emptyVF (k : ℕ) : Obj k where
  rvArity := 0
  carrier := ∅
  definable := sortedDefinableOver_empty
  dimension := vfDimension_le_arity _
  finiteFibers := by simp
  form := fun x => x.property.elim
  form_ne_zero := fun x => x.property.elim
  form_graph := emptyRelation.congr fun _ _ => by simp

private theorem vf_iso_empty (I : MuVFInputs S) {A : Obj k} (h : A.carrier = ∅) :
    A.Isomorphic (emptyVF k) := by
  let : IsEmpty A.carrier := ⟨fun x => (h ▸ x.property : x.val ∈ (∅ : Set _)).elim⟩
  let : IsEmpty (emptyVF k (S := S)).carrier := ⟨fun x => x.property.elim⟩
  let e := Equiv.equivOfIsEmpty A.carrier (emptyVF k (S := S)).carrier
  refine iso_of_tag_equiv I e ?_ ?_ ?_
  · exact emptyRelation.congr fun _ _ => by simp [carrierGraph, h]
  · intro x
    exact (h ▸ x.property : x.val ∈ (∅ : Set _)).elim
  · intro x
    exact (h ▸ x.property : x.val ∈ (∅ : Set _)).elim

private theorem pair_empty (I : MuVFInputs S) (A : Obj k) :
    (pair A (emptyVF k)).Isomorphic A := by
  let B : Obj k := emptyVF k
  let : IsEmpty B.carrier := ⟨fun x => x.property.elim⟩
  let e := (pairEquiv A B).symm.trans (Equiv.sumEmpty _ _)
  have he (a : A.carrier) : e (leftTag A B a) = a := by simp [e, leftTag]
  refine iso_of_tag_equiv I e ?_ ?_ ?_
  · refine (leftTag_graph A B).transpose.congr fun x y => ?_
    constructor
    · rintro ⟨hy, rfl⟩
      exact ⟨_, congrArg Subtype.val (he ⟨y, hy⟩)⟩
    · rintro ⟨hx, rfl⟩
      obtain ⟨a | b, ha⟩ := (pairEquiv A B).surjective ⟨x, hx⟩
      · exact ⟨(e ⟨x, hx⟩).property, by
          change (leftTag A B (e ⟨x, hx⟩)).val = x
          rw [← ha, show pairEquiv A B (.inl a) = leftTag A B a from rfl, he]
          exact congrArg Subtype.val ha⟩
      · exact isEmptyElim b
  · intro x
    obtain ⟨a | b, rfl⟩ := (pairEquiv A B).surjective x
    · rw [show pairEquiv A B (.inl a) = leftTag A B a from rfl, he]
      rfl
    · exact isEmptyElim b
  · intro x
    obtain ⟨a | b, rfl⟩ := (pairEquiv A B).surjective x
    · rw [show pairEquiv A B (.inl a) = leftTag A B a from rfl, he]
      exact leftTag_form A B a
    · exact isEmptyElim b

private theorem pair_iso (I : MuVFInputs S) {A B C D : Obj k} (h₁ : A.Isomorphic C)
    (h₂ : B.Isomorphic D) : (pair A B).Isomorphic (pair C D) := by
  obtain ⟨f⟩ := h₁
  obtain ⟨g⟩ := h₂
  obtain ⟨F, -⟩ := exists_tagPairHom I f g
  exact ⟨F⟩

private theorem pair_cut (I : MuVFInputs S) {A B C : (μVF).Obj k}
    (h : (μVF).IsCut A B C) : A.Isomorphic (pair B C) := by
  obtain ⟨X, Y, hX, hY, hXA, hYA, hdisj, hcover, ⟨f⟩, ⟨g⟩⟩ := h
  obtain ⟨H, -⟩ := exists_tagPartitionHom I A hX hY hXA hYA hdisj hcover
  obtain ⟨F, -⟩ := exists_tagPairHom I f g
  exact ⟨H.comp I F⟩

/-- Equality in the positive measured VF presentation is realized by an essential isomorphism. -/
theorem muVFLevels_lpcls_eq_iff (I : MuVFInputs S) {A B : Obj k} :
    (μVF).lpcls A = (μVF).lpcls B ↔ A.Isomorphic B := by
  let D : SumData μVF k :=
    { sum := pair
      empty := emptyVF k
      iso_refl := (MuVFObject.isomorphic_equivalence I).refl
      iso_symm := (MuVFObject.isomorphic_equivalence I).symm
      iso_trans := (MuVFObject.isomorphic_equivalence I).trans
      iso_sum := pair_iso I
      sum_comm := pair_comm I
      sum_assoc := pair_assoc I
      sum_empty := pair_empty I
      iso_empty := vf_iso_empty I
      iso_cut := pair_cut I }
  exact lpcls_eq_iff D

end IntegrationTCVF.Section5
