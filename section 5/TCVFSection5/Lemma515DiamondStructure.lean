module

public import TCVFSection5.Lemma515Diamond
import all TCVFSection5.Lemma515Diamond
import all TCVFSection5.Lemma515Realization
import all TCVFSection4.DiamondIsoLift

/-!
# Structural isomorphisms of proper invariant VF objects

Field-fixed recodings of RV tags give diamond steps for commutativity,
associativity, and the empty object of the tagged sum.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section5 IntegrationTCVF.Section2
  IntegrationTCVF.Section3 IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}
  {F : OrderedFieldTerms L} {k r s : ℕ}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Obj" => MuVFObject M₀ S
attribute [local instance] Preorder.topology

/-- A field-fixed carrier equivalence given by a recoding of RV tags is a diamond step. -/
private theorem diamond_of_tag_equiv {A B : Obj k}
    (hA : MuVFObject.IsProperInvariantObject A) (hB : MuVFObject.IsProperInvariantObject B)
    (e : A.carrier ≃ B.carrier)
    (hg : DefinableRelation M₀ S.carrier (carrierGraph e))
    (hv : ∀ x : A.carrier, (e x).val .vf = x.val .vf)
    (hf : ∀ x : A.carrier, A.form x = B.form (e x))
    (ht : ∀ x y : A.carrier, x.val .rv = y.val .rv → (e x).val .rv = (e y).val .rv) :
    Nonempty (DiamondStep A B) := by
  classical
  let ψ (t : Fin A.rvArity → RV0 O) : Fin B.rvArity → RV0 O :=
    if h : ∃ x : A.carrier, x.val .rv = t then (e h.choose).val .rv else 0
  have hψ (x : A.carrier) : ψ (x.val .rv) = (e x).val .rv := by
    have hx : ∃ z : A.carrier, z.val .rv = x.val .rv := ⟨x, rfl⟩
    simp only [ψ, dite_eq_left hx]
    exact ht _ x hx.choose_spec
  let f (x : (Fin k → K) × (Fin A.rvArity → RV0 O)) := (x.1, ψ x.2)
  have he (x : A.carrier) : f (x.val .vf, x.val .rv) = ((e x).val .vf, (e x).val .rv) :=
    Prod.ext (hv x).symm (hψ x)
  have he' {x : (Fin k → K) × (Fin A.rvArity → RV0 O)} (hx : x ∈ fromSorted A.carrier) :
      mixedPoint (f x).1 (f x).2 = (e ⟨mixedPoint x.1 x.2, hx⟩).val := by
    have h := he ⟨mixedPoint x.1 x.2, hx⟩
    exact (congrArg (fun p => mixedPoint p.1 p.2) h).trans (mixedPoint_eta _)
  refine ⟨diamondRecodingStep hA.1 hB.1 ψ ?_ ?_ ?_ ?_⟩
  · let G (x : SortedAssignment (CanonicalSort O) (MixedVariables k (Fin A.rvArity)))
        (y : SortedAssignment (CanonicalSort O) (MixedVariables k (Fin B.rvArity))) :=
      (x .vf, x .rv) ∈ fromSorted A.carrier ∧ f (x .vf, x .rv) = (y .vf, y .rv)
    exact MixedPred.of_relation (Rel := G) (hg.congr fun x y => by
      constructor
      · rintro ⟨hx, rfl⟩
        exact ⟨(mem_fromSorted_iff _).mp hx, he ⟨x, hx⟩⟩
      · rintro ⟨hx, h⟩
        have hsrc : x ∈ A.carrier := (mem_fromSorted_iff _).mpr hx
        refine ⟨hsrc, ?_⟩
        have hxy := (he ⟨x, hsrc⟩).symm.trans h
        exact mixed_assignment_ext (congrArg Prod.fst hxy) (congrArg Prod.snd hxy))
  · intro x hx y hy h
    have heq := e.injective (Subtype.ext ((he' hx).symm.trans
      ((congrArg (fun p => mixedPoint p.1 p.2) h).trans (he' hy))))
    exact Prod.ext (congrArg (fun z : A.carrier => z.val .vf) heq)
      (congrArg (fun z : A.carrier => z.val .rv) heq)
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      change mixedPoint (f x).1 (f x).2 ∈ B.carrier
      exact (he' hx).symm ▸ (e ⟨_, hx⟩).property
    · intro hy
      obtain ⟨x, hx⟩ := e.surjective ⟨mixedPoint y.1 y.2, hy⟩
      exact ⟨(x.val .vf, x.val .rv), (mem_fromSorted_iff _).mp x.property,
        (he x).trans (congrArg (fun z : B.carrier => (z.val .vf, z.val .rv)) hx)⟩
  · intro x hx
    have hmem : f x ∈ fromSorted B.carrier := by
      change mixedPoint (f x).1 (f x).2 ∈ B.carrier
      exact (he' hx).symm ▸ (e ⟨_, hx⟩).property
    rw [MuVFObject.formExt_of_mem A hx, MuVFObject.formExt_of_mem B hmem]
    exact (hf ⟨_, hx⟩).trans (congrArg B.form (Subtype.ext (he' hx).symm))

private abbrev dbTagLeft (I : CovarianceInputs (L := L) O P F) (A B : Obj k) (x : A.carrier) :
    (dbPair I A B).carrier := dbPairEquiv A B (.inl x)

private abbrev dbTagRight (I : CovarianceInputs (L := L) O P F) (A B : Obj k) (x : B.carrier) :
    (dbPair I A B).carrier := dbPairEquiv A B (.inr x)

private theorem dbTagLeft_graph (I : CovarianceInputs (L := L) O P F) (A B : Obj k) :
    DefinableRelation M₀ S.carrier (carrierGraph (dbTagLeft I A B)) :=
  ((dbLeft_graph I).inter_left A.definable).congr fun _ _ => and_comm.trans exists_prop.symm

private theorem dbTagRight_graph (I : CovarianceInputs (L := L) O P F) (A B : Obj k) :
    DefinableRelation M₀ S.carrier (carrierGraph (dbTagRight I A B)) :=
  ((dbRight_graph I).inter_left B.definable).congr fun _ _ => and_comm.trans exists_prop.symm

private theorem dbTagLeft_form (I : CovarianceInputs (L := L) O P F) (A B : Obj k) (x : A.carrier) :
    (dbPair I A B).form (dbTagLeft I A B x) = A.form x := by
  change Sum.elim A.form B.form ((dbPairEquiv A B).symm (dbPairEquiv A B (.inl x))) = _
  rw [Equiv.symm_apply_apply]
  rfl

private theorem dbTagRight_form (I : CovarianceInputs (L := L) O P F) (A B : Obj k) (x : B.carrier) :
    (dbPair I A B).form (dbTagRight I A B x) = B.form x := by
  change Sum.elim A.form B.form ((dbPairEquiv A B).symm (dbPairEquiv A B (.inr x))) = _
  rw [Equiv.symm_apply_apply]
  rfl

private theorem dbTagLeft_eq_iff (I : CovarianceInputs (L := L) O P F) (A B : Obj k)
    (x y : A.carrier) :
    (dbTagLeft I A B x).val .rv = (dbTagLeft I A B y).val .rv ↔ x.val .rv = y.val .rv :=
  ⟨dbLeft_tag_inj, congrArg (fun t => dbLeft (s := B.rvArity) (mixedPoint (0 : Fin k → K) t) .rv)⟩

private theorem dbTagRight_eq_iff (I : CovarianceInputs (L := L) O P F) (A B : Obj k)
    (x y : B.carrier) :
    (dbTagRight I A B x).val .rv = (dbTagRight I A B y).val .rv ↔ x.val .rv = y.val .rv :=
  ⟨dbRight_tag_inj, congrArg (fun t => dbRight (r := A.rvArity) (mixedPoint (0 : Fin k → K) t) .rv)⟩

private theorem dbTagLeft_ne_dbTagRight (I : CovarianceInputs (L := L) O P F) (A B : Obj k)
    (x : A.carrier) (y : B.carrier) :
    (dbTagLeft I A B x).val .rv ≠ (dbTagRight I A B y).val .rv :=
  dbLeft_ne_dbRight x.val y.val

private theorem dbPair_comm (I : CovarianceInputs (L := L) O P F) {A B : Obj k}
    (hA : MuVFObject.IsProperInvariantObject A) (hB : MuVFObject.IsProperInvariantObject B) :
    Nonempty (DiamondStep (dbPair I A B) (dbPair I B A)) := by
  let e := (dbPairEquiv A B).symm.trans ((Equiv.sumComm _ _).trans (dbPairEquiv B A))
  have h₁ (a : A.carrier) : e (dbTagLeft I A B a) = dbTagRight I B A a := by
    simp [e, dbTagLeft, dbTagRight]
  have h₂ (b : B.carrier) : e (dbTagRight I A B b) = dbTagLeft I B A b := by
    simp [e, dbTagLeft, dbTagRight]
  refine diamond_of_tag_equiv (A := dbPair I A B) (B := dbPair I B A) (dbPair_proper I hA hB) (dbPair_proper I hB hA) e ?_ ?_ ?_ ?_
  · refine ((carrierGraph_match (dbTagLeft_graph I A B) (dbTagRight_graph I B A)).union
      (carrierGraph_match (dbTagRight_graph I A B) (dbTagLeft_graph I B A))).congr fun _ _ => ?_
    constructor
    · rintro (⟨a, rfl, rfl⟩ | ⟨b, rfl, rfl⟩)
      · exact ⟨_, congrArg Subtype.val (h₁ a)⟩
      · exact ⟨_, congrArg Subtype.val (h₂ b)⟩
    · rintro ⟨hx, rfl⟩
      obtain ⟨a | b, he⟩ := (dbPairEquiv A B).surjective ⟨_, hx⟩
      · exact Or.inl ⟨a, congrArg Subtype.val he, congrArg Subtype.val ((h₁ a).symm.trans (congrArg e he))⟩
      · exact Or.inr ⟨b, congrArg Subtype.val he, congrArg Subtype.val ((h₂ b).symm.trans (congrArg e he))⟩
  · intro x
    obtain ⟨a | b, rfl⟩ := (dbPairEquiv A B).surjective x
    · exact congrArg (fun z : (dbPair I B A).carrier => z.val .vf) (h₁ a)
    · exact congrArg (fun z : (dbPair I B A).carrier => z.val .vf) (h₂ b)
  · intro x
    obtain ⟨a | b, rfl⟩ := (dbPairEquiv A B).surjective x
    · exact (dbTagLeft_form I A B a).trans ((dbTagRight_form I B A a).symm.trans
        (congrArg (dbPair I B A).form (h₁ a).symm))
    · exact (dbTagRight_form I A B b).trans ((dbTagLeft_form I B A b).symm.trans
        (congrArg (dbPair I B A).form (h₂ b).symm))

  · intro x y ht
    obtain ⟨a | b, rfl⟩ := (dbPairEquiv A B).surjective x <;>
      obtain ⟨a' | b', rfl⟩ := (dbPairEquiv A B).surjective y
    · exact (congrArg (fun z : (dbPair I B A).carrier => z.val .rv) (h₁ a)).trans
        (((dbTagRight_eq_iff I B A a a').mpr ((dbTagLeft_eq_iff I A B a a').mp ht)).trans
          (congrArg (fun z : (dbPair I B A).carrier => z.val .rv) (h₁ a')).symm)
    · exact (dbTagLeft_ne_dbTagRight I A B a b' ht).elim
    · exact (dbTagLeft_ne_dbTagRight I A B a' b ht.symm).elim
    · exact (congrArg (fun z : (dbPair I B A).carrier => z.val .rv) (h₂ b)).trans
        (((dbTagLeft_eq_iff I B A b b').mpr ((dbTagRight_eq_iff I A B b b').mp ht)).trans
          (congrArg (fun z : (dbPair I B A).carrier => z.val .rv) (h₂ b')).symm)

private theorem dbPair_assoc (I : CovarianceInputs (L := L) O P F) {A B C : Obj k}
    (hA : MuVFObject.IsProperInvariantObject A) (hB : MuVFObject.IsProperInvariantObject B) (hC : MuVFObject.IsProperInvariantObject C) :
    Nonempty (DiamondStep (dbPair I (dbPair I A B) C) (dbPair I A (dbPair I B C))) := by
  let toLeft := (Equiv.sumCongr (dbPairEquiv A B) (Equiv.refl C.carrier)).trans
    (dbPairEquiv (dbPair I A B) C)
  let toRight := (Equiv.sumCongr (Equiv.refl A.carrier) (dbPairEquiv B C)).trans
    (dbPairEquiv A (dbPair I B C))
  let e := toLeft.symm.trans ((Equiv.sumAssoc _ _ _).trans toRight)
  let f₁ := dbTagLeft I (dbPair I A B) C ∘ dbTagLeft I A B
  let f₂ := dbTagLeft I (dbPair I A B) C ∘ dbTagRight I A B
  let f₃ := dbTagRight I (dbPair I A B) C
  let g₁ := dbTagLeft I A (dbPair I B C)
  let g₂ := dbTagRight I A (dbPair I B C) ∘ dbTagLeft I B C
  let g₃ := dbTagRight I A (dbPair I B C) ∘ dbTagRight I B C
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
  refine diamond_of_tag_equiv (A := dbPair I (dbPair I A B) C) (B := dbPair I A (dbPair I B C))
    (dbPair_proper I (dbPair_proper I hA hB) hC)
    (dbPair_proper I hA (dbPair_proper I hB hC)) e ?_ ?_ ?_ ?_
  · have hf₁ := carrierGraph_comp (dbTagLeft_graph I A B) (dbTagLeft_graph I (dbPair I A B) C)
    have hf₂ := carrierGraph_comp (dbTagRight_graph I A B) (dbTagLeft_graph I (dbPair I A B) C)
    have hg₂ := carrierGraph_comp (dbTagLeft_graph I B C) (dbTagRight_graph I A (dbPair I B C))
    have hg₃ := carrierGraph_comp (dbTagRight_graph I B C) (dbTagRight_graph I A (dbPair I B C))
    refine ((carrierGraph_match hf₁ (dbTagLeft_graph I A (dbPair I B C))).union
      ((carrierGraph_match hf₂ hg₂).union
        (carrierGraph_match (dbTagRight_graph I (dbPair I A B) C) hg₃))).congr fun _ _ => ?_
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
    · change (dbPair I (dbPair I A B) C).form (f₁ a) = (dbPair I A (dbPair I B C)).form (e (f₁ a))
      rw [h₁]
      simp only [f₁, g₁, Function.comp_apply, dbTagLeft_form]
    · change (dbPair I (dbPair I A B) C).form (f₂ b) = (dbPair I A (dbPair I B C)).form (e (f₂ b))
      rw [h₂]
      simp only [f₂, g₂, Function.comp_apply, dbTagLeft_form, dbTagRight_form]
    · change (dbPair I (dbPair I A B) C).form (f₃ c) = (dbPair I A (dbPair I B C)).form (e (f₃ c))
      rw [h₃]
      simp only [f₃, g₃, Function.comp_apply, dbTagRight_form]

  · intro x y ht
    obtain ⟨(a | b) | c, rfl⟩ := toLeft.surjective x <;>
      obtain ⟨(d | p) | q, rfl⟩ := toLeft.surjective y
    · change (f₁ a).val .rv = (f₁ d).val .rv at ht
      change (e (f₁ a)).val .rv = (e (f₁ d)).val .rv
      rw [h₁, h₁]
      exact (dbTagLeft_eq_iff I A (dbPair I B C) a d).mpr
        ((dbTagLeft_eq_iff I A B a d).mp
          ((dbTagLeft_eq_iff I (dbPair I A B) C (dbTagLeft I A B a) (dbTagLeft I A B d)).mp ht))
    · exact (dbTagLeft_ne_dbTagRight I A B a p
        ((dbTagLeft_eq_iff I (dbPair I A B) C (dbTagLeft I A B a) (dbTagRight I A B p)).mp ht)).elim
    · exact (dbTagLeft_ne_dbTagRight I (dbPair I A B) C (dbTagLeft I A B a) q ht).elim
    · exact (dbTagLeft_ne_dbTagRight I A B d b
        (((dbTagLeft_eq_iff I (dbPair I A B) C (dbTagRight I A B b) (dbTagLeft I A B d)).mp ht).symm)).elim
    · change (f₂ b).val .rv = (f₂ p).val .rv at ht
      change (e (f₂ b)).val .rv = (e (f₂ p)).val .rv
      rw [h₂, h₂]
      exact (dbTagRight_eq_iff I A (dbPair I B C) (dbTagLeft I B C b) (dbTagLeft I B C p)).mpr
        ((dbTagLeft_eq_iff I B C b p).mpr ((dbTagRight_eq_iff I A B b p).mp
          ((dbTagLeft_eq_iff I (dbPair I A B) C (dbTagRight I A B b) (dbTagRight I A B p)).mp ht)))
    · exact (dbTagLeft_ne_dbTagRight I (dbPair I A B) C (dbTagRight I A B b) q ht).elim
    · exact (dbTagLeft_ne_dbTagRight I (dbPair I A B) C (dbTagLeft I A B d) c ht.symm).elim
    · exact (dbTagLeft_ne_dbTagRight I (dbPair I A B) C (dbTagRight I A B p) c ht.symm).elim
    · change (f₃ c).val .rv = (f₃ q).val .rv at ht
      change (e (f₃ c)).val .rv = (e (f₃ q)).val .rv
      rw [h₃, h₃]
      exact (dbTagRight_eq_iff I A (dbPair I B C) (dbTagRight I B C c) (dbTagRight I B C q)).mpr
        ((dbTagRight_eq_iff I B C c q).mpr ((dbTagRight_eq_iff I (dbPair I A B) C c q).mp ht))

private theorem proper_of_empty (I : CovarianceInputs (L := L) O P F) {A : Obj k}
    (h : A.carrier = ∅) : MuVFObject.IsProperInvariantObject A := by
  have h0 : fromSorted A.carrier = ∅ := by
    ext x
    change mixedPoint x.1 x.2 ∈ A.carrier ↔ x ∈ ∅
    rw [h]
    rfl
  refine isProperInvariantObject_of_const I A ⟨?_, ?_, 1, one_ne_zero, ?_⟩
    ⟨1, one_ne_zero, fun x hx => (show x ∈ (∅ : Set _) from h0 ▸ hx).elim⟩
  · rw [h0, image_empty]
    exact (isBoundedVF_iff _).mpr ⟨1, one_ne_zero, fun _ hx => hx.elim⟩
  · rw [h0, image_empty]
    exact (isDoublyBoundedRV_iff _).mpr ⟨1, one_ne_zero, fun _ hx => hx.elim⟩
  · intro t
    refine (isInvariant_const_iff one_ne_zero).mpr fun a ha => ?_
    exact (show (a,t) ∈ (∅ : Set _) from h0 ▸ ha).elim

/-- The empty object of the proper measured VF presentation. -/
private def dbEmptyVF (I : CovarianceInputs (L := L) O P F) (k : ℕ) :
    (muVFDiamondLevels O L P S).Obj k :=
  ⟨emptyVF k, proper_of_empty I rfl⟩

/-- A diamond step identifies any object with empty carrier with the empty object. -/
private theorem dbIso_empty (I : CovarianceInputs (L := L) O P F) {A : Obj k} (h : A.carrier = ∅) :
    Nonempty (DiamondStep A (emptyVF k)) := by
  let : IsEmpty A.carrier := ⟨fun x => (h ▸ x.property : x.val ∈ (∅ : Set _)).elim⟩
  let : IsEmpty (emptyVF k (S := S)).carrier := ⟨fun x => x.property.elim⟩
  let e := Equiv.equivOfIsEmpty A.carrier (emptyVF k (S := S)).carrier
  refine diamond_of_tag_equiv (A := A) (B := emptyVF k)
    (proper_of_empty I h) (proper_of_empty I rfl) e ?_
    (fun x => isEmptyElim x) (fun x => isEmptyElim x) (fun x => isEmptyElim x)
  exact emptyRelation.congr fun _ _ => by simp [carrierGraph, h]

private theorem dbPair_empty (I : CovarianceInputs (L := L) O P F) {A : Obj k}
    (hA : MuVFObject.IsProperInvariantObject A) :
    Nonempty (DiamondStep (dbPair I A (emptyVF k)) A) := by
  let B : Obj k := emptyVF k
  let : IsEmpty B.carrier := ⟨fun x => x.property.elim⟩
  let e := (dbPairEquiv A B).symm.trans (Equiv.sumEmpty _ _)
  have he (a : A.carrier) : e (dbTagLeft I A B a) = a := by simp [e, dbTagLeft]
  refine diamond_of_tag_equiv (A := dbPair I A B) (B := A)
    (dbPair_proper I hA (proper_of_empty I (A := B) rfl)) hA e ?_ ?_ ?_ ?_
  · refine (dbTagLeft_graph I A B).transpose.congr fun x y => ?_
    constructor
    · rintro ⟨hy, rfl⟩
      exact ⟨_, congrArg Subtype.val (he ⟨y, hy⟩)⟩
    · rintro ⟨hx, rfl⟩
      obtain ⟨a | b, ha⟩ := (dbPairEquiv A B).surjective ⟨x, hx⟩
      · exact ⟨(e ⟨x, hx⟩).property, by
          change (dbTagLeft I A B (e ⟨x, hx⟩)).val = x
          rw [← ha, show dbPairEquiv A B (.inl a) = dbTagLeft I A B a from rfl, he]
          exact congrArg Subtype.val ha⟩
      · exact isEmptyElim b
  · intro x
    obtain ⟨a | b, rfl⟩ := (dbPairEquiv A B).surjective x
    · exact congrArg (fun z : A.carrier => z.val .vf) (he a)
    · exact isEmptyElim b
  · intro x
    obtain ⟨a | b, rfl⟩ := (dbPairEquiv A B).surjective x
    · exact (dbTagLeft_form I A B a).trans (congrArg A.form (he a).symm)
    · exact isEmptyElim b
  · intro x y ht
    obtain ⟨a | b, rfl⟩ := (dbPairEquiv A B).surjective x
    · obtain ⟨a' | b, rfl⟩ := (dbPairEquiv A B).surjective y
      · change (e (dbTagLeft I A B a)).val .rv = (e (dbTagLeft I A B a')).val .rv
        rw [he, he]
        exact (dbTagLeft_eq_iff I A B a a').mp ht
      · exact isEmptyElim b
    · exact isEmptyElim b

end IntegrationTCVF.Section5
