module

public import TCVFSection5.IntegralsFubiniEndpoints
public import TCVFSection5.IntegralsBoundedArithmetic
public import TCVFSection5.Lemma516
public import TCVFSection5.MainTheorems
public import TCVFSection5.DefinableFunctions
public import TCVFSection5.IntegralsRightProduct
public import TCVFSection5.StandardContractions
public import TCVFSection5.Lemma514
public import TCVFSection5.IntegralsRepresentatives
public import TCVFSection5.IntegralsChangeVariables
public import TCVFSection5.IntegralsFubiniRuns
public import TCVFSection5.IntegralsDiamondChange
import all TCVFSection5.IntegralsRepresentatives
import all TCVFSection5.IntegralsBoundedArithmetic
import all TCVFSection5.IntegralsFubiniRuns
import all TCVFSection5.StandardContractions

/-!
# Linear motivic integration

Classes are invariant under equivalence of representatives. Ordinary and proper
integration descend to linear maps on the corresponding spaces of functions.
-/

public section
noncomputable section

/-! ## Congruence of representatives and their lifts -/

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
variable {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)} {n m k : ℕ} {A : Set (Fin n → K)}

local instance instPreorderTopologyCongr : TopologicalSpace K := Preorder.topology K

namespace DefFnRep

/-- The representative of a single contraction pair with its full head start. -/
@[expose, reducible] def ofContractionPair (Q : ContractionPair S n m k)
    (hA : ∀ x ∈ Q.carrier, x.1 ∈ A) : DefFnRep S A :=
  ofTerminal Q.graphFamily (Equiv.refl _) (Fin.last m)
    (fun p hp => by obtain ⟨q, hq, rfl⟩ := hp; exact hA q hq)
    (fun _ hp => Q.graphFamily_form_ne_zero hp)

theorem ofContractionPair_labels_ne_zero (Q : ContractionPair S n m k)
    (hA : ∀ x ∈ Q.carrier, x.1 ∈ A)
    (a : Fin n → K) (x : ((ofContractionPair Q hA).fiberLe a).carrier) (j : Fin k) :
    x.val (Fin.castAdd (ofContractionPair Q hA).l j) ≠ 0 :=
  ofTerminal_labels_ne_zero _ _ _ _ _ a x j

theorem ofContractionPair_fiber_iso (Q : ContractionPair S n m k)
    (hA : ∀ x ∈ Q.carrier, x.1 ∈ A)
    (a : Fin n → K) (I : RVRegularityInputs (baseAt S a)) :
    (Q.fiberComponent a k).Isomorphic ((ofContractionPair Q hA).fiberComponent a k) := by
  apply ofTerminal_fiber_isomorphic Q.graphFamily (Equiv.refl _) (Fin.last m) _ _ a I
    (Q.fiberComponent a k) (Equiv.refl _)
  · intro t
    refine ⟨fun ht => ⟨ht.1, Q.fiberLe_labels_ne_zero a ⟨t, ht.1⟩⟩, fun h => ?_⟩
    change t ∈ (Q.fiberLe a).degreeSet k
    rw [(Q.fiberLe a).degreeSet_self_of_ne_zero (Q.fiberLe_labels_ne_zero a)]
    exact h.1
  · exact Q.topFiber_label a
  · intro x
    rfl

theorem ofContractionPair_sharp_chart (Q : ContractionPair S n m k)
    (p : (Fin (n+k) → K) × (Fin (m+1) → RV0 O)) :
    p ∈ fromSorted Q.sharp.carrier ↔
      (p.1 ∘ Fin.castAdd k, p.2) ∈ Q.graphFamily.carrier ∧
        (∀ i, p.2 (Q.graphFamily.select i) ≠ 0) ∧
        rv O ∘ p.1 ∘ Fin.natAdd n = p.2 ∘ Q.graphFamily.select :=
  ⟨fun h => ⟨h.1, Q.graphFamily_headStart.2 _ h.1, h.2⟩,
    fun h => ⟨h.1, h.2.2⟩⟩

theorem ofContractionPair_sharp_form (Q : ContractionPair S n m k)
    (p : (Fin (n+k) → K) × (Fin (m+1) → RV0 O))
    (hp : p ∈ fromSorted Q.sharp.carrier) :
    MuVFObject.formExt Q.sharp p = p.2 (Fin.last m) := by
  obtain ⟨v,t⟩ := p
  exact MuVFObject.formExt_of_mem Q.sharp hp

theorem ofContractionPair_sharp_sum (Q : ContractionPair S n m k)
    (hA : ∀ x ∈ Q.carrier, x.1 ∈ A) (I : MuVFInputs S) :
    (∑ J : Finset (Fin k), (muVF S).cls (((ofContractionPair Q hA).patternPair J).sharp)) =
      (muVF S).cls Q.sharp :=
  ofTerminal_outer_class I Q.graphFamily (Equiv.refl _) (Fin.last m) _ _ Q.sharp (Equiv.refl _)
    (ofContractionPair_sharp_chart Q) (ofContractionPair_sharp_form Q)

theorem ofContractionPair_proper {F : OrderedFieldTerms L}
    (cov : CovarianceInputs (L := L) O P F)
    (Q : ContractionPair S n m k) (hA : ∀ x ∈ Q.carrier, x.1 ∈ A)
    (hp : IsProperInvariantPair (L := L) (P := P) Q.carrier Q.form)
    (J : Finset (Fin (ofContractionPair Q hA).m)) :
    IsProperInvariantPair (L := L) (P := P)
      ((ofContractionPair Q hA).patternPair J).carrier ((ofContractionPair Q hA).patternPair J).form := by
  have ho := ofTerminal_proper Q.graphFamily (Equiv.refl _) (Fin.last m) cov
    (fun p hp => by obtain ⟨q, hq, rfl⟩ := hp; exact hA q hq)
    (fun _ hp => Q.graphFamily_form_ne_zero hp) (hp.isProperInvariant_formGraph cov)
  exact (ofContractionPair Q hA).patternPair_proper_of_proper _ ho.1 ho.2 J

/-- A full head remains nonzero when two representatives of that degree are added. -/
theorem add_labels_ne_zero (R T : DefFnRep S A) (he : R.m = T.m)
    (hR : ∀ a (x : (R.fiberLe a).carrier) j, (R.fiberLe a).label x j ≠ 0)
    (hT : ∀ a (x : (T.fiberLe a).carrier) j, (T.fiberLe a).label x j ≠ 0)
    (a : Fin n → K) (x : ((R.add T).fiberLe a).carrier) (j : Fin (R.add T).m) :
    ((R.add T).fiberLe a).label x j ≠ 0 := by
  rcases x.property with h | h
  · change x.val (Fin.castAdd _ j) ≠ 0
    have hj : j.val < R.m := by simpa only [show (R.add T).m = max R.m T.m from rfl,
      ← he, max_self] using j.isLt
    have ht := congrFun h.2 (Fin.castAdd (max R.l T.l + 1) j)
    have ht' := (R.addTuple_struct (m := max R.m T.m) (l := max R.l T.l) 1 _ j).symm.trans ht
    rw [dite_eq_left hj] at ht'
    exact fun hz => hR a ⟨_, h.1⟩ ⟨j.val, hj⟩ (ht'.trans hz)
  · change x.val (Fin.castAdd _ j) ≠ 0
    have hj : j.val < T.m := by simpa only [show (R.add T).m = max R.m T.m from rfl,
      he, max_self] using j.isLt
    have ht := congrFun h.2 (Fin.castAdd (max R.l T.l + 1) j)
    have ht' := (T.addTuple_struct (m := max R.m T.m) (l := max R.l T.l) (rv O (-1)) _ j).symm.trans ht
    rw [dite_eq_left hj] at ht'
    exact fun hz => hT a ⟨_, h.1⟩ ⟨j.val, hj⟩ (ht'.trans hz)

end DefFnRep

namespace ContractionPair

/-- The empty pair in any prescribed degree. -/
@[expose] def empty (n k : ℕ) : ContractionPair S n k k where
  carrier := ∅
  definable := ⟨.falsum, fun _ => Iff.rfl⟩
  head := ⟨le_rfl, fun _ h => h.elim, fun _ _ =>
    Set.finite_empty.subset fun _ h => h.1.elim⟩
  form _ := 1
  nonzero _ h := h.elim
  graph := ⟨.falsum, fun _ => ⟨fun ⟨_, h, _⟩ => h.elim, False.elim⟩⟩

theorem mem_projection_iff (Q : ContractionPair S n m k) (a : Fin n → K) :
    a ∈ Prod.fst '' Q.carrier ↔ (Q.fiberComponent a k).carrier.Nonempty := by
  constructor
  · rintro ⟨⟨b, t⟩, hp, rfl⟩
    refine ⟨Fin.snoc t (Q.form (b,t)), ?_⟩
    change _ ∈ (Q.fiberLe b).degreeSet k
    rw [(Q.fiberLe b).degreeSet_self_of_ne_zero (Q.fiberLe_labels_ne_zero b)]
    exact ⟨(b,t), hp, rfl⟩
  · rintro ⟨t, ht⟩
    obtain ⟨x, hx, he⟩ := ht.1
    exact ⟨x, hx, congrArg Prod.fst he⟩

/-- Restrict a pair by a predicate on its VF coordinates. -/
@[expose] def restrictBase (Q : ContractionPair S n m k) (B : Set (Fin n → K))
    (hB : MixedPred S (R := Empty) (fun v _ => v ∈ B)) : ContractionPair S n m k where
  carrier := {p | p ∈ Q.carrier ∧ p.1 ∈ B}
  definable := ((MixedPred.of_set Q.definable).and (hB.comap id Empty.elim)).to_set
  head := ⟨Q.head.le, fun p hp => Q.head.nonzero p hp.1, fun a v =>
    (Q.head.finite a v).subset fun _ h => ⟨h.1.1, h.2⟩⟩
  form := Q.form
  nonzero p hp := Q.nonzero p hp.1
  graph := by
    apply MixedPred.to_set (Q := fun v t => (v,t) ∈ IntegrationTCVF.Section4.formGraph Q.form ''
      {p | p ∈ Q.carrier ∧ p.1 ∈ B})
    refine ((MixedPred.of_set Q.graph).and (hB.comap id Empty.elim)).congr ?_
    intro v t
    change (((v,t) ∈ Q.graphFamily.carrier) ∧ v ∈ B) ↔ _
    constructor
    · rintro ⟨⟨p, hp, he⟩, hx⟩
      exact ⟨p, ⟨hp, (show p.1 = v from congrArg Prod.fst he).symm ▸ hx⟩, he⟩
    · rintro ⟨p, hp, he⟩
      exact ⟨⟨p, hp.1, he⟩, (show p.1 = v from congrArg Prod.fst he) ▸ hp.2⟩

theorem restrictBase_graphFamily (Q : ContractionPair S n m k) (B : Set (Fin n → K))
    (hB : MixedPred S (R := Empty) (fun v _ => v ∈ B))
    (p : (Fin n → K) × (Fin (m+1) → RV0 O)) :
    p ∈ (Q.restrictBase B hB).graphFamily.carrier ↔ p ∈ Q.graphFamily.carrier ∧ p.1 ∈ B := by
  constructor
  · rintro ⟨q, hq, he⟩
    exact ⟨⟨q, hq.1, he⟩, congrArg Prod.fst he ▸ hq.2⟩
  · rintro ⟨⟨q, hq, he⟩, hp⟩
    exact ⟨q, ⟨hq, (congrArg Prod.fst he).symm ▸ hp⟩, he⟩

theorem sharp_restrictBase_class (Q : ContractionPair S n m k) (N : Set (Fin n → K))
    (hN : MixedPred S (R := Empty) (fun v _ => v ∈ N))
    (hsmall : VFDimLT (O := O) {x : SortedAssignment (CanonicalSort O) (MixedVariables n (Fin 0)) |
      x .vf ∈ N} n) (I : MuVFInputs S) :
    (muVF S).cls (Q.restrictBase Nᶜ hN.not).sharp = (muVF S).cls Q.sharp := by
  let R := Q.restrictBase Nᶜ hN.not
  have hmem (x : SortedAssignment (CanonicalSort O) (MixedVariables (n+k) (Fin (m+1)))) :
      x ∈ R.sharp.carrier ↔ x ∈ Q.sharp.carrier ∧ x .vf ∘ Fin.castAdd k ∈ Nᶜ := by
    change ((x .vf ∘ Fin.castAdd k, x .rv) ∈ R.graphFamily.carrier ∧ _) ↔ _
    rw [Q.restrictBase_graphFamily]
    exact and_right_comm
  have hsub : R.sharp.carrier ⊆ Q.sharp.carrier := fun x hx => ((hmem x).mp hx).1
  have hex : VFDimLT (Q.sharp.carrier \ R.sharp.carrier) (n+k) := by
    have hInt : interior N = ∅ := by
      have hh := IntegrationTCVF.Section3.interior_fiber_eq_empty_of_vfDimLT hsmall Fin.elim0
      convert hh using 2
      ext a
      constructor
      · intro ha
        exact ⟨mixedPoint a Fin.elim0, ha, rfl⟩
      · rintro ⟨p, hp, he⟩
        have h : p .vf = a := congrArg Prod.fst he
        exact h ▸ hp
    apply vfDimLT_of_interior_fiber
    intro t
    apply Set.eq_empty_of_subset_empty
    refine (interior_mono ?_).trans (interior_cylinder_left_eq_empty (l := k) hInt).subset
    rintro v ⟨x, ⟨hx, hn⟩, he⟩
    have hnv : x .vf ∘ Fin.castAdd k ∈ N := by
      by_contra h
      exact hn ((hmem x).mpr ⟨hx, h⟩)
    have h : x .vf = v := congrArg Prod.fst he
    change v ∘ Fin.castAdd k ∈ N
    exact h ▸ hnv
  symm
  apply GradedScissors.cls_eq_of_iso (C := muVF S)
  let E := restrictionEssentialBijection R.sharp.definable hsub hex
  refine ⟨MuVFObject.Hom.of_fieldFixed I E (fun _ => rfl) ?_⟩
  intro x
  rfl

end ContractionPair

private theorem blowupResult_nonempty_iff {d : ℕ} {V : MuRVObject M₀ S (d+1)}
    (D : BlowupData V) (hsmall : ∃ t : RV0 O, t ≠ 0 ∧ unsignedValue O t < 1) :
    D.result.carrier.Nonempty ↔ V.carrier.Nonempty := by
  classical
  let W : Fin (D.n + 1) → MuRVObject M₀ S (d+1) := Fin.cons (V.restrict (V.carrier \ D.locusUnion) D.isRVSet_compl sdiff_subset)
    fun j => elementaryBlowup (D.source j) (D.coord j) (D.finiteDelete j) (D.aperture j)
  change (tagSum W).carrier.Nonempty ↔ _
  have hpiece (j) (x : (W j).carrier) : (tagSum W).carrier.Nonempty :=
    ⟨_, tagSum.piece_subset W j (tagSum.pad W j x).property⟩
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp ht
    let x := tagSum.pieceBase W j ⟨t, hj⟩
    refine Fin.cases (motive := fun j => (W j).carrier → V.carrier.Nonempty) ?_ ?_ j x
    · exact fun x => ⟨x.val, x.property.1⟩
    · intro j x
      obtain ⟨y, _, _⟩ := x.property
      exact ⟨_, D.subset j ((D.hom j).toEquiv y).property⟩
  · rintro ⟨t, ht⟩
    by_cases h : t ∈ D.locusUnion
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp h
      let x := (D.hom j).toEquiv.symm ⟨t, hj⟩
      let r := (D.aperture j).point x
      have he : (multiplierSet O r).Nonempty := by
        by_cases hr : r = 0
        · obtain ⟨s, hs, hlt⟩ := hsmall
          exact ⟨(s,1), by simpa [multiplierSet, hr] using And.intro hs hlt⟩
        · exact ⟨(markedPoint O r,0), by simp [multiplierSet, hr]⟩
      obtain ⟨u, hu⟩ := he
      refine hpiece j.succ ⟨Fin.append x.val ![u.1, u.2], ?_⟩
      refine ⟨x, funext fun i => (Fin.append_left _ _ i).symm, ?_⟩
      change (Fin.append x.val ![u.1,u.2] (Fin.natAdd (D.source j).arity 0),
        Fin.append x.val ![u.1,u.2] (Fin.natAdd (D.source j).arity 1)) ∈ multiplierSet O r
      have he : (Fin.append x.val ![u.1,u.2] (Fin.natAdd (D.source j).arity 0),
          Fin.append x.val ![u.1,u.2] (Fin.natAdd (D.source j).arity 1)) = u :=
        Prod.ext (Fin.append_right x.val ![u.1,u.2] (0 : Fin 2))
          (Fin.append_right x.val ![u.1,u.2] (1 : Fin 2))
      exact he.symm ▸ hu
    · exact hpiece 0 ⟨t, ht, h⟩

private theorem steps_preserve_nonempty {X : Type*} {rel : X → X → Prop} (P : X → Prop)
    (hrel : ∀ {U V}, rel U V → (P U ↔ P V)) {l : ℕ} {U V : X}
    (h : BlowupSteps rel l U V) : P U ↔ P V := by
  induction l generalizing U with
  | zero =>
    have he : U = V := h
    rw [he]
  | succ l ih =>
    obtain ⟨W, hUW, hWV⟩ := h
    exact (hrel hUW).trans (ih hWV)

private theorem MuRVObject.Isomorphic.nonempty_iff {U V : MuRVObject M₀ S k}
    (h : U.Isomorphic V) : U.carrier.Nonempty ↔ V.carrier.Nonempty := by
  obtain ⟨f⟩ := h
  exact ⟨fun ⟨x,hx⟩ => ⟨_, (f.toEquiv ⟨x,hx⟩).property⟩,
    fun ⟨y,hy⟩ => ⟨_, (f.toEquiv.symm ⟨y,hy⟩).property⟩⟩

theorem isp_nonempty_iff {U V : MuRVObject M₀ S k} (h : Isp U V)
    (hsmall : ∃ t : RV0 O, t ≠ 0 ∧ unsignedValue O t < 1) :
    U.carrier.Nonempty ↔ V.carrier.Nonempty := by
  have step {U V : MuRVObject M₀ S k} (h : BlowupStep U V) :
      U.carrier.Nonempty ↔ V.carrier.Nonempty := by
    cases k with
    | zero => exact False.elim h
    | succ k =>
      obtain ⟨D, _, rfl⟩ := h
      exact (blowupResult_nonempty_iff D hsmall).symm
  obtain ⟨U', V', _, _, hU, hV, hUV⟩ := h
  exact (steps_preserve_nonempty (fun X => X.carrier.Nonempty) step hU).trans
    ((MuRVObject.Isomorphic.nonempty_iff hUV).trans (steps_preserve_nonempty (fun X => X.carrier.Nonempty) step hV).symm)

theorem ispDb_nonempty_iff {U V : (muRVdb M₀ S).Obj k} (h : IspDb U V)
    (hsmall : ∃ t : RV0 O, t ≠ 0 ∧ unsignedValue O t < 1) :
    U.1.carrier.Nonempty ↔ V.1.carrier.Nonempty := by
  have step {U V : (muRVdb M₀ S).Obj k} (h : DbBlowupStep U V) :
      U.1.carrier.Nonempty ↔ V.1.carrier.Nonempty := by
    cases k with
    | zero => exact False.elim h
    | succ k =>
      obtain ⟨D, _, he⟩ := h
      rw [he]
      exact (blowupResult_nonempty_iff D hsmall).symm
  obtain ⟨U', V', _, _, hU, hV, hUV⟩ := h
  exact (steps_preserve_nonempty (fun X => X.1.carrier.Nonempty) step hU).trans
    ((MuRVObject.Isomorphic.nonempty_iff hUV).trans (steps_preserve_nonempty (fun X => X.1.carrier.Nonempty) step hV).symm)

namespace DefFnRep

@[expose] def sharpSum (R : DefFnRep S A) : (muVF S).Semiring :=
  ∑ J : Finset (Fin R.m), (muVF S).cls (R.patternPair J).sharp

@[expose] def fiberSum (R : DefFnRep S A) (a : Fin n → K) : (muRV M₀ (baseAt S a)).Semiring :=
  ∑ i : Fin (R.m+1), (muRV M₀ (baseAt S a)).cls (R.fiberComponent a i)

@[expose] def properSharpSum {F : OrderedFieldTerms L}
    (cov : CovarianceInputs (L := L) O P F) (R : DefFnRep S A)
    (hp : ∀ J, IsProperInvariantPair (L := L) (P := P) (R.patternPair J).carrier (R.patternPair J).form) :
    (muVFDiamond S).Semiring :=
  ∑ J : Finset (Fin R.m), (muVFDiamond S).cls
    ⟨(R.patternPair J).sharp,
      (R.patternPair J).sharp_isProperInvariantObject cov ((hp J).isProperInvariant_formGraph cov)⟩

@[expose] def properFiberSum (R : DefFnRep S A)
    (hp : ∀ J, IsProperInvariantPair (L := L) (P := P) (R.patternPair J).carrier (R.patternPair J).form)
    (a : Fin n → K) : (muRVdb M₀ (baseAt S a)).Semiring :=
  ∑ J : Finset (Fin R.m), (muRVdb M₀ (baseAt S a)).cls
    ⟨(R.patternPair J).fiberComponent a J.card,
      (R.patternPair J).proper_fiberComponent_doublyBounded a (hp J) J.card⟩

private theorem ofContractionPair_fiberSum (Q : ContractionPair S n m k)
    (hA : ∀ x ∈ Q.carrier, x.1 ∈ A)
    (a : Fin n → K) (I : RVAlgebraInputs (baseAt S a)) :
    (ofContractionPair Q hA).fiberSum a = (muRV M₀ (baseAt S a)).cls (Q.fiberComponent a k) := by
  classical
  let R := ofContractionPair Q hA
  change (∑ i : Fin (k+1), (muRV M₀ (baseAt S a)).cls (R.fiberComponent a i.val)) = _
  rw [Finset.sum_eq_single (Fin.last k)]
  · exact (GradedScissors.cls_eq_of_iso (C := muRV M₀ (baseAt S a))
      (ofContractionPair_fiber_iso Q hA a I.toRVRegularityInputs)).symm
  · intro i _ hi
    exact GradedScissors.cls_eq_zero
      ((R.fiberLe a).degreeSet_eq_empty_of_ne_zero (ofContractionPair_labels_ne_zero Q hA a)
        (fun h => hi (Fin.ext h)))
  · exact fun h => (h (Finset.mem_univ _)).elim

private theorem properSharpSum_top {F : OrderedFieldTerms L}
    (cov : CovarianceInputs (L := L) O P F) (R : DefFnRep S A)
    (hp : ∀ J, IsProperInvariantPair (L := L) (P := P) (R.patternPair J).carrier (R.patternPair J).form)
    (hn : ∀ a (x : (R.fiberLe a).carrier) j, (R.fiberLe a).label x j ≠ 0) :
    R.properSharpSum cov hp = (muVFDiamond S).cls ⟨(R.patternPair Finset.univ).sharp,
      (R.patternPair Finset.univ).sharp_isProperInvariantObject cov
        ((hp Finset.univ).isProperInvariant_formGraph cov)⟩ := by
  classical
  unfold properSharpSum
  rw [Finset.sum_eq_single Finset.univ]
  · intro J _ hJ
    apply GradedScissors.cls_eq_zero
    exact Set.eq_empty_of_forall_notMem fun p hp =>
      R.patternFiber_empty_of_ne_univ _ (hn _) J hJ _ hp.1
  · exact fun h => (h (Finset.mem_univ _)).elim

private theorem ofContractionPair_properSharpSum {F : OrderedFieldTerms L}
    (cov : CovarianceInputs (L := L) O P F) (prep : PreparationInputs S)
    (Q : ContractionPair S n m k) (hA : ∀ x ∈ Q.carrier, x.1 ∈ A)
    (hp : IsProperInvariantPair (L := L) (P := P) Q.carrier Q.form) :
    (ofContractionPair Q hA).properSharpSum cov (ofContractionPair_proper cov Q hA hp) =
      (muVFDiamond S).cls ⟨Q.sharp,
        Q.sharp_isProperInvariantObject cov (hp.isProperInvariant_formGraph cov)⟩ := by
  rw [properSharpSum_top cov _ _ (ofContractionPair_labels_ne_zero Q hA)]
  exact ofTerminal_outer_diamond_class cov prep Q.graphFamily (Equiv.refl _) (Fin.last m) _ _
    (hp.isProperInvariant_formGraph cov) rfl Q.sharp (Equiv.refl _) _
    (ofContractionPair_sharp_chart Q) (ofContractionPair_sharp_form Q) _

private theorem sharpSum_top (R : DefFnRep S A)
    (hn : ∀ a (x : (R.fiberLe a).carrier) j, (R.fiberLe a).label x j ≠ 0) :
    R.sharpSum = (muVF S).cls (R.patternPair Finset.univ).sharp := by
  classical
  unfold sharpSum
  rw [Finset.sum_eq_single Finset.univ]
  · intro J _ hJ
    apply GradedScissors.cls_eq_zero
    exact Set.eq_empty_of_forall_notMem fun p hp =>
      R.patternFiber_empty_of_ne_univ _ (hn _) J hJ _ hp.1
  · exact fun h => (h (Finset.mem_univ _)).elim

private theorem fiberSum_top (R : DefFnRep S A)
    (hn : ∀ a (x : (R.fiberLe a).carrier) j, (R.fiberLe a).label x j ≠ 0)
    (a : Fin n → K) (I : RVAlgebraInputs (baseAt S a)) :
    R.fiberSum a = (muRV M₀ (baseAt S a)).cls
      ((R.patternPair Finset.univ).fiberComponent a (Finset.univ : Finset (Fin R.m)).card) := by
  classical
  rw [fiberSum, R.fiberClass_eq_sum_patterns a I, Finset.sum_eq_single Finset.univ]
  · intro J _ hJ
    apply GradedScissors.cls_eq_zero
    exact Set.eq_empty_of_forall_notMem fun t ht =>
      R.patternFiber_empty_of_ne_univ a (hn a) J hJ _ ht.1
  · exact fun h => (h (Finset.mem_univ _)).elim

end DefFnRep

variable (H : IntegrationBaseInputs S)
  (fibers : ∀ {r : ℕ} (a : Fin r → K), IntegrationBaseInputs (baseAt S a))
  (cov : CovarianceInputs (L := L) O P H.rv.terms)

include H fibers cov in
private theorem exists_sum_full_rep {ι : Type*} {r : ι → ℕ}
    (Q : ∀ j, ContractionPair S n (r j) k)
    (qA : ∀ j x, x ∈ (Q j).carrier → x.1 ∈ A) (s : Finset ι) :
    ∃ R : DefFnRep S A, R.m = k ∧
      (∀ a (x : (R.fiberLe a).carrier) j, (R.fiberLe a).label x j ≠ 0) ∧
      R.sharpSum = ∑ j ∈ s, (muVF S).cls (Q j).sharp ∧
      (∀ a, R.fiberSum a = ∑ j ∈ s, (muRV M₀ (baseAt S a)).cls ((Q j).fiberComponent a k)) ∧
      ∀ hp : ∀ j, IsProperInvariantPair (L := L) (P := P) (Q j).carrier (Q j).form,
        ∃ hR : ∀ J, IsProperInvariantPair (L := L) (P := P)
            (R.patternPair J).carrier (R.patternPair J).form,
          R.properSharpSum cov hR = ∑ j ∈ s, (muVFDiamond S).cls
            ⟨(Q j).sharp, (Q j).sharp_isProperInvariantObject cov ((hp j).isProperInvariant_formGraph cov)⟩ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    let Q₀ : ContractionPair S n k k := ContractionPair.empty n k
    let hA : ∀ x ∈ Q₀.carrier, x.1 ∈ A := fun _ hx => hx.elim
    let R := DefFnRep.ofContractionPair Q₀ hA
    refine ⟨R, rfl, DefFnRep.ofContractionPair_labels_ne_zero Q₀ hA, ?_, ?_, fun _ => ?_⟩
    · rw [Finset.sum_empty]
      refine (DefFnRep.ofContractionPair_sharp_sum Q₀ hA H.dim).trans ?_
      apply GradedScissors.cls_eq_zero
      exact Set.eq_empty_of_forall_notMem fun _ h => by obtain ⟨_, hx, _⟩ := h.1; exact hx.elim
    · intro a
      rw [Finset.sum_empty, DefFnRep.ofContractionPair_fiberSum Q₀ hA a (fibers a).rv]
      apply GradedScissors.cls_eq_zero
      exact Set.eq_empty_of_forall_notMem fun _ h => by obtain ⟨_, hx, _⟩ := h.1; exact hx.elim
    · let hp : IsProperInvariantPair (L := L) (P := P) Q₀.carrier Q₀.form :=
        properInvariantPair_empty Q₀.form
      refine ⟨DefFnRep.ofContractionPair_proper cov Q₀ hA hp, ?_⟩
      rw [Finset.sum_empty, DefFnRep.ofContractionPair_properSharpSum cov H.prep Q₀ hA hp]
      apply GradedScissors.cls_eq_zero
      exact Set.eq_empty_of_forall_notMem fun _ h => by obtain ⟨_, hx, _⟩ := h.1; exact hx.elim
  | @insert j s hj ih =>
    obtain ⟨R, hRk, hRn, hRs, hRf, hRp⟩ := ih
    let T := DefFnRep.ofContractionPair (Q j) (qA j)
    have hTk : T.m = k := rfl
    refine ⟨T.add R, by change max T.m R.m = k; rw [hTk, hRk, max_self],
      DefFnRep.add_labels_ne_zero T R (hTk.trans hRk.symm)
        (DefFnRep.ofContractionPair_labels_ne_zero (Q j) (qA j)) hRn, ?_, ?_, fun hp => ?_⟩
    · rw [Finset.sum_insert hj, DefFnRep.sharpSum, DefFnRep.sum_patternSharp_add _ _ H.dim]
      exact congrArg₂ (· + ·) (DefFnRep.ofContractionPair_sharp_sum (Q j) (qA j) H.dim) hRs
    · intro a
      rw [Finset.sum_insert hj, DefFnRep.fiberSum, DefFnRep.fiberClass_add _ _ a (fibers a).rv.toRVRegularityInputs]
      exact congrArg₂ (· + ·) (DefFnRep.ofContractionPair_fiberSum (Q j) (qA j) a (fibers a).rv) (hRf a)
    · obtain ⟨hRp, hRs⟩ := hRp hp
      let hTp := DefFnRep.ofContractionPair_proper cov (Q j) (qA j) (hp j)
      let hp' := DefFnRep.add_patternPair_proper cov T R hTp hRp
      refine ⟨hp', ?_⟩
      rw [Finset.sum_insert hj, DefFnRep.properSharpSum, DefFnRep.sum_patternSharp_add_diamond cov T R
        (fun J => (T.patternPair J).sharp_isProperInvariantObject cov ((hTp J).isProperInvariant_formGraph cov))
        (fun J => (R.patternPair J).sharp_isProperInvariantObject cov ((hRp J).isProperInvariant_formGraph cov))
        (fun J => ((T.add R).patternPair J).sharp_isProperInvariantObject cov ((hp' J).isProperInvariant_formGraph cov))]
      exact congrArg₂ (· + ·) (DefFnRep.ofContractionPair_properSharpSum cov H.prep (Q j) (qA j) (hp j)) hRs

include H fibers cov in
theorem exists_sum_contractionPair {ι : Type*} {r : ι → ℕ}
    (Q : ∀ j, ContractionPair S n (r j) k)
    (qA : ∀ j x, x ∈ (Q j).carrier → x.1 ∈ A) (s : Finset ι) :
    ∃ (m : ℕ) (T : ContractionPair S n m k),
      (∀ x ∈ T.carrier, x.1 ∈ A) ∧
      (muVF S).cls T.sharp = ∑ j ∈ s, (muVF S).cls (Q j).sharp ∧
      (∀ a, (muRV M₀ (baseAt S a)).cls (T.fiberComponent a k) =
        ∑ j ∈ s, (muRV M₀ (baseAt S a)).cls ((Q j).fiberComponent a k)) ∧
      ∀ hp : ∀ j, IsProperInvariantPair (L := L) (P := P) (Q j).carrier (Q j).form,
        ∃ hT : IsProperInvariantPair (L := L) (P := P) T.carrier T.form,
          (muVFDiamond S).cls ⟨T.sharp, T.sharp_isProperInvariantObject cov (hT.isProperInvariant_formGraph cov)⟩ =
            ∑ j ∈ s, (muVFDiamond S).cls
              ⟨(Q j).sharp, (Q j).sharp_isProperInvariantObject cov ((hp j).isProperInvariant_formGraph cov)⟩ ∧
          ∀ a, (muRVdb M₀ (baseAt S a)).cls
            ⟨T.fiberComponent a k, T.proper_fiberComponent_doublyBounded a hT k⟩ =
              ∑ j ∈ s, (muRVdb M₀ (baseAt S a)).cls
                ⟨(Q j).fiberComponent a k, (Q j).proper_fiberComponent_doublyBounded a (hp j) k⟩ := by
  obtain ⟨R, hk, hn, hsharp, hfiber, hp⟩ := exists_sum_full_rep H fibers cov Q qA s
  let J : Finset (Fin R.m) := Finset.univ
  have hJ : J.card = k := (Finset.card_univ.trans (Fintype.card_fin _)).trans hk
  generalize he : J.card = i at hJ
  clear hk
  subst k
  cases he
  refine ⟨_, R.patternPair J, fun x hx => R.subset _ hx.1,
    (DefFnRep.sharpSum_top R hn).symm.trans hsharp,
    fun a => (DefFnRep.fiberSum_top R hn a (fibers a).rv).symm.trans (hfiber a), fun h => ?_⟩
  obtain ⟨hR, hs⟩ := hp h
  refine ⟨hR J, (DefFnRep.properSharpSum_top cov R hR hn).symm.trans hs, fun a => ?_⟩
  apply forgetBoundedClass_injective (fibers a).rv
  rw [map_sum]
  refine (forgetBoundedClass_cls (fibers a).rv _).trans
    (((DefFnRep.fiberSum_top R hn a (fibers a).rv).symm.trans (hfiber a)).trans ?_)
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (forgetBoundedClass_cls (fibers a).rv (k := J.card)
    ⟨(Q j).fiberComponent a J.card, (Q j).proper_fiberComponent_doublyBounded a (h j) J.card⟩).symm

namespace DefFnRep

private theorem sum_by_card {M : Type*} [AddCommMonoid M] (R : DefFnRep S A)
    (b : ℕ) (hb : R.m ≤ b) (f : Finset (Fin R.m) → M) :
    (∑ J, f J) = ∑ d : Fin (b+1), ∑ J : {J : Finset (Fin R.m) // J.card = d.val}, f J.val := by
  classical
  let deg (J : Finset (Fin R.m)) : Fin (b + 1) :=
    ⟨J.card, Nat.lt_succ_of_le ((J.card_le_univ.trans_eq (Fintype.card_fin _)).trans hb)⟩
  refine (Finset.sum_fiberwise_of_maps_to (fun J _ => Finset.mem_univ (deg J)) f).symm.trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  have hf : Finset.univ.filter (fun J => deg J = i) =
      Finset.univ.filter (fun J => J.card = i.val) := by
    ext J
    simp [deg, Fin.ext_iff]
  rw [hf, ← Finset.sum_subtype_eq_sum_filter]
  simp

private def patternPairDegree (R : DefFnRep S A) (d : ℕ)
    (J : {J : Finset (Fin R.m) // J.card = d}) : ContractionPair S n (J.val.card+R.l) d :=
  cast (congrArg (ContractionPair S n (J.val.card+R.l)) J.property) (R.patternPair J.val)

include H fibers cov in
theorem exists_degree_pairs (R : DefFnRep S A) (b : ℕ) (hb : R.m ≤ b) :
    ∃ (r : Fin (b+1) → ℕ) (Q : ∀ i : Fin (b+1), ContractionPair S n (r i) i.val),
      (∀ i x, x ∈ (Q i).carrier → x.1 ∈ A) ∧
      R.sharpSum = ∑ i, (muVF S).cls (Q i).sharp ∧
      (∀ a, R.fiberSum a = ∑ i, (muRV M₀ (baseAt S a)).cls ((Q i).fiberComponent a i.val)) ∧
      ∀ h : ∀ J, IsProperInvariantPair (L := L) (P := P) (R.patternPair J).carrier (R.patternPair J).form,
        ∃ hQ : ∀ i, IsProperInvariantPair (L := L) (P := P) (Q i).carrier (Q i).form,
          R.properSharpSum cov h = ∑ i, (muVFDiamond S).cls
            ⟨(Q i).sharp, (Q i).sharp_isProperInvariantObject cov ((hQ i).isProperInvariant_formGraph cov)⟩ ∧
          ∀ a, R.properFiberSum h a = ∑ i, (muRVdb M₀ (baseAt S a)).cls
            ⟨(Q i).fiberComponent a i.val, (Q i).proper_fiberComponent_doublyBounded a (hQ i) i.val⟩ := by
  classical
  have ex (k : ℕ) := exists_sum_contractionPair H fibers cov (R.patternPairDegree k)
    (A := A) (fun J => by rcases J with ⟨J, hJ⟩; subst k; exact fun x hx => R.subset _ hx.1)
    Finset.univ
  choose r Q hA hsharp hfiber hProper using fun i : Fin (b+1) => ex i.val
  refine ⟨r, Q, hA, ?_, ?_, fun h => ?_⟩
  · rw [sharpSum, R.sum_by_card b hb]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsharp i]
    exact Finset.sum_congr rfl fun J _ => by
      rcases J with ⟨J, hJ⟩
      cases i
      cases hJ
      rfl
  · intro a
    rw [fiberSum, R.fiberClass_eq_sum_patterns a (fibers a).rv, R.sum_by_card b hb]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hfiber i a]
    exact Finset.sum_congr rfl fun J _ => by rcases J with ⟨J, hJ⟩; cases i; cases hJ; rfl
  · have hp (d : ℕ) (J : {J : Finset (Fin R.m) // J.card = d}) :
        IsProperInvariantPair (L := L) (P := P) (R.patternPairDegree d J).carrier
          (R.patternPairDegree d J).form := by
      rcases J with ⟨J, hJ⟩
      subst d
      exact h J
    choose hQ hQs hQf using fun i : Fin (b+1) => hProper i (hp i.val)
    refine ⟨hQ, ?_, fun a => ?_⟩
    · rw [properSharpSum, R.sum_by_card b hb]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hQs i]
      exact Finset.sum_congr rfl fun J _ => by rcases J with ⟨J, hJ⟩; cases i; cases hJ; rfl
    · rw [properFiberSum, R.sum_by_card b hb]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hQf i a]
      exact Finset.sum_congr rfl fun J _ => by rcases J with ⟨J, hJ⟩; cases i; cases hJ; rfl

end DefFnRep

private theorem graded_sum_component {C : GradedScissors.{u}} (P : GradedScissors.PlusProducts C)
    {b : ℕ} (U : ∀ i : Fin (b+1), C.Obj i.val) (i : Fin (b+1)) :
    P.toPlusGraded (∑ j, C.cls (U j)) i.val = C.lpcls (U i) := by
  classical
  rw [map_sum, DFinsupp.finsetSum_apply, Finset.sum_eq_single i]
  · rw [P.toPlusGraded_cls, DirectSum.of_eq_same]
  · intro j _ hj
    rw [P.toPlusGraded_cls, DirectSum.of_eq_of_ne]
    exact fun h => hj (Fin.ext h.symm)
  · exact fun h => (h (Finset.mem_univ _)).elim

private theorem ispSum_degree (I : RVAlgebraInputs S) {b : ℕ}
    (U V : ∀ i : Fin (b+1), MuRVObject M₀ S i.val)
    (h : (ispRingCon S).mk' (∑ i, (muRV M₀ S).cls (U i)) =
      (ispRingCon S).mk' (∑ i, (muRV M₀ S).cls (V i))) (i : Fin (b+1)) : Isp (U i) (V i) := by
  classical
  let P := muRVPlusProducts I.laws I.sat
  obtain ⟨c, hc⟩ := lemma_5_9_graded I
  have hle : ispRingCon S ≤ c := by
    apply RingCon.ringConGen_le.mpr
    rintro _ _ ⟨d, U, V, hi, rfl, rfl⟩
    apply (hc _ _).mpr
    intro k
    change IspLevel k (P.toPlusGraded ((muRV M₀ S).cls U) k) (P.toPlusGraded ((muRV M₀ S).cls V) k)
    rw [P.toPlusGraded_cls U, P.toPlusGraded_cls V]
    by_cases hd : k = d
    · subst k
      simp only [DirectSum.of_eq_same]
      exact ⟨U, V, rfl, rfl, hi⟩
    · rw [DirectSum.of_eq_of_ne _ _ _ hd, DirectSum.of_eq_of_ne _ _ _ hd]
      exact ((lemma_5_9 I k).choose_spec _ _).mp ((lemma_5_9 I k).choose.refl _)
  have hr := (hc _ _).mp (hle ((RingCon.eq _).mp h)) i.val
  change IspLevel i.val (P.toPlusGraded _ i.val) (P.toPlusGraded _ i.val) at hr
  rw [graded_sum_component P U i, graded_sum_component P V i] at hr
  obtain ⟨U', V', hU, hV, hUV⟩ := hr
  exact corollary_5_7 I hU hV hUV

private theorem ispDbSum_degree (H : IntegrationBaseInputs S) {b : ℕ}
    (U V : ∀ i : Fin (b+1), (muRVdb M₀ S).Obj i.val)
    (h : (ispDbRingCon S).mk' (∑ i, (muRVdb M₀ S).cls (U i)) =
      (ispDbRingCon S).mk' (∑ i, (muRVdb M₀ S).cls (V i))) (i : Fin (b+1)) :
    IspDb (U i) (V i) := by
  classical
  have hr := (ispDbRingCon_eq_IspLevels H _ _).mp ((RingCon.eq _).mp h) i.val
  rw [graded_sum_component _ U i, graded_sum_component _ V i] at hr
  obtain ⟨U', V', hU, hV, hUV⟩ := hr
  exact corollary_5_7_db H.rv hU hV hUV

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem exists_smallRV (hnontrivial : ∃ c : K, c ≠ 0 ∧ O.valuation c < 1) :
    ∃ t : RV0 O, t ≠ 0 ∧ unsignedValue O t < 1 := by
  obtain ⟨c, hc, hlt⟩ := hnontrivial
  exact ⟨rv O c, fun h => hc ((rv_eq_zero_iff O).mp h), by rwa [unsignedValue_rv]⟩

include H fibers cov in
theorem DefFnRep.sharpSum_integral_congr (R T : DefFnRep S A) (h : R.Equiv T) :
    (theorem_5_28_graded H fibers cov).choose R.sharpSum =
      (theorem_5_28_graded H fibers cov).choose T.sharpSum := by
  classical
  obtain ⟨N, hN, hsmall, hval⟩ := h
  let b := max R.m T.m
  obtain ⟨_, Q, hQA, hQ, hQf, _⟩ := R.exists_degree_pairs H fibers cov b (le_max_left _ _)
  obtain ⟨_, U, hUA, hU, hUf, _⟩ := T.exists_degree_pairs H fibers cov b (le_max_right _ _)
  rw [hQ, hU, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  let Q' := (Q i).restrictBase Nᶜ hN.not
  let U' := (U i).restrictBase Nᶜ hN.not
  rw [← (Q i).sharp_restrictBase_class N hN hsmall H.dim,
    ← (U i).sharp_restrictBase_class N hN hsmall H.dim]
  have hf (a : Fin n → K) (ha : a ∈ A) (haN : a ∉ N) :
      Isp (Q'.fiberComponent a i.val) (U'.fiberComponent a i.val) := by
    have hv := hval a ha haN
    change (ispRingCon (baseAt S a)).mk' (R.fiberSum a) =
      (ispRingCon (baseAt S a)).mk' (T.fiberSum a) at hv
    rw [hQf a, hUf a] at hv
    have hQ' : Q'.fiberComponent a i.val = (Q i).fiberComponent a i.val :=
      Q'.fiberComponent_congr (Q i) a fun t =>
        ((Q i).restrictBase_graphFamily Nᶜ hN.not (a,t)).trans (and_iff_left haN)
    have hU' : U'.fiberComponent a i.val = (U i).fiberComponent a i.val :=
      U'.fiberComponent_congr (U i) a fun t =>
        ((U i).restrictBase_graphFamily Nᶜ hN.not (a,t)).trans (and_iff_left haN)
    rw [hQ', hU']
    exact ispSum_degree (fibers a).rv (fun j => (Q j).fiberComponent a j.val)
      (fun j => (U j).fiberComponent a j.val) hv i
  have hproj : Prod.fst '' Q'.carrier = Prod.fst '' U'.carrier := by
    ext a
    have hs (h : a ∈ Prod.fst '' Q'.carrier ∪ Prod.fst '' U'.carrier) : a ∈ A ∧ a ∉ N := by
      rcases h with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      · exact ⟨hQA _ _ hx.1, hx.2⟩
      · exact ⟨hUA _ _ hx.1, hx.2⟩
    by_cases h : a ∈ Prod.fst '' Q'.carrier ∪ Prod.fst '' U'.carrier
    · rw [Q'.mem_projection_iff, U'.mem_projection_iff]
      exact isp_nonempty_iff (hf a (hs h).1 (hs h).2) (exists_smallRV cov.section2.nontrivial)
    · exact ⟨fun ha => (h (Or.inl ha)).elim, fun ha => (h (Or.inr ha)).elim⟩
  let I := H.toComparisonInputs cov
  obtain ⟨C⟩ := Q'.exists_pseudo I.head (Equiv.refl _)
  obtain ⟨D⟩ := U'.exists_pseudo I.head (Equiv.refl _)
  rw [Q'.integral_sharp H fibers cov C, U'.integral_sharp H fibers cov D]
  apply (ispRingCon S).eq.mpr
  apply RingCon.le_ringConGen
  refine ⟨_, _, _, Q'.lemma_5_16 I (fun a => (fibers a).toComparisonInputs cov) U' hproj ?_ C D, rfl, rfl⟩
  rintro _ ⟨x, hx, rfl⟩
  exact hf x.1 (hQA _ _ hx.1) hx.2

include H fibers cov in
theorem DefFnRep.properSharpSum_integral_congr (R T : DefFnRep S A)
    (hR : ∀ J, IsProperInvariantPair (L := L) (P := P) (R.patternPair J).carrier (R.patternPair J).form)
    (hT : ∀ J, IsProperInvariantPair (L := L) (P := P) (T.patternPair J).carrier (T.patternPair J).form)
    (h : ∀ a ∈ A, (ispDbRingCon (baseAt S a)).mk' (R.properFiberSum hR a) =
      (ispDbRingCon (baseAt S a)).mk' (T.properFiberSum hT a)) :
    (theorem_5_28_db_graded H fibers cov).choose (R.properSharpSum cov hR) =
      (theorem_5_28_db_graded H fibers cov).choose (T.properSharpSum cov hT) := by
  classical
  let b := max R.m T.m
  obtain ⟨_, Q, hQA, _, _, hpQ⟩ := R.exists_degree_pairs H fibers cov b (le_max_left _ _)
  obtain ⟨_, U, hUA, _, _, hpU⟩ := T.exists_degree_pairs H fibers cov b (le_max_right _ _)
  obtain ⟨hQp, hQs, hQf⟩ := hpQ hR
  obtain ⟨hUp, hUs, hUf⟩ := hpU hT
  rw [hQs, hUs, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  let Q' := Q i
  let U' := U i
  let F (a : Fin n → K) (j : Fin (b+1)) : (muRVdb M₀ (baseAt S a)).Obj j.val :=
    ⟨(Q j).fiberComponent a j.val, (Q j).proper_fiberComponent_doublyBounded a (hQp j) j.val⟩
  let G (a : Fin n → K) (j : Fin (b+1)) : (muRVdb M₀ (baseAt S a)).Obj j.val :=
    ⟨(U j).fiberComponent a j.val, (U j).proper_fiberComponent_doublyBounded a (hUp j) j.val⟩
  have hf (a : Fin n → K) (ha : a ∈ A) : IspDb (F a i) (G a i) := by
    have hv := h a ha
    rw [hQf a, hUf a] at hv
    exact ispDbSum_degree (fibers a) (F a) (G a) hv i
  have hproj : Prod.fst '' Q'.carrier = Prod.fst '' U'.carrier := by
    ext a
    have hs (h : a ∈ Prod.fst '' Q'.carrier ∪ Prod.fst '' U'.carrier) : a ∈ A := by
      rcases h with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      · exact hQA _ _ hx
      · exact hUA _ _ hx
    by_cases h : a ∈ Prod.fst '' Q'.carrier ∪ Prod.fst '' U'.carrier
    · rw [Q'.mem_projection_iff, U'.mem_projection_iff]
      exact ispDb_nonempty_iff (hf a (hs h)) (exists_smallRV cov.section2.nontrivial)
    · exact ⟨fun ha => (h (Or.inl ha)).elim, fun ha => (h (Or.inr ha)).elim⟩
  let I := H.toComparisonInputs cov
  obtain ⟨C⟩ := Q'.lemma_5_14 cov H.prep H.lift.baseVFPoints (hQp i) (Equiv.refl _)
  obtain ⟨D⟩ := U'.lemma_5_14 cov H.prep H.lift.baseVFPoints (hUp i) (Equiv.refl _)
  rw [Q'.integral_sharp_db H fibers cov (hQp i) C _, U'.integral_sharp_db H fibers cov (hUp i) D _]
  apply (ispDbRingCon S).eq.mpr
  apply RingCon.le_ringConGen
  refine ⟨_, _, _, Q'.lemma_5_16_db I (fun a => (fibers a).toComparisonInputs cov) U' hproj
    (hQp i) (hUp i) ?_ C D, rfl, rfl⟩
  rintro _ ⟨x, hx, rfl⟩
  exact hf x.1 (hQA _ _ hx)

end IntegrationTCVF.Section5

end

/-! ## Integrals and semimodule structures -/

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

section

/-- The order topology used in the fiber integral and pushforward formulas. -/
local instance instPreorderTopologyIntegrals : TopologicalSpace K := Preorder.topology K

end

local instance instPreorderTopologyIntegralSemimodules : TopologicalSpace K := Preorder.topology K

/-- Definition 5.31. The class of the union of the sharp fibers with the induced form.
On pattern J the first n VF coordinates are the base point and the last |J| lift
the structural labels. The sharp object stores the form as its final RV tag. -/
@[expose] def DefFnRep.liftClass (R : DefFnRep S A) : (muVF S).Semiring :=
  ∑ J : Finset (Fin R.m), (muVF S).cls (R.patternPair J).sharp

variable (H : IntegrationBaseInputs S)
  (fibers : ∀ {r : ℕ} (a : Fin r → K), IntegrationBaseInputs (baseAt S a))
  (cov : CovarianceInputs (L := L) O P H.rv.terms)

@[expose] def DefFnRep.integral (R : DefFnRep S A) : IspQuotient S :=
  (theorem_5_28_graded H fibers cov).choose R.liftClass

include H fibers cov in
theorem DefFnRep.integral_congr {R T : DefFnRep S A} (h : R.Equiv T) :
    R.integral H fibers cov = T.integral H fibers cov :=
  R.sharpSum_integral_congr H fibers cov T h

local notation "dimS" => MuVFInputs.toVFDimensionInputs (IntegrationBaseInputs.dim H)
local notation "regs" => (fun a =>
  RVAlgebraInputs.toRVRegularityInputs (IntegrationBaseInputs.rv (fibers a)))

/-- Definition 5.31 on the quotient of representatives. -/
@[expose] def integralOn : DefFn dimS A → IspQuotient S :=
  Quotient.lift (DefFnRep.integral H fibers cov) (fun _ _ => DefFnRep.integral_congr H fibers cov)

include H fibers cov in
theorem integralOn_zero :
    letI _addition := DefFn.instAddCommMonoid dimS regs A
    integralOn H fibers cov (0 : DefFn dimS A) = 0 := by
  letI _addition := DefFn.instAddCommMonoid dimS regs A
  change (DefFnRep.zero A).integral H fibers cov = 0
  unfold DefFnRep.integral DefFnRep.liftClass
  rw [Finset.sum_eq_zero, map_zero]
  intro J _
  apply GradedScissors.cls_eq_zero (C := muVF S)
  exact Set.eq_empty_of_forall_notMem fun p hp => by
    obtain ⟨_, hq, _⟩ := hp.1
    exact hq.1

include H fibers cov in
theorem DefFnRep.integral_add (R T : DefFnRep S A) :
    (R.add T).integral H fibers cov = R.integral H fibers cov + T.integral H fibers cov := by
  unfold DefFnRep.integral DefFnRep.liftClass
  rw [R.sum_patternSharp_add T H.dim, map_add]

include H fibers cov in
theorem integralOn_add :
    letI _addition := DefFn.instAddCommMonoid dimS regs A
    ∀ f g : DefFn dimS A, integralOn H fibers cov (f + g) =
      integralOn H fibers cov f + integralOn H fibers cov g := by
  letI _addition := DefFn.instAddCommMonoid dimS regs A
  intro f g
  refine Quotient.inductionOn₂ f g fun R T => ?_
  exact R.integral_add H fibers cov T

include H fibers cov in
theorem DefFnRep.integral_smulRight (R : DefFnRep S A) {k : ℕ} (W : MuRVObject M₀ S k) :
    (R.smulRight W).integral H fibers cov =
      R.integral H fibers cov * (ispRingCon S).mk' ((muRV M₀ S).cls W) := by
  let e := (theorem_5_28_graded H fibers cov).choose
  change e (R.smulRight W).liftClass = e R.liftClass * _
  unfold DefFnRep.liftClass
  rw [R.sum_patternSharp_smulRight W H.dim, map_mul]
  exact congrArg (e R.liftClass * ·) ((theorem_5_28_graded H fibers cov).choose_spec W)

include H fibers cov in
theorem integralOn_linear :
    letI _scalarSemiring := RingCon.instSemiringQuotient (ispRingCon S)
    letI _addition := DefFn.instAddCommMonoid dimS regs A
    letI _rightModule := DefFn.instModuleOp dimS regs A
    ∃ f : DefFn dimS A →ₗ[(IspQuotient S)ᵐᵒᵖ] IspQuotient S,
      ∀ x, f x = integralOn H fibers cov x := by
  letI _addition := DefFn.instAddCommMonoid dimS regs A
  letI _rightModule := DefFn.instModuleOp dimS regs A
  refine ⟨{ toFun := integralOn H fibers cov
            map_add' := integralOn_add H fibers cov
            map_smul' := ?_ }, fun _ => rfl⟩
  intro q f
  let π := (ispRingCon S).mk'
  let F : (muRV M₀ S).Semiring →+ IspQuotient S :=
    { toFun := fun x => integralOn H fibers cov (MulOpposite.op (π x) • f)
      map_zero' := by rw [map_zero, MulOpposite.op_zero, _rightModule.zero_smul, integralOn_zero]
      map_add' := fun x y => by
        rw [map_add, MulOpposite.op_add, _rightModule.add_smul, integralOn_add] }
  let G := (AddMonoidHom.mulLeft (integralOn H fibers cov f)).comp π.toAddMonoidHom
  have h : F = G := (muRVPlusProducts H.rv.laws H.rv.sat).semiring_addHom_ext
      (f := F) (g := G) fun W => by
    change integralOn H fibers cov (MulOpposite.op (π ((muRV M₀ S).cls W)) • f) =
      integralOn H fibers cov f * π ((muRV M₀ S).cls W)
    refine Quotient.inductionOn f fun R => ?_
    change integralOn H fibers cov (MulOpposite.op (π ((muRV M₀ S).cls W)) •
      (⟦R⟧ : DefFn dimS A)) = R.integral H fibers cov * π ((muRV M₀ S).cls W)
    rw [DefFn.op_smul_mk dimS regs W R]
    exact R.integral_smulRight H fibers cov W
  obtain ⟨x, hx⟩ := (ispRingCon S).mk'_surjective (MulOpposite.unop q)
  have hx' : MulOpposite.op (π x) = q := congrArg MulOpposite.op hx
  have he := DFunLike.congr_fun h x
  change integralOn H fibers cov (MulOpposite.op (π x) • f) =
    integralOn H fibers cov f * π x at he
  rw [hx', hx] at he
  exact he

/-! ## Proper invariant functions -/

/-- A finite graded presentation of proper invariant pairs. On each actual RV chart
we require Section 4's proper invariance of the carrier and proper covariance of
the form. Structural zeros used to pad different degrees are removed first. -/
structure DefFnDiamondRep (S : SortedSubstructure M₀) (A : Set (Fin n → K))
    extends DefFnRep S A where
  proper (J : Finset (Fin toDefFnRep.m)) : IsProperInvariantPair (L := L) (P := P)
    (toDefFnRep.patternPair J).carrier (toDefFnRep.patternPair J).form

/-- Supply the original proper pair directly when its RV coordinates already form
one proper invariant carrier. The extension of ω is used only on that carrier. -/
@[expose] def DefFnDiamondRep.ofProperPair (R : DefFnRep S A)
    (ω : (Fin n → K) × (Fin (R.m + R.l) → RV0 O) → RV0 O)
    (hω : ∀ x : R.carrier, ω x.val = R.form x)
    (hp : IsProperInvariantPair (L := L) (P := P) R.carrier ω) : DefFnDiamondRep S A where
  toDefFnRep := R
  proper := R.patternPair_proper_of_proper ω hω hp

namespace DefFnDiamondRep

/-- The class of the formed fiber before taking the bounded blowup quotient. -/
@[expose] def fiberClass (R : DefFnDiamondRep S A) (a : Fin n → K) : (muRVdb M₀ (baseAt S a)).Semiring :=
  ∑ J : Finset (Fin R.m), ∑ i : Fin (J.card + 1),
    let Q := R.toDefFnRep.patternPair J
    (muRVdb M₀ (baseAt S a)).cls
      ⟨Q.fiberComponent a i, Q.proper_fiberComponent_doublyBounded a (R.proper J) i⟩

theorem forget_fiberClass (R : DefFnDiamondRep S A) (a : Fin n → K)
    (I : RVAlgebraInputs (baseAt S a)) :
    forgetBoundedClass I (R.fiberClass a) =
      ∑ i : Fin (R.m + 1), (muRV M₀ (baseAt S a)).cls (R.toDefFnRep.fiberComponent a i) := by
  classical
  rw [R.toDefFnRep.fiberClass_eq_sum_patterns a I]
  simp only [fiberClass, map_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [Finset.sum_eq_single (Fin.last J.card)]
  · exact forgetBoundedClass_cls I _
  · intro i _ hi
    refine (forgetBoundedClass_cls I _).trans ?_
    exact GradedScissors.cls_eq_zero (C := muRV M₀ (baseAt S a))
      ((R.toDefFnRep.patternPair J).fiberComponent_eq_empty_of_ne a (fun h => hi (Fin.ext h)))
  · exact fun h => (h (Finset.mem_univ _)).elim

theorem fiberClass_eq_of_topIso (R : DefFnDiamondRep S A) (a : Fin n → K)
    (I : RVAlgebraInputs (baseAt S a))
    (hn : ∀ (x : (R.toDefFnRep.fiberLe a).carrier) i, (R.toDefFnRep.fiberLe a).label x i ≠ 0)
    (U : (muRVdb M₀ (baseAt S a)).Obj R.m)
    (hU : U.1.Isomorphic (R.toDefFnRep.fiberComponent a R.m)) :
    R.fiberClass a = (muRVdb M₀ (baseAt S a)).cls U := by
  classical
  let J : Finset (Fin R.m) := Finset.univ
  unfold fiberClass
  rw [Finset.sum_eq_single J]
  · let Q := R.toDefFnRep.patternPair J
    let C := muRVdb M₀ (baseAt S a)
    rw [Finset.sum_eq_single (Fin.last J.card)]
    · have htop (d : ℕ) (hd : d = R.m) (hb : (Q.fiberComponent a d).IsDoublyBounded) :
          C.cls (⟨Q.fiberComponent a d, hb⟩ : C.Obj d) = C.cls U := by
        subst d
        apply GradedScissors.cls_eq_of_iso (C := C)
        exact MuRVObject.isomorphic_trans' I
          (R.toDefFnRep.patternFiber_isomorphic_univ a I.toRVRegularityInputs hn)
          (MuRVObject.isomorphic_symm' I hU)
      exact htop J.card (Finset.card_univ.trans (Fintype.card_fin _)) _
    · intro i _ hi
      apply GradedScissors.cls_eq_zero (C := C)
      exact Q.fiberComponent_eq_empty_of_ne a (fun h => hi (Fin.ext h))
    · exact fun h => (h (Finset.mem_univ _)).elim
  · intro J _ hJ
    refine Finset.sum_eq_zero fun i _ => ?_
    exact (R.toDefFnRep.patternPair J).fiberComponent_db_cls_eq_zero a (R.proper J)
      (R.toDefFnRep.patternFiber_empty_of_ne_univ a hn J hJ)
  · exact fun h => (h (Finset.mem_univ _)).elim

@[expose] def ofTerminal {k l : ℕ} {F₀ : OrderedFieldTerms L} (F : RetainedFieldFamily (O := O) M₀ S n k)
    (e : Fin l ≃ F.tags) (j : F.tags) (cov : CovarianceInputs (L := L) O P F₀)
    (hA : ∀ p : PreparationPoint O (Fin n) F.tags, p ∈ F.carrier → p.1 ∈ A)
    (hw : ∀ p : PreparationPoint O (Fin n) F.tags, p ∈ F.carrier → p.2 j ≠ 0)
    (hF : IsProperInvariant O F.carrier) : DefFnDiamondRep S A :=
  let h := DefFnRep.ofTerminal_proper F e j cov hA hw hF
  DefFnDiamondRep.ofProperPair (DefFnRep.ofTerminal F e j hA hw) _ h.1 h.2

theorem ofTerminal_fiberClass {k l : ℕ} {F₀ : OrderedFieldTerms L}
    (F : RetainedFieldFamily (O := O) M₀ S n k) (e : Fin l ≃ F.tags) (j : F.tags)
    (cov : CovarianceInputs (L := L) O P F₀)
    (hA : ∀ p : PreparationPoint O (Fin n) F.tags, p ∈ F.carrier → p.1 ∈ A)
    (hw : ∀ p : PreparationPoint O (Fin n) F.tags, p ∈ F.carrier → p.2 j ≠ 0)
    (hF : IsProperInvariant O F.carrier) (a : Fin n → K) (I : RVAlgebraInputs (baseAt S a))
    (U : (muRVdb M₀ (baseAt S a)).Obj k) (f : Fin U.1.arity ≃ F.tags)
    (hc : ∀ x, x ∈ U.1.carrier ↔ (a, x ∘ f.symm) ∈ F.carrier ∧ ∀ i, x (f.symm (F.select i)) ≠ 0)
    (hl : ∀ x : U.1.carrier, U.1.label x = x.val ∘ f.symm ∘ F.select)
    (hf : ∀ x : U.1.carrier, U.1.form x = x.val (f.symm j)) :
    (ofTerminal F e j cov hA hw hF).fiberClass a = (muRVdb M₀ (baseAt S a)).cls U := by
  apply fiberClass_eq_of_topIso _ a I (DefFnRep.ofTerminal_labels_ne_zero F e j hA hw a)
  exact DefFnRep.ofTerminal_fiber_isomorphic F e j hA hw a I.toRVRegularityInputs U.1 f hc hl hf

/-- A bounded measured terminal family has a proper representative of its top-degree classes. -/
theorem exists_terminal_rep {k l : ℕ} (F : RetainedFieldFamily (O := O) M₀ S n k)
    (e : Fin l ≃ F.tags) (j : F.tags)
    (cov : CovarianceInputs (L := L) O P H.rv.terms)
    (hA : ∀ p : PreparationPoint O (Fin n) F.tags, p ∈ F.carrier → p.1 ∈ A)
    (hw : ∀ p : PreparationPoint O (Fin n) F.tags, p ∈ F.carrier → p.2 j ≠ 0)
    (hF : IsProperInvariant O F.carrier) :
    ∃ R : DefFnDiamondRep S A, ∀ (a : Fin n → K) (I : RVAlgebraInputs (baseAt S a))
      (U : (muRVdb M₀ (baseAt S a)).Obj k) (f : Fin U.1.arity ≃ F.tags),
      (∀ x, x ∈ U.1.carrier ↔ (a, x ∘ f.symm) ∈ F.carrier ∧ ∀ i, x (f.symm (F.select i)) ≠ 0) →
      (∀ x : U.1.carrier, U.1.label x = x.val ∘ f.symm ∘ F.select) →
      (∀ x : U.1.carrier, U.1.form x = x.val (f.symm j)) →
      R.fiberClass a = (muRVdb M₀ (baseAt S a)).cls U := by
  exact ⟨ofTerminal F e j cov hA hw hF, ofTerminal_fiberClass F e j cov hA hw hF⟩

@[expose] def value (R : DefFnDiamondRep S A) (a : Fin n → K) : (ispDbRingCon (baseAt S a)).Quotient :=
  (ispDbRingCon (baseAt S a)).mk' (R.fiberClass a)

/-- The empty representative lies in the proper category. -/
@[expose] def zero (A : Set (Fin n → K)) : DefFnDiamondRep S A :=
  ofProperPair (DefFnRep.zero A) (fun _ => 1) (fun x => x.property.elim) (properInvariantPair_empty _)

theorem fiberClass_zero (a : Fin n → K) : (zero (S := S) A).fiberClass a = 0 := by
  apply Finset.sum_eq_zero
  intro J _
  refine Finset.sum_eq_zero fun i _ => ?_
  exact ((zero (S := S) A).toDefFnRep.patternPair J).fiberComponent_db_cls_eq_zero a
    ((zero (S := S) A).proper J) (fun t ⟨_, h, _⟩ => h.1)

theorem value_zero (a : Fin n → K) : (zero (S := S) A).value a = 0 := by
  rw [value, fiberClass_zero, map_zero]

@[expose] def add {F : OrderedFieldTerms L} (cov : CovarianceInputs (L := L) O P F)
    (R T : DefFnDiamondRep S A) : DefFnDiamondRep S A where
  toDefFnRep := R.toDefFnRep.add T.toDefFnRep
  proper := DefFnRep.add_patternPair_proper cov R.toDefFnRep T.toDefFnRep R.proper T.proper

theorem fiberClass_add {F : OrderedFieldTerms L} (cov : CovarianceInputs (L := L) O P F)
    (R T : DefFnDiamondRep S A) (a : Fin n → K) (I : RVAlgebraInputs (baseAt S a)) :
    (add cov R T).fiberClass a = R.fiberClass a + T.fiberClass a := by
  apply forgetBoundedClass_injective I
  rw [map_add, forget_fiberClass, forget_fiberClass, forget_fiberClass]
  exact R.toDefFnRep.fiberClass_add T.toDefFnRep a I.toRVRegularityInputs

theorem exists_sum_fiberClass {F : OrderedFieldTerms L} (cov : CovarianceInputs (L := L) O P F)
    {ι : Type*} (R : ι → DefFnDiamondRep S A) (s : Finset ι)
    (I : ∀ a : Fin n → K, RVAlgebraInputs (baseAt S a)) :
    ∃ T : DefFnDiamondRep S A, ∀ a, T.fiberClass a = ∑ j ∈ s, (R j).fiberClass a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨zero A, fun a => by rw [Finset.sum_empty, fiberClass_zero]⟩
  | @insert j s hj ih =>
    obtain ⟨T, hT⟩ := ih
    exact ⟨add cov (R j) T, fun a => by rw [Finset.sum_insert hj, fiberClass_add cov _ _ a (I a), hT a]⟩

/-- Generic equality in the doubly bounded quotient over the named point. -/
@[expose] def Equiv (R T : DefFnDiamondRep S A) : Prop :=
  ∃ N : Set (Fin n → K), MixedPred S (R := Empty) (fun v _ => v ∈ N) ∧
    VFDimLT (O := O) {x : SortedAssignment (CanonicalSort O) (MixedVariables n (Fin 0)) |
      x .vf ∈ N} n ∧ ∀ a ∈ A, a ∉ N → R.value a = T.value a

include H fibers cov in
/-- The a-definable point argument upgrades generic equality to equality at every point. -/
theorem equiv_iff_value {R T : DefFnDiamondRep S A} :
    R.Equiv T ↔ ∀ a ∈ A, R.value a = T.value a := by
  classical
  constructor
  · rintro ⟨N, hN, hsmall, hval⟩ a ha
    let I := Finset (Fin R.m) ⊕ Finset (Fin T.m)
    let size : I → ℕ := Sum.elim (fun J => J.card + R.l + 1) (fun J => J.card + T.l + 1)
    let G : ∀ j : I, Set ((Fin n → K) × (Fin (size j) → RV0 O))
      | .inl J => (R.toDefFnRep.patternPair J).graphFamily.carrier
      | .inr J => (T.toDefFnRep.patternPair J).graphFamily.carrier
    have hG : ∀ j, MixedPred (J := L) (O := O) (P := P) S (fun v t => (v, t) ∈ G j)
      | .inl J => MixedPred.of_set (R.toDefFnRep.patternPair J).graph
      | .inr J => MixedPred.of_set (T.toDefFnRep.patternPair J).graph
    have hGp : ∀ j, IsProperInvariant O (G j)
      | .inl J => (R.proper J).isProperInvariant_formGraph cov
      | .inr J => (T.proper J).isProperInvariant_formGraph cov
    obtain ⟨c, hc0, hc⟩ := cov.section2.nontrivial
    obtain ⟨b, hb, hbN, hsame⟩ := exists_named_point_same_proper_fibers G hG hGp hc0 hc a
      (fibers a).lift.baseVFPoints hN hsmall
    let hle := baseAt_le_of_vf_mem (S := S) (a := a) hb
    have htransport (U : DefFnDiamondRep S A) (he : ∀ J t,
        (a, t) ∈ (U.toDefFnRep.patternPair J).graphFamily.carrier ↔
          (b, t) ∈ (U.toDefFnRep.patternPair J).graphFamily.carrier) :
        ispDbQuotientBaseChange hle (U.value b) = U.value a := by
      simp only [value, fiberClass, map_sum]
      refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun i _ => ?_
      let Q := U.toDefFnRep.patternPair J
      let W : (muRVdb M₀ (baseAt S b)).Obj i.val :=
        ⟨Q.fiberComponent b i, Q.proper_fiberComponent_doublyBounded b (U.proper J) i⟩
      refine (ispDbQuotientBaseChange_cls hle W).trans ?_
      exact congrArg (fun V => (ispDbRingCon (baseAt S a)).mk' ((muRVdb M₀ (baseAt S a)).cls V))
        (Subtype.ext (Q.baseChange_fiberComponent hle (he J)))
    have hbase (U : DefFnDiamondRep S A) (J : Finset (Fin U.m)) {t}
        (ht : (b, t) ∈ (U.toDefFnRep.patternPair J).graphFamily.carrier) : b ∈ A := by
      obtain ⟨p, hp, he⟩ := ht
      have hpb : p.1 = b := congrArg Prod.fst he
      rw [← hpb]
      exact U.subset _ hp.1
    by_cases hbA : b ∈ A
    · rw [← htransport R (fun J => hsame (.inl J)), ← htransport T (fun J => hsame (.inr J)),
        hval b hbA hbN]
    · have hempty (U : DefFnDiamondRep S A) (he : ∀ J t,
          (a, t) ∈ (U.toDefFnRep.patternPair J).graphFamily.carrier ↔
            (b, t) ∈ (U.toDefFnRep.patternPair J).graphFamily.carrier) : U.value a = 0 := by
        unfold value fiberClass
        have hzero (J : Finset (Fin U.m)) (i : Fin (J.card + 1)) :=
          (U.toDefFnRep.patternPair J).fiberComponent_db_cls_eq_zero (i := i.val) a (U.proper J)
            (fun t ht => hbA (hbase U J ((he J t).mp ht)))
        simp only [hzero, Finset.sum_const_zero, map_zero]
      rw [hempty R (fun J => hsame (.inl J)), hempty T (fun J => hsame (.inr J))]
  · intro h
    exact ⟨∅, ⟨.falsum, fun _ => Iff.rfl⟩, vfDimLT_empty n, fun a ha _ => h a ha⟩

@[expose] def liftClass (R : DefFnDiamondRep S A) : (muVFDiamond S).Semiring :=
  ∑ J : Finset (Fin R.m), (muVFDiamond S).cls
    ⟨(R.toDefFnRep.patternPair J).sharp, (R.toDefFnRep.patternPair J).sharp_isProperInvariantObject
      cov ((R.proper J).isProperInvariant_formGraph cov)⟩

theorem liftClass_eq_top_of_ne_zero (R : DefFnDiamondRep S A)
    (hn : ∀ a (p : (R.toDefFnRep.fiberLe a).carrier) i, (R.toDefFnRep.fiberLe a).label p i ≠ 0) :
    R.liftClass H cov = (muVFDiamond S).cls
      ⟨(R.toDefFnRep.patternPair Finset.univ).sharp,
        (R.toDefFnRep.patternPair Finset.univ).sharp_isProperInvariantObject
          cov ((R.proper Finset.univ).isProperInvariant_formGraph cov)⟩ := by
  classical
  unfold liftClass
  rw [Finset.sum_eq_single Finset.univ]
  · intro J _ hJ
    apply GradedScissors.cls_eq_zero (C := muVFDiamond S)
    exact Set.eq_empty_of_forall_notMem fun p hp =>
      R.toDefFnRep.patternFiber_empty_of_ne_univ _ (hn _) J hJ _ hp.1
  · exact fun h => (h (Finset.mem_univ _)).elim

theorem liftClass_zero : (zero (S := S) A).liftClass H cov = 0 := by
  apply Finset.sum_eq_zero
  intro J _
  apply GradedScissors.cls_eq_zero (C := muVFDiamond S)
  exact Set.eq_empty_of_forall_notMem fun p hp => by
    obtain ⟨_, hq, _⟩ := hp.1
    exact hq.1

theorem liftClass_add (R T : DefFnDiamondRep S A) :
    (add cov R T).liftClass H cov = R.liftClass H cov + T.liftClass H cov := by
  have hp (U : DefFnDiamondRep S A) (J : Finset (Fin U.m)) :
      MuVFObject.IsProperInvariantObject (U.toDefFnRep.patternPair J).sharp :=
    (U.toDefFnRep.patternPair J).sharp_isProperInvariantObject cov
      ((U.proper J).isProperInvariant_formGraph cov)
  exact DefFnRep.sum_patternSharp_add_diamond cov R.toDefFnRep T.toDefFnRep
    (hp R) (hp T) (hp (add cov R T))

theorem exists_sum_fiberClass_liftClass {ι : Type*} (R : ι → DefFnDiamondRep S A) (s : Finset ι)
    (I : ∀ a : Fin n → K, RVAlgebraInputs (baseAt S a)) :
    ∃ T : DefFnDiamondRep S A, (∀ a, T.fiberClass a = ∑ j ∈ s, (R j).fiberClass a) ∧
      T.liftClass H cov = ∑ j ∈ s, (R j).liftClass H cov := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨zero A, fun a => by rw [Finset.sum_empty, fiberClass_zero],
      by rw [Finset.sum_empty, liftClass_zero]⟩
  | @insert j s hj ih =>
    obtain ⟨T, hT, hLift⟩ := ih
    refine ⟨add cov (R j) T, fun a => ?_, ?_⟩
    · rw [Finset.sum_insert hj, fiberClass_add cov _ _ a (I a), hT a]
    · rw [Finset.sum_insert hj, liftClass_add H cov, hLift]

@[expose] def integral (R : DefFnDiamondRep S A) : (ispDbRingCon S).Quotient :=
  (theorem_5_28_db_graded H fibers cov).choose (R.liftClass H cov)

include H fibers cov in
theorem integral_zero : (zero (S := S) A).integral H fibers cov = 0 := by
  rw [integral, liftClass_zero, map_zero]

include H fibers cov in
theorem integral_congr {R T : DefFnDiamondRep S A} (h : R.Equiv T) :
    R.integral H fibers cov = T.integral H fibers cov := by
  have hf (U : DefFnDiamondRep S A) (a : Fin n → K) :
      U.fiberClass a = U.toDefFnRep.properFiberSum U.proper a := by
    classical
    unfold fiberClass DefFnRep.properFiberSum
    refine Finset.sum_congr rfl fun J _ => ?_
    refine (Finset.sum_eq_single (Fin.last J.card) ?_ ?_).trans rfl
    · intro i _ hi
      apply GradedScissors.cls_eq_zero (C := muRVdb M₀ (baseAt S a))
      exact (U.toDefFnRep.patternPair J).fiberComponent_eq_empty_of_ne a (fun h => hi (Fin.ext h))
    · exact fun h => (h (Finset.mem_univ _)).elim
  refine R.toDefFnRep.properSharpSum_integral_congr H fibers cov T.toDefFnRep R.proper T.proper ?_
  intro a ha
  rw [← hf R a, ← hf T a]
  exact (equiv_iff_value H fibers cov).1 h a ha

end DefFnDiamondRep

/-- Pointwise equality presents the proper quotient by the preceding equivalence. -/
@[expose] def diamondSetoid (S : SortedSubstructure M₀) (A : Set (Fin n → K)) :
    Setoid (DefFnDiamondRep S A) :=
  Setoid.ker (fun R => fun a : A => R.value a.val)

abbrev DefFnDiamond (S : SortedSubstructure M₀) (A : Set (Fin n → K)) :=
  Quotient (diamondSetoid S A)

@[expose] def DefFnDiamond.value (f : DefFnDiamond S A) (a : A) : (ispDbRingCon (baseAt S a.val)).Quotient :=
  Quotient.liftOn f (fun R => R.value a.val) (fun _ _ h => congrFun h a)

theorem DefFnDiamond.ext {f g : DefFnDiamond S A} (h : ∀ a, f.value a = g.value a) : f = g := by
  revert h
  refine Quotient.inductionOn₂ f g fun _ _ h => ?_
  exact Quotient.sound (funext h)

@[expose] def integralOnDiamond : DefFnDiamond S A → (ispDbRingCon S).Quotient :=
  Quotient.lift (DefFnDiamondRep.integral H fibers cov) fun _ _ h =>
    DefFnDiamondRep.integral_congr H fibers cov ((DefFnDiamondRep.equiv_iff_value H fibers cov).2
      fun a ha => congrFun h ⟨a, ha⟩)

/-! ## The semimodule on proper functions

The following presentation specifies the operations by evaluation. Scalars are
specified on all bounded object classes, which generate the scalar semiring.
-/

local notation "DbScalars" => RingCon.Quotient (ispDbRingCon S)

@[expose] def DefFnDiamondRep.smulRight (R : DefFnDiamondRep S A)
    {k : ℕ} (W : (muRVdb M₀ S).Obj k) (hc : IsDoublyBoundedRV O W.1.carrier) :
    DefFnDiamondRep S A where
  toDefFnRep := R.toDefFnRep.smulRight W.1
  proper := DefFnRep.smulRight_patternPair_proper cov R.toDefFnRep W.1 W.2 hc R.proper

theorem DefFnDiamondRep.fiberClass_smulRight (R : DefFnDiamondRep S A)
    {k : ℕ} (W : (muRVdb M₀ S).Obj k) (hc : IsDoublyBoundedRV O W.1.carrier)
    (a : Fin n → K) (I : RVAlgebraInputs (baseAt S a)) :
    (R.smulRight H cov W hc).fiberClass a =
      R.fiberClass a * (muRVdb M₀ (baseAt S a)).cls ⟨baseChangeObj (le_baseAt a) W.1, W.2⟩ := by
  apply forgetBoundedClass_injective I
  let V : (muRVdb M₀ (baseAt S a)).Obj k := ⟨baseChangeObj (le_baseAt a) W.1, W.2⟩
  change forgetBoundedClass I ((R.smulRight H cov W hc).fiberClass a) =
    forgetBoundedClass I (R.fiberClass a * (muRVdb M₀ (baseAt S a)).cls V)
  rw [forgetBoundedClass_mul I, forgetBoundedClass_cls I V, forget_fiberClass _ a I, forget_fiberClass R a I]
  exact R.toDefFnRep.fiberClass_smulRight W.1 a I.toRVRegularityInputs

theorem DefFnDiamondRep.value_smulRight (R : DefFnDiamondRep S A)
    {k : ℕ} (W : (muRVdb M₀ S).Obj k) (hc : IsDoublyBoundedRV O W.1.carrier)
    (a : Fin n → K) (I : RVAlgebraInputs (baseAt S a)) :
    (R.smulRight H cov W hc).value a = R.value a *
      ispDbQuotientBaseChange (le_baseAt a) ((ispDbRingCon S).mk' ((muRVdb M₀ S).cls W)) := by
  rw [value, R.fiberClass_smulRight H cov W hc a I, map_mul, ispDbQuotientBaseChange_cls]
  rfl

include H fibers cov in
private theorem DefFnDiamondRep.smulRight_representable (q : DbScalars) (R : DefFnDiamondRep S A) :
    ∃ T : DefFnDiamondRep S A, ∀ a, T.value a =
      R.value a * ispDbQuotientBaseChange (le_baseAt a) q := by
  classical
  let C := muRVdb M₀ S
  let Q := muRVdbPlusProducts H.rv.laws H.rv.sat
  obtain ⟨c, rfl⟩ := (ispDbRingCon S).mk'_surjective q
  obtain ⟨d, g, rfl⟩ := GradedScissors.exists_sum_cls C Q.exists_mul Q.unit Q.cls_unit c
  have h (j : Fin d) : ∃ T : DefFnDiamondRep S A, ∀ a, T.value a =
      R.value a * ispDbQuotientBaseChange (le_baseAt a) ((ispDbRingCon S).mk' (C.cls (g j).2)) := by
    obtain ⟨V, _, hV, hc, _, _, _, hiso⟩ :=
      exists_diamond_recoding H.rv.interpret H.rv.laws H.rv.sat (g j).2.1 (g j).2.2
    let W : C.Obj (g j).1 := ⟨V, hV⟩
    have he : C.cls (g j).2 = C.cls W := GradedScissors.cls_eq_of_iso (C := C) hiso
    refine ⟨R.smulRight H cov W hc, fun a => ?_⟩
    rw [he, R.value_smulRight H cov W hc a (fibers a).rv]
  choose T hT using h
  obtain ⟨U, hU⟩ := DefFnDiamondRep.exists_sum_fiberClass cov T Finset.univ (fun a => (fibers a).rv)
  refine ⟨U, fun a => ?_⟩
  let _fiberScalars := RingCon.instSemiringQuotient (ispDbRingCon (baseAt S a))
  rw [DefFnDiamondRep.value, hU, map_sum, map_sum, map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => hT j a

structure DiamondFunctionModule (S : SortedSubstructure M₀) (A : Set (Fin n → K)) where
  addition : AddCommMonoid (DefFnDiamond S A)
  scalars : letI _addition := addition
            Module ((ispDbRingCon S).Quotient)ᵐᵒᵖ (DefFnDiamond S A)
  eval_zero (a : A) : DefFnDiamond.value addition.zero a = 0
  eval_add (f g : DefFnDiamond S A) (a : A) :
    DefFnDiamond.value (addition.add f g) a = f.value a + g.value a
  eval_scalar {k : ℕ} (U : (muRVdb M₀ S).Obj k) (f : DefFnDiamond S A) (a : A) :
    DefFnDiamond.value (scalars.smul (MulOpposite.op ((ispDbRingCon S).mk' ((muRVdb M₀ S).cls U))) f) a =
      f.value a *
      (ispDbRingCon (baseAt S a.val)).mk' ((muRVdb M₀ (baseAt S a.val)).cls
        ⟨baseChangeObj (le_baseAt a.val) U.1, U.2⟩)

include H fibers cov in
theorem integralOnDiamond_zero (M : DiamondFunctionModule S A) :
    integralOnDiamond H fibers cov M.addition.zero = 0 := by
  let f : DefFnDiamond S A := Quotient.mk (diamondSetoid S A) (DefFnDiamondRep.zero A)
  have he : M.addition.zero = f := DefFnDiamond.ext fun a =>
    (M.eval_zero a).trans (DefFnDiamondRep.value_zero a.val).symm
  rw [he]
  exact DefFnDiamondRep.integral_zero H fibers cov

include H fibers cov in
theorem exists_diamondFunctionModule (A : Set (Fin n → K)) : Nonempty (DiamondFunctionModule S A) := by
  let mk (R : DefFnDiamondRep S A) : DefFnDiamond S A := Quotient.mk (diamondSetoid S A) R
  have eadd (R T : DefFnDiamondRep S A) (a : A) :
      (mk (R.add cov T)).value a = (mk R).value a + (mk T).value a := by
    change (R.add cov T).value a.val = R.value a.val + T.value a.val
    simp only [DefFnDiamondRep.value, DefFnDiamondRep.fiberClass_add cov R T a.val (fibers a.val).rv,
      map_add]
  let zero := mk (DefFnDiamondRep.zero A)
  let add : DefFnDiamond S A → DefFnDiamond S A → DefFnDiamond S A :=
    Quotient.map₂ (DefFnDiamondRep.add cov) fun {R T} h {U V} h' => funext fun a : A => by
      change (mk (R.add cov U)).value a = (mk (T.add cov V)).value a
      rw [eadd, eadd, show (mk R).value a = (mk T).value a from congrFun h a,
        show (mk U).value a = (mk V).value a from congrFun h' a]
  have hzero (a : A) : zero.value a = 0 := DefFnDiamondRep.value_zero a.val
  have hadd (f g : DefFnDiamond S A) (a : A) :
      (add f g).value a = f.value a + g.value a :=
    Quotient.inductionOn₂ f g fun R T => eadd R T a
  let addition : AddCommMonoid (DefFnDiamond S A) :=
    { zero := zero
      add := add
      nsmul := @nsmulRec _ ⟨zero⟩ ⟨add⟩
      zero_add := fun f => DefFnDiamond.ext fun a => by
        let _fiberScalars := RingCon.instSemiringQuotient (ispDbRingCon (baseAt S a.val))
        change (add zero f).value a = f.value a
        rw [hadd, hzero, zero_add]
      add_zero := fun f => DefFnDiamond.ext fun a => by
        let _fiberScalars := RingCon.instSemiringQuotient (ispDbRingCon (baseAt S a.val))
        change (add f zero).value a = f.value a
        rw [hadd, hzero, add_zero]
      add_assoc := fun f g h => DefFnDiamond.ext fun a => by
        let _fiberScalars := RingCon.instSemiringQuotient (ispDbRingCon (baseAt S a.val))
        change (add (add f g) h).value a = (add f (add g h)).value a
        simp only [hadd, add_assoc]
      add_comm := fun f g => DefFnDiamond.ext fun a => by
        let _fiberScalars := RingCon.instSemiringQuotient (ispDbRingCon (baseAt S a.val))
        change (add f g).value a = (add g f).value a
        rw [hadd, hadd, add_comm] }
  let rep (q : DbScalarsᵐᵒᵖ) (R : DefFnDiamondRep S A) :=
    (R.smulRight_representable H fibers cov q.unop).choose
  have hrep (q : DbScalarsᵐᵒᵖ) (R : DefFnDiamondRep S A) (a : A) :
      (mk (rep q R)).value a =
        (mk R).value a * ispDbQuotientBaseChange (le_baseAt a.val) q.unop :=
    (R.smulRight_representable H fibers cov q.unop).choose_spec a.val
  let smul (q : DbScalarsᵐᵒᵖ) : DefFnDiamond S A → DefFnDiamond S A :=
    Quotient.map (rep q) fun {R T} h => funext fun a : A => by
      change (mk (rep q R)).value a = (mk (rep q T)).value a
      rw [hrep, hrep, show (mk R).value a = (mk T).value a from congrFun h a]
  have hsmul (q : DbScalarsᵐᵒᵖ) (f : DefFnDiamond S A) (a : A) :
      (smul q f).value a = f.value a * ispDbQuotientBaseChange (le_baseAt a.val) q.unop :=
    Quotient.inductionOn f fun R => hrep q R a
  refine ⟨{ addition := addition
            scalars := { smul := smul
                         one_smul := fun f => DefFnDiamond.ext fun a => ?one
                         mul_smul := fun q p f => DefFnDiamond.ext fun a => ?mul
                         smul_zero := fun q => DefFnDiamond.ext fun a => ?smulZero
                         smul_add := fun q f g => DefFnDiamond.ext fun a => ?smulAdd
                         add_smul := fun q p f => DefFnDiamond.ext fun a => ?addSmul
                         zero_smul := fun f => DefFnDiamond.ext fun a => ?zeroSmul }
            eval_zero := hzero
            eval_add := hadd
            eval_scalar := fun W f a => ?evalScalar }⟩
  all_goals let _fiberScalars := RingCon.instSemiringQuotient (ispDbRingCon (baseAt S a.val))
  case one =>
    change (smul 1 f).value a = f.value a
    rw [hsmul, MulOpposite.unop_one, map_one, mul_one]
  case mul =>
    change (smul (q * p) f).value a = (smul q (smul p f)).value a
    simp only [hsmul, MulOpposite.unop_mul, map_mul, mul_assoc]
  case smulZero =>
    change (smul q zero).value a = zero.value a
    rw [hsmul, hzero, zero_mul]
  case smulAdd =>
    change (smul q (add f g)).value a = (add (smul q f) (smul q g)).value a
    simp only [hsmul, hadd, add_mul]
  case addSmul =>
    change (smul (q + p) f).value a = (add (smul q f) (smul p f)).value a
    simp only [hsmul, hadd, MulOpposite.unop_add, map_add, mul_add]
  case zeroSmul =>
    change (smul 0 f).value a = zero.value a
    rw [hsmul, hzero, MulOpposite.unop_zero, map_zero, mul_zero]
  case evalScalar =>
    exact (hsmul _ f a).trans (congrArg _ (ispDbQuotientBaseChange_cls (le_baseAt a.val) W))

@[expose] def diamondFunctionModule (A : Set (Fin n → K)) : DiamondFunctionModule S A :=
  (exists_diamondFunctionModule H fibers cov A).some

@[expose, instance_reducible] def DefFnDiamond.instModuleOp (A : Set (Fin n → K)) :
    let M := diamondFunctionModule H fibers cov A
    letI _addition := M.addition
    Module DbScalarsᵐᵒᵖ (DefFnDiamond S A) :=
  (diamondFunctionModule H fibers cov A).scalars

theorem DiamondFunctionModule.eval_smul (M : DiamondFunctionModule S A)
    (I : RVAlgebraInputs S) (q : DbScalarsᵐᵒᵖ) (f : DefFnDiamond S A) (a : A) :
    DefFnDiamond.value (M.scalars.smul q f) a =
      f.value a * ispDbQuotientBaseChange (le_baseAt a.val) q.unop := by
  letI _fiberScalars := RingCon.instSemiringQuotient (ispDbRingCon (baseAt S a.val))
  let F : (muRVdb M₀ S).Semiring →+ (ispDbRingCon (baseAt S a.val)).Quotient :=
    { toFun := fun c => (M.scalars.smul (MulOpposite.op ((ispDbRingCon S).mk' c)) f).value a
      map_zero' := by
        rw [map_zero, MulOpposite.op_zero]
        exact (congrArg (fun y : DefFnDiamond S A => y.value a) (M.scalars.zero_smul f)).trans (M.eval_zero a)
      map_add' := fun c d => by
        rw [map_add, MulOpposite.op_add]
        exact (congrArg (fun y : DefFnDiamond S A => y.value a)
          (M.scalars.add_smul (MulOpposite.op ((ispDbRingCon S).mk' c))
            (MulOpposite.op ((ispDbRingCon S).mk' d)) f)).trans (M.eval_add _ _ a) }
  let G : (muRVdb M₀ S).Semiring →+ (ispDbRingCon (baseAt S a.val)).Quotient :=
    { toFun := fun c => f.value a * ispDbQuotientBaseChange (le_baseAt a.val) ((ispDbRingCon S).mk' c)
      map_zero' := by rw [map_zero, map_zero, mul_zero]
      map_add' := fun c d => by rw [map_add, map_add, mul_add] }
  have he : F = G := (muRVdbPlusProducts I.laws I.sat).semiring_addHom_ext
    (f := F) (g := G) fun U => by
    change _ = f.value a *
      ispDbQuotientBaseChange (le_baseAt a.val) ((ispDbRingCon S).mk' ((muRVdb M₀ S).cls U))
    rw [ispDbQuotientBaseChange_cls]
    exact M.eval_scalar U f a
  obtain ⟨c, hc⟩ := (ispDbRingCon S).mk'_surjective q.unop
  have hq := congrArg MulOpposite.op hc
  have h := DFunLike.congr_fun he c
  change (M.scalars.smul (MulOpposite.op ((ispDbRingCon S).mk' c)) f).value a =
    f.value a * ispDbQuotientBaseChange (le_baseAt a.val) ((ispDbRingCon S).mk' c) at h
  rw [hq, hc] at h
  exact h

include H fibers cov in
theorem integralOnDiamond_add (M : DiamondFunctionModule S A) (f g : DefFnDiamond S A) :
    integralOnDiamond H fibers cov (M.addition.add f g) =
      integralOnDiamond H fibers cov f + integralOnDiamond H fibers cov g := by
  refine Quotient.inductionOn₂ f g fun R T => ?_
  let u := Quotient.mk (diamondSetoid S A) (R.add cov T)
  have he : M.addition.add ⟦R⟧ ⟦T⟧ = u := DefFnDiamond.ext fun a =>
    (M.eval_add ⟦R⟧ ⟦T⟧ a).trans (by
      change R.value a.val + T.value a.val = (R.add cov T).value a.val
      simp only [DefFnDiamondRep.value, DefFnDiamondRep.fiberClass_add cov R T a.val (fibers a.val).rv,
        map_add])
  rw [he]
  change (R.add cov T).integral H fibers cov = R.integral H fibers cov + T.integral H fibers cov
  rw [DefFnDiamondRep.integral, DefFnDiamondRep.liftClass_add H cov, map_add]
  rfl

include H fibers cov in
theorem DefFnDiamondRep.integral_smulRight (R : DefFnDiamondRep S A) {k : ℕ}
    (W : (muRVdb M₀ S).Obj k) (hc : IsDoublyBoundedRV O W.1.carrier) :
    (R.smulRight H cov W hc).integral H fibers cov =
      R.integral H fibers cov * (ispDbRingCon S).mk' ((muRVdb M₀ S).cls W) := by
  let T := R.smulRight H cov W hc
  let C := muVFDiamond S
  let hW := MuRVObject.isProperInvariantObject_lift cov W.1 W.2 hc
  let V : C.Obj k := ⟨MuRVObject.lift W.1, hW⟩
  have hp (U : DefFnDiamondRep S A) (J : Finset (Fin U.m)) :
      MuVFObject.IsProperInvariantObject (U.toDefFnRep.patternPair J).sharp :=
    (U.toDefFnRep.patternPair J).sharp_isProperInvariantObject cov
      ((U.proper J).isProperInvariant_formGraph cov)
  have hl : T.liftClass H cov = R.liftClass H cov * C.cls V :=
    DefFnRep.sum_patternSharp_smulRight_diamond cov R.toDefFnRep W.1 hW (hp R) (hp T)
  change T.integral H fibers cov = _
  let e := (theorem_5_28_db_graded H fibers cov).choose
  change e (T.liftClass H cov) = e (R.liftClass H cov) * _
  rw [hl, map_mul]
  have h := (theorem_5_28_db_graded H fibers cov).choose_spec W
  rw [diamondLiftClass_eq H.rv cov H.dim H.prep H.lift W hc] at h
  exact congrArg (e (R.liftClass H cov) * ·)
    ((congrArg e (C.levelPlusToSemiring_lpcls V).symm).trans h)

include H fibers cov in
theorem integralOnDiamond_linear :
    letI _scalarSemiring := RingCon.instSemiringQuotient (ispDbRingCon S)
    let M := diamondFunctionModule H fibers cov A
    letI _addition := M.addition
    letI _rightModule := M.scalars
    ∃ f : DefFnDiamond S A →ₗ[DbScalarsᵐᵒᵖ] DbScalars,
      ∀ x, f x = integralOnDiamond H fibers cov x := by
  let M := diamondFunctionModule H fibers cov A
  letI _addition := M.addition
  letI _rightModule := M.scalars
  refine ⟨{ toFun := integralOnDiamond H fibers cov
            map_add' := integralOnDiamond_add H fibers cov M
            map_smul' := ?_ }, fun _ => rfl⟩
  intro q f
  let C := muRVdb M₀ S
  let π := (ispDbRingCon S).mk'
  let F : C.Semiring →+ DbScalars :=
    { toFun := fun x => integralOnDiamond H fibers cov (MulOpposite.op (π x) • f)
      map_zero' := by
        rw [map_zero, MulOpposite.op_zero, M.scalars.zero_smul]
        exact integralOnDiamond_zero H fibers cov M
      map_add' := fun x y => by
        rw [map_add, MulOpposite.op_add, M.scalars.add_smul]
        exact integralOnDiamond_add H fibers cov M _ _ }
  let G := (AddMonoidHom.mulLeft (integralOnDiamond H fibers cov f)).comp π.toAddMonoidHom
  have h : F = G := (muRVdbPlusProducts H.rv.laws H.rv.sat).semiring_addHom_ext
      (f := F) (g := G) fun U => by
    obtain ⟨V, _, hV, hc, _, _, _, hiso⟩ :=
      exists_diamond_recoding H.rv.interpret H.rv.laws H.rv.sat U.1 U.2
    let W : C.Obj _ := ⟨V, hV⟩
    have he : C.cls U = C.cls W := GradedScissors.cls_eq_of_iso (C := C) hiso
    change integralOnDiamond H fibers cov (MulOpposite.op (π (C.cls U)) • f) =
      integralOnDiamond H fibers cov f * π (C.cls U)
    rw [he]
    refine Quotient.inductionOn f fun R => ?_
    have hs : M.scalars.smul (MulOpposite.op (π (C.cls W))) ⟦R⟧ =
        Quotient.mk (diamondSetoid S A) (R.smulRight H cov W hc) := by
      apply DefFnDiamond.ext
      intro a
      exact (M.eval_smul H.rv _ ⟦R⟧ a).trans
        (R.value_smulRight H cov W hc a.val (fibers a.val).rv).symm
    change integralOnDiamond H fibers cov (M.scalars.smul (MulOpposite.op (π (C.cls W))) ⟦R⟧) =
      R.integral H fibers cov * π (C.cls W)
    rw [hs]
    exact R.integral_smulRight H fibers cov W hc
  obtain ⟨x, hx⟩ := (ispDbRingCon S).mk'_surjective q.unop
  have hx' : MulOpposite.op (π x) = q := congrArg MulOpposite.op hx
  have he := DFunLike.congr_fun h x
  change integralOnDiamond H fibers cov (MulOpposite.op (π x) • f) =
    integralOnDiamond H fibers cov f * π x at he
  rw [hx', hx] at he
  exact he

end IntegrationTCVF.Section5

end
