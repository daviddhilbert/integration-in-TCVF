module

public import TCVFSection5.IntegralsLinear
public import TCVFSection5.IntegralsFubiniEndpoints
import all TCVFSection5.IntegralsFubiniRuns
import all TCVFSection5.StandardContractions
import all TCVFSection5.IntegralsLinear

/-!
# Fiber integration and the coordinate shuffle

Ordinary and proper fiber integrals are represented by their contraction
terminals. The sign of the coordinate shuffle gives the iterated integration
formulas of Theorem 5.32.
-/

public section
noncomputable section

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

attribute [local instance] instPreorderTopologyIntegrals

variable (H : IntegrationBaseInputs S)
  (fibers : ∀ {r : ℕ} (a : Fin r → K), IntegrationBaseInputs (baseAt S a))
  (cov : CovarianceInputs (L := L) O P H.rv.terms)

local notation "dimS" => MuVFInputs.toVFDimensionInputs (IntegrationBaseInputs.dim H)
local notation "regs" => (fun a =>
  RVAlgebraInputs.toRVRegularityInputs (IntegrationBaseInputs.rv (fibers a)))

local notation "DbScalars" => RingCon.Quotient (ispDbRingCon S)

/-! ## Coordinate projections and fiber integrals -/

/-- The family obtained by fixing the projected VF tuple. Its defining parameters now include a. -/
@[expose] def DefFnRep.slice (R : DefFnRep S A) (D : Finset (Fin n)) (a : Fin D.card → K) :
    DefFnRep (baseAt S a) (fiberDomain D A a) where
  m := R.m
  l := R.l
  carrier := {p | (joinCoords D a p.1, p.2) ∈ R.carrier}
  subset _ h := R.subset _ h
  definable := mixedPred_joinCoords R.definable D a
  tag_ne_zero _ h := R.tag_ne_zero _ h
  finiteFibers x := R.finiteFibers (joinCoords D a x)
  form p := R.form ⟨_, p.property⟩
  form_ne_zero _ := R.form_ne_zero _
  form_graph := mixedPred_joinCoords R.form_graph D a

@[expose] def DefFnDiamondRep.slice (R : DefFnDiamondRep S A) (D : Finset (Fin n)) (a : Fin D.card → K) :
    DefFnDiamondRep (baseAt S a) (fiberDomain D A a) where
  toDefFnRep := R.toDefFnRep.slice D a
  proper J := properInvariantPair_joinCoords
    (MixedPred.of_set (R.toDefFnRep.patternPair J).graph) (R.proper J) D a

private theorem DefFnRep.slice_patternPair_graphCarrier (R : DefFnRep S A)
    (D : Finset (Fin n)) (a : Fin D.card → K) (J : Finset (Fin R.m)) :
    ((R.slice D a).patternPair J).graphFamily.carrier =
      (coordSliceFamily D (R.patternPair J).graphFamily a).carrier := by
  ext p
  change p ∈ IntegrationTCVF.Section4.formGraph ((R.slice D a).patternPair J).form ''
    ((R.slice D a).patternPair J).carrier ↔
      (joinCoords D a p.1, p.2) ∈ IntegrationTCVF.Section4.formGraph (R.patternPair J).form '' (R.patternPair J).carrier
  constructor
  · rintro ⟨q, hq, hqp⟩
    have h₁ := congrArg Prod.fst hqp
    have h₂ := congrArg Prod.snd hqp
    exact ⟨(joinCoords D a q.1, q.2), hq, Prod.ext (congrArg (joinCoords D a) h₁) h₂⟩
  · rintro ⟨q, hq, hqp⟩
    have h₁ : q.1 = joinCoords D a p.1 := congrArg Prod.fst hqp
    refine ⟨(p.1, q.2), ?_, Prod.ext rfl ?_⟩
    · change (joinCoords D a p.1, q.2) ∈ (R.patternPair J).carrier
      exact h₁ ▸ hq
    · have h₂ := congrArg Prod.snd hqp
      change Fin.snoc q.2 ((R.patternPair J).form (joinCoords D a p.1, q.2)) = p.2
      rw [← h₁]
      exact h₂

private theorem DefFnRep.slice_patternPair_graphFamily (R : DefFnRep S A)
    (D : Finset (Fin n)) (a : Fin D.card → K) (J : Finset (Fin R.m)) :
    ((R.slice D a).patternPair J).graphFamily = coordSliceFamily D (R.patternPair J).graphFamily a :=
  RetainedFieldFamily.mk_eq_of_carrier_eq (R.slice_patternPair_graphCarrier D a J)

/-- The inputs at twice-named points are already supplied by the inputs for single tuples. -/
@[expose] def integrationFibersAt {k : ℕ} (a : Fin k → K) {l : ℕ} (x : Fin l → K) :
    IntegrationBaseInputs (baseAt (baseAt S a) x) :=
  (baseAt_append (S := S) a x).symm ▸ fibers (Fin.append a x)

abbrev integrationCovAt {k : ℕ} (a : Fin k → K) :
    CovarianceInputs (L := L) O P (fibers a).rv.terms :=
  ((fibers a).toComparisonInputs cov).covariance

/-- Standard contractions in precisely the complementary field coordinates, with the
retained tuple as parameter. For each original zero pattern the contraction maps
have a common RV arity and one graph definable over S as the parameter varies. -/
structure FiberContractions (kind : SpecialKind) (R : DefFnRep S A) (D : Finset (Fin n)) where
  order : Equiv.Perm (Fin Dᶜ.card)
  arity : Finset (Fin R.m) → ℕ
  run (a : Fin D.card → K) (J : Finset (Fin R.m)) :
    StandardContraction kind (((R.slice D a).patternPair J).graphFamily) order
  size_eq (a J) : (run a J).arity = arity J
  uniform (J : Finset (Fin R.m)) : MixedPred S (fun (v : Fin n → K)
      (t : Fin (J.card + R.l + 1) ⊕ Fin (arity J) → RV0 O) =>
    let a := coordProjection D v
    let x := (coordProjection Dᶜ v, t ∘ Sum.inl)
    x ∈ ((R.slice D a).patternPair J).graphFamily.carrier ∧
      ∀ j, (run a J).contract x j = t (.inr (Fin.cast (size_eq a J) j)))

/-- The endpoint in degree |Dᶜ| + |J|, before imposing blowup equivalence.
Lower-dimensional loci in these VF coordinates have zero class in that degree. -/
@[expose] def FiberContractions.terminalClass {R : DefFnRep S A} {D : Finset (Fin n)}
    (C : FiberContractions .pseudo R D) (a : Fin D.card → K) : (muRV M₀ (baseAt S a)).Semiring :=
  ∑ J : Finset (Fin R.m), (muRV M₀ (baseAt S a)).cls
    (((R.slice D a).patternPair J).measured (C.run a J))

@[expose] def FiberContractions.terminalClassDb {R : DefFnDiamondRep S A} {D : Finset (Fin n)}
    (C : FiberContractions .proper R.toDefFnRep D) (a : Fin D.card → K) :
    (muRVdb M₀ (baseAt S a)).Semiring :=
  ∑ J : Finset (Fin R.m), (muRVdb M₀ (baseAt S a)).cls
    (((R.toDefFnRep.slice D a).patternPair J).measuredDb (C.run a J))

include H fibers cov in
theorem FiberContractions.integral_slice {R : DefFnRep S A} {D : Finset (Fin n)}
    (C : FiberContractions .pseudo R D) (a : Fin D.card → K) :
    (R.slice D a).integral (fibers a) (integrationFibersAt fibers a)
        (integrationCovAt H fibers cov a) =
      (ispRingCon (baseAt S a)).mk' (C.terminalClass a) := by
  rw [DefFnRep.integral, DefFnRep.liftClass, FiberContractions.terminalClass, map_sum, map_sum]
  exact Finset.sum_congr rfl fun J _ =>
    ContractionPair.integral_sharp (fibers a) (integrationFibersAt fibers a)
      (integrationCovAt H fibers cov a) _ (C.run a J)

include H fibers cov in
theorem FiberContractions.integral_slice_diamond {R : DefFnDiamondRep S A} {D : Finset (Fin n)}
    (C : FiberContractions .proper R.toDefFnRep D) (a : Fin D.card → K) :
    (R.slice D a).integral (fibers a) (integrationFibersAt fibers a)
        (integrationCovAt H fibers cov a) =
      (ispDbRingCon (baseAt S a)).mk' (C.terminalClassDb a) := by
  rw [DefFnDiamondRep.integral, DefFnDiamondRep.liftClass, FiberContractions.terminalClassDb,
    map_sum, map_sum]
  exact Finset.sum_congr rfl fun J _ =>
    ContractionPair.integral_sharp_db (fibers a) (integrationFibersAt fibers a)
      (integrationCovAt H fibers cov a) _ ((R.slice D a).proper J) (C.run a J) _

/-- A representative of the inner function realizes the measured terminal objects and
evaluates at every point to the integral taken over that point's generated base. -/
@[expose] def IsFiberIntegral (R : DefFnRep S A) (D : Finset (Fin n)) (g : DefFn dimS (projectedDomain D A)) :
    Prop :=
  ∃ (T : DefFnRep S (projectedDomain D A)) (C : FiberContractions .pseudo R D),
    g = ⟦T⟧ ∧ ∀ a ∈ projectedDomain D A,
      (∑ i : Fin (T.m + 1), (muRV M₀ (baseAt S a)).cls (T.fiberComponent a i)) =
        C.terminalClass a ∧
      T.value a = (R.slice D a).integral (fibers a) (integrationFibersAt fibers a)
        (integrationCovAt H fibers cov a)

@[expose] def IsFiberIntegralDiamond (R : DefFnDiamondRep S A) (D : Finset (Fin n))
    (g : DefFnDiamond S (projectedDomain D A)) : Prop :=
  ∃ (T : DefFnDiamondRep S (projectedDomain D A)) (C : FiberContractions .proper R.toDefFnRep D),
    g = Quotient.mk (diamondSetoid S _) T ∧ ∀ a ∈ projectedDomain D A,
      T.fiberClass a = C.terminalClassDb a ∧
      T.value a = (R.slice D a).integral (fibers a) (integrationFibersAt fibers a)
        (integrationCovAt H fibers cov a)

include H fibers cov in
private theorem exists_pseudoFiberIntegral_with_charts (R : DefFnRep S A) (D : Finset (Fin n))
    (X : Finset (Fin R.m) → DefFnRep S (projectedDomain D A) → Prop)
    (hX : ∀ (J : Finset (Fin R.m))
      (F : RetainedFieldFamily M₀ S D.card (J.card + Dᶜ.card))
      (f : PreparationPoint O (Fin n) (R.patternPair J).graphFamily.tags → F.tags → RV0 O)
      (old : (R.patternPair J).graphFamily.tags → F.tags),
      (∃ g, ContractionPrefix .pseudo D.card (d := Dᶜ.card) (splitPrefixFamily D (R.patternPair J).graphFamily) F g ∧
        ∀ p, (g (withFieldTail (coordProjection D p.1) (coordProjection Dᶜ p.1), p.2)).2 = f p) →
      (∀ p ∈ (R.patternPair J).graphFamily.carrier, f p ∘ old = p.2) →
      (∀ p ∈ F.carrier, ∃ q ∈ (R.patternPair J).graphFamily.carrier, f q = p.2) →
      ∀ {l : ℕ} (e : Fin l ≃ F.tags)
        (hbase : ∀ p ∈ F.carrier, p.1 ∈ projectedDomain D A)
        (hform : ∀ p ∈ F.carrier, p.2 (old (Fin.last (J.card + R.l))) ≠ 0),
      X J (DefFnRep.ofTerminal (reindexSelected F (@finAddFlip Dᶜ.card J.card)) e
        (old (Fin.last (J.card + R.l))) hbase hform)) :
    ∃ (T : Finset (Fin R.m) → DefFnRep S (projectedDomain D A)) (V : DefFnRep S (projectedDomain D A)),
      (∀ J, X J (T J)) ∧ IsFiberIntegral H fibers cov R D ⟦V⟧ ∧
      V.liftClass = ∑ J, (T J).liftClass := by
  classical
  let Q (J : Finset (Fin R.m)) := R.patternPair J
  choose F f old hpref hgraph hold hrun using fun J : Finset (Fin R.m) =>
    exists_uniformPseudoContractions_run (H.toComparisonInputs cov).head D (Q J).graphFamily
  choose lift hlift hlift_tag using hrun
  have hnumber (J : Finset (Fin R.m)) : ∃ l, Nonempty (Fin l ≃ (F J).tags) := by
    let := (F J).finiteTags
    obtain ⟨l, ⟨e⟩⟩ := Finite.exists_equiv_fin (F J).tags
    exact ⟨l, ⟨e.symm⟩⟩
  choose arity number using hnumber
  let e (J : Finset (Fin R.m)) : Fin (arity J) ≃ (F J).tags := (number J).some
  let U (a : Fin D.card → K) (J : Finset (Fin R.m)) := (R.slice D a).patternPair J
  let run (a : Fin D.card → K) (J : Finset (Fin R.m)) :
      StandardContraction .pseudo (U a J).graphFamily (Equiv.refl _) :=
    { headStart := (U a J).graphFamily_headStart
      properDomain := fun h => by cases h
      terminal := terminalFiberFamily (F J) a
      lift := lift J a
      run := (hlift J a).changeSource (R.slice_patternPair_graphFamily D a J).symm
      arity := arity J
      tags := e J }
  have htags (a : Fin D.card → K) (J : Finset (Fin R.m))
      (p : (Fin Dᶜ.card → K) × (Fin (J.card + R.l + 1) → RV0 O)) :
      (run a J).contract p = f J (joinCoords D a p.1, p.2) ∘ e J :=
    congrArg (· ∘ e J) (hlift_tag J a p)
  let C : FiberContractions .pseudo R D :=
    { order := Equiv.refl _
      arity := arity
      run := run
      size_eq := fun _ _ => rfl
      uniform := fun J => by
        have h := MixedPred.comap (hgraph J) id (Sum.map id (e J).symm)
        refine h.congr fun v t => ?_
        have ht : (t ∘ Sum.inr ∘ (e J).symm) ∘ e J = t ∘ Sum.inr := by
          funext i
          simp
        dsimp only
        rw [R.slice_patternPair_graphCarrier]
        change ((v, t ∘ Sum.inl) ∈ (Q J).graphFamily.carrier ∧
          f J (v, t ∘ Sum.inl) = t ∘ Sum.inr ∘ (e J).symm) ↔
          (joinCoords D (coordProjection D v) (coordProjection Dᶜ v), t ∘ Sum.inl) ∈ (Q J).graphFamily.carrier ∧
            ∀ i, (run (coordProjection D v) J).contract (coordProjection Dᶜ v, t ∘ Sum.inl) i = t (.inr i)
        rw [joinCoords_coordProjection]
        have htag := (htags (coordProjection D v) J (coordProjection Dᶜ v, t ∘ Sum.inl)).trans
          (congrArg (fun w => f J (w, t ∘ Sum.inl) ∘ e J) (joinCoords_coordProjection D v))
        refine and_congr_right fun _ => ⟨fun h i =>
          congrFun (htag.trans ((congrArg (· ∘ e J) h).trans ht)) i, ?_⟩
        intro h
        have he := (htag.symm.trans (funext h)).trans ht.symm
        funext i
        obtain ⟨j, rfl⟩ := (e J).surjective i
        exact congrFun he j }
  have hsource (J : Finset (Fin R.m)) {a : Fin D.card → K} {t : (F J).tags → RV0 O}
      (ht : (a, t) ∈ (F J).carrier) :
      ∃ p : (Fin Dᶜ.card → K) × (Fin (J.card + R.l + 1) → RV0 O),
        (joinCoords D a p.1, p.2) ∈ (Q J).graphFamily.carrier ∧ f J (joinCoords D a p.1, p.2) = t := by
    have ht' : (Fin.elim0, t) ∈ (terminalFiberFamily (F J) a).carrier := ht
    rw [← (hlift J a).terminal_image] at ht'
    obtain ⟨p, hp, he⟩ := ht'
    exact ⟨p, hp, (hlift_tag J a p).symm.trans (congrArg Prod.snd he)⟩
  let F' (J : Finset (Fin R.m)) := reindexSelected (F J) (@finAddFlip Dᶜ.card J.card)
  let j (J : Finset (Fin R.m)) := old J (Fin.last (J.card + R.l))
  have hbase (J : Finset (Fin R.m)) (p) (hp : p ∈ (F' J).carrier) : p.1 ∈ projectedDomain D A := by
    obtain ⟨x, hx, _⟩ := hsource J hp
    obtain ⟨q, hq, he⟩ := hx
    have ha : q.1 = joinCoords D p.1 x.1 := congrArg Prod.fst he
    exact ⟨q.1, R.subset _ hq.1, by rw [ha, coordProjection_joinCoords]⟩
  have hform (J : Finset (Fin R.m)) (p) (hp : p ∈ (F' J).carrier) : p.2 (j J) ≠ 0 := by
    obtain ⟨x, hx, he⟩ := hsource J hp
    rw [← he]
    have he' : f J (joinCoords D p.1 x.1, x.2) (j J) = x.2 (Fin.last (J.card + R.l)) :=
      congrFun (hold J _ hx) (Fin.last (J.card + R.l))
    rw [he']
    exact (Q J).graphFamily_form_ne_zero hx
  let T (J : Finset (Fin R.m)) := DefFnRep.ofTerminal (F' J) (e J) (j J) (hbase J) (hform J)
  have hclass (a : Fin D.card → K) (J : Finset (Fin R.m)) :
      (∑ i : Fin ((T J).m + 1), (muRV M₀ (baseAt S a)).cls ((T J).fiberComponent a i)) =
        (muRV M₀ (baseAt S a)).cls ((U a J).measured (run a J)) := by
    let c := run a J
    have hidx : c.labelIndex = (e J).symm ∘ (F' J).select := by
      funext i
      induction i using Fin.addCases with
      | left i =>
          simp only [c, run, F', reindexSelected, StandardContraction.labelIndex,
            Equiv.refl_symm, Equiv.refl_apply, terminalFiberFamily, RetainedFieldFamily.terminalSelect]
          refine congrArg ((e J).symm ∘ (F J).select) ?_
          exact (Fin.addCases_left (motive := fun _ => Fin (J.card + Dᶜ.card))
            (left := fun i => Fin.natAdd J.card i) (right := Fin.castAdd Dᶜ.card) i).trans
              (finAddFlip_apply_castAdd i J.card).symm
      | right i =>
          simp only [c, run, F', reindexSelected, StandardContraction.labelIndex,
            Equiv.refl_symm, Equiv.refl_apply, terminalFiberFamily, RetainedFieldFamily.terminalSelect]
          refine congrArg ((e J).symm ∘ (F J).select) ?_
          exact (Fin.addCases_right (motive := fun _ => Fin (J.card + Dᶜ.card))
            (left := fun i => Fin.natAdd J.card i) (right := Fin.castAdd Dᶜ.card) i).trans
              (finAddFlip_apply_natAdd i Dᶜ.card).symm
    apply DefFnRep.ofTerminal_fiberClass (F' J) (e J) (j J) (hbase J) (hform J) a (regs a)
      ((U a J).measured c) (e J)
    · intro t
      refine (mem_measured_iff525 (U a J) c t).trans ?_
      rw [hidx]
      rfl
    · intro t
      rw [(U a J).measured_label_top c, hidx]
      rfl
    · intro t
      have hm : t.val ∈ c.contract '' (U a J).graphFamily.carrier := c.contract_image.symm ▸ t.property.1
      obtain ⟨p, hp, he⟩ := hm
      have hs : (joinCoords D a p.1, p.2) ∈ (Q J).graphFamily.carrier := by
        change p ∈ ((R.slice D a).patternPair J).graphFamily.carrier at hp
        rw [R.slice_patternPair_graphCarrier] at hp
        exact hp
      rw [show ((U a J).measured c).form t = p.2 (Fin.last (J.card + R.l)) from
        (U a J).measured_form c p hp t he, ← he]
      change p.2 (Fin.last (J.card + R.l)) = (run a J).contract p ((e J).symm (j J))
      refine Eq.trans ?_ (congrFun (htags a J p) ((e J).symm (j J))).symm
      have hForm : f J (joinCoords D a p.1, p.2) (j J) = p.2 (Fin.last (J.card + R.l)) :=
        congrFun (hold J _ hs) (Fin.last (J.card + R.l))
      change p.2 (Fin.last (J.card + R.l)) = f J (joinCoords D a p.1, p.2) (e J ((e J).symm (j J)))
      rw [Equiv.apply_symm_apply]
      exact hForm.symm
  have hs (s : Finset (Finset (Fin R.m))) :
      ∃ V : DefFnRep S (projectedDomain D A),
        (∀ a, (∑ i : Fin (V.m + 1), (muRV M₀ (baseAt S a)).cls (V.fiberComponent a i)) =
          ∑ j ∈ s, (muRV M₀ (baseAt S a)).cls ((U a j).measured (run a j))) ∧
        V.liftClass = ∑ j ∈ s, (T j).liftClass := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨DefFnRep.zero _, fun a => ?_, ?_⟩
      · rw [Finset.sum_empty]
        exact Finset.sum_eq_zero fun i _ => GradedScissors.cls_eq_zero
          (C := muRV M₀ (baseAt S a)) (Set.eq_empty_of_forall_notMem fun _ h => h.1)
      · unfold DefFnRep.liftClass
        rw [Finset.sum_empty]
        exact Finset.sum_eq_zero fun J _ => GradedScissors.cls_eq_zero (C := muVF S)
          (Set.eq_empty_of_forall_notMem fun _ h => by
            obtain ⟨_, hq, _⟩ := h.1
            exact hq.1)
    | @insert j s hj ih =>
      obtain ⟨V, hV, hsum⟩ := ih
      refine ⟨(T j).add V, fun a => ?_, ?_⟩
      · rw [DefFnRep.fiberClass_add _ _ a (regs a), hV a, hclass a j, Finset.sum_insert hj]
      · unfold DefFnRep.liftClass at hsum ⊢
        rw [(T j).sum_patternSharp_add V H.dim, hsum, Finset.sum_insert hj]
  obtain ⟨V, hV, hsum⟩ := hs Finset.univ
  refine ⟨T, V, fun J => hX J (F J) (f J) (old J) (hpref J) (hold J) (fun p hp => ?_)
    (e J) (hbase J) (hform J), ⟨V, C, rfl, fun a _ => ?_⟩, hsum⟩
  · obtain ⟨q, hq, he⟩ := hsource J hp
    exact ⟨(joinCoords D p.1 q.1, q.2), hq, he⟩
  · have he : (∑ i : Fin (V.m + 1), (muRV M₀ (baseAt S a)).cls (V.fiberComponent a i)) =
        C.terminalClass a := hV a
    exact ⟨he, (congrArg (ispRingCon (baseAt S a)).mk' he).trans (C.integral_slice H fibers cov a).symm⟩

include H fibers cov in
/-- Theorem 5.32: existence of the inner integral as a definable function on the projection. -/
theorem theorem_5_32_inner (hA : MixedPred S (R := Empty) (fun v _ => v ∈ A))
    (R : DefFnRep S A) (D : Finset (Fin n)) (_ : D.Nonempty) :
    ∃ g, IsFiberIntegral H fibers cov R D g := by
  obtain ⟨T, V, _, hV, _⟩ := exists_pseudoFiberIntegral_with_charts H fibers cov R D
    (fun _ _ => True) (by intros; trivial)
  exact ⟨⟦V⟧, hV⟩

/-! ### The sign of the coordinate shuffle in Theorem 5.32 -/

/-- The permutation `π_D` of `Fin n` listing the coordinates in `D` first and then the others,
each in increasing order: position `i` goes to the `i`-th coordinate of that list. -/
@[expose] def shufflePerm (D : Finset (Fin n)) : Equiv.Perm (Fin n) :=
  (finCongr (by rw [Finset.card_add_card_compl, Fintype.card_fin] : D.card + Dᶜ.card = n)).symm.trans
    (finSumFinEquiv.symm.trans
      ((Equiv.sumCongr (D.orderIsoOfFin rfl).toEquiv
        ((Dᶜ.orderIsoOfFin rfl).toEquiv.trans (Equiv.subtypeEquivRight fun _ => Finset.mem_compl))).trans
        (Equiv.sumCompl (· ∈ D))))

@[simp] theorem shufflePerm_castAdd (D : Finset (Fin n)) (i : Fin D.card) :
    shufflePerm D (Fin.cast (coordCard_add_compl D) (Fin.castAdd Dᶜ.card i)) =
      D.orderEmbOfFin rfl i := by
  simp [shufflePerm, Finset.coe_orderIsoOfFin_apply]

@[simp] theorem shufflePerm_natAdd (D : Finset (Fin n)) (i : Fin Dᶜ.card) :
    shufflePerm D (Fin.cast (coordCard_add_compl D) (Fin.natAdd D.card i)) =
      Dᶜ.orderEmbOfFin rfl i := by
  simp [shufflePerm, Finset.coe_orderIsoOfFin_apply]

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
theorem joinCoords_comp_shufflePerm (D : Finset (Fin n))
    (a : Fin D.card → K) (x : Fin Dᶜ.card → K) :
    joinCoords D a x ∘ shufflePerm D ∘ Fin.cast (coordCard_add_compl D) = Fin.append a x := by
  funext i
  induction i using Fin.addCases with
  | left i => simpa [coordProjection] using congrFun (coordProjection_joinCoords D a x) i
  | right i => simpa [coordProjection] using congrFun (coordProjection_compl_joinCoords D a x) i

/-- `ε_D = sgn(π_D)`. -/
@[expose] def shuffleSign (D : Finset (Fin n)) : ℤˣ := Equiv.Perm.sign (shufflePerm D)

/-- If the coordinates in `D` precede all the others, `π_D` is the identity. -/
theorem shufflePerm_eq_one_of_initial {D : Finset (Fin n)} (hD : ∀ i ∈ D, ∀ j ∉ D, i < j) :
    shufflePerm D = 1 := by
  let v : Fin n → ℚ := fun i => i.val
  let a := coordProjection D v
  let x := coordProjection Dᶜ v
  have hj : joinCoords D a x = v := joinCoords_coordProjection D v
  apply Equiv.ext
  intro i
  change shufflePerm D i = i
  suffices v (shufflePerm D i) = v i by
    apply Fin.ext
    change (((shufflePerm D i).val : ℚ) = (i.val : ℚ)) at this
    exact_mod_cast this
  have h₁ := congrFun (joinCoords_comp_shufflePerm D a x) (Fin.cast (coordCard_add_compl D).symm i)
  have h₂ := congrFun (joinCoords_eq_append D hD a x) i
  exact (by simpa [hj] using h₁ : v (shufflePerm D i) =
    Fin.append a x (Fin.cast (coordCard_add_compl D).symm i)).trans (by simpa [hj] using h₂.symm)

theorem shuffleSign_eq_one_of_initial {D : Finset (Fin n)} (hD : ∀ i ∈ D, ∀ j ∉ D, i < j) :
    shuffleSign D = 1 := by
  rw [shuffleSign, shufflePerm_eq_one_of_initial hD, map_one]

private theorem mixedRVSign {I J : Type} (ε : ℤˣ) (j : J) :
    MixedPred S (fun (_ : I → K) (t : J → RV0 O) => t j = rv O ((ε : ℤ) : K)) := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simpa using (DefFnRep.mixedRVOne (S := S) (I := I) j)
  · simpa using (DefFnRep.mixedRVNegOne (S := S) (I := I) j)

theorem mixedRVMulSign {I J : Type} (ε : ℤˣ) (i j : J) :
    MixedPred S (fun (_ : I → K) (t : J → RV0 O) => t i * rv O ((ε : ℤ) : K) = t j) := by
  have hm := DefFnRep.mixedOfRV (I := I)
    (isRVSet_mul (S := S) (.inl i) (.inr ()) (.inl j : J ⊕ Unit))
  refine (DefFnRep.mixedExistsRV (hm.and (mixedRVSign (S := S) ε (.inr ())))).congr fun v t => ?_
  exact ⟨fun ⟨z, hz, he⟩ => (congrArg (t i * ·) he.symm).trans hz.symm,
    fun h => ⟨fun _ => rv O ((ε : ℤ) : K), h.symm, rfl⟩⟩

/-- The representative with its volume form multiplied by `rv(ε)`, for a sign `ε = ±1`. -/
@[expose] def DefFnRep.signTwist (R : DefFnRep S A) (ε : ℤˣ) : DefFnRep S A where
  m := R.m
  l := R.l
  carrier := R.carrier
  subset := R.subset
  definable := R.definable
  tag_ne_zero := R.tag_ne_zero
  finiteFibers := R.finiteFibers
  form x := R.form x * rv O ((ε : ℤ) : K)
  form_ne_zero x := mul_ne_zero (R.form_ne_zero x) (by
    rcases Int.units_eq_one_or ε with rfl | rfl
    · simpa using (rv_one_ne_zero (O := O))
    · simpa using (rv_neg_one_ne_zero (O := O)))
  form_graph := by
    let I := Fin (R.m + R.l) ⊕ Fin 1
    let i : I ⊕ Unit := .inr ()
    have hf := R.form_graph.comap id (Sum.elim (Sum.inl ∘ Sum.inl) (fun _ => i))
    have hm := mixedRVMulSign (S := S) (I := Fin n) ε i (.inl (.inr 0))
    refine (DefFnRep.mixedExistsRV (hf.and hm)).congr fun v t => ?_
    constructor
    · rintro ⟨z, ⟨h, hf⟩, hm⟩
      exact ⟨h, (congrArg (· * rv O ((ε : ℤ) : K)) hf).trans hm⟩
    · rintro ⟨h, hf⟩
      exact ⟨fun _ => R.form ⟨_, h⟩, ⟨h, rfl⟩, hf⟩

theorem DefFnRep.signTwist_one (R : DefFnRep S A) : R.signTwist 1 = R := by
  cases R
  simp [signTwist]
  funext x
  exact mul_one (M := RV0 O) _

private theorem rv_intUnit_mul_self (ε : ℤˣ) :
    rv O ((ε : ℤ) : K) * rv O ((ε : ℤ) : K) = 1 := by
  have he : ((ε : ℤ) : K) * ((ε : ℤ) : K) = 1 := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> norm_num
  rw [← map_mul, he, map_one]

private theorem unsignedValue_rv_intUnit (ε : ℤˣ) : unsignedValue O (rv O ((ε : ℤ) : K)) = 1 := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [unsignedValue_rv]

/-- The proper invariant representative with its volume form multiplied by `rv(ε)`. -/
@[expose] def DefFnDiamondRep.signTwist (R : DefFnDiamondRep S A) (ε : ℤˣ) : DefFnDiamondRep S A where
  toDefFnRep := R.toDefFnRep.signTwist ε
  proper J := by
    let c := rv O ((ε : ℤ) : K)
    refine properInvariantPair_congr_form (properInvariantPair_mul_form (R.proper J)
      (rv_intUnit_mul_self (O := O) ε) (unsignedValue_rv_intUnit (O := O) ε)) ?_
    intro p hp
    have h : (p.1, R.toDefFnRep.unpackPattern J p.2) ∈ R.carrier := hp.1
    rw [R.toDefFnRep.patternPair_form_of_mem J p h,
      (R.toDefFnRep.signTwist ε).patternPair_form_of_mem J p h]
    exact mul_comm c (R.form ⟨_, h⟩)

theorem DefFnDiamondRep.signTwist_one (R : DefFnDiamondRep S A) : R.signTwist 1 = R := by
  cases R
  simpa only [signTwist, DefFnDiamondRep.mk.injEq] using DefFnRep.signTwist_one _

section PrefixOuter

open ContractionPair

private theorem DefFnRep.signTwist_patternForm (R : DefFnRep S A) (ε : ℤˣ)
    (J : Finset (Fin R.m)) (p : (Fin n → K) × (Fin (J.card + R.l) → RV0 O))
    (hp : p ∈ (R.patternPair J).carrier) :
    ((R.signTwist ε).patternPair J).form p =
      (R.patternPair J).form p * rv O ((ε : ℤ) : K) := by
  have h : (p.1, R.unpackPattern J p.2) ∈ R.carrier := hp.1
  exact ((R.signTwist ε).patternPair_form_of_mem J p h).trans
    (congrArg (· * rv O ((ε : ℤ) : K)) (R.patternPair_form_of_mem J p h).symm)

private theorem DefFnRep.signTwist_prefix_class (I : MuVFInputs S) (R : DefFnRep S A)
    (D : Finset (Fin n)) (J : Finset (Fin R.m)) :
    let T := (R.signTwist (shuffleSign D)).patternPair J
    (muVF S).cls (R.patternPair J).sharp = (muVF S).cls
      (packObj (splitPrefixFamily D T.graphFamily) (prefixPackedOrder D J.card)
        (Equiv.refl _) (Fin.last (J.card + R.l)) (fun _ h => T.graphFamily_form_ne_zero h)) := by
  exact ContractionPair.signedPrefix_class I D (shufflePerm D)
    (shufflePerm_castAdd D) (shufflePerm_natAdd D) (R.patternPair J)
    ((R.signTwist (shuffleSign D)).patternPair J) rfl (R.signTwist_patternForm _ J)
    (mixedRVMulSign (shuffleSign D) _ _)

include H cov in
private theorem DefFnDiamondRep.signTwist_prefix_class (R : DefFnDiamondRep S A)
    (D : Finset (Fin n)) (J : Finset (Fin R.m)) :
    let Q := R.toDefFnRep.patternPair J
    let T := (R.signTwist (shuffleSign D)).toDefFnRep.patternPair J
    ∃ hp, (muVFDiamond S).cls ⟨Q.sharp, Q.sharp_isProperInvariantObject
      cov ((R.proper J).isProperInvariant_formGraph cov)⟩ = (muVFDiamond S).cls
        ⟨packObj (splitPrefixFamily D T.graphFamily) (prefixPackedOrder D J.card)
          (Equiv.refl _) (Fin.last (J.card + R.l)) (fun _ h => T.graphFamily_form_ne_zero h), hp⟩ := by
  let Q := R.toDefFnRep.patternPair J
  let R' := R.signTwist (shuffleSign D)
  let T := R'.toDefFnRep.patternPair J
  exact ContractionPair.signedPrefix_class_diamond cov H.prep D (shufflePerm D)
    (shufflePerm_castAdd D) (shufflePerm_natAdd D) Q T rfl
    (R.toDefFnRep.signTwist_patternForm _ J) (mixedRVMulSign (shuffleSign D) _ _)
    (Q.sharp_isProperInvariantObject cov ((R.proper J).isProperInvariant_formGraph cov))
    (T.sharp_isProperInvariantObject cov ((R'.proper J).isProperInvariant_formGraph cov))

include H cov in
private theorem prefix_terminal_objects {m k : ℕ} (Q : ContractionPair S n m k)
    (D : Finset (Fin n)) {kind : SpecialKind}
    (F : RetainedFieldFamily M₀ S D.card (k + Dᶜ.card))
    (f : PreparationPoint O (Fin n) Q.graphFamily.tags → F.tags → RV0 O)
    (old : Q.graphFamily.tags → F.tags)
    (hprefix : ∃ g, ContractionPrefix kind D.card (d := Dᶜ.card) (splitPrefixFamily D Q.graphFamily) F g ∧
      ∀ p ∈ Q.graphFamily.carrier,
        (g (withFieldTail (coordProjection D p.1) (coordProjection Dᶜ p.1), p.2)).2 = f p)
    (hproper : kind = .proper → IsProperInvariant O (splitPrefixFamily D Q.graphFamily).carrier)
    (hold : ∀ p ∈ Q.graphFamily.carrier, f p ∘ old = p.2)
    (hsurj : ∀ p ∈ F.carrier, ∃ q ∈ Q.graphFamily.carrier, f q = p.2) :
    let G := reindexSelected F (@finAddFlip Dᶜ.card k)
    let U := packObj (splitPrefixFamily D Q.graphFamily) (prefixPackedOrder D k)
      (Equiv.refl _) (Fin.last m) (fun _ hp => Q.graphFamily_form_ne_zero hp)
    ∃ (hn : D.card + (Dᶜ.card + k) = n + k) (W : MuVFObject M₀ S (n + k))
      (dst : Fin W.rvArity ≃ F.tags),
      (muVF S).cls U = (muVF S).cls W ∧
      (kind = .proper → ∃ (hU : Section4.MuVFObject.IsProperInvariantObject U)
        (hW : Section4.MuVFObject.IsProperInvariantObject W),
        (muVFDiamond S).cls ⟨U, hU⟩ = (muVFDiamond S).cls ⟨W, hW⟩) ∧
      (∀ p, p ∈ fromSorted W.carrier ↔
        (p.1 ∘ Fin.cast hn ∘ Fin.castAdd (Dᶜ.card + k), p.2 ∘ dst.symm) ∈ G.carrier ∧
          rv O ∘ p.1 ∘ Fin.cast hn ∘ Fin.natAdd D.card = p.2 ∘ dst.symm ∘ G.select) ∧
      ∀ p ∈ fromSorted W.carrier, MuVFObject.formExt W p = p.2 (dst.symm (old (Fin.last m))) := by
  classical
  obtain ⟨g, run, hg⟩ := hprefix
  let G := reindexSelected F (@finAddFlip Dᶜ.card k)
  let j := old (Fin.last m)
  let E := prefixPackedOrder D k
  obtain ⟨l', dst, E', w', hnz', hF, hIso, hDia, hleft, hstruct, hcomp, htag⟩ :=
    run.pack_end H.dim cov E (Equiv.refl _) (Fin.last m) (fun _ hp => Q.graphFamily_form_ne_zero hp) hproper
  let W := packObj F E' dst w' hnz'
  have heq (p : PreparationPoint O (Fin D.card) F.tags) (hp : p ∈ F.carrier) :
      p.2 w' = p.2 j := by
    obtain ⟨q, hq, he⟩ := hsurj p hp
    let q' := (withFieldTail (coordProjection D q.1) (coordProjection Dᶜ q.1), q.2)
    have hq' : q' ∈ (splitPrefixFamily D Q.graphFamily).carrier := by
      change (q'.1 ∘ splitFieldOrder D, q'.2) ∈ Q.graphFamily.carrier
      rw [show q'.1 ∘ splitFieldOrder D = q.1 from
        (withFieldTail_splitFieldOrder D _ _).trans (joinCoords_coordProjection D q.1)]
      exact hq
    calc
      p.2 w' = f q w' := congrFun he.symm w'
      _ = (g q').2 w' := congrFun (hg q hq).symm w'
      _ = q.2 (Fin.last m) := htag q' hq'
      _ = f q j := (congrFun (hold q hq) (Fin.last m)).symm
      _ = p.2 j := congrFun he j
  have hN : D.card + (Dᶜ.card + k) = n + k := by rw [← Nat.add_assoc, coordCard_add_compl]
  have hl (i : Fin D.card) :
      E' (.inl i) = Fin.cast hN (Fin.castAdd (Dᶜ.card + k) i) := by
    rw [hleft, prefixPackedOrder_retained]
    exact Fin.ext rfl
  have hr (i : Fin (Dᶜ.card + k)) :
      E' (.inr (finAddFlip i)) = Fin.cast hN (Fin.natAdd D.card i) := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [finAddFlip_apply_castAdd, ← show Fin.cast run.selected_count (Fin.natAdd k i) =
        Fin.natAdd k i from Fin.ext rfl, hcomp, prefixPackedOrder_active]
      exact Fin.ext rfl
    · rw [finAddFlip_apply_natAdd, ← show Fin.cast run.selected_count (Fin.castAdd Dᶜ.card i) =
        Fin.castAdd Dᶜ.card i from Fin.ext rfl, hstruct, prefixPackedOrder_selected]
      exact Fin.ext (by simp [Fin.val_natAdd]; have h := coordCard_add_compl D; omega)
  refine ⟨hN, W, dst, GradedScissors.cls_eq_of_iso (C := muVF S) hIso,
    (fun hk => ?_), (fun p => ?_), fun p hp => ?_⟩
  · have hU := packObj_proper cov (splitPrefixFamily D Q.graphFamily) E (Equiv.refl _) (Fin.last m)
      (fun _ hp => Q.graphFamily_form_ne_zero hp) (hproper hk)
    have hW := packObj_proper cov F E' dst w' hnz' (hF hk)
    obtain ⟨Φ⟩ := hDia hk
    let C := muVFDiamond S
    exact ⟨hU, hW, (C.levelPlusToSemiring_lpcls _).symm.trans
      ((congrArg (C.levelPlusToSemiring (n + k)) (Φ.lpcls_eq hU hW)).trans
        (C.levelPlusToSemiring_lpcls _))⟩
  · have h₁ : p.1 ∘ E' ∘ Sum.inl = p.1 ∘ Fin.cast hN ∘ Fin.castAdd (Dᶜ.card + k) :=
      funext fun i => congrArg p.1 (hl i)
    change ((p.1 ∘ E' ∘ Sum.inl, p.2 ∘ dst.symm) ∈ F.carrier ∧
      ∀ i, rv O (p.1 (E' (.inr i))) = p.2 (dst.symm (F.select i))) ↔
      (p.1 ∘ Fin.cast hN ∘ Fin.castAdd (Dᶜ.card + k), p.2 ∘ dst.symm) ∈ G.carrier ∧
        rv O ∘ p.1 ∘ Fin.cast hN ∘ Fin.natAdd D.card = p.2 ∘ dst.symm ∘ G.select
    rw [h₁]
    refine and_congr_right fun _ => ⟨fun he => funext fun i => ?_, fun he i => ?_⟩
    · change rv O (p.1 (Fin.cast hN (Fin.natAdd D.card i))) =
        p.2 (dst.symm (F.select (finAddFlip i)))
      rw [← hr]
      exact he (finAddFlip i)
    · obtain ⟨i, rfl⟩ := finAddFlip.surjective i
      have hi := congrFun he i
      change rv O (p.1 (Fin.cast hN (Fin.natAdd D.card i))) =
        p.2 (dst.symm (F.select (finAddFlip i))) at hi
      rw [← hr] at hi
      exact hi
  · have ht : (p.1 ∘ E' ∘ Sum.inl, p.2 ∘ dst.symm) ∈ F.carrier := hp.1
    exact (MuVFObject.formExt_of_mem W hp).trans (heq _ ht)

include H cov in
private theorem prefix_terminal_outer_class {m k : ℕ} (Q : ContractionPair S n m k)
    (D : Finset (Fin n)) {kind : SpecialKind}
    (F : RetainedFieldFamily M₀ S D.card (k + Dᶜ.card))
    (f : PreparationPoint O (Fin n) Q.graphFamily.tags → F.tags → RV0 O)
    (old : Q.graphFamily.tags → F.tags)
    (hprefix : ∃ g, ContractionPrefix kind D.card (d := Dᶜ.card) (splitPrefixFamily D Q.graphFamily) F g ∧
      ∀ p ∈ Q.graphFamily.carrier,
        (g (withFieldTail (coordProjection D p.1) (coordProjection Dᶜ p.1), p.2)).2 = f p)
    (hproper : kind = .proper → IsProperInvariant O (splitPrefixFamily D Q.graphFamily).carrier)
    (hold : ∀ p ∈ Q.graphFamily.carrier, f p ∘ old = p.2)
    (hsurj : ∀ p ∈ F.carrier, ∃ q ∈ Q.graphFamily.carrier, f q = p.2)
    {l : ℕ} (e : Fin l ≃ F.tags)
    (hbase : ∀ p ∈ F.carrier, p.1 ∈ projectedDomain D A)
    (hform : ∀ p ∈ F.carrier, p.2 (old (Fin.last m)) ≠ 0) :
    (DefFnRep.ofTerminal (reindexSelected F (@finAddFlip Dᶜ.card k))
      e (old (Fin.last m)) hbase hform).liftClass =
      (muVF S).cls (packObj (splitPrefixFamily D Q.graphFamily) (prefixPackedOrder D k)
        (Equiv.refl _) (Fin.last m) (fun _ hp => Q.graphFamily_form_ne_zero hp)) := by
  classical
  let G := reindexSelected F (@finAddFlip Dᶜ.card k)
  let j := old (Fin.last m)
  obtain ⟨hN, W, dst, hIso, _, hc, hf⟩ :=
    prefix_terminal_objects H cov Q D F f old hprefix hproper hold hsurj
  let Z : MixedSet O (n + k) W.rvArity :=
    W.carrier ∩ {p | ∀ i, p .rv (dst.symm (G.select i)) ≠ 0}
  have hZ : SortedDefinableOver M₀ S.carrier Z := W.definable.inter
    (MixedPred.iInter fun i => (DefFnRep.mixedRVZero
      (S := S) (I := Fin (n + k)) (dst.symm (G.select i))).not).to_set
  let V := W.restrict Z hZ inter_subset_left
  have hW : (muVF S).cls V = (muVF S).cls W :=
    MuVFObject.cls_restrict_of_zero H.dim W hZ inter_subset_left fun p hp => by
      have hn : ¬ ∀ i, p .rv (dst.symm (G.select i)) ≠ 0 := fun hn => hp.2 ⟨hp.1, hn⟩
      obtain ⟨i, hi⟩ := not_forall.mp hn
      have hmem : (p .vf, p .rv) ∈ fromSorted W.carrier := (mem_fromSorted_iff p).mp hp.1
      have hval := congrFun ((hc (p .vf, p .rv)).mp hmem).2 i
      exact ⟨Fin.cast hN (Fin.natAdd D.card i), (rv_eq_zero_iff O).mp (hval.trans (not_ne_iff.mp hi))⟩
  refine (DefFnRep.ofTerminal_outer_class_cast H.dim G e j hbase hform hN V dst ?_ ?_).trans
    (hW.trans hIso.symm)
  · intro p
    change (p ∈ fromSorted W.carrier ∧ ∀ i, p.2 (dst.symm (G.select i)) ≠ 0) ↔ _
    exact ⟨fun ⟨hp, hn⟩ => ⟨((hc p).mp hp).1, hn, ((hc p).mp hp).2⟩,
      fun ⟨h₁, hn, h₂⟩ => ⟨(hc p).mpr ⟨h₁, h₂⟩, hn⟩⟩
  · intro p hp
    exact (MuVFObject.formExt_of_mem V hp).trans
      ((MuVFObject.formExt_of_mem W hp.1).symm.trans (hf p hp.1))

include H cov in
private theorem prefix_terminal_outer_diamond_class {m k : ℕ} (Q : ContractionPair S n m k)
    (D : Finset (Fin n))
    (F : RetainedFieldFamily M₀ S D.card (k + Dᶜ.card))
    (f : PreparationPoint O (Fin n) Q.graphFamily.tags → F.tags → RV0 O)
    (old : Q.graphFamily.tags → F.tags)
    (hprefix : ∃ g, ContractionPrefix .proper D.card (d := Dᶜ.card) (splitPrefixFamily D Q.graphFamily) F g ∧
      ∀ p ∈ Q.graphFamily.carrier,
        (g (withFieldTail (coordProjection D p.1) (coordProjection Dᶜ p.1), p.2)).2 = f p)
    (hproper : IsProperInvariant O (splitPrefixFamily D Q.graphFamily).carrier)
    (hold : ∀ p ∈ Q.graphFamily.carrier, f p ∘ old = p.2)
    (hsurj : ∀ p ∈ F.carrier, ∃ q ∈ Q.graphFamily.carrier, f q = p.2)
    (hFproper : IsProperInvariant O F.carrier)
    {l : ℕ} (e : Fin l ≃ F.tags)
    (hbase : ∀ p ∈ F.carrier, p.1 ∈ projectedDomain D A)
    (hform : ∀ p ∈ F.carrier, p.2 (old (Fin.last m)) ≠ 0) :
    ∃ hp, (DefFnDiamondRep.ofTerminal (reindexSelected F (@finAddFlip Dᶜ.card k))
      e (old (Fin.last m)) cov hbase hform hFproper).liftClass H cov =
      (muVFDiamond S).cls ⟨packObj (splitPrefixFamily D Q.graphFamily) (prefixPackedOrder D k)
        (Equiv.refl _) (Fin.last m) (fun _ hp => Q.graphFamily_form_ne_zero hp), hp⟩ := by
  classical
  let G := reindexSelected F (@finAddFlip Dᶜ.card k)
  let j := old (Fin.last m)
  let T := DefFnDiamondRep.ofTerminal G e j cov hbase hform hFproper
  obtain ⟨hN, W, dst, _, hDia, hc, hf⟩ :=
    prefix_terminal_objects H cov Q D F f old hprefix (fun _ => hproper) hold hsurj
  obtain ⟨hS, hW, hIso⟩ := hDia rfl
  refine ⟨hS, (T.liftClass_eq_top_of_ne_zero H cov (fun a =>
    DefFnRep.ofTerminal_labels_ne_zero G e j hbase hform a)).trans ?_⟩
  have hQ := (T.toDefFnRep.patternPair Finset.univ).sharp_isProperInvariantObject cov
    ((T.proper Finset.univ).isProperInvariant_formGraph cov)
  refine (DefFnRep.ofTerminal_outer_diamond_class cov H.prep G e j hbase hform hFproper
    hN W dst hW (fun p => ?_) hf hQ).trans hIso.symm
  rw [hc p]
  obtain ⟨δ, hδ, hb⟩ := (isDoublyBoundedRV_iff _).mp hFproper.doublyBounded
  refine ⟨fun ⟨hp, he⟩ => ⟨hp, fun i => ?_, he⟩, fun ⟨hp, _, he⟩ => ⟨hp, he⟩⟩
  have hl := (hb _ ⟨_, hp, rfl⟩ (G.select i)).1
  change δ ≤ unsignedValue O (p.2 (dst.symm (G.select i))) at hl
  intro hz
  have hz' : unsignedValue O (p.2 (dst.symm (G.select i))) = 0 :=
    (congrArg (unsignedValue O) hz).trans (map_zero _)
  exact hδ (le_antisymm (hz' ▸ hl) zero_le)

end PrefixOuter

include H fibers cov in
/-- Theorem 5.32: the total integral. The inner integral over the coordinates outside `D`, of the function with
volume form twisted by `ε_D`, integrates over the projection to the integral over `A`. -/
theorem theorem_5_32_total (R : DefFnRep S A) (D : Finset (Fin n)) (_ : D.Nonempty)
    {g} (hg : IsFiberIntegral H fibers cov (R.signTwist (shuffleSign D)) D g) :
    integralOn H fibers cov g = R.integral H fibers cov := by
  classical
  let R' := R.signTwist (shuffleSign D)
  let X (J : Finset (Fin R'.m)) (T : DefFnRep S (projectedDomain D A)) :=
    T.liftClass = (muVF S).cls (R.patternPair J).sharp
  obtain ⟨T, V, hT, ⟨V', C', hVV', hV'⟩, hsum⟩ :=
    exists_pseudoFiberIntegral_with_charts H fibers cov R' D X (by
      rintro J F f old ⟨g, run, hg⟩ hold hsurj l e hbase hform
      exact (prefix_terminal_outer_class H cov (R'.patternPair J) D F f old
        ⟨g, run, fun p _ => hg p⟩ (fun h => by cases h) hold hsurj e hbase hform).trans
        (R.signTwist_prefix_class H.dim D J).symm)
  obtain ⟨U, C, hgU, hU⟩ := hg
  have he : g = ⟦V⟧ := by
    rw [hgU, hVV']
    apply Quotient.sound
    exact ⟨∅, ⟨.falsum, fun _ => Iff.rfl⟩, vfDimLT_empty D.card, fun a ha _ =>
      (hU a ha).2.trans (hV' a ha).2.symm⟩
  rw [he]
  change V.integral H fibers cov = R.integral H fibers cov
  unfold DefFnRep.integral
  exact congrArg (theorem_5_28_graded H fibers cov).choose
    (hsum.trans (Finset.sum_congr rfl fun J _ => hT J))

include H fibers cov in
/-- Theorem 5.32, the total integral, when the retained coordinates come first (`ε_D = 1`). -/
theorem theorem_5_32_total_initial (R : DefFnRep S A) (D : Finset (Fin n)) (hne : D.Nonempty)
    (hD : ∀ i ∈ D, ∀ j ∉ D, i < j) {g} (hg : IsFiberIntegral H fibers cov R D g) :
    integralOn H fibers cov g = R.integral H fibers cov :=
  theorem_5_32_total H fibers cov R D hne
    (by rwa [shuffleSign_eq_one_of_initial hD, DefFnRep.signTwist_one])

include H fibers cov in
/-- Theorem 5.32: comparison of the integrals over two projections, for any two choices of retained coordinates and inner functions. -/
theorem theorem_5_32 (R : DefFnRep S A) (D D' : Finset (Fin n)) (_ : D.Nonempty) (_ : D'.Nonempty)
    {g g'} (hg : IsFiberIntegral H fibers cov (R.signTwist (shuffleSign D)) D g)
    (hg' : IsFiberIntegral H fibers cov (R.signTwist (shuffleSign D')) D' g') :
    integralOn H fibers cov g = integralOn H fibers cov g' :=
  (theorem_5_32_total H fibers cov R D ‹D.Nonempty› hg).trans
    (theorem_5_32_total H fibers cov R D' ‹D'.Nonempty› hg').symm

include H fibers cov in
private theorem exists_properFiberTerminals (R : DefFnDiamondRep S A) (D : Finset (Fin n))
    (X : Finset (Fin R.m) → DefFnDiamondRep S (projectedDomain D A) → Prop)
    (hX : ∀ (J : Finset (Fin R.m))
      (F : RetainedFieldFamily M₀ S D.card (J.card + Dᶜ.card))
      (f : PreparationPoint O (Fin n) (R.toDefFnRep.patternPair J).graphFamily.tags → F.tags → RV0 O)
      (old : (R.toDefFnRep.patternPair J).graphFamily.tags → F.tags),
      (∃ g, ContractionPrefix .proper D.card (d := Dᶜ.card)
        (splitPrefixFamily D (R.toDefFnRep.patternPair J).graphFamily) F g ∧
        ∀ p ∈ (R.toDefFnRep.patternPair J).graphFamily.carrier,
          (g (withFieldTail (coordProjection D p.1) (coordProjection Dᶜ p.1), p.2)).2 = f p) →
      IsProperInvariant O (splitPrefixFamily D (R.toDefFnRep.patternPair J).graphFamily).carrier →
      (∀ p ∈ (R.toDefFnRep.patternPair J).graphFamily.carrier, f p ∘ old = p.2) →
      (∀ p ∈ F.carrier, ∃ q ∈ (R.toDefFnRep.patternPair J).graphFamily.carrier, f q = p.2) →
      ∀ (hF : IsProperInvariant O F.carrier) {l : ℕ} (e : Fin l ≃ F.tags)
        (hbase : ∀ p ∈ F.carrier, p.1 ∈ projectedDomain D A)
        (hform : ∀ p ∈ F.carrier, p.2 (old (Fin.last (J.card + R.l))) ≠ 0),
      X J (DefFnDiamondRep.ofTerminal (reindexSelected F (@finAddFlip Dᶜ.card J.card)) e
        (old (Fin.last (J.card + R.l))) cov hbase hform hF)) :
    ∃ (C : FiberContractions .proper R.toDefFnRep D)
      (T : Finset (Fin R.m) → DefFnDiamondRep S (projectedDomain D A)),
      (∀ J, X J (T J)) ∧ ∀ a J, (T J).fiberClass a = (muRVdb M₀ (baseAt S a)).cls
        (((R.toDefFnRep.slice D a).patternPair J).measuredDb (C.run a J)) := by
  classical
  let Z := R.toDefFnRep
  let Q (J : Finset (Fin R.m)) := Z.patternPair J
  choose F f old hpref hsourceProper hgraph hproper hold hrun using fun J : Finset (Fin R.m) =>
    exists_uniformProperContractions_run cov H.prep H.lift.baseVFPoints D (Q J).graphFamily
      ((R.proper J).isProperInvariant_formGraph cov)
  choose lift hlift hlift_tag using hrun
  have hnumber (J : Finset (Fin R.m)) : ∃ l, Nonempty (Fin l ≃ (F J).tags) := by
    let finiteTags := (F J).finiteTags
    obtain ⟨l, ⟨e⟩⟩ := Finite.exists_equiv_fin (F J).tags
    exact ⟨l, ⟨e.symm⟩⟩
  choose arity number using hnumber
  let e (J : Finset (Fin R.m)) : Fin (arity J) ≃ (F J).tags := (number J).some
  let U (a : Fin D.card → K) (J : Finset (Fin R.m)) := (Z.slice D a).patternPair J
  let run (a : Fin D.card → K) (J : Finset (Fin R.m)) :
      StandardContraction .proper (U a J).graphFamily (Equiv.refl _) :=
    { headStart := (U a J).graphFamily_headStart
      properDomain := fun _ => ((R.slice D a).proper J).isProperInvariant_formGraph
        (integrationCovAt H fibers cov a)
      terminal := terminalFiberFamily (F J) a
      lift := lift J a
      run := (hlift J a).changeSource (Z.slice_patternPair_graphFamily D a J).symm
      arity := arity J
      tags := e J }
  have htags (a : Fin D.card → K) (J : Finset (Fin R.m))
      (p : (Fin Dᶜ.card → K) × (Fin (J.card + R.l + 1) → RV0 O))
      (hp : p ∈ (coordSliceFamily D (Q J).graphFamily a).carrier) :
      (run a J).contract p = f J (joinCoords D a p.1, p.2) ∘ e J :=
    congrArg (· ∘ e J) (hlift_tag J a p hp)
  let C : FiberContractions .proper Z D :=
    { order := Equiv.refl _
      arity := arity
      run := run
      size_eq := fun _ _ => rfl
      uniform := fun J => by
        have h := MixedPred.comap (hgraph J) id (Sum.map id (e J).symm)
        refine h.congr fun v t => ?_
        have ht : (t ∘ Sum.inr ∘ (e J).symm) ∘ e J = t ∘ Sum.inr := by
          funext i
          simp
        dsimp only
        rw [Z.slice_patternPair_graphCarrier]
        change ((v, t ∘ Sum.inl) ∈ (Q J).graphFamily.carrier ∧
          f J (v, t ∘ Sum.inl) = t ∘ Sum.inr ∘ (e J).symm) ↔
          (joinCoords D (coordProjection D v) (coordProjection Dᶜ v), t ∘ Sum.inl) ∈ (Q J).graphFamily.carrier ∧
            ∀ i, (run (coordProjection D v) J).contract (coordProjection Dᶜ v, t ∘ Sum.inl) i = t (.inr i)
        rw [joinCoords_coordProjection]
        refine and_congr_right fun hp => ?_
        have hs : (coordProjection Dᶜ v, t ∘ Sum.inl) ∈
            (coordSliceFamily D (Q J).graphFamily (coordProjection D v)).carrier := by
          change (joinCoords D (coordProjection D v) (coordProjection Dᶜ v), t ∘ Sum.inl) ∈
            (Q J).graphFamily.carrier
          rwa [joinCoords_coordProjection]
        have htag := (htags (coordProjection D v) J (coordProjection Dᶜ v, t ∘ Sum.inl) hs).trans
          (congrArg (fun w => f J (w, t ∘ Sum.inl) ∘ e J) (joinCoords_coordProjection D v))
        refine ⟨fun h i =>
          congrFun (htag.trans ((congrArg (· ∘ e J) h).trans ht)) i, ?_⟩
        intro h
        have he := (htag.symm.trans (funext h)).trans ht.symm
        funext i
        obtain ⟨j, rfl⟩ := (e J).surjective i
        exact congrFun he j }
  have hsource (J : Finset (Fin R.m)) {a : Fin D.card → K} {t : (F J).tags → RV0 O}
      (ht : (a, t) ∈ (F J).carrier) :
      ∃ p : (Fin Dᶜ.card → K) × (Fin (J.card + R.l + 1) → RV0 O),
        (joinCoords D a p.1, p.2) ∈ (Q J).graphFamily.carrier ∧ f J (joinCoords D a p.1, p.2) = t := by
    have ht' : (Fin.elim0, t) ∈ (terminalFiberFamily (F J) a).carrier := ht
    rw [← (hlift J a).terminal_image] at ht'
    obtain ⟨p, hp, he⟩ := ht'
    exact ⟨p, hp, (hlift_tag J a p hp).symm.trans (congrArg Prod.snd he)⟩
  let F' (J : Finset (Fin R.m)) := reindexSelected (F J) (@finAddFlip Dᶜ.card J.card)
  let j (J : Finset (Fin R.m)) := old J (Fin.last (J.card + R.l))
  have hbase (J : Finset (Fin R.m)) (p) (hp : p ∈ (F' J).carrier) : p.1 ∈ projectedDomain D A := by
    obtain ⟨x, hx, _⟩ := hsource J hp
    obtain ⟨q, hq, he⟩ := hx
    have ha : q.1 = joinCoords D p.1 x.1 := congrArg Prod.fst he
    exact ⟨q.1, Z.subset _ hq.1, by rw [ha, coordProjection_joinCoords]⟩
  have hform (J : Finset (Fin R.m)) (p) (hp : p ∈ (F' J).carrier) : p.2 (j J) ≠ 0 := by
    obtain ⟨x, hx, he⟩ := hsource J hp
    rw [← he]
    have he' : f J (joinCoords D p.1 x.1, x.2) (j J) = x.2 (Fin.last (J.card + R.l)) :=
      congrFun (hold J _ hx) (Fin.last (J.card + R.l))
    rw [he']
    exact (Q J).graphFamily_form_ne_zero hx
  let T (J : Finset (Fin R.m)) :=
    DefFnDiamondRep.ofTerminal (F' J) (e J) (j J) cov (hbase J) (hform J) (hproper J)
  have hclass (a : Fin D.card → K) (J : Finset (Fin R.m)) :
      (T J).fiberClass a = (muRVdb M₀ (baseAt S a)).cls ((U a J).measuredDb (run a J)) := by
    let c := run a J
    have hidx : c.labelIndex = (e J).symm ∘ (F' J).select := by
      funext i
      induction i using Fin.addCases with
      | left i =>
          simp only [c, run, F', reindexSelected, StandardContraction.labelIndex,
            Equiv.refl_symm, Equiv.refl_apply, terminalFiberFamily, RetainedFieldFamily.terminalSelect]
          refine congrArg ((e J).symm ∘ (F J).select) ?_
          exact (Fin.addCases_left (motive := fun _ => Fin (J.card + Dᶜ.card))
            (left := fun i => Fin.natAdd J.card i) (right := Fin.castAdd Dᶜ.card) i).trans
              (finAddFlip_apply_castAdd i J.card).symm
      | right i =>
          simp only [c, run, F', reindexSelected, StandardContraction.labelIndex,
            Equiv.refl_symm, Equiv.refl_apply, terminalFiberFamily, RetainedFieldFamily.terminalSelect]
          refine congrArg ((e J).symm ∘ (F J).select) ?_
          exact (Fin.addCases_right (motive := fun _ => Fin (J.card + Dᶜ.card))
            (left := fun i => Fin.natAdd J.card i) (right := Fin.castAdd Dᶜ.card) i).trans
              (finAddFlip_apply_natAdd i Dᶜ.card).symm
    apply DefFnDiamondRep.ofTerminal_fiberClass (F' J) (e J) (j J) cov (hbase J) (hform J)
      (hproper J) a (fibers a).rv ((U a J).measuredDb c) (e J)
    · intro t
      refine (mem_measured_iff525 (U a J) c t).trans ?_
      rw [hidx]
      rfl
    · intro t
      change ((U a J).measured c).label t = t.val ∘ (e J).symm ∘ (F' J).select
      exact ((U a J).measured_label_top c t).trans (congrArg (t.val ∘ ·) hidx)
    · intro t
      change ((U a J).measured c).form t = t.val ((e J).symm (j J))
      have hm : t.val ∈ c.contract '' (U a J).graphFamily.carrier := c.contract_image.symm ▸ t.property.1
      obtain ⟨p, hp, he⟩ := hm
      have hs : (joinCoords D a p.1, p.2) ∈ (Q J).graphFamily.carrier := by
        change p ∈ ((Z.slice D a).patternPair J).graphFamily.carrier at hp
        rw [Z.slice_patternPair_graphCarrier] at hp
        exact hp
      rw [show ((U a J).measured c).form t = p.2 (Fin.last (J.card + R.l)) from
        (U a J).measured_form c p hp t he, ← he]
      change p.2 (Fin.last (J.card + R.l)) = (run a J).contract p ((e J).symm (j J))
      refine Eq.trans ?_ (congrFun (htags a J p hs) ((e J).symm (j J))).symm
      have hForm : f J (joinCoords D a p.1, p.2) (j J) = p.2 (Fin.last (J.card + R.l)) :=
        congrFun (hold J _ hs) (Fin.last (J.card + R.l))
      change p.2 (Fin.last (J.card + R.l)) = f J (joinCoords D a p.1, p.2) (e J ((e J).symm (j J)))
      rw [Equiv.apply_symm_apply]
      exact hForm.symm
  refine ⟨C, T, fun J => hX J (F J) (f J) (old J) (hpref J) (hsourceProper J) (hold J) ?_
    (hproper J) (e J) (hbase J) (hform J), hclass⟩
  intro p hp
  obtain ⟨q, hq, he⟩ := hsource J hp
  exact ⟨(joinCoords D p.1 q.1, q.2), hq, he⟩

include H fibers cov in
theorem theorem_5_32_inner_diamond (hA : MixedPred S (R := Empty) (fun v _ => v ∈ A))
    (R : DefFnDiamondRep S A) (D : Finset (Fin n)) (_ : D.Nonempty) :
    ∃ g, IsFiberIntegralDiamond H fibers cov R D g := by
  classical
  obtain ⟨C, T, _, hT⟩ := exists_properFiberTerminals H fibers cov R D
    (fun _ _ => True) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
  obtain ⟨V, hV⟩ := DefFnDiamondRep.exists_sum_fiberClass cov T Finset.univ (fun a => (fibers a).rv)
  refine ⟨Quotient.mk (diamondSetoid S _) V, V, C, rfl, fun a _ => ?_⟩
  have he : V.fiberClass a = C.terminalClassDb a :=
    (hV a).trans (Finset.sum_congr rfl fun J _ => hT a J)
  exact ⟨he, (congrArg (ispDbRingCon (baseAt S a)).mk' he).trans (C.integral_slice_diamond H fibers cov a).symm⟩

include H fibers cov in
theorem theorem_5_32_total_diamond (R : DefFnDiamondRep S A) (D : Finset (Fin n)) (_ : D.Nonempty)
    {g} (hg : IsFiberIntegralDiamond H fibers cov (R.signTwist (shuffleSign D)) D g) :
    integralOnDiamond H fibers cov g = R.integral H fibers cov := by
  classical
  let R' := R.signTwist (shuffleSign D)
  let X (J : Finset (Fin R'.m)) (T : DefFnDiamondRep S (projectedDomain D A)) :=
    let Q := R.toDefFnRep.patternPair J
    T.liftClass H cov = (muVFDiamond S).cls
      ⟨Q.sharp, Q.sharp_isProperInvariantObject cov ((R.proper J).isProperInvariant_formGraph cov)⟩
  obtain ⟨C, T, hT, hF⟩ := exists_properFiberTerminals H fibers cov R' D X (by
    intro J F f old hg hp hold hsurj hF l e hbase hform
    obtain ⟨_, hsource⟩ := R.signTwist_prefix_class H cov D J
    obtain ⟨_, hterminal⟩ := prefix_terminal_outer_diamond_class H cov (R'.toDefFnRep.patternPair J)
      D F f old hg hp hold hsurj hF e hbase hform
    exact hterminal.trans hsource.symm)
  obtain ⟨V, hV, hsum⟩ :=
    DefFnDiamondRep.exists_sum_fiberClass_liftClass H cov T Finset.univ (fun a => (fibers a).rv)
  obtain ⟨U, _, hgU, hU⟩ := hg
  let v : DefFnDiamond S (projectedDomain D A) := Quotient.mk (diamondSetoid S _) V
  have he : g = v := by
    rw [hgU]
    apply DefFnDiamond.ext
    intro a
    have hfiber : V.fiberClass a.val = C.terminalClassDb a.val :=
      (hV a.val).trans (Finset.sum_congr rfl fun J _ => hF a.val J)
    have hvalue : V.value a.val =
        (R'.slice D a.val).integral (fibers a.val) (integrationFibersAt fibers a.val)
          (integrationCovAt H fibers cov a.val) :=
      (congrArg (ispDbRingCon (baseAt S a.val)).mk' hfiber).trans
        (C.integral_slice_diamond H fibers cov a.val).symm
    exact (hU a.val a.property).2.trans hvalue.symm
  rw [he]
  change V.integral H fibers cov = R.integral H fibers cov
  unfold DefFnDiamondRep.integral
  exact congrArg (theorem_5_28_db_graded H fibers cov).choose
    (hsum.trans (Finset.sum_congr rfl fun J _ => hT J))

include H fibers cov in
theorem theorem_5_32_total_initial_diamond (R : DefFnDiamondRep S A) (D : Finset (Fin n))
    (hne : D.Nonempty) (hD : ∀ i ∈ D, ∀ j ∉ D, i < j) {g} (hg : IsFiberIntegralDiamond H fibers cov R D g) :
    integralOnDiamond H fibers cov g = R.integral H fibers cov :=
  theorem_5_32_total_diamond H fibers cov R D hne
    (by rwa [shuffleSign_eq_one_of_initial hD, DefFnDiamondRep.signTwist_one])

include H fibers cov in
theorem theorem_5_32_diamond (R : DefFnDiamondRep S A) (D D' : Finset (Fin n))
    (_ : D.Nonempty) (_ : D'.Nonempty) {g g'}
    (hg : IsFiberIntegralDiamond H fibers cov (R.signTwist (shuffleSign D)) D g)
    (hg' : IsFiberIntegralDiamond H fibers cov (R.signTwist (shuffleSign D')) D' g') :
    integralOnDiamond H fibers cov g = integralOnDiamond H fibers cov g' :=
  (theorem_5_32_total_diamond H fibers cov R D ‹D.Nonempty› hg).trans
    (theorem_5_32_total_diamond H fibers cov R D' ‹D'.Nonempty› hg').symm

end IntegrationTCVF.Section5
