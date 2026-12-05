module

public import TCVFSection5.Lemma516
public import TCVFSection5.Lemma523
public import TCVFSection5.Lemma524FixedHeads
public import TCVFSection5.Lemma524SlicesAndTags
public import TCVFSection5.Lemma516FinalComparison
public import TCVFSection5.Corollary517FibersAndSlices
public import TCVFSection5.Lemma524Translation
public import Section5.ContractionTailOrders
import all TCVFSection5.Lemma516Bookends
import all TCVFSection5.BlowupCongruence
import all TCVFSection5.Lemma516FinalBases
import all TCVFSection5.Lemma514
import all TCVFSection5.Lemma516PathSchemes

/-!
# Comparison of contraction runs

Compare pseudo plane contractions by terminal tag recoding, transport runs with a common first
head, and pass between runs on retained families and standard contractions of formed pairs.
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
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

/-! ## Measured fibers of the terminal tag recoding -/

section

namespace ContractionPair

variable {m : ℕ} {A : ContractionPair S 2 m 0} {kind : SpecialKind} {σ : Equiv.Perm (Fin 2)}

theorem terminalTagged_projection (C : StandardContraction kind A.graphFamily σ) :
    Prod.fst '' A.carrier = Prod.fst '' (terminalTagged C).carrier := by
  change Prod.fst '' A.carrier = Prod.fst '' (terminalPoint C '' (formGraph A.form '' A.carrier))
  rw [Set.image_image, Set.image_image]
  rfl

private theorem mem_fiberComponent_zero (a : Fin 2 → K) (t : Fin (m + 1) → RV0 O) :
    t ∈ (A.fiberComponent a 0).carrier ↔ (a, t) ∈ A.graphFamily.carrier := by
  refine (mem_top_degree_iff (A.fiberLe a) (t := t)).trans ?_
  exact ⟨fun ⟨ht, _⟩ => ht, fun ht => ⟨ht, fun i => i.elim0⟩⟩

theorem terminalTagged_fiber_iso (C : StandardContraction kind A.graphFamily σ)
    (a : Fin 2 → K) (I : RVAlgebraInputs (baseAt S a)) :
    (A.fiberComponent a 0).Isomorphic ((terminalTagged C).fiberComponent a 0) := by
  let B := terminalTagged C
  let g (t : Fin (m + 1) → RV0 O) := (terminalTagMap C (a, t)).2
  have hb := terminalTagMap_bijOn C
  erw [fromSorted_sharp_eq_graphFamily A, fromSorted_sharp_eq_graphFamily B] at hb
  let F : (A.fiberComponent a 0).carrier ≃ (B.fiberComponent a 0).carrier :=
    Equiv.ofBijective (fun x => ⟨g x.val, (mem_fiberComponent_zero a _).mpr
      (hb.mapsTo ((mem_fiberComponent_zero a _).mp x.property))⟩) (by
        constructor
        · intro x y he
          have h := hb.injOn ((mem_fiberComponent_zero a _).mp x.property)
            ((mem_fiberComponent_zero a _).mp y.property) (Prod.ext rfl (congrArg Subtype.val he))
          exact Subtype.ext (congrArg Prod.snd h)
        · intro y
          obtain ⟨x, hx, he⟩ := hb.surjOn ((mem_fiberComponent_zero a _).mp y.property)
          have ex : x = (a, x.2) := Prod.ext ((terminalTagMap_fst C x).symm.trans (congrArg Prod.fst he)) rfl
          refine ⟨⟨x.2, (mem_fiberComponent_zero a _).mpr (ex ▸ hx)⟩, Subtype.ext ?_⟩
          exact congrArg Prod.snd ((congrArg (terminalTagMap C) ex).symm.trans he))
  let ren : Fin 2 ⊕ Fin 2 → Empty ⊕ Fin 2 := Sum.elim Sum.inr Sum.inr
  have hgraph : MixedPred (baseAt S a) (fun (_ : Empty → K)
      (t : Fin (m + 1) ⊕ Fin (C.arity + 1) → RV0 O) =>
      (a, t ∘ Sum.inl) ∈ A.graphFamily.carrier ∧ g (t ∘ Sum.inl) = t ∘ Sum.inr) := by
    have eq : (M₀).termGenerated (centerAssignment O hO.out P S a) = baseAt S a := by
      rw [show centerAssignment O hO.out P S a = namedTuple S (fieldTupleAssignment a) by
        funext s; cases s <;> rfl]
    have hp := mixedPred_fixTail ((terminalTagMap_graph C).comap ren id) a
    rw [eq] at hp
    refine hp.congr fun _ t => ?_
    change ((a, t ∘ Sum.inl) ∈ fromSorted A.sharp.carrier ∧
      terminalTagMap C (a, t ∘ Sum.inl) = (a, t ∘ Sum.inr)) ↔ _
    erw [fromSorted_sharp_eq_graphFamily A]
    exact and_congr_right fun _ => ⟨congrArg Prod.snd, fun he =>
      Prod.ext (terminalTagMap_fst C _) he⟩
  have hF : SortedDefinableOver M₀ (baseAt S a).carrier
      (rvGraph (X := CanonicalSort O) (fun x : (A.fiberComponent a 0).carrier => (F x).val)) := by
    have hh := isRVSet_of_mixedPred hgraph
    obtain ⟨φ, hφ⟩ := hh
    refine ⟨φ, fun v => Iff.trans ?_ (hφ v)⟩
    change (∃ x : (A.fiberComponent a 0).carrier, x.val = v .rv ∘ Sum.inl ∧ (F x).val = v .rv ∘ Sum.inr) ↔
      ((a, v .rv ∘ Sum.inl) ∈ A.graphFamily.carrier ∧ g (v .rv ∘ Sum.inl) = v .rv ∘ Sum.inr)
    constructor
    · rintro ⟨x, hx, hy⟩
      exact ⟨hx ▸ (mem_fiberComponent_zero a _).mp x.property, hx ▸ hy⟩
    · rintro ⟨hx, hy⟩
      exact ⟨⟨_, (mem_fiberComponent_zero a _).mpr hx⟩, rfl, hy⟩
  refine rvHom_of_perm I.laws I.sat _ _ F hF 1 (fun _ => Subsingleton.elim _ _) fun x => ?_
  rw [residueRV_sign_one]
  change x.val (Fin.last m) =
    (Fin.snoc (α := fun _ => RV0 O) (C.contract (a, x.val)) (x.val (Fin.last m))) (Fin.last C.arity) * 1
  rw [Fin.snoc_last]
  exact (mul_one (M := RV0 O) _).symm

end ContractionPair

end

/-! ## Comparison of pseudo plane runs -/

section

local notation "Fam" => RetainedFieldFamily M₀ S

namespace ContractionPair

/-- Compare any two plane contractions by the common preparation of Lemma 5.23. -/
theorem comparePlaneOrders (I : ContractionComparisonInputs S)
    (Ia : ∀ {r : ℕ} (a : Fin r → K), ContractionComparisonInputs (baseAt S a))
    (chart : ChartsAtMixedBases S 0) {m : ℕ} (A : ContractionPair S 2 m 0)
    (C : StandardContraction .pseudo A.graphFamily order12)
    (D : StandardContraction .pseudo A.graphFamily order21) :
    Isp (A.measured C) (A.measured D) := by
  obtain ⟨_, E, hE⟩ := lemma_5_21 I.covariance I.head chart A
  let B := terminalTagged E
  obtain ⟨C', D', he⟩ := lemma_5_22_tag_form I.algebra I.covariance I.charts I.head I.points B
    (terminalTagged_isTwoCellFamily E hE) (terminalTagged_form E)
  have proj := terminalTagged_projection E
  have fibers (a : Fin 2 → K) (_ : a ∈ Prod.fst '' A.carrier) :
      Isp (A.fiberComponent a 0) (B.fiberComponent a 0) :=
    ⟨_, _, 0, 0, rfl, rfl, terminalTagged_fiber_iso E a (Ia a).algebra⟩
  have hC := A.lemma_5_16 I Ia B proj fibers C C'
  have hD := A.lemma_5_16 I Ia B proj fibers D D'
  let eqv := isp_equivalence I.algebra 2
  exact eqv.trans (corollary_5_7 I.algebra rfl he hC) (eqv.symm hD)

/-- Compare two plane endpoints over the base naming the common head-start labels. -/
theorem compare_fixedHeadPlane_pseudo {k m r s : ℕ} (A : ContractionPair S 2 m k)
    (Ia : ∀ {t : ℕ} (a : Fin t → K), ContractionComparisonInputs (baseAt S a))
    (Imix : ∀ {t : ℕ} (a : Fin t → K), ChartsAtMixedBases (baseAt S a) 0)
    {U U' : Fam 1 (k + 1)} {V V' : Fam 0 (k + 2)} {f f' g g'}
    (H : ContractionHead .pseudo (A.graphFamily.permuteVF order12) U f) (J : ContractionHead .pseudo U V g)
    (H' : ContractionHead .pseudo (A.graphFamily.permuteVF order21) U' f') (J' : ContractionHead .pseudo U' V' g')
    (tags : Fin r ≃ V.tags) (tags' : Fin s ≃ V'.tags) (j : V.tags) (j' : V'.tags)
    (nz : ∀ p ∈ V.carrier, p.2 j ≠ 0) (nz' : ∀ p ∈ V'.carrier, p.2 j' ≠ 0)
    (keep : ∀ p ∈ (A.graphFamily.permuteVF order12).carrier, (g (contractHead f p)).2 j = p.2 (Fin.last m))
    (keep' : ∀ p ∈ (A.graphFamily.permuteVF order21).carrier, (g' (contractHead f' p)).2 j' = p.2 (Fin.last m))
    (q : Fin k → RV0 O) :
    Isp (planeTerminalFiber V tags q j nz)
      (planeTerminalFiber (retainedReselect V' (activeHeadPermutation order21)) tags' q j' nz') := by
  obtain ⟨a, _, inc, down⟩ := exists_baseAt_rv_definition_descent Ia q
  let I := Ia a
  let B := A.fixedHead q inc
  let W := fixedHeadFamily V q inc
  let W' := fixedHeadFamily V' q inc
  let Y := retainedReselect V' (activeHeadPermutation order21)
  obtain ⟨C, hC⟩ := A.exists_fixedHeadPlane_pseudo H J q inc I.algebra tags j nz keep
  obtain ⟨D, hD⟩ := A.exists_fixedHeadPlane_pseudo H' J' q inc I.algebra tags' j' nz' keep'
  have hC' : (retainedTerminalComponent W tags j (fun p hp => nz p hp.1)).Isomorphic (B.measured C) := by
    simpa only [order12, MuRVObject.relabel_refl_eq] using hC
  have hD' := retainedTerminalComponent_reselect_iso I.algebra W' tags' j' (fun p hp => nz' p hp.1) order21
  rw [show order21.symm = order21 from Equiv.symm_swap _ _] at hD'
  have he : fixedHeadFamily Y q inc = retainedReselect W' order21 := fixedHeadFamily_reselect V' q inc order21
  have hF := baseChange_planeTerminalFiber_isomorphic V q inc I.algebra tags j nz
  have hG := baseChange_planeTerminalFiber_isomorphic Y q inc I.algebra tags' j' nz'
  have transport (X : RetainedFieldFamily M₀ (baseAt S a) 0 2) (eX : fixedHeadFamily Y q inc = X) :
      ∀ (jX : X.tags) (hX : ∀ p ∈ X.carrier, p.2 jX ≠ 0)
        (tX : Fin s ≃ X.tags),
        (cast (congrArg (fun T : RetainedFieldFamily M₀ (baseAt S a) 0 2 => Fin s ≃ T.tags) eX) tags' = tX) →
        (cast (congrArg (fun T : RetainedFieldFamily M₀ (baseAt S a) 0 2 => T.tags) eX) j' = jX) →
      (baseChangeObj inc (planeTerminalFiber Y tags' q j' nz')).Isomorphic
        (retainedTerminalComponent X tX jX hX) := by
    subst X
    intro jX hX tX et ej
    subst tX jX
    exact hG
  have hG' := transport _ he j' (fun p hp => nz' p hp.1) tags' rfl rfl
  refine isp_of_rvDefinitionsDescend inc down (corollary_5_7 I.algebra ?_ ?_
    (B.comparePlaneOrders I (comparisonInputs_baseAt_append Ia a) (Imix a) C D))
  · exact (GradedScissors.lpcls_eq_of_iso hC').symm.trans (GradedScissors.lpcls_eq_of_iso hF).symm
  · exact (GradedScissors.lpcls_eq_of_iso hD).symm.trans
      ((GradedScissors.lpcls_eq_of_iso hD').trans (GradedScissors.lpcls_eq_of_iso hG').symm)

/-- Compare a first-pair exchange with any nonzero head start. -/
theorem compare_firstTwoHeads_headStart_pseudo {n k m : ℕ} (A : ContractionPair S (n + 2) m k)
    (Ia : ∀ {r : ℕ} (a : Fin r → K), ContractionComparisonInputs (baseAt S a))
    (Imix : ∀ {r : ℕ} (a : Fin r → K), ChartsAtMixedBases (baseAt S a) 0)
    {U U' : Fam (n + 1) (k + 1)} {V V' : Fam n (k + 2)} {f f' g g'}
    (H : ContractionHead .pseudo A.graphFamily U f) (J : ContractionHead .pseudo U V g)
    (H' : ContractionHead .pseudo (A.graphFamily.permuteVF (Equiv.swap 0 1)) U' f')
    (J' : ContractionHead .pseudo U' V' g') :
    ∃ (j : V.tags) (j' : V'.tags) (nz : ∀ p ∈ V.carrier, p.2 j ≠ 0)
      (nz' : ∀ p ∈ V'.carrier, p.2 j' ≠ 0),
      (∀ p ∈ A.graphFamily.carrier, (g (contractHead f p)).2 j = p.2 (Fin.last m)) ∧
      (∀ p ∈ (A.graphFamily.permuteVF (Equiv.swap 0 1)).carrier,
        (g' (contractHead f' p)).2 j' = p.2 (Fin.last m)) ∧
      retainedFieldwiseComparison .pseudo V (retainedReselect V' (activeHeadPermutation order21)) j j' nz nz' := by
  obtain ⟨jU, hU, keepH⟩ := H.oldFormTag (Fin.last m) (fun _ hp => A.graphFamily_form_ne_zero hp)
  obtain ⟨jV, hV, keepJ⟩ := J.oldFormTag jU hU
  obtain ⟨jU', hU', keepH'⟩ := H'.oldFormTag (Fin.last m) (fun p hp =>
    A.graphFamily_form_ne_zero (p := (p.1 ∘ (Equiv.swap 0 1).symm, p.2)) hp)
  obtain ⟨jV', hV', keepJ'⟩ := J'.oldFormTag jU' hU'
  have keep (p) (hp : p ∈ A.graphFamily.carrier) : (g (contractHead f p)).2 jV = p.2 (Fin.last m) :=
    (keepJ _ (H.image_contractHead.2.subset (mem_image_of_mem _ hp))).trans (keepH p hp)
  have keep' (p) (hp : p ∈ (A.graphFamily.permuteVF (Equiv.swap 0 1)).carrier) :
      (g' (contractHead f' p)).2 jV' = p.2 (Fin.last m) :=
    (keepJ' _ (H'.image_contractHead.2.subset (mem_image_of_mem _ hp))).trans (keepH' p hp)
  refine ⟨jV, jV', hV, hV', keep, keep', ?_⟩
  intro a r s tags tags'
  let B := A.firstTwoSlice a
  have left : B.graphFamily.permuteVF order12 = A.graphFamily.firstTwoSlice (fieldTupleAssignment a) :=
    (RetainedFieldFamily.permuteVF_refl _).trans (A.firstTwoSlice_graphFamily a)
  have right : B.graphFamily.permuteVF order21 =
      (A.graphFamily.permuteVF (Equiv.swap 0 1)).firstTwoSlice (fieldTupleAssignment a) := by
    rw [A.firstTwoSlice_graphFamily a, RetainedFieldFamily.firstTwoSlice_swap]
    rfl
  obtain ⟨f₁, g₁, hF, hG, hf, hg⟩ := H.twoFieldSlice_pseudo J a
  obtain ⟨f₂, g₂, hF', hG', hf', hg'⟩ := H'.twoFieldSlice_pseudo J' a
  obtain ⟨F, G, HF, HG, hLeft⟩ := twoFieldSlice_form H a left
    ⟨f₁, g₁, hF, hG, fun p _ => hf p, fun p _ => hg p⟩ (Fin.last m) jV (Fin.last m) keep (fun _ _ => rfl)
  obtain ⟨F', G', HF', HG', hRight⟩ := twoFieldSlice_form H' a right
    ⟨f₂, g₂, hF', hG', fun p _ => hf' p, fun p _ => hg' p⟩ (Fin.last m) jV' (Fin.last m) keep' (fun _ _ => rfl)
  let L := V.atFieldTuple (fieldTupleAssignment a)
  let R := V'.atFieldTuple (fieldTupleAssignment a)
  have nzL (p) (hp : p ∈ L.carrier) := hV (a, p.2) hp
  have nzR (p) (hp : p ∈ R.carrier) := hV' (a, p.2) hp
  have charts {b : ℕ} (v : Fin b → K) : ChartsAtMixedBases (baseAt (baseAt S a) v) 0 :=
    (lemma516_baseAt_append (S := S) a v).symm ▸ Imix (Fin.append a v)
  exact compare_planeTerminals_of_fibers (kind := .pseudo) (Ia a) (comparisonInputs_baseAt_append Ia a)
    L (retainedReselect R (activeHeadPermutation order21)) tags tags' jV jV' nzL nzR
    (fun h => nomatch h) (fun h => nomatch h) (fun q _ =>
      B.compare_fixedHeadPlane_pseudo (comparisonInputs_baseAt_append Ia a) charts HF HG HF' HG'
        tags tags' jV jV' nzL nzR hLeft hRight q)

/-- A first-pair exchange with a head start propagates through the common tail. -/
theorem compare_firstTwoRuns_headStart_pseudo {n k m d : ℕ} (A : ContractionPair S (n + 2) m k)
    (Ia : ∀ {r : ℕ} (a : Fin r → K), ContractionComparisonInputs (baseAt S a))
    (Imix : ∀ {r : ℕ} (a : Fin r → K), ChartsAtMixedBases (baseAt S a) 0)
    {V V' : Fam 0 d} {f f'}
    (C : ContractionRun .pseudo A.graphFamily V f)
    (D : ContractionRun .pseudo (A.graphFamily.permuteVF (Equiv.swap 0 1)) V' f')
    (hd : d = (k + 2) + n) :
    ∃ (j : V.tags) (j' : V'.tags) (nz : ∀ p ∈ V.carrier, p.2 j ≠ 0)
      (nz' : ∀ p ∈ V'.carrier, p.2 j' ≠ 0),
      (∀ p ∈ A.graphFamily.carrier, (f p).2 j = p.2 (Fin.last m)) ∧
      (∀ p ∈ (A.graphFamily.permuteVF (Equiv.swap 0 1)).carrier, (f' p).2 j' = p.2 (Fin.last m)) ∧
      retainedFieldwiseComparison .pseudo V (retainedReselect V' (firstTwoRunLabelSwapWithHead k n hd))
        j j' nz nz' := by
  cases C with
  | next H C =>
    cases C with
    | next J C =>
      cases D with
      | next H' D =>
        cases D with
        | next J' D =>
          have step : RetainedHeadComparison .pseudo S :=
            retainedHeadComparison_pseudo_of_unary (fun a =>
              unaryRetainedHeadComparison_pseudo (Ia a) (comparisonInputs_baseAt_append Ia a))
          obtain ⟨jV, jV', hV, hV', keep, keep', common⟩ :=
            A.compare_firstTwoHeads_headStart_pseudo Ia Imix H J H' J'
          have DR := D.reselect (activeHeadPermutation (k := k) (d := 2) order21)
          obtain ⟨j, j', nz, nz', form, form', terminal⟩ :=
            contractionRun_retainedFieldwiseComparison .pseudo step C DR jV jV' hV hV' common
          refine ⟨j, j', nz, nz', ?_, ?_, terminal⟩
          · intro p hp
            have h₁ := H.image_contractHead.2.subset (mem_image_of_mem _ hp)
            have h₂ := J.image_contractHead.2.subset (mem_image_of_mem _ h₁)
            exact (form _ h₂).trans (keep _ hp)
          · intro p hp
            have h₁ := H'.image_contractHead.2.subset (mem_image_of_mem _ hp)
            have h₂ := J'.image_contractHead.2.subset (mem_image_of_mem _ h₁)
            exact (form' _ h₂).trans (keep' _ hp)

end ContractionPair

end

/-! ## Comparing orders with a common first head -/

section

local notation "Fam" => RetainedFieldFamily M₀ S
local notation "Pt" => fun (d : ℕ) (T : Type) => PreparationPoint O (Fin d) T

local instance sharedFirstTopology : TopologicalSpace K := Preorder.topology K

variable {n k : ℕ}

/-- Read a terminal with the old head start first and the VF labels in original order. -/
@[expose] def runLabelOrder (q : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (k + n)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr (Equiv.refl (Fin k)) q.symm).trans finSumFinEquiv)

@[simp] theorem runLabelOrder_castAdd (q : Equiv.Perm (Fin n)) (i : Fin k) :
    runLabelOrder q (Fin.castAdd n i) = Fin.castAdd n i := by
  simp [runLabelOrder]

@[simp] theorem runLabelOrder_natAdd (q : Equiv.Perm (Fin n)) (i : Fin n) :
    runLabelOrder q (Fin.natAdd k i) = Fin.natAdd k (q.symm i) := by
  simp [runLabelOrder]

theorem runLabelOrder_trans (p q : Equiv.Perm (Fin n)) :
    runLabelOrder (k := k) (q.trans p) = (runLabelOrder p).trans (runLabelOrder q) := by
  apply Equiv.ext
  intro i
  induction i using Fin.addCases with
  | left i => simp only [runLabelOrder_castAdd, Equiv.trans_apply]
  | right i => simp only [runLabelOrder_natAdd, Equiv.trans_apply, Equiv.symm_trans_apply]

theorem runLabelOrder_keepFirst (q : Equiv.Perm (Fin n)) (h : k + (n + 1) = (k + 1) + n) :
    runLabelOrder (k := k) (FinOrder.keepFirst q) =
      (finCongr h).trans ((runLabelOrder (k := k + 1) q).trans (finCongr h.symm)) := by
  apply Equiv.ext
  intro i
  induction i using Fin.addCases with
  | left i =>
    have he : finCongr h (Fin.castAdd (n + 1) i) = Fin.castAdd n i.castSucc := Fin.ext rfl
    simp only [Equiv.trans_apply, runLabelOrder_castAdd, he]
    rfl
  | right i =>
    induction i using Fin.cases with
    | zero =>
      have he : finCongr h (Fin.natAdd k (0 : Fin (n + 1))) = Fin.castAdd n (Fin.last k) :=
        Fin.ext (by simp)
      have hz : (FinOrder.keepFirst q).symm 0 = 0 := rfl
      simp only [Equiv.trans_apply, runLabelOrder_natAdd, hz, he, runLabelOrder_castAdd]
      apply Fin.ext
      simp
    | succ i =>
      have he : finCongr h (Fin.natAdd k i.succ) = Fin.natAdd (k + 1) i :=
        Fin.ext (by simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm])
      have hs : (FinOrder.keepFirst q).symm i.succ = (q.symm i).succ := rfl
      simp only [Equiv.trans_apply, runLabelOrder_natAdd, hs, he]
      apply Fin.ext
      simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem terminalReadingOrder_eq_runLabelOrder (q : Equiv.Perm (Fin n)) :
    terminalReadingOrder (k := k) q =
      (terminalReadingOrder (Equiv.refl (Fin n))).trans (runLabelOrder q) := by
  apply Equiv.ext
  intro i
  induction i using Fin.addCases with
  | left i => simp [terminalReadingOrder_apply]
  | right i => simp [terminalReadingOrder_apply]

/-- A pseudo head depends on the same tail tuple after its coordinates are renumbered. -/
@[expose] def taggedHeadPermuteTail {A : Fam (n + 1) k} (H : TaggedHeadContractionData A)
    (q : Equiv.Perm (Fin n)) :
    TaggedHeadContractionData (A.permuteVF (FinOrder.keepFirst q)) where
  length := H.length
  preparation b := H.preparation (b ∘ q.symm)
  mapGraph := by
    let ρ : ∀ s, TaggedHistoryGraphVariables n H.length A.tags s →
        TaggedHistoryGraphVariables n H.length A.tags s
      | .vf => Sum.map id q.symm
      | .rv => id
    exact H.mapGraph.pullback_relabel ρ
  constant b t x y he := by
    change ((Fin.cons x b ∘ (FinOrder.keepFirst q).symm, t) ∈ A.carrier ↔
      (Fin.cons y b ∘ (FinOrder.keepFirst q).symm, t) ∈ A.carrier)
    rw [FinOrder.cons_keepFirst, FinOrder.cons_keepFirst]
    exact H.constant (b ∘ q.symm) t x y he
  finiteOffsets b := H.finiteOffsets (b ∘ q.symm)
  finalLead b := H.finalLead (b ∘ q.symm)

theorem taggedHeadPermuteTail_target {A : Fam (n + 1) k} (H : TaggedHeadContractionData A)
    (q : Equiv.Perm (Fin n)) :
    (taggedHeadPermuteTail H q).target = H.target.permuteVF q := by
  have hc : (taggedHeadPermuteTail H q).target.carrier = (H.target.permuteVF q).carrier := by
    ext p
    change (∃ x, (Fin.cons x p.1 ∘ (FinOrder.keepFirst q).symm, p.2 ∘ Sum.inr) ∈ A.carrier ∧
      (H.preparation (p.1 ∘ q.symm) (p.2 ∘ Sum.inr)).label x = decodeHistory O H.length (p.2 ∘ Sum.inl)) ↔
      (∃ x, (Fin.cons x (p.1 ∘ q.symm), p.2 ∘ Sum.inr) ∈ A.carrier ∧
        (H.preparation (p.1 ∘ q.symm) (p.2 ∘ Sum.inr)).label x = decodeHistory O H.length (p.2 ∘ Sum.inl))
    simp only [FinOrder.cons_keepFirst]
  unfold TaggedHeadContractionData.target RetainedFieldFamily.permuteVF
  congr

@[expose] def permuteFieldPoint {d : ℕ} (q : Equiv.Perm (Fin d)) (T : Type) : Pt d T ≃ Pt d T where
  toFun p := (p.1 ∘ q, p.2)
  invFun p := (p.1 ∘ q.symm, p.2)
  left_inv p := Prod.ext (funext fun i => congrArg p.1 (q.apply_symm_apply i)) rfl
  right_inv p := Prod.ext (funext fun i => congrArg p.1 (q.symm_apply_apply i)) rfl

private theorem numberedMap_injOn {A : Fam (n + 1) k} {B : Fam n (k + 1)} {f}
    (H : ProperContractionHead A B f) :
    InjOn (numberedMap H.src H.dst f) (numberedFamily A H.src) := by
  intro p hp q hq he
  let castSrc (x : Pt (n + 1) (Fin H.srcArity)) : Pt (n + 1) A.tags := (x.1, x.2 ∘ H.src.symm)
  have hf : f (castSrc p) = f (castSrc q) := by
    refine Prod.ext (congrArg (fun x : Pt (n + 1) (Fin H.dstArity) => x.1) he) (funext fun i => ?_)
    simpa only [numberedMap, Function.comp_apply, H.dst.apply_symm_apply] using
      congrFun (congrArg Prod.snd he) (H.dst.symm i)
  have hs := (ContractionHead.proper H).image_contractHead.1 hp hq hf
  refine Prod.ext (congrArg (fun x : Pt (n + 1) A.tags => x.1) hs) (funext fun i => ?_)
  simpa only [castSrc, Function.comp_apply, H.src.symm_apply_apply] using
    congrFun (congrArg Prod.snd hs) (H.src i)

/-- Keep the first proper contraction while changing the order of the other field coordinates. -/
def properHeadPermuteTail {A : Fam (n + 1) k} {B : Fam n (k + 1)} {f}
    (H : ProperContractionHead A B f) (q : Equiv.Perm (Fin n)) :
    ProperContractionHead (A.permuteVF (FinOrder.keepFirst q)) (B.permuteVF q)
      (permuteFieldPoint (FinOrder.keepFirst q) B.tags ∘ f ∘
        (permuteFieldPoint (FinOrder.keepFirst q) A.tags).symm) where
  srcArity := H.srcArity
  dstArity := H.dstArity
  src := H.src
  dst := H.dst
  old := H.old
  keep := by
    intro p hp
    let x := (p.1 ∘ (FinOrder.keepFirst q).symm, p.2)
    refine ⟨funext fun i => ?_, (H.keep x hp).2⟩
    change (f x).1 (q i).succ = p.1 i.succ
    exact (congrFun (H.keep x hp).1 (q i)).trans
      (congrArg (p.1 ∘ Fin.succ) (q.symm_apply_apply i))
  selected := H.selected
  image := by
    let e := permuteFieldPoint (O := O) (FinOrder.keepFirst q) A.tags
    let e' := permuteFieldPoint (O := O) (FinOrder.keepFirst q) B.tags
    change (e' ∘ f ∘ e.symm) '' (e.symm ⁻¹' A.carrier) = _
    have he : (e' ∘ f ∘ e.symm) '' (e.symm ⁻¹' A.carrier) = e'.symm ⁻¹' (f '' A.carrier) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨e.symm x, hx, (e'.symm_apply_apply _).symm⟩
      · rintro ⟨x, hx, hxy⟩
        exact ⟨e x, by simpa only [mem_preimage, Equiv.symm_apply_apply] using hx, by
          simp only [Function.comp_apply, Equiv.symm_apply_apply, hxy, Equiv.apply_symm_apply]⟩
    rw [he, H.image]
    exact rfl
  sourceProper := properInvariant_permuteVF A H.sourceProper (FinOrder.keepFirst q)
  targetProper := properInvariant_permuteVF B H.targetProper q
  graph := orderedMap_graph (FinOrder.keepFirst q) H.graph
  continuous := by
    intro s t
    let σ := FinOrder.keepFirst q
    let reindex (e : Equiv.Perm (Fin (n + 1))) (x : Fin (n + 1) → K) := x ∘ e
    have hc (e : Equiv.Perm (Fin (n + 1))) : Continuous (reindex e) :=
      continuous_pi (fun i => continuous_apply (e i))
    exact (hc σ).comp_continuousOn ((H.continuous s t).comp (hc σ.symm).continuousOn
      (fun _ hx => hx))
  covariant := orderedMap_properCovariant (FinOrder.keepFirst q) H.covariant (numberedMap_injOn H)
  special := by
    intro a
    have hc (b : Fin n → K) : centerAssignment O hO.out P S b = namedTuple S (fieldTupleAssignment b) := by
      funext z
      cases z <;> rfl
    have hbase : (M₀).termGenerated (centerAssignment O hO.out P S a) =
        (M₀).termGenerated (centerAssignment O hO.out P S (a ∘ q.symm)) := by
      rw [hc, hc]
      exact (baseAt_permute (S := S) a q.symm).symm
    rw [hbase]
    have hD : headFiber (numberedFamily (A.permuteVF (FinOrder.keepFirst q)) H.src) a =
        headFiber (numberedFamily A H.src) (a ∘ q.symm) := by
      ext p
      change (Fin.cons (p.1 0) a ∘ (FinOrder.keepFirst q).symm, p.2 ∘ H.src.symm) ∈ A.carrier ↔ _
      rw [FinOrder.cons_keepFirst]
      rfl
    rw [hD]
    convert H.special (a ∘ q.symm) using 1
    funext p
    have he := FinOrder.cons_keepFirst q (p.1 0) a
    change ((fun _ : Fin 1 => (f (Fin.cons (p.1 0) a ∘ (FinOrder.keepFirst q).symm,
      p.2 ∘ H.src.symm)).1 0), (f (Fin.cons (p.1 0) a ∘ (FinOrder.keepFirst q).symm,
        p.2 ∘ H.src.symm)).2 ∘ H.dst) =
      ((fun _ : Fin 1 => (f (Fin.cons (p.1 0) (a ∘ q.symm), p.2 ∘ H.src.symm)).1 0),
        (f (Fin.cons (p.1 0) (a ∘ q.symm), p.2 ∘ H.src.symm)).2 ∘ H.dst)
    rw [he]

/-- Moving only the retained field coordinates transports the first head and its tags. -/
theorem ContractionHead.exists_permuteTail {kind : SpecialKind} {A : Fam (n + 1) k}
    {B : Fam n (k + 1)} {f} (H : ContractionHead kind A B f) (q : Equiv.Perm (Fin n)) :
    ∃ g, ContractionHead kind (A.permuteVF (FinOrder.keepFirst q)) (B.permuteVF q) g ∧
      ∀ p, (g p).2 = (f (p.1 ∘ (FinOrder.keepFirst q).symm, p.2)).2 := by
  cases H with
  | pseudo H =>
    let J := taggedHeadPermuteTail H q
    have h : J.target = H.target.permuteVF q := taggedHeadPermuteTail_target H q
    have transfer (W : Fam n (k + 1)) (e : J.target = W)
        (g : Pt (n + 1) A.tags → Pt (n + 1) W.tags) (hg : HEq J.liftPoint g) :
        ContractionHead .pseudo (A.permuteVF (FinOrder.keepFirst q)) W g := by
      subst W
      cases hg
      exact .pseudo J
    exact ⟨J.liftPoint, transfer _ h _ HEq.rfl, fun _ => rfl⟩
  | proper H => exact ⟨_, .proper (properHeadPermuteTail H q), fun _ => rfl⟩

theorem ContractionRun.terminal_form_eq {d r : ℕ} {kind : SpecialKind}
    {A : Fam n k} {U : Fam 0 d} {f} (C : ContractionRun kind A U f)
    (idx : Fin r ≃ U.tags) (i : A.tags) (j j' : U.tags)
    (nz : ∀ p ∈ U.carrier, p.2 j ≠ 0) (nz' : ∀ p ∈ U.carrier, p.2 j' ≠ 0)
    (keep : ∀ p ∈ A.carrier, (f p).2 j = p.2 i)
    (keep' : ∀ p ∈ A.carrier, (f p).2 j' = p.2 i) :
    retainedTerminalComponent U idx j nz = retainedTerminalComponent U idx j' nz' := by
  let X := retainedTerminalComponent U idx j nz
  let Y := retainedTerminalComponent U idx j' nz'
  refine muRVObject_eq_of_data (U := Y) (V := X) rfl rfl ?_
  intro x
  refine ⟨rfl, ?_⟩
  have hx : (Fin.elim0, x.val ∘ idx.symm) ∈ U.carrier := x.property.1
  rw [← C.terminal_image] at hx
  obtain ⟨p, hp, he⟩ := hx
  have et : (f p).2 = x.val ∘ idx.symm := congrArg Prod.snd he
  change (x.val ∘ idx.symm) j = (x.val ∘ idx.symm) j'
  rw [← et, keep p hp, keep' p hp]

/-- At a common source the starting comparison is just renumbering the same fibers. -/
theorem retainedFieldwiseComparison_sameSource {kind : SpecialKind} (A : Fam n k)
    (Ia : ∀ a : Fin n → K, ContractionComparisonInputs (baseAt S a))
    (properA : kind = .proper → IsDoublyBoundedRV O (Prod.snd '' A.carrier))
    (j : A.tags) (nz : ∀ p ∈ A.carrier, p.2 j ≠ 0) :
    retainedFieldwiseComparison kind A A j j nz nz := by
  intro a r s e e'
  have h := retainedFiberComponent_reindex A a (Ia a).algebra e e' j nz
  cases kind with
  | pseudo => exact ⟨_, _, 0, 0, rfl, rfl, h⟩
  | proper =>
    refine ⟨retainedFiberComponent_doublyBounded A a e j nz k (properA rfl),
      retainedFiberComponent_doublyBounded A a e' j nz k (properA rfl), ?_⟩
    exact ⟨_, _, 0, 0, rfl, rfl, h⟩

/-- Compare terminal components with any choice of retained tag representing the source form. -/
theorem ContractionRun.compareTerminals_of_fieldwise {d r s : ℕ} {kind : SpecialKind}
    {A B : Fam n k} {U V : Fam 0 d} {f g}
    (step : RetainedHeadComparison kind S)
    (C : ContractionRun kind A U f) (D : ContractionRun kind B V g)
    (e : Fin r ≃ U.tags) (e' : Fin s ≃ V.tags)
    (i : A.tags) (i' : B.tags) (j : U.tags) (j' : V.tags)
    (nzA : ∀ p ∈ A.carrier, p.2 i ≠ 0) (nzB : ∀ p ∈ B.carrier, p.2 i' ≠ 0)
    (nzU : ∀ p ∈ U.carrier, p.2 j ≠ 0) (nzV : ∀ p ∈ V.carrier, p.2 j' ≠ 0)
    (keep : ∀ p ∈ A.carrier, (f p).2 j = p.2 i)
    (keep' : ∀ p ∈ B.carrier, (g p).2 j' = p.2 i')
    (common : retainedFieldwiseComparison kind A B i i' nzA nzB) :
    retainedRVComparison kind (retainedTerminalComponent U e j nzU)
      (retainedTerminalComponent V e' j' nzV) := by
  obtain ⟨u, v, hU, hV, hC, hD, h⟩ :=
    contractionRun_retainedFieldwiseComparison kind step C D i i' nzA nzB common
  have hc := C.terminal_form_eq e i j u nzU hU keep hC
  have hd := D.terminal_form_eq e' i' j' v nzV hV keep' hD
  rw [hc, hd]
  exact retainedTerminalComparison_of_fieldwise e e' h

theorem ContractionRun.castSourceByHEq {d : ℕ} {kind : SpecialKind}
    {A B : Fam n k} {U : Fam 0 d} {f g}
    (C : ContractionRun kind A U f) (h : A = B) (hg : HEq f g) :
    ContractionRun kind B U g := by
  subst B
  cases hg
  exact C

theorem retainedFamily_mem_of_eq {A B : Fam n k} {p : Pt n A.tags} {q : Pt n B.tags}
    (he : A = B) (hpq : HEq p q) (hp : p ∈ A.carrier) : q ∈ B.carrier := by
  subst B
  cases hpq
  exact hp

/-- The field preparations give a run on a retained family in its current field order. -/
theorem exists_retainedRun (I : ContractionComparisonInputs S) (kind : SpecialKind)
    (A : Fam n k) (hA : kind = .proper → IsProperInvariant O A.carrier) :
    ∃ (U : Fam 0 (k + n)) (f : Pt n A.tags → Pt n U.tags), ContractionRun kind A U f := by
  cases kind with
  | pseudo =>
    obtain ⟨C⟩ := tagged_standard_head_output_exists I.head A (Equiv.refl _)
    obtain ⟨f, hf⟩ := (pseudoRun_iff _ _).mpr C.run
    exact ⟨C.terminal, f, hf.castSourceByHEq (RetainedFieldFamily.permuteVF_refl A) HEq.rfl⟩
  | proper =>
    exact exists_properContractionRun
      (fun T hT => exists_properContractionHead I.covariance I.preparation I.points T hT)
      A (hA rfl)

theorem ContractionRun.exists_terminalForm {d : ℕ} {kind : SpecialKind}
    {A : Fam n k} {U : Fam 0 d} {f} (C : ContractionRun kind A U f)
    (i : A.tags) (nz : ∀ p ∈ A.carrier, p.2 i ≠ 0) :
    ∃ (j : U.tags), (∀ p ∈ U.carrier, p.2 j ≠ 0) ∧ (∀ p ∈ A.carrier, (f p).2 j = p.2 i) := by
  obtain ⟨old, keep⟩ := C.oldTags
  refine ⟨old i, ?_, fun p hp => congrFun (keep p hp) i⟩
  intro p hp
  rw [← C.terminal_image] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  exact (congrFun (keep q hq) i).trans_ne (nz q hq)

private theorem retainedRVComparison_trans (I : RVAlgebraInputs S) {d : ℕ} {kind : SpecialKind}
    {U V W : MuRVObject M₀ S d} (h : retainedRVComparison kind U V)
    (j : retainedRVComparison kind V W) : retainedRVComparison kind U W := by
  cases kind with
  | pseudo => exact (isp_equivalence I d).trans h j
  | proper =>
    obtain ⟨u, v, h⟩ := h
    obtain ⟨_, w, j⟩ := j
    exact ⟨u, w, (lemma524IspDb_equivalence I d).trans h j⟩

@[expose] def retainedRunLabelOrder {d : ℕ} (q : Equiv.Perm (Fin n)) (h : k + n = d) :
    Equiv.Perm (Fin d) :=
  (finCongr h.symm).trans ((runLabelOrder q).trans (finCongr h))

/-- Compare runs on the same retained family, with their labels in the input coordinate order. -/
@[expose] def RetainedOrderComparisonFor (kind : SpecialKind) (q : Equiv.Perm (Fin n))
    (S : SortedSubstructure M₀) : Prop :=
  ∀ {k d r s : ℕ} (A : RetainedFieldFamily M₀ S n k)
    (properA : kind = .proper → IsProperInvariant O A.carrier)
    {U V : RetainedFieldFamily M₀ S 0 d} {f g}
    (C : ContractionRun kind A U f) (D : ContractionRun kind (A.permuteVF q) V g)
    (e : Fin r ≃ U.tags) (e' : Fin s ≃ V.tags) (i : A.tags) (j : U.tags) (j' : V.tags)
    (nz : ∀ p ∈ A.carrier, p.2 i ≠ 0)
    (nzU : ∀ p ∈ U.carrier, p.2 j ≠ 0) (nzV : ∀ p ∈ V.carrier, p.2 j' ≠ 0),
    (∀ p ∈ A.carrier, (f p).2 j = p.2 i) →
    (∀ p ∈ (A.permuteVF q).carrier, (g p).2 j' = p.2 i) →
    retainedRVComparison kind (retainedTerminalComponent U e j nzU)
      ((retainedTerminalComponent V e' j' nzV).relabel (retainedRunLabelOrder q C.selected_count).symm)

/-- For orders with the same first coordinate, use one first head and compare the remaining runs. -/
theorem retainedOrderComparison_sharedFirst {kind : SpecialKind}
    (I : ContractionComparisonInputs S)
    (Ia : ∀ {r : ℕ} (a : Fin r → K), ContractionComparisonInputs (baseAt S a))
    (step : RetainedHeadComparison kind S)
    (q : Equiv.Perm (Fin n)) (tailCompare : RetainedOrderComparisonFor kind q S) :
    RetainedOrderComparisonFor kind (FinOrder.keepFirst q) S := by
  intro k d r s A proper U V f g C D e e' i j j' nz nzU nzV keep keep'
  cases C with
  | @next _ _ _ _ B _ f g H C =>
    have hd := C.selected_count
    subst d
    obtain ⟨iB, keepB, nzB⟩ := H.form_ne_zero i nz
    obtain ⟨gH, HH, tags⟩ := H.exists_permuteTail q
    have properB (h : kind = .proper) : IsProperInvariant O B.carrier := by
      subst kind
      cases H with
      | proper H => exact H.targetProper
    have permProper (h : kind = .proper) : IsProperInvariant O (B.permuteVF q).carrier :=
      properInvariant_permuteVF B (properB h) q
    obtain ⟨W, gW, CW⟩ := exists_retainedRun I kind (B.permuteVF q) permProper
    have nzB' (p) (hp : p ∈ (B.permuteVF q).carrier) : p.2 iB ≠ 0 :=
      nzB (p.1 ∘ q.symm, p.2) hp
    obtain ⟨jW, nzW, keepW⟩ := CW.exists_terminalForm iB nzB'
    let terminalTags : Finite W.tags := W.finiteTags
    obtain ⟨l, ⟨idx⟩⟩ := Finite.exists_equiv_fin W.tags
    have keepU (p) (hp : p ∈ B.carrier) : (g p).2 j = p.2 iB := by
      rw [← H.image_contractHead.2] at hp
      obtain ⟨p, hp, rfl⟩ := hp
      exact (keep p hp).trans (keepB p hp).symm
    have hc := tailCompare B properB C CW e idx.symm iB j jW nzB nzU nzW keepU keepW
    let CM := ContractionRun.next HH CW
    have nzA' (p) (hp : p ∈ (A.permuteVF (FinOrder.keepFirst q)).carrier) : p.2 i ≠ 0 :=
      nz (p.1 ∘ (FinOrder.keepFirst q).symm, p.2) hp
    have keepM (p) (hp : p ∈ (A.permuteVF (FinOrder.keepFirst q)).carrier) :
        (consLift gH gW p).2 jW = p.2 i := by
      have hB := HH.image_contractHead.2.subset (mem_image_of_mem _ hp)
      exact (keepW _ hB).trans ((congrFun (tags p) iB).trans (keepB _ hp))
    have properA (h : kind = .proper) :
        IsDoublyBoundedRV O (Prod.snd '' (A.permuteVF (FinOrder.keepFirst q)).carrier) := by
      subst kind
      cases HH with
      | proper HH => exact HH.sourceProper.doublyBounded
    have hr := CM.compareTerminals_of_fieldwise step D idx.symm e' i i jW j' nzA' nzA' nzW nzV
      keepM keep' (retainedFieldwiseComparison_sameSource _ (fun a => Ia a) properA i nzA')
    have labelEq : retainedRunLabelOrder (FinOrder.keepFirst q)
        (ContractionRun.selected_count (.next H C)) = retainedRunLabelOrder q C.selected_count := by
      unfold retainedRunLabelOrder
      rw [runLabelOrder_keepFirst q (by omega)]
      ext x
      rfl
    rw [labelEq]
    exact retainedRVComparison_trans I.algebra hc
      (retainedRVComparison_relabel I.algebra I.rv_neg_one_mem _ hr)

private theorem retainedRunLabelOrder_trans {d : ℕ} (p q : Equiv.Perm (Fin n)) (h : k + n = d) :
    retainedRunLabelOrder (q.trans p) h =
      (retainedRunLabelOrder p h).trans (retainedRunLabelOrder q h) := by
  unfold retainedRunLabelOrder
  rw [runLabelOrder_trans]
  subst d
  rfl

private theorem retainedRunLabelOrder_refl {d : ℕ} (h : k + n = d) :
    retainedRunLabelOrder (Equiv.refl (Fin n)) h = Equiv.refl (Fin d) := by
  subst d
  apply Equiv.ext
  intro i
  induction i using Fin.addCases with
  | left i => exact runLabelOrder_castAdd (Equiv.refl _) i
  | right i => exact runLabelOrder_natAdd (Equiv.refl _) i

/-- Move the desired first coordinate to second place, exchange it with the first,
and use induction for changes with the first coordinate fixed. -/
theorem retainedOrderComparison_of_firstTwo {kind : SpecialKind}
    (I : ContractionComparisonInputs S)
    (Ia : ∀ {r : ℕ} (a : Fin r → K), ContractionComparisonInputs (baseAt S a))
    (step : RetainedHeadComparison kind S)
    (firstTwo : ∀ r, RetainedOrderComparisonFor kind (Equiv.swap (0 : Fin (r + 2)) 1) S)
    (n : ℕ) (p : Equiv.Perm (Fin n)) : RetainedOrderComparisonFor kind p S := by
  induction n with
  | zero =>
    have eq : p = Equiv.refl _ := Equiv.ext fun i => i.elim0
    subst p
    intro k d r s A pA U V f g C D e e' i j j' nz nzU nzV keep keep'
    have D' : ContractionRun kind A V g :=
      D.castSourceByHEq (RetainedFieldFamily.permuteVF_refl A) HEq.rfl
    rw [retainedRunLabelOrder_refl, Equiv.refl_symm, MuRVObject.relabel_refl_eq]
    exact C.compareTerminals_of_fieldwise step D' e e' i i j j' nz nz nzU nzV keep keep'
      (retainedFieldwiseComparison_sameSource A (fun a => Ia a) (fun h => (pA h).doublyBounded) i nz)
  | succ n ih =>
    have shared (q : Equiv.Perm (Fin (n + 1))) (hq : q 0 = 0) :
        RetainedOrderComparisonFor kind q S := by
      obtain ⟨v, rfl⟩ := FinOrder.eq_keepFirst_of_fixes_zero q hq
      exact retainedOrderComparison_sharedFirst I Ia step v (ih v)
    rcases Classical.em (p 0 = 0) with hp | hp
    · exact @shared p hp
    · cases n with
      | zero => exact (hp (Fin.eq_zero _)).elim
      | succ n =>
        intro k d r s A properA U V f g C D e e' i j j' nz nzU nzV keep keep'
        let swap : Equiv.Perm (Fin (n + 2)) := Equiv.swap 0 1
        let q := FinOrder.keepFirst (Equiv.swap 0 ((p 0).pred hp))
        let q' := swap.trans q
        have hq : q 0 = 0 := rfl
        have hq' : q' 0 = p 0 := by
          change q (swap 0) = p 0
          rw [show swap 0 = 1 from Equiv.swap_apply_left _ _]
          change (Equiv.swap 0 ((p 0).pred hp) 0).succ = p 0
          rw [Equiv.swap_apply_left, Fin.succ_pred]
        let back := p.trans q'.symm
        have hback : back 0 = 0 := q'.symm_apply_eq.2 hq'.symm
        have eq : back.trans q' = p := Equiv.ext fun i => q'.apply_symm_apply (p i)
        have hd := C.selected_count
        subst d
        have properq (q : Equiv.Perm (Fin (n + 2))) (hk : kind = .proper) :
            IsProperInvariant O (A.permuteVF q).carrier :=
          properInvariant_permuteVF A (properA hk) q
        obtain ⟨W, fW, CW⟩ := exists_retainedRun I kind (A.permuteVF q) (properq q)
        obtain ⟨Y, fY, CY⟩ := exists_retainedRun I kind (A.permuteVF q') (properq q')
        let hTagsW : Finite W.tags := W.finiteTags
        let hTagsY : Finite Y.tags := Y.finiteTags
        obtain ⟨_, ⟨idxW⟩⟩ := Finite.exists_equiv_fin W.tags
        obtain ⟨_, ⟨idxY⟩⟩ := Finite.exists_equiv_fin Y.tags
        have nzq (q : Equiv.Perm (Fin (n + 2))) (x) (hx : x ∈ (A.permuteVF q).carrier) : x.2 i ≠ 0 :=
          nz (x.1 ∘ q.symm, x.2) hx
        obtain ⟨jW, nzW, keepW⟩ := CW.exists_terminalForm i (nzq q)
        obtain ⟨jY, nzY, keepY⟩ := CY.exists_terminalForm i (nzq q')
        have CYa : ContractionRun kind ((A.permuteVF q).permuteVF swap) Y fY :=
          CY.castSourceByHEq (RetainedFieldFamily.permuteVF_comp A q swap).symm HEq.rfl
        have Da : ContractionRun kind ((A.permuteVF q').permuteVF back) V g :=
          D.castSourceByHEq ((RetainedFieldFamily.permuteVF_comp A q' back).trans (congrArg A.permuteVF eq)).symm HEq.rfl
        have h₁ := shared q hq A properA C CW e idxW.symm i j jW nz nzU nzW keep keepW
        have h₂ := firstTwo n (A.permuteVF q) (properq q) CW CYa idxW.symm idxY.symm i jW jY
          (nzq q) nzW nzY keepW (fun x hx => keepY x
            (retainedFamily_mem_of_eq (RetainedFieldFamily.permuteVF_comp A q swap) HEq.rfl hx))
        have h₃ := shared back hback (A.permuteVF q') (properq q') CY Da idxY.symm e' i jY j'
          (nzq q') nzY nzV keepY (fun x hx => keep' x
            (retainedFamily_mem_of_eq ((RetainedFieldFamily.permuteVF_comp A q' back).trans
              (congrArg A.permuteVF eq)) HEq.rfl hx))
        have c₂ := retainedRVComparison_relabel I.algebra I.rv_neg_one_mem
          (retainedRunLabelOrder q C.selected_count).symm h₂
        have c₃ := retainedRVComparison_relabel I.algebra I.rv_neg_one_mem
          (retainedRunLabelOrder q' C.selected_count).symm h₃
        have trans₂ : retainedRunLabelOrder q' C.selected_count =
            (retainedRunLabelOrder q C.selected_count).trans (retainedRunLabelOrder swap CW.selected_count) :=
          retainedRunLabelOrder_trans q swap C.selected_count
        have trans₃ : retainedRunLabelOrder p C.selected_count =
            (retainedRunLabelOrder q' C.selected_count).trans (retainedRunLabelOrder back CY.selected_count) :=
          eq ▸ retainedRunLabelOrder_trans q' back C.selected_count
        rw [MuRVObject.relabel_relabel_eq, ← Equiv.symm_trans, ← trans₂] at c₂
        rw [MuRVObject.relabel_relabel_eq, ← Equiv.symm_trans, ← trans₃] at c₃
        exact retainedRVComparison_trans I.algebra h₁ (retainedRVComparison_trans I.algebra c₂ c₃)

namespace ContractionPair

theorem compareStandardContractions_of_retainedOrders {m : ℕ} {kind : SpecialKind}
    (I : ContractionComparisonInputs S) (A : ContractionPair S n m k)
    (properA : kind = .proper → IsProperInvariant O A.graphFamily.carrier)
    (compare : ∀ q : Equiv.Perm (Fin n), RetainedOrderComparisonFor kind q S)
    {σ τ : Equiv.Perm (Fin n)} (C : StandardContraction kind A.graphFamily σ)
    (D : StandardContraction kind A.graphFamily τ) :
    retainedRVComparison kind (A.measured C) (A.measured D) := by
  let q := τ.trans σ.symm
  let B := A.graphFamily.permuteVF σ
  have eq : q.trans σ = τ := Equiv.ext fun i => σ.apply_symm_apply (τ i)
  have he : B.permuteVF q = A.graphFamily.permuteVF τ :=
    (RetainedFieldFamily.permuteVF_comp A.graphFamily σ q).trans (congrArg A.graphFamily.permuteVF eq)
  have runD : ContractionRun kind (B.permuteVF q) D.terminal D.lift :=
    D.run.castSourceByHEq he.symm HEq.rfl
  have nz (p) (hp : p ∈ B.carrier) : p.2 (Fin.last m) ≠ 0 :=
    A.graphFamily_form_ne_zero (p := (p.1 ∘ σ.symm, p.2)) hp
  have nz' (p) (hp : p ∈ (B.permuteVF q).carrier) : p.2 (Fin.last m) ≠ 0 :=
    nz (p.1 ∘ q.symm, p.2) hp
  obtain ⟨j, nzC, keepC⟩ := C.run.exists_terminalForm (Fin.last m) nz
  obtain ⟨j', nzD, keepD⟩ := runD.exists_terminalForm (Fin.last m) nz'
  have hProper (hk : kind = .proper) : IsProperInvariant O B.carrier :=
    properInvariant_permuteVF _ (properA hk) σ
  let e := retainedRunLabelOrder q C.run.selected_count
  have h := compare q B hProper C.run runD C.tags D.tags (Fin.last m) j j'
    nz nzC nzD keepC keepD
  have heLabel : e = runLabelOrder q := rfl
  have order : (terminalReadingOrder (k := k) σ).trans e = terminalReadingOrder τ := by
    rw [heLabel, terminalReadingOrder_eq_runLabelOrder σ, terminalReadingOrder_eq_runLabelOrder τ,
      Equiv.trans_assoc, ← runLabelOrder_trans, eq]
  refine A.compareContractions_of_reselectedTerminal I A C D j j' nzC nzD keepC
    (fun p hp => keepD p (retainedFamily_mem_of_eq he.symm HEq.rfl hp)) e order ?_
  rwa [retainedTerminalComponent_reselect_eq]

end ContractionPair

end

/-! ## Comparisons using formed pairs -/

section

local notation "Fam" => RetainedFieldFamily M₀ S

variable {n k m d : ℕ} {kind : SpecialKind}

theorem retainedRVComparison_symm (I : RVAlgebraInputs S)
    {U V : MuRVObject M₀ S d} (h : retainedRVComparison kind U V) :
    retainedRVComparison kind V U := by
  cases kind with
  | pseudo => exact (isp_equivalence I d).symm h
  | proper =>
    obtain ⟨u, v, h⟩ := h
    exact ⟨v, u, (lemma524IspDb_equivalence I d).symm h⟩

private theorem relabelBound {d' : ℕ} (e : Fin d ≃ Fin d') (U : MuRVObject M₀ S d)
    (h : U.IsDoublyBounded) : (U.relabel e).IsDoublyBounded := by
  obtain ⟨δ, hb⟩ := h
  exact ⟨δ, fun x i => hb x (e.symm i)⟩

private theorem existsStandard_pair (I : ContractionComparisonInputs S) (A : ContractionPair S n m k)
    (p : Equiv.Perm (Fin n))
    (proper : kind = .proper → IsProperInvariantPair (L := L) (P := P) A.carrier A.form) :
    Nonempty (StandardContraction kind A.graphFamily p) := by
  cases kind with
  | pseudo => exact A.exists_pseudo I.head p
  | proper => exact A.lemma_5_14 I.covariance I.preparation I.points (proper rfl) p

/-- Use a formed presentation of the source, compare its two orders, and then transport
the two equal-order comparisons back to the original retained family. -/
theorem retainedOrderComparison_of_paired {q : Equiv.Perm (Fin n)}
    (I : ContractionComparisonInputs S) (step : RetainedHeadComparison kind S)
    (pack : ∀ {k : ℕ} (A : Fam n k)
      (properA : kind = .proper → IsProperInvariant O A.carrier)
      (j : A.tags) (nz : ∀ p ∈ A.carrier, p.2 j ≠ 0),
      ∃ (m : ℕ) (B : ContractionPair S n m k),
        (kind = .proper → IsProperInvariantPair (L := L) (P := P) B.carrier B.form) ∧
        retainedFieldwiseComparison kind A B.graphFamily j (Fin.last m) nz
          (fun p hp => B.graphFamily_form_ne_zero (p := p) hp))
    (compare : ∀ {k m : ℕ} (B : ContractionPair S n m k)
      (properB : kind = .proper → IsProperInvariantPair (L := L) (P := P) B.carrier B.form)
      (C : StandardContraction kind B.graphFamily (Equiv.refl _))
      (D : StandardContraction kind B.graphFamily q),
      retainedRVComparison kind (B.measured C) (B.measured D)) :
    RetainedOrderComparisonFor kind q S := by
  intro k d r s A properA U V f g C D e e' i j j' nz nzU nzV keep keep'
  have hd := C.selected_count
  subst d
  obtain ⟨m, B, properB, same⟩ := pack A properA i nz
  obtain ⟨C'⟩ := existsStandard_pair (kind := kind) I B (Equiv.refl _) properB
  obtain ⟨D'⟩ := existsStandard_pair (kind := kind) I B q properB
  let σ := Equiv.refl (Fin n)
  have runC : ContractionRun kind B.graphFamily C'.terminal C'.lift :=
    C'.run.castSourceByHEq (RetainedFieldFamily.permuteVF_refl B.graphFamily) HEq.rfl
  have nzB (p) (hp : p ∈ B.graphFamily.carrier) : p.2 (Fin.last m) ≠ 0 :=
    B.graphFamily_form_ne_zero hp
  have nzB' (p) (hp : p ∈ (B.graphFamily.permuteVF q).carrier) : p.2 (Fin.last m) ≠ 0 :=
    nzB (p.1 ∘ q.symm, p.2) hp
  obtain ⟨u, hU, ku⟩ := runC.exists_terminalForm (Fin.last m) nzB
  obtain ⟨v, hV, kv⟩ := D'.run.exists_terminalForm (Fin.last m) nzB'
  have hL := C.compareTerminals_of_fieldwise step runC e C'.tags i (Fin.last m) j u
    nz nzB nzU hU keep ku same
  have hR := D.compareTerminals_of_fieldwise step D'.run e' D'.tags i (Fin.last m) j' v
    (fun p hp => nz (p.1 ∘ q.symm, p.2) hp) nzB' nzV hV keep' kv
    (retainedFieldwiseComparison_permuteVF same q)
  let w := terminalReadingOrder (k := k) σ
  let lq := retainedRunLabelOrder q C.selected_count
  have lw : lq = runLabelOrder q := rfl
  have order : w.trans lq = terminalReadingOrder (k := k) q := by
    rw [lw, terminalReadingOrder_eq_runLabelOrder]
  have hiC := B.measured_isomorphic_relabel_readingOrder I.algebra C' u hU
    (fun p hp => ku p (retainedFamily_mem_of_eq
      (RetainedFieldFamily.permuteVF_refl B.graphFamily) HEq.rfl hp))
  have hiD := B.measured_isomorphic_relabel_readingOrder I.algebra D' v hV kv
  have hMid := retainedRVComparison_of_isomorphic I.algebra
    (MuRVObject.isomorphic_symm' I.algebra hiC) (MuRVObject.isomorphic_symm' I.algebra hiD)
    (fun h => by
      cases h
      obtain ⟨_, hb, _⟩ := hL
      exact relabelBound _ _ hb)
    (fun h => by
      cases h
      obtain ⟨_, hb, _⟩ := hR
      exact relabelBound _ _ hb)
    (compare B properB C' D')
  have hm := retainedRVComparison_relabel I.algebra I.rv_neg_one_mem w hMid
  have eq : (terminalReadingOrder (k := k) q).symm.trans w = lq.symm := by
    rw [← order, Equiv.symm_trans, Equiv.trans_assoc, Equiv.symm_trans_self, Equiv.trans_refl]
  rw [MuRVObject.relabel_relabel_eq, MuRVObject.relabel_relabel_eq, eq] at hm
  have hx : (terminalReadingOrder (k := k) σ).symm.trans w = Equiv.refl _ :=
    Equiv.symm_trans_self w
  rw [hx, MuRVObject.relabel_refl_eq] at hm
  exact retainedRVComparison_trans I.algebra hL (retainedRVComparison_trans I.algebra hm
    (retainedRVComparison_relabel I.algebra I.rv_neg_one_mem lq.symm
      (retainedRVComparison_symm I.algebra hR)))

end

end IntegrationTCVF.Section5
