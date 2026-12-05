module

public import TCVFSection5.BlowupCongruence
import all TCVFSection5.BlowupCongruence
public import TCVFSection5.Lemma516Bookends
import all TCVFSection5.Lemma516Bookends
import all TCVFSection5.Lemma516Slices

/-!
# Coordinate readings of terminal measured classes

Transports measured comparisons under permutations of structural labels and
reads the weighted terminal classes of a run in the original coordinate order.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section5

/-! ### A simultaneous permutation of the structural labels preserves a measured comparison -/

section

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5
  IntegrationTCVF.Section3 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

private theorem signPoint_prod_isomorphic (I : RVAlgebraInputs S)
    (neg : rv O (-1) ∈ S.carrier .rv) {k : ℕ} (σ : Equiv.Perm (Fin k))
    (U : MuRVObject M₀ S k) :
    (((rvSignPoint neg (Equiv.Perm.sign σ.symm)).prod U).relabel
      (finCongr (Nat.zero_add k))).Isomorphic (U.relabel σ) := by
  let τ : Fin U.arity ≃ Fin (0 + U.arity) := finCongr (Nat.zero_add _).symm
  have hcoord (x : Fin (0 + U.arity) → RV0 O) : x ∘ finSumFinEquiv ∘ Sum.inr = x ∘ τ := by
    funext i
    simp only [Function.comp_apply]
    congr 1
    ext
    simp [τ]
  refine MuRVObject.isomorphic_of_reindex I.laws I.sat _ _ τ (fun x => ?_) σ.symm
    (fun x => ?_) (fun x => ?_)
  · have e := congrArg (· ∈ U.carrier) (hcoord x)
    exact ⟨fun h => e.mp h.2, fun h => ⟨mem_univ _, e.mpr h⟩⟩
  · have hx : (⟨x.val ∘ finSumFinEquiv ∘ Sum.inr, x.property.2⟩ : U.carrier) =
        ⟨x.val ∘ τ, hcoord x.val ▸ x.property.2⟩ := Subtype.ext (hcoord x.val)
    funext i
    change U.label ⟨x.val ∘ τ, _⟩ (σ.symm i) = Sum.elim (fun j : Fin 0 => j.elim0)
      (U.label ⟨x.val ∘ finSumFinEquiv ∘ Sum.inr, x.property.2⟩)
      (finSumFinEquiv.symm ((finCongr (Nat.zero_add k)).symm (σ.symm i)))
    rw [finSumFinEquiv_symm_zero_add, Equiv.apply_symm_apply, Sum.elim_inr, hx]
  · have hx : (⟨x.val ∘ finSumFinEquiv ∘ Sum.inr, x.property.2⟩ : U.carrier) =
        ⟨x.val ∘ τ, hcoord x.val ▸ x.property.2⟩ := Subtype.ext (hcoord x.val)
    change rvSign (Equiv.Perm.sign σ.symm) * U.form ⟨x.val ∘ finSumFinEquiv ∘ Sum.inr, x.property.2⟩ =
      U.form ⟨x.val ∘ τ, _⟩ * rvSign (Equiv.Perm.sign σ.symm)
    rw [hx]
    exact mul_comm (G := RV0 O) _ _

private theorem isp_prod_left (I : RVAlgebraInputs S) {k l : ℕ}
    (W : MuRVObject M₀ S l) {U V : MuRVObject M₀ S k} (h : Isp U V) : Isp (W.prod U) (W.prod V) := by
  have hc := commonBlowup_map_between ((muRVPlusProducts I.laws I.sat).lmulLevel W k)
    (fun {_ _} => rvClassStep_mul I W) ((isp_iff_common I U V).mp h)
  rw [rv_lmul_lpcls I, rv_lmul_lpcls I] at hc
  exact (isp_iff_common I _ _).mpr hc

private theorem ispDb_prod_left (I : RVAlgebraInputs S) {k l : ℕ}
    (W : (muRVdb M₀ S).Obj l) {U V : (muRVdb M₀ S).Obj k} (h : IspDb U V) :
    IspDb ((muRVdbPlusProducts I.laws I.sat).prod W U) ((muRVdbPlusProducts I.laws I.sat).prod W V) := by
  have hc := commonBlowup_map_between ((muRVdbPlusProducts I.laws I.sat).lmulLevel W k)
    (fun {_ _} => dbClassStep_mul I W) ((ispDb_iff_common I U V).mp h)
  rw [db_lmul_lpcls I, db_lmul_lpcls I] at hc
  exact (ispDb_iff_common I _ _).mpr hc

private theorem isp_of_cast_iso (I : RVAlgebraInputs S) {k l : ℕ} (e : k = l)
    {U V : MuRVObject M₀ S k} {U' V' : MuRVObject M₀ S l}
    (hU : (U.relabel (finCongr e)).Isomorphic U') (hV : (V.relabel (finCongr e)).Isomorphic V')
    (h : Isp U V) : Isp U' V' := by
  subst l
  exact corollary_5_7 I (GradedScissors.lpcls_eq_of_iso (C := muRV M₀ S) hU)
    (GradedScissors.lpcls_eq_of_iso (C := muRV M₀ S) hV) h

private theorem ispDb_of_cast_iso (I : RVAlgebraInputs S) {k l : ℕ} (e : k = l)
    {U V : (muRVdb M₀ S).Obj k} {U' V' : (muRVdb M₀ S).Obj l}
    (hU : (U.1.relabel (finCongr e)).Isomorphic U'.1) (hV : (V.1.relabel (finCongr e)).Isomorphic V'.1)
    (h : IspDb U V) : IspDb U' V' := by
  have h' : IspDb (GradedScissors.objCast (C := muRVdb M₀ S) e U)
      (GradedScissors.objCast (C := muRVdb M₀ S) e V) := by subst l; exact h
  exact corollary_5_7_db I (GradedScissors.lpcls_eq_of_iso (C := muRVdb M₀ S)
    (iso_objCast_muRV_full (fun U => U.IsDoublyBounded) e _ _ hU))
    (GradedScissors.lpcls_eq_of_iso (C := muRVdb M₀ S)
      (iso_objCast_muRV_full (fun U => U.IsDoublyBounded) e _ _ hV)) h'

/-- A simultaneous change of label order preserves the ordinary measured comparison. -/
theorem isp_relabel_perm (I : RVAlgebraInputs S) (neg : rv O (-1) ∈ S.carrier .rv) {k : ℕ}
    (σ : Equiv.Perm (Fin k)) {U V : MuRVObject M₀ S k} (h : Isp U V) :
    Isp (U.relabel σ) (V.relabel σ) :=
  isp_of_cast_iso I (Nat.zero_add k) (signPoint_prod_isomorphic I neg σ U)
    (signPoint_prod_isomorphic I neg σ V) (isp_prod_left I _ h)

/-- A simultaneous change of label order preserves the doubly bounded measured comparison. -/
theorem ispDb_relabel_perm (I : RVAlgebraInputs S) (neg : rv O (-1) ∈ S.carrier .rv) {k : ℕ}
    (σ : Equiv.Perm (Fin k)) {U V : (muRVdb M₀ S).Obj k}
    (hU : (U.1.relabel σ).IsDoublyBounded) (hV : (V.1.relabel σ).IsDoublyBounded) (h : IspDb U V) :
    IspDb ⟨U.1.relabel σ, hU⟩ ⟨V.1.relabel σ, hV⟩ :=
  ispDb_of_cast_iso I (Nat.zero_add k) (signPoint_prod_isomorphic I neg σ U.1)
    (signPoint_prod_isomorphic I neg σ V.1)
    (ispDb_prod_left I ⟨rvSignPoint neg (Equiv.Perm.sign σ.symm), 0, fun _ i => i.elim0⟩ h)

end

/-! ### Reading the weighted terminal classes of a run in the original coordinate order -/

section

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Fam" => RetainedFieldFamily M₀ S
local notation "a₀" => (Fin.elim0 : Fin 0 → K)

variable {n m l k r s : ℕ}

@[expose] def retainedTerminalLe (U : Fam 0 k) (e : Fin r ≃ U.tags) : RVLeObject M₀ S k :=
  retainedFiberLeOfProjection (U.terminalLabels e) (U.terminalSelect e)
    (U.terminalLabels_definable e) (U.terminalLabels_finite e)

/-- Read the top component of a terminal family over its original base. -/
@[expose] def retainedTerminalComponent (U : Fam 0 k) (e : Fin r ≃ U.tags) (j : U.tags)
    (nz : ∀ p ∈ U.carrier, p.2 j ≠ 0) : MuRVObject M₀ S k :=
  componentWithCoordinateForm (retainedTerminalLe U e) (e.symm j)
    (fun t ht => nz (a₀, t ∘ e.symm) ht) k

private theorem retainedFiberComponent_zero (U : Fam 0 k) (e : Fin r ≃ U.tags) (j : U.tags)
    (nz : ∀ p ∈ U.carrier, p.2 j ≠ 0) :
    ((generated_base_emptyField S (fieldTupleAssignment a₀)) ▸ retainedFiberComponent U a₀ e j nz k :
      MuRVObject M₀ S k) = retainedTerminalComponent U e j nz := by
  unfold retainedFiberComponent retainedFiberLe retainedTerminalComponent retainedTerminalLe
  apply componentOfProjection_cast
  rfl

private theorem relabel_degree_cast {d d' : ℕ} {kind : SpecialKind}
    {U V : MuRVObject M₀ S d} (e : d = d') (h : retainedRVComparison kind U V) :
    retainedRVComparison kind (U.relabel (finCongr e)) (V.relabel (finCongr e)) := by
  subst d'
  exact h

theorem retainedTerminalComparison_of_fieldwise {kind : SpecialKind} {U V : Fam 0 k}
    (eU : Fin r ≃ U.tags) (eV : Fin s ≃ V.tags) {jU : U.tags} {jV : V.tags}
    {hU : ∀ p ∈ U.carrier, p.2 jU ≠ 0} {hV : ∀ p ∈ V.carrier, p.2 jV ≠ 0}
    (h : retainedFieldwiseComparison kind U V jU jV hU hV) :
    retainedRVComparison kind (retainedTerminalComponent U eU jU hU)
      (retainedTerminalComponent V eV jV hV) := by
  rw [← retainedFiberComponent_zero U eU jU hU, ← retainedFiberComponent_zero V eV jV hV]
  exact retainedRVComparison_cast (generated_base_emptyField S (fieldTupleAssignment a₀))
    (h a₀ r s eU eV)

/-- The reading order of a terminal family, indexed by the original VF coordinates first. -/
@[expose] def terminalReadingOrder (σ : Equiv.Perm (Fin n)) : Fin (n + k) ≃ Fin (k + n) :=
  finSumFinEquiv.symm.trans <|
    (Equiv.sumCongr σ.symm (Equiv.refl (Fin k))).trans <|
      (Equiv.sumComm (Fin n) (Fin k)).trans finSumFinEquiv

theorem terminalReadingOrder_apply (σ : Equiv.Perm (Fin n)) (i : Fin (n + k)) :
    terminalReadingOrder σ i =
      Fin.addCases (fun j => Fin.natAdd k (σ.symm j)) (Fin.castAdd n) i := by
  induction i using Fin.addCases with
  | left i => simp [terminalReadingOrder]
  | right i => simp [terminalReadingOrder]

@[expose] def terminalRelabelPermutation (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + k)) :=
  ((terminalReadingOrder (k := k) σ).trans (finCongr (Nat.add_comm k n))).symm

namespace ContractionPair

variable (A : ContractionPair S n m k) {kind : SpecialKind} {σ : Equiv.Perm (Fin n)}
  (C : StandardContraction kind A.graphFamily σ)

private theorem terminal_form_eq_of_provenance (j : C.terminal.tags)
    (h : ∀ p ∈ (A.graphFamily.permuteVF σ).carrier, (C.lift p).2 j = p.2 (Fin.last m))
    (t : Fin C.arity → RV0 O) (ht : t ∈ C.terminalObject.carrier) :
    t (C.tags.symm j) = t (C.exists_oldTags.choose (Fin.last m)) := by
  rw [← C.contract_image] at ht
  obtain ⟨p, hp, rfl⟩ := ht
  have hp' : (p.1 ∘ σ, p.2) ∈ (A.graphFamily.permuteVF σ).carrier := by
    change ((p.1 ∘ σ) ∘ σ.symm, p.2) ∈ A.graphFamily.carrier
    simpa [Function.comp_assoc] using hp
  have hc := congrFun (C.exists_oldTags.choose_spec p hp) (Fin.last m)
  have hj : C.contract p (C.tags.symm j) = p.2 (Fin.last m) := by
    change (C.lift (p.1 ∘ σ, p.2)).2 (C.tags (C.tags.symm j)) = _
    rw [C.tags.apply_symm_apply]
    exact h _ hp'
  exact hj.trans hc.symm

/-- The formed terminal family presents the measured endpoint after the common permutation. -/
theorem measured_isomorphic_relabel_terminalComponent (I : RVAlgebraInputs S)
    (j : C.terminal.tags) (nz : ∀ p ∈ C.terminal.carrier, p.2 j ≠ 0)
    (h : ∀ p ∈ (A.graphFamily.permuteVF σ).carrier, (C.lift p).2 j = p.2 (Fin.last m)) :
    (((retainedTerminalComponent C.terminal C.tags j nz).relabel
      (finCongr (Nat.add_comm k n))).relabel (terminalRelabelPermutation σ)).Isomorphic
      (A.measured C) := by
  let Q := retainedTerminalLe C.terminal C.tags
  let d := terminalReadingOrder (k := k) σ
  have ho (i : Fin (n + k)) : C.labelIndex i = C.terminal.terminalSelect C.tags (d i) := by
    change C.terminal.terminalSelect C.tags
      (Fin.addCases (fun j => Fin.natAdd k (σ.symm j)) (Fin.castAdd n) i) =
      C.terminal.terminalSelect C.tags (d i)
    rw [terminalReadingOrder_apply]
  have hmem (t : Fin C.arity → RV0 O) :
      t ∈ Q.degreeSet (k + n) ↔ t ∈ C.terminalObject.degreeSet (n + k) := by
    refine (mem_top_degree_iff Q).trans (Iff.trans ?_ (mem_top_degree_iff C.terminalObject).symm)
    change (∃ _ : t ∈ C.terminalObject.carrier,
      ∀ i, t (C.terminal.terminalSelect C.tags i) ≠ 0) ↔
      ∃ _ : t ∈ C.terminalObject.carrier, ∀ i, t (C.labelIndex i) ≠ 0
    simp only [ho, d.surjective.forall]
  refine MuRVObject.isomorphic_of_reindex I.laws I.sat _ _ (Equiv.refl _) hmem 1
    (fun x => ?_) (fun x => ?_)
  · funext i
    let y : (C.terminalObject.component (n + k)).carrier := ⟨x.val, (hmem _).mp x.property⟩
    let j' := (finCongr (Nat.add_comm k n)).symm ((terminalRelabelPermutation σ).symm i)
    have hOrder : j' = d i := by simp [j', terminalRelabelPermutation, d]
    calc
      (C.terminalObject.component (n + k)).label y i = x.val (C.labelIndex i) :=
        congrFun (top_label_eq C.terminalObject y) i
      _ = x.val (C.terminal.terminalSelect C.tags j') := congrArg x.val ((ho i).trans (congrArg _ hOrder.symm))
      _ = (Q.component (k + n)).label x j' := (congrFun (top_label_eq Q x) j').symm
  · rw [residueRV_sign_one]
    exact (A.terminal_form_eq_of_provenance C j h x.val x.property.1).trans (mul_one (_ : RV0 O)).symm

/-- Pass from compared terminal families to the measured endpoints of the original runs. -/
theorem compareContractions_of_terminalComparison (B : ContractionPair S n l k)
    (D : StandardContraction kind B.graphFamily σ) (I : RVAlgebraInputs S)
    (neg : rv O (-1) ∈ S.carrier .rv) (jC : C.terminal.tags) (jD : D.terminal.tags)
    (nzC : ∀ p ∈ C.terminal.carrier, p.2 jC ≠ 0) (nzD : ∀ p ∈ D.terminal.carrier, p.2 jD ≠ 0)
    (keepC : ∀ p ∈ (A.graphFamily.permuteVF σ).carrier, (C.lift p).2 jC = p.2 (Fin.last m))
    (keepD : ∀ p ∈ (B.graphFamily.permuteVF σ).carrier, (D.lift p).2 jD = p.2 (Fin.last l))
    (common : retainedFieldwiseComparison kind C.terminal D.terminal jC jD nzC nzD) :
    retainedRVComparison kind (A.measured C) (B.measured D) := by
  let W := (retainedTerminalComponent C.terminal C.tags jC nzC).relabel (finCongr (Nat.add_comm k n))
  let Z := (retainedTerminalComponent D.terminal D.tags jD nzD).relabel (finCongr (Nat.add_comm k n))
  let π := terminalRelabelPermutation (k := k) σ
  have h : retainedRVComparison kind W Z := relabel_degree_cast (Nat.add_comm k n)
    (retainedTerminalComparison_of_fieldwise C.tags D.tags common)
  have isoC : (W.relabel π).Isomorphic (A.measured C) :=
    A.measured_isomorphic_relabel_terminalComponent C I jC nzC keepC
  have isoD : (Z.relabel π).Isomorphic (B.measured D) :=
    B.measured_isomorphic_relabel_terminalComponent D I jD nzD keepD
  cases kind with
  | pseudo =>
    exact corollary_5_7 I (GradedScissors.lpcls_eq_of_iso isoC) (GradedScissors.lpcls_eq_of_iso isoD)
      (isp_relabel_perm I neg π h)
  | proper =>
    have bound (X : MuRVObject M₀ S (n + k)) (hX : X.IsDoublyBounded) :
        (X.relabel π).IsDoublyBounded := by
      obtain ⟨δ, hδ⟩ := hX
      exact ⟨δ, fun x i => hδ x (π.symm i)⟩
    obtain ⟨hW, hZ, hp⟩ := h
    refine ⟨A.proper_measured_doublyBounded C, B.proper_measured_doublyBounded D,
      corollary_5_7_db I ?_ ?_ (ispDb_relabel_perm I neg π (bound W hW) (bound Z hZ) hp)⟩
    · exact GradedScissors.lpcls_eq_of_iso isoC
    · exact GradedScissors.lpcls_eq_of_iso isoD

end ContractionPair

/-- A single compatible pair of measured heads transfers the pointwise relation to their targets. -/
@[expose] def RetainedHeadComparison (kind : SpecialKind) (S : SortedSubstructure M₀) : Prop :=
  ∀ {n k : ℕ}
    {A B : RetainedFieldFamily M₀ S (n + 1) k} {U V : RetainedFieldFamily M₀ S n (k + 1)} {f g},
    ContractionHead kind A U f → ContractionHead kind B V g →
    ∀ (jA : A.tags) (jB : B.tags)
      (hA : ∀ p ∈ A.carrier, p.2 jA ≠ 0) (hB : ∀ p ∈ B.carrier, p.2 jB ≠ 0),
    retainedFieldwiseComparison kind A B jA jB hA hB →
    ∃ (jU : U.tags) (jV : V.tags)
      (hU : ∀ p ∈ U.carrier, p.2 jU ≠ 0) (hV : ∀ p ∈ V.carrier, p.2 jV ≠ 0),
      (∀ p ∈ A.carrier, (f p).2 jU = p.2 jA) ∧ (∀ p ∈ B.carrier, (g p).2 jV = p.2 jB) ∧
      retainedFieldwiseComparison kind U V jU jV hU hV

namespace ContractionPair

/-- The comparison of a full run reduces to the comparison of one head. -/
theorem compareContractions_of_headComparison (A : ContractionPair S n m k)
    (B : ContractionPair S n l k) (kind : SpecialKind)
    (I : ContractionComparisonInputs S) (Ia : ∀ a : Fin n → K, ContractionComparisonInputs (baseAt S a))
    (neg : rv O (-1) ∈ S.carrier .rv) (step : RetainedHeadComparison kind S)
    (projection : Prod.fst '' A.carrier = Prod.fst '' B.carrier)
    (fibers : ∀ a ∈ Prod.fst '' A.carrier,
      retainedRVComparison kind (A.fiberComponent a k) (B.fiberComponent a k))
    {σ : Equiv.Perm (Fin n)} (C : StandardContraction kind A.graphFamily σ)
    (D : StandardContraction kind B.graphFamily σ) :
    retainedRVComparison kind (A.measured C) (B.measured D) := by
  have common := A.retainedFieldwiseComparison_of_fibers B kind Ia projection fibers
    (fun hp => (C.properDomain hp).doublyBounded) (fun hp => (D.properDomain hp).doublyBounded)
  have input := retainedFieldwiseComparison_permuteVF common σ
  obtain ⟨jC, jD, nzC, nzD, keepC, keepD, terminal⟩ :=
    contractionRun_retainedFieldwiseComparison kind step C.run D.run (Fin.last m) (Fin.last l) _ _ input
  exact A.compareContractions_of_terminalComparison C B D I.algebra neg jC jD nzC nzD keepC keepD terminal

end ContractionPair

end

end IntegrationTCVF.Section5
