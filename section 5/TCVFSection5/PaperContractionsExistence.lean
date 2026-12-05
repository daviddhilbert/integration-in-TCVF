module

public import TCVFSection5.PaperContractionsCore
import all TCVFSection5.PaperContractionsPreparation
import all Section5.PreparationGraph
import all TCVFSection4.SimultaneousSpecial
import all Section2.RVReduct
import TCVFSection5.Lemma514Preparation

/-! The marked uniform preparation is a Section 4 chain in every unary fiber. -/

public section

noncomputable section

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder FirstOrder.Language Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Fam" => RetainedFieldFamily M₀ S
local notation "Pair₁" => fun r : ℕ => PreparationPoint O (Fin 1) (Fin r)
local notation "Labels" => PreparationLabels O (RV0 O)

variable {J : Type} {n k r : ℕ}

/-- Every move strictly decreases the unsigned leading term. Thus the last change in the
leading terms identifies the current offset, with `none` for offset zero. -/
private def lastMove (O : ValuationSubring K) :
    (cs : List J) → (HistoryIndex cs.length → RV0 O) → Option J
  | [], _ => none
  | c :: cs, t => by
    classical
    exact if t (.inl (lastIndex cs.length)) = t (.inr ()) then lastMove O cs (t ∘ Sum.inl)
      else some c

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem lastMove_offset (center : Option J → K) (hz : center none = 0)
    (cs : List J) (x : K) :
    let T := centerPreparation (O := O) center cs
    center (lastMove O cs (encodeHistory O _ (T.label x))) = T.offset (T.label x) := by
  classical
  induction cs with
  | nil => exact hz
  | cons c cs ih =>
    let T := centerPreparation (O := O) center cs
    let h := T.label x
    let s := T.lead h
    let t := rv O (x - T.nextOffset (center (some c)) h)
    have hs : encodeHistory O cs.length h (lastIndex cs.length) = s := by
      have he := lead_decode_history O (center ∘ some) cs (encodeHistory O cs.length h)
      rw [decode_encode_history] at he
      exact he.symm
    change center (if encodeHistory O cs.length h (lastIndex cs.length) = t then
      lastMove O cs (encodeHistory O _ h) else some c) = T.nextOffset (center (some c)) h
    rw [hs]
    by_cases guard : s ≠ 0 ∧ rv O (center (some c) - T.offset h) = s
    · have ht := (T.step_label_range (center (some c)) h t).mp ⟨x, rfl⟩
      have hne : s ≠ t := fun he => (ne_of_lt (ht.2.1 guard)) (congrArg (unsignedValue O) he.symm)
      rw [ite_eq_right hne]
      exact (ite_eq_left guard).symm
    · have ht : t = s := by
        change rv O (x - T.nextOffset (center (some c)) h) = s
        rw [UnaryPreparation.nextOffset, ite_eq_right guard]
        exact T.leading x
      rw [ite_eq_left ht.symm]
      exact ih.trans (ite_eq_right guard).symm

private theorem lastMove_definable {X R : Type} (cs : List J)
    (pick : HistoryIndex cs.length → R) (j : Option J) :
    MixedPred (O := O) (I := X) S (fun _ t => lastMove O cs (t ∘ pick) = j) := by
  classical
  induction cs with
  | nil =>
    by_cases h : none = j
    · exact ⟨.imp .falsum .falsum, fun _ => iff_of_true h (fun e => e)⟩
    · exact ⟨.falsum, fun _ => iff_of_false h id⟩
  | cons c cs ih =>
    have test := MixedPred.eq_rv (S := S) (I := X)
      (pick (.inl (lastIndex cs.length))) (pick (.inr ()))
    have keep := test.and (ih (fun i => pick (.inl i)))
    let cond := fun t : R → RV0 O => t (pick (.inl (lastIndex cs.length))) = t (pick (.inr ()))
    let old := fun t : R → RV0 O => lastMove O cs (fun i => t (pick (.inl i))) = j
    by_cases h : some c = j
    · refine (keep.or test.not).congr fun _ t => ?_
      change (cond t ∧ old t ∨ ¬ cond t) ↔
        (if cond t then lastMove O cs (fun i => t (pick (.inl i))) else some c) = j
      by_cases e : cond t <;> simp only [e, ite_eq_left, ite_eq_right, true_and, not_true,
        or_false, false_and, not_false_eq_true, or_true, h, old]
    · refine keep.congr fun _ t => ?_
      change (cond t ∧ old t) ↔
        (if cond t then lastMove O cs (fun i => t (pick (.inl i))) else some c) = j
      by_cases e : cond t <;> simp [e, h, old]

private def readStageTags {r : ℕ} (t : Fin r → RV0 O) (s : RV0 O) : Fin (1 + r) → RV0 O :=
  Fin.append (fun _ => s) t

private def centerMove (center : Option J → K) (cs : List J) (c : J)
    (pick : HistoryIndex cs.length → Fin (1 + r)) :
    RelativeTranslation O (id : (Fin r → RV0 O) → (Fin r → RV0 O)) where
  locus := {q | q.2 ≠ 0 ∧ rv O
    (center (some c) - center (lastMove O cs (readStageTags q.1 q.2 ∘ pick))) = q.2}
  focus t s := center (some c) - center (lastMove O cs (readStageTags t s ∘ pick))

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem centerMove_focus (center : Option J → K) (cs : List J) (c : J)
    (pick : HistoryIndex cs.length → Fin (1 + r)) :
    ∀ t s, (t, s) ∈ (centerMove (O := O) center cs c pick).locus →
      rv O ((centerMove (O := O) center cs c pick).focus t s) = s :=
  fun _ _ h => h.2

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem centerMove_offset (center : Option J → K) (cs : List J) (c : J)
    (pick : HistoryIndex cs.length → Fin (1 + r)) (t : Fin r → RV0 O) (s : RV0 O) :
    let d := center (some c) - center (lastMove O cs (readStageTags t s ∘ pick))
    (centerMove (O := O) center cs c pick).offset t s =
      (by classical exact if s ≠ 0 ∧ rv O d = s then d else 0) := by
  classical
  intro d
  by_cases h : s ≠ 0 ∧ rv O d = s
  · rw [RelativeTranslation.offset, ite_eq_left h,
      ite_eq_left (show (id t, s) ∈ (centerMove (O := O) center cs c pick).locus from h)]
    rfl
  · rw [RelativeTranslation.offset, ite_eq_right h,
      ite_eq_right (show (id t, s) ∉ (centerMove (O := O) center cs c pick).locus from h)]

private theorem centerMove_definable [Finite J] (center : Option J → K) (cs : List J) (c : J)
    (pick : HistoryIndex cs.length → Fin (1 + r))
    (hz : (0 : K) ∈ S.carrier .vf) (hzr : (0 : RV0 O) ∈ S.carrier .rv)
    (hsub : ∀ j, center (some c) - center j ∈ S.carrier .vf) :
    UnaryOffsetDefinable O hO.out P S (centerMove center cs c pick) := by
  classical
  let X := Fin 1 ⊕ Fin 1
  let R := Fin r ⊕ Fin 1
  let lead : R := .inr 0
  let out : X := .inr 0
  let rename : Fin (1 + r) → R := Fin.addCases Sum.inr Sum.inl
  have eqRV (j : R) (x : S.carrier .rv) :
      MixedPred S (I := X) (fun _ t => t j = x.val) :=
    SortedDefinableOver.coordinate_eq_parameter (Var := VRVars X R) .rv j x
  have eqVF (x : S.carrier .vf) :
      MixedPred S (R := R) (fun v _ => v out = x.val) :=
    SortedDefinableOver.coordinate_eq_parameter (Var := VRVars X R) .vf out x
  have casesDef (j : Option J) :
      MixedPred S (I := X) (R := R) (fun v t =>
        lastMove O cs (t ∘ rename ∘ pick) = j ∧
        v out = if t lead ≠ 0 ∧ rv O (center (some c) - center j) = t lead then
          center (some c) - center j else 0) := by
    have hrv : rv O (center (some c) - center j) ∈ S.carrier .rv :=
      rv_mem_of_vf_mem (hsub j)
    have guard := (eqRV lead ⟨0, hzr⟩).not.and (eqRV lead ⟨_, hrv⟩)
    refine (lastMove_definable cs (rename ∘ pick) j).and
      (((guard.and (eqVF ⟨_, hsub j⟩)).or (guard.not.and (eqVF ⟨0, hz⟩))).congr fun v t => ?_)
    change ((t lead ≠ 0 ∧ t lead = rv O (center (some c) - center j)) ∧
      v out = center (some c) - center j ∨
      ¬ (t lead ≠ 0 ∧ t lead = rv O (center (some c) - center j)) ∧ v out = 0) ↔ _
    rw [eq_comm (a := t lead) (b := rv O (center (some c) - center j))]
    split <;> simp_all
  have offsets : MixedPred S (I := X) (R := R) (fun v t =>
      v out = (centerMove (O := O) center cs c pick).offset (t ∘ Sum.inl) (t lead)) := by
    have hunion := (MixedPred.iInter fun j => (casesDef j).not).not
    refine hunion.congr fun v t => ?_
    simp only [not_forall, not_not]
    have e : t ∘ rename = readStageTags (t ∘ Sum.inl) (t lead) := by
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp [rename, readStageTags, lead, Fin.eq_zero j]
      · simp [rename, readStageTags]
    rw [show t ∘ rename ∘ pick = readStageTags (t ∘ Sum.inl) (t lead) ∘ pick from
      congrArg (· ∘ pick) e]
    generalize hj : lastMove O cs (readStageTags (t ∘ Sum.inl) (t lead) ∘ pick) = j
    have off : (centerMove (O := O) center cs c pick).offset (t ∘ Sum.inl) (t lead) =
        if t lead ≠ 0 ∧ rv O (center (some c) - center j) = t lead then center (some c) - center j
        else 0 := by
      simpa only [hj] using centerMove_offset center cs c pick (t ∘ Sum.inl) (t lead)
    rw [off]
    exact ⟨fun ⟨_, e, he⟩ => e ▸ he, fun he => ⟨j, rfl, he⟩⟩
  have input := mixedPred_rv_eq (S := S) (I := X) (.inl 0) lead
  let U := SumVariables (MixedVariables 1 (Fin r)) (MixedVariables 1 Empty)
  let relabel : (s : TCsort) → VRVars X R s → SumVariables U (RVVariables (Fin 1)) s
    | .vf => Sum.inl
    | .rv => Sum.map Sum.inl id
  obtain ⟨φ, hφ⟩ := definable_project_mixed ((offsets.and input).pullback_relabel relabel)
  refine ⟨φ, fun a => Iff.trans ?_ (hφ a)⟩
  change _ ↔ ∃ z : SortedAssignment (CanonicalSort O) (RVVariables (Fin 1)),
    a .vf (.inr 0) = (centerMove (O := O) center cs c pick).offset (a .rv ∘ Sum.inl) (z .rv 0) ∧
      z .rv 0 = rv O (a .vf (.inl 0))
  exact ⟨fun he => ⟨fun s => match s with
    | .vf => PEmpty.elim
    | .rv => fun _ => rv O (a .vf (.inl 0)), he, rfl⟩,
    fun ⟨_, he, hrv⟩ => by
      change a .vf (.inr 0) = (centerMove (O := O) center cs c pick).offset
        (a .rv ∘ Sum.inl) (rv O (a .vf (.inl 0)))
      rwa [hrv] at he⟩

private def pushLast {H I : Type} : (H ⊕ I) ⊕ Unit ≃ (H ⊕ Unit) ⊕ I where
  toFun
    | .inl (.inl h) => .inl (.inl h)
    | .inl (.inr i) => .inr i
    | .inr u => .inl (.inr u)
  invFun
    | .inl (.inl h) => .inl (.inl h)
    | .inl (.inr u) => .inr u
    | .inr i => .inl (.inr i)
  left_inv := by rintro ((h | i) | u) <;> rfl
  right_inv := by rintro ((h | u) | i) <;> rfl

private def precede {H I : Type} (e : Fin r ≃ H ⊕ I) :
    Fin (1 + r) ≃ (H ⊕ Unit) ⊕ I :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr finOneEquiv e).trans
    ((Equiv.sumComm Unit (H ⊕ I)).trans pushLast))

private def appendMarker {H I : Type} (e : Fin r ≃ H ⊕ I) :
    Fin (r + 1) ≃ (H ⊕ Unit) ⊕ I :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr e finOneEquiv).trans pushLast)

private theorem precede_first {H I : Type} (e : Fin r ≃ H ⊕ I) (j : Fin 1) :
    precede e (Fin.castAdd r j) = .inl (.inr ()) := by
  simp only [precede, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd,
    Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumComm_apply, Sum.swap_inl]
  rfl

private theorem precede_old {H I : Type} (e : Fin r ≃ H ⊕ I) (j : Fin r) :
    precede e (Fin.natAdd 1 j) = Sum.map Sum.inl id (e j) := by
  simp only [precede, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd,
    Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumComm_apply, Sum.swap_inr]
  cases e j <;> rfl

private theorem appendMarker_old {H I : Type} (e : Fin r ≃ H ⊕ I) (j : Fin r) :
    appendMarker e j.castSucc = Sum.map Sum.inl id (e j) := by
  rw [show j.castSucc = Fin.castAdd 1 j from Fin.ext rfl]
  simp only [appendMarker, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd,
    Equiv.sumCongr_apply, Sum.map_inl]
  cases e j <;> rfl

private theorem appendMarker_last {H I : Type} (e : Fin r ≃ H ⊕ I) :
    appendMarker e (Fin.last r) = .inl (.inr ()) := by
  rw [show Fin.last r = Fin.natAdd r (0 : Fin 1) from Fin.ext rfl]
  simp only [appendMarker, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd,
    Equiv.sumCongr_apply, Sum.map_inr]
  rfl

private def stageArity (r : ℕ) : List J → ℕ
  | [] => r
  | _ :: cs => (1 + stageArity r cs) + 1

private def stageNumbering {I : Type} (src : Fin r ≃ I) :
    (cs : List J) → Fin (1 + stageArity r cs) ≃ HistoryIndex (markedLength cs) ⊕ I
  | [] => finSumFinEquiv.symm.trans (Equiv.sumCongr finOneEquiv src)
  | _ :: cs => precede (appendMarker (stageNumbering src cs))

private theorem stageNumbering_first {I : Type} (src : Fin r ≃ I) (cs : List J) (j : Fin 1) :
    stageNumbering src cs (Fin.castAdd (stageArity r cs) j) = .inl (lastIndex (markedLength cs)) := by
  cases cs with
  | nil =>
    change (Equiv.sumCongr finOneEquiv src) (finSumFinEquiv.symm (Fin.castAdd r j)) = _
    rw [finSumFinEquiv_symm_apply_castAdd]
    rfl
  | cons c cs => exact precede_first (appendMarker (stageNumbering src cs)) j

private def stageComplete {I : Type} (src : Fin r ≃ I) (center : Option J → K)
    (cs : List J) (p : Pair₁ r) : Pair₁ (1 + stageArity r cs) :=
  let T := centerPreparation (O := O) center cs
  let x := p.1 0
  (fun _ => (T.map x).1, Sum.elim (markHistory cs (encodeHistory O _ (T.label x)))
    (p.2 ∘ src.symm) ∘ stageNumbering src cs)

private def stageMap {I : Type} (src : Fin r ≃ I) (center : Option J → K)
    (cs : List J) (p : Pair₁ r) : Pair₁ (stageArity r cs) :=
  let q := stageComplete src center cs p
  (q.1, q.2 ∘ Fin.natAdd 1)

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem stageMap_nil {I : Type} (src : Fin r ≃ I) (center : Option J → K) :
    stageMap (O := O) src center [] = id := by
  funext p
  refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
  · change p.1 0 - 0 = p.1 i
    rw [sub_zero, Fin.eq_zero i]
  · change Fin r at j
    have e : stageNumbering src ([] : List J) (Fin.natAdd 1 j) = .inr (src j) := by
      change (Equiv.sumCongr finOneEquiv src) (finSumFinEquiv.symm (Fin.natAdd 1 j)) = _
      rw [finSumFinEquiv_symm_apply_natAdd]
      rfl
    change Sum.elim _ (p.2 ∘ src.symm) (stageNumbering src ([] : List J) (Fin.natAdd 1 j)) = p.2 j
    rw [e]
    exact congrArg p.2 (src.symm_apply_apply j)

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem stageComplete_regularize {I : Type} (src : Fin r ≃ I) (center : Option J → K)
    (cs : List J) (p : Pair₁ r) :
    regularize O (stageMap src center cs p) = stageComplete src center cs p := by
  refine Prod.ext rfl (funext fun i => ?_)
  refine Fin.addCases (fun j => ?_) (fun _ => Fin.append_right _ _ _) i
  let T := centerPreparation (O := O) center cs
  simp only [regularize, Fin.append_left, Function.comp_apply, stageMap, stageComplete,
    stageNumbering_first, Sum.elim_inl]
  have h := congrFun (markHistory_leads cs (encodeHistory O cs.length (T.label (p.1 0))))
    (lastIndex cs.length)
  change markHistory cs (encodeHistory O _ (T.label (p.1 0))) (leadIndex cs (lastIndex cs.length)) =
    encodeHistory O _ (T.label (p.1 0)) (lastIndex cs.length) at h
  rw [leadIndex_last] at h
  have e := lead_decode_history O (center ∘ some) cs (encodeHistory O cs.length (T.label (p.1 0)))
  rw [decode_encode_history] at e
  rw [h, ← e]
  exact T.leading (p.1 0)

omit [IsStrictOrderedRing K] hO in
private theorem stageMap_cons {I : Type} (src : Fin r ≃ I) (center : Option J → K)
    (hz : center none = 0) (cs : List J) (c : J) (p : Pair₁ r) :
    stageMap src center (c :: cs) p = simultaneousStep
      (centerMove center cs c (fun i => (stageNumbering src cs).symm (.inl (leadIndex cs i))))
      id (stageMap src center cs p) := by
  classical
  let T := centerPreparation (O := O) center cs
  let x := p.1 0
  let h := T.label x
  let s := T.lead h
  let d := center (some c) - T.offset h
  let Q := stageMap src center cs p
  let pick := fun i => (stageNumbering src cs).symm (.inl (leadIndex cs i))
  let move := centerMove (O := O) center cs c pick
  have hlead : rv O (Q.1 0) = s := T.leading x
  have hread : readStageTags (Q.2 ∘ id) (rv O (Q.1 0)) ∘ pick = encodeHistory O cs.length h := by
    have e : readStageTags (Q.2 ∘ id) (rv O (Q.1 0)) = (stageComplete src center cs p).2 :=
      congrArg Prod.snd (stageComplete_regularize src center cs p)
    rw [e, ← markHistory_leads cs (encodeHistory O cs.length h)]
    funext i
    change Sum.elim _ _ (stageNumbering src cs ((stageNumbering src cs).symm _)) = _
    rw [Equiv.apply_symm_apply]
    rfl
  have hoff : move.offset (Q.2 ∘ id) (rv O (Q.1 0)) = if s ≠ 0 ∧ rv O d = s then d else 0 := by
    have e := centerMove_offset center cs c pick (Q.2 ∘ id) (rv O (Q.1 0))
    have hc : center (lastMove O cs (encodeHistory O cs.length h)) = T.offset h :=
      lastMove_offset center hz cs x
    dsimp only at e
    simp only [hread, hc] at e
    simpa only [hlead, d, h] using e
  let y := x - T.nextOffset (center (some c)) h
  have hnew : Q.1 0 - move.offset (Q.2 ∘ id) (rv O (Q.1 0)) = y := by
    rw [hoff]
    change x - T.offset h - (if s ≠ 0 ∧ rv O d = s then d else 0) = _
    unfold y UnaryPreparation.nextOffset
    by_cases guard : s ≠ 0 ∧ rv O d = s
    · rw [ite_eq_left guard, ite_eq_left guard]
      dsimp [d]
      ring
    · rw [ite_eq_right guard, ite_eq_right guard, sub_zero]
  have marker : (if move.offset (Q.2 ∘ id) (rv O (Q.1 0)) ≠ 0 ∧ y = 0 then rv O 2 else rv O 1) =
      clause O s (rv O y) := by
    rw [hoff]
    unfold clause
    by_cases guard : s ≠ 0 ∧ rv O d = s
    · have hd : d ≠ 0 := fun e => guard.1 (guard.2.symm.trans ((rv_eq_zero_iff O).2 e))
      by_cases he : y = 0
      · rw [ite_eq_left guard, ite_eq_left ⟨hd, he⟩,
          ite_eq_left ⟨guard.1, (rv_eq_zero_iff O).2 he⟩]
      · rw [ite_eq_left guard, ite_eq_right (fun h => he h.2),
          ite_eq_right (fun h => he ((rv_eq_zero_iff O).1 h.2))]
    · have hy : rv O y = s := by
        change rv O (x - T.nextOffset (center (some c)) h) = s
        rw [UnaryPreparation.nextOffset, ite_eq_right guard]
        exact T.leading x
      rw [ite_eq_right guard, hy]
      simp
  refine Prod.ext (funext fun _ => hnew.symm) (funext fun i => ?_)
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change (stageComplete src center (c :: cs) p).2 (Fin.natAdd 1 (Fin.last _)) =
      (Fin.snoc (α := fun _ => RV0 O) (regularize O Q).2
        (if move.offset (Q.2 ∘ id) (rv O (Q.1 0)) ≠ 0 ∧
          Q.1 0 - move.offset (Q.2 ∘ id) (rv O (Q.1 0)) = 0 then rv O 2 else rv O 1)) (Fin.last _)
    rw [Fin.snoc_last, hnew, marker]
    change Sum.elim (markHistory (c :: cs) _) (p.2 ∘ src.symm)
      (precede (appendMarker (stageNumbering src cs)) (Fin.natAdd 1 (Fin.last (1 + stageArity r cs)))) = _
    rw [precede_old, appendMarker_last]
    change clause O (encodeHistory O cs.length h (lastIndex cs.length)) (rv O y) = _
    have e := lead_decode_history O (center ∘ some) cs (encodeHistory O cs.length h)
    rw [decode_encode_history] at e
    rw [← e]
  · change (stageComplete src center (c :: cs) p).2 (Fin.natAdd 1 j.castSucc) =
      (Fin.snoc (α := fun _ => RV0 O) (regularize O Q).2
        (if move.offset (Q.2 ∘ id) (rv O (Q.1 0)) ≠ 0 ∧
          Q.1 0 - move.offset (Q.2 ∘ id) (rv O (Q.1 0)) = 0 then rv O 2 else rv O 1)) j.castSucc
    rw [Fin.snoc_castSucc, stageComplete_regularize]
    change Sum.elim (markHistory (c :: cs) _) (p.2 ∘ src.symm)
      (precede (appendMarker (stageNumbering src cs)) (Fin.natAdd 1 j.castSucc)) =
      Sum.elim (markHistory cs _) (p.2 ∘ src.symm) (stageNumbering src cs j)
    rw [precede_old, appendMarker_old]
    cases stageNumbering src cs j <;> rfl

private theorem stageComplete_special {I : Type} [Finite J] (src : Fin r ≃ I)
    (F : FieldTerms (convexLanguage L)) (minusOne : L.Term Empty)
    (hm : minusOne.realize (Empty.elim : Empty → K) = -1)
    (hF : letI := convexStructure O L; InterpretsFieldTerms (K := K) F)
    (center : Option J → K) (hz : center none = 0)
    (hcenter : ∀ j, center j ∈ S.carrier .vf) (cs : List J) {D : Set (Pair₁ r)}
    (hD : MixedPred S (fun v t => (v, t) ∈ D)) :
    IsSpecialCovariant S .pseudo D (stageComplete src center cs) := by
  obtain ⟨h0, h0r, -, -⟩ := simultaneous_constants F minusOne hm hF (S := S)
  have sub_mem (i j : Option J) : center i - center j ∈ S.carrier .vf := by
    let a : (s : TCsort) → S.carrier s → CanonicalSort O s := fun _ => Subtype.val
    let t : SortedTerm L E (fun s => S.carrier s) .vf :=
      subVF F (.var ⟨center i, hcenter i⟩) (.var ⟨center j, hcenter j⟩)
    have mem := GeneralizedEuler.Section2.SortedTerm.realize_mem S a
      (fun _ x => x.property) t
    simpa only [t, eval_subVF O hO.out P F minusOne hm hF, SortedTerm.realize, a] using mem
  have stage (cs : List J) :
      IsSpecialCovariant S .pseudo D (stageMap src center cs) ∧
      MixedPred S (fun v t => (v, t) ∈ stageMap src center cs '' D) := by
    induction cs with
    | nil =>
      refine ⟨(IsSpecialCovariant.id (kind := .pseudo) D trivial).congr
        (fun p _ => (congrFun (stageMap_nil src center) p).symm),
        hD.congr (fun v t => ?_)⟩
      have e : stageMap (O := O) src center ([] : List J) '' D = D :=
        (congrArg (· '' D) (stageMap_nil src center)).trans (image_id D)
      exact (Set.ext_iff.mp e (v, t)).symm
    | cons c cs ih =>
      let pick := fun i => (stageNumbering src cs).symm (.inl (leadIndex cs i))
      let move := centerMove (O := O) center cs c pick
      have hdef := centerMove_definable (S := S) center cs c pick h0 h0r (sub_mem (some c))
      have he : stageMap src center (c :: cs) = simultaneousStep move id ∘ stageMap src center cs :=
        funext (stageMap_cons src center hz cs c)
      have hs := ih.1.comp (simultaneousStep_special F minusOne hm hF id ih.2 move
        (centerMove_focus center cs c pick) hdef)
      have him := mixedPred_image (simultaneousStep_graph F minusOne hm hF move hdef id ih.2)
      refine ⟨hs.congr (fun p _ => (congrFun he p).symm), him.congr (fun v t => ?_)⟩
      have e : stageMap src center (c :: cs) '' D =
          simultaneousStep move id '' (stageMap src center cs '' D) :=
        (congrArg (· '' D) he).trans (image_comp _ _ _)
      exact (Set.ext_iff.mp e (v, t)).symm
  exact ((stage cs).1.comp (.regularize _ trivial)).congr fun p _ =>
    stageComplete_regularize src center cs p

/-- A single center list from uniform vertical preparation gives a tagged head with
Section 4 certificates on every unary fiber, including the collapse markers. -/
theorem PseudoContractionHead.exists_of_preparation
    (hyp : HeadPreparationHypotheses (L := L) O hO.out P S) (A : Fam (n + 1) k) :
    Nonempty (PseudoContractionHead A) := by
  obtain ⟨m, terms, stable, graph, _⟩ := uniform_vertical_preparation O hO.out P S
    hyp.minusOne hyp.minusOne_realizes hyp.fieldTerms hyp.fieldTerms_realize
    (hyp.saturated n A.tags A.finiteTags) (hyp.immediate n) A.verticalCarrier A.verticalCarrier_definable
  let cs := List.ofFn (id : Fin m → Fin m)
  let center := centerValues O hO.out P S terms
  obtain ⟨_, h0, h1, h2⟩ :=
    simultaneous_constants hyp.fieldTerms hyp.minusOne hyp.minusOne_realizes hyp.fieldTerms_realize
      (S := S)
  let H : TaggedHeadContractionData A := {
    length := markedLength cs
    preparation := fun a _ => markedPreparation (center a) cs
    mapGraph := markedPreparation_mapGraph center cs graph h0 h1 h2
    constant := fun b t x y e => stable b x y t (by
      have he := congrArg (readLeads cs) e
      simpa only [markedPreparation, readLeads_markLabels] using he)
    finiteOffsets := fun b => (UnaryPreparation.finite_prepared_offsets (center b ∘ some) cs).subset
      (fun _ ⟨_, h, he⟩ => ⟨readLeads cs h, he⟩)
    finalLead := fun b _ t => by
      change (centerPreparation (O := O) (center b) cs).lead
        (decodeHistory O _ (encodeHistory O _ (decodeHistory O _ t) ∘ leadIndex cs)) = _
      rw [encode_decode_history, lead_decode_history O (center b ∘ some) cs]
      exact congrArg t (leadIndex_last cs) }
  let r := Nat.card A.tags
  let src : Fin r ≃ A.tags := (@Finite.equivFin A.tags A.finiteTags).symm
  let dst := stageNumbering src cs
  refine ⟨⟨H, r, _, src, dst, fun a => ?_⟩⟩
  let S' := SortedStructure.termGenerated M₀ (centerAssignment O hO.out P S a)
  let rename : (s : TCsort) → MixedVariables (n + 1) A.tags s → MixedVariables (n + 1) (Fin r) s
    | .vf => id
    | .rv => src.symm
  have hA : MixedPred S (fun v t => (v, t) ∈ numberedFamily A src) :=
    MixedPred.of_set (A.definable.pullback_relabel rename)
  obtain ⟨hz, _, _, _⟩ :=
    simultaneous_constants hyp.fieldTerms hyp.minusOne hyp.minusOne_realizes hyp.fieldTerms_realize
      (S := S')
  have hcenter (j : Option (Fin m)) : center a j ∈ S'.carrier .vf := by
    cases j with
    | none => exact hz
    | some i => exact ⟨terms i, rfl⟩
  refine (stageComplete_special src hyp.fieldTerms hyp.minusOne hyp.minusOne_realizes
    hyp.fieldTerms_realize (center a) rfl hcenter cs (headFiber_mixedPred hA a)).congr ?_
  intro p _
  simp only [stageComplete, numberedMap, TaggedHeadContractionData.liftPoint, Fin.cons_comp_succ,
    Fin.cons_zero, H, UnaryPreparation.map, markedPreparation, readLeads_markLabels]
  simp only [markLabels, encode_decode_history, dst]
  rfl

/-- Any retained family admits a certified run down to field arity zero. -/
theorem PaperContractionRun.exists_run (hyp : HeadPreparationHypotheses (L := L) O hO.out P S) :
    ∀ {n k : ℕ} (A : Fam n k), ∃ (B : Fam 0 (k + n))
      (f : PreparationPoint O (Fin n) A.tags → PreparationPoint O (Fin n) B.tags),
      PaperContractionRun A B f
  | 0, _, A => ⟨A, id, .done A⟩
  | n + 1, k, A => by
    obtain ⟨H⟩ := PseudoContractionHead.exists_of_preparation hyp A
    obtain ⟨B, f, run⟩ := exists_run hyp H.toTagged.target
    have degree : k + (n + 1) = k + 1 + n := by omega
    rw [degree]
    exact ⟨B, consLift H.toTagged.liftPoint f, .next H run⟩

/-- Certified pseudo standard contractions exist in every order. -/
theorem PaperStandardContraction.exists_of_headStart
    (hyp : HeadPreparationHypotheses (L := L) O hO.out P S) (A : Fam n k)
    (start : IsRVHeadStart A) (σ : Equiv.Perm (Fin n)) :
    Nonempty (PaperStandardContraction A σ) := by
  obtain ⟨_, _, run⟩ := PaperContractionRun.exists_run hyp (A.permuteVF σ)
  exact ⟨ofRun start run⟩

/-- The pseudo part of Lemma 5.14 with certified heads. -/
theorem exists_pseudoContraction_paper (hyp : HeadPreparationHypotheses (L := L) O hO.out P S)
    {m : ℕ} {A : Set (PreparationPoint O (Fin n) (Fin m))}
    (hA : SortedDefinableOver M₀ S.carrier {a | mixedTuple a ∈ A})
    (_ : IsInvariantMixed O A) (h : HeadStart A k) (σ : Equiv.Perm (Fin n)) :
    Nonempty (PaperStandardContraction (h.family hA) σ) :=
  PaperStandardContraction.exists_of_headStart hyp _ ⟨Fin.castLE_injective h.le, h.nonzero⟩ σ

/-- Certified pseudo standard contractions of a pair exist in every order. -/
theorem ContractionPair.exists_pseudo_paper {m : ℕ} (A : ContractionPair S n m k)
    (hyp : HeadPreparationHypotheses (L := L) O hO.out P S) (σ : Equiv.Perm (Fin n)) :
    Nonempty (PaperStandardContraction A.graphFamily σ) :=
  PaperStandardContraction.exists_of_headStart hyp _ A.graphFamily_headStart σ

end IntegrationTCVF.Section5
