module

public import TCVFSection5.PaperContractionsCore
import TCVFSection3.GenericVFRegularity
import all Section5.PreparationGraph

/-! Enrich the uniform unary preparation with the collapse markers of the Section 4 steps. -/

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
local notation "Labels" => PreparationLabels O (RV0 O)

variable {J : Type} {n k : ℕ}

/-- Each center adds a clause marker and a leading term, giving length `2 * cs.length`. -/
private def markedLength : List J → ℕ
  | [] => 0
  | _ :: cs => markedLength cs + 2

private def leadIndex : (cs : List J) → HistoryIndex cs.length → HistoryIndex (markedLength cs)
  | [], i => i
  | _ :: cs, .inl i => .inl (.inl (leadIndex cs i))
  | _ :: _, .inr i => .inr i

private theorem leadIndex_last (cs : List J) :
    leadIndex cs (lastIndex cs.length) = lastIndex (markedLength cs) := by
  cases cs <;> rfl

private def clause (O : ValuationSubring K) (s t : RV0 O) : RV0 O := by
  classical
  exact if s ≠ 0 ∧ t = 0 then rv O 2 else rv O 1

private def markHistory : (cs : List J) → (HistoryIndex cs.length → RV0 O) →
    HistoryIndex (markedLength cs) → RV0 O
  | [], t => t
  | _ :: cs, t => Sum.elim
      (Sum.elim (markHistory cs (t ∘ Sum.inl))
        (fun _ => clause O (t (.inl (lastIndex cs.length))) (t (.inr ()))))
      (fun j => t (.inr j))

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem markHistory_leads (cs : List J) (t : HistoryIndex cs.length → RV0 O) :
    markHistory cs t ∘ leadIndex cs = t := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    funext i
    rcases i with i | i
    · exact congrFun (ih (t ∘ Sum.inl)) i
    · rfl

private def hasClauses : (cs : List J) → (HistoryIndex (markedLength cs) → RV0 O) → Prop
  | [], _ => True
  | _ :: cs, t =>
    hasClauses cs (fun i => t (.inl (.inl i))) ∧
      t (.inl (.inr ())) = clause O (t (.inl (.inl (lastIndex (markedLength cs))))) (t (.inr ()))

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem hasClauses_iff (cs : List J) (t : HistoryIndex (markedLength cs) → RV0 O) :
    hasClauses cs t ↔ markHistory cs (t ∘ leadIndex cs) = t := by
  induction cs with
  | nil => exact iff_of_true trivial rfl
  | cons c cs ih =>
    change (hasClauses cs (fun i => t (.inl (.inl i))) ∧
      t (.inl (.inr ())) = clause O (t (.inl (.inl (lastIndex (markedLength cs))))) (t (.inr ()))) ↔ _
    rw [ih]
    constructor
    · rintro ⟨h, hm⟩
      funext i
      rcases i with (i | ⟨⟩) | i
      · exact congrFun h i
      · change clause O (t (.inl (.inl (leadIndex cs (lastIndex cs.length))))) (t (.inr ())) =
          t (.inl (.inr ()))
        rw [leadIndex_last]
        exact hm.symm
      · rfl
    · intro h
      refine ⟨funext fun i => congrFun h (.inl (.inl i)), ?_⟩
      have hm := (congrFun h (.inl (.inr ()))).symm
      change t (.inl (.inr ())) =
        clause O (t (.inl (.inl (leadIndex cs (lastIndex cs.length))))) (t (.inr ())) at hm
      rwa [leadIndex_last] at hm

private theorem hasClauses_definable {X R : Type} (cs : List J)
    (pick : HistoryIndex (markedLength cs) → R)
    (h0 : (0 : RV0 O) ∈ S.carrier .rv) (h1 : rv O 1 ∈ S.carrier .rv)
    (h2 : rv O 2 ∈ S.carrier .rv) :
    MixedPred S (I := X) (fun _ t => hasClauses cs (t ∘ pick)) := by
  classical
  induction cs with
  | nil => exact ⟨.imp .falsum .falsum, fun _ => iff_of_true trivial (fun h => h)⟩
  | cons c cs ih =>
    let prev : R := pick (.inl (.inl (lastIndex (markedLength cs))))
    let next : R := pick (.inr ())
    let mark : R := pick (.inl (.inr ()))
    have eq (i : R) (z : S.carrier .rv) :
        MixedPred S (I := X) (fun _ t => t i = z.val) :=
      SortedDefinableOver.coordinate_eq_parameter (Var := VRVars X R) .rv i z
    have test := (eq prev ⟨0, h0⟩).not.and (eq next ⟨0, h0⟩)
    refine (ih (fun i => pick (.inl (.inl i)))).and
      (((test.and (eq mark ⟨_, h2⟩)).or (test.not.and (eq mark ⟨_, h1⟩))).congr fun _ t => ?_)
    change ((t prev ≠ 0 ∧ t next = 0) ∧ t mark = rv O 2 ∨
      ¬ (t prev ≠ 0 ∧ t next = 0) ∧ t mark = rv O 1) ↔ t mark = clause O (t prev) (t next)
    by_cases h : t prev ≠ 0 ∧ t next = 0 <;> simp [clause, h]

private def markLabels (cs : List J) (t : Labels cs.length) : Labels (markedLength cs) :=
  decodeHistory O _ (markHistory cs (encodeHistory O _ t))

private def readLeads (cs : List J) (t : Labels (markedLength cs)) : Labels cs.length :=
  decodeHistory O _ (encodeHistory O _ t ∘ leadIndex cs)

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem readLeads_markLabels (cs : List J) (t : Labels cs.length) :
    readLeads cs (markLabels cs t) = t := by
  simp only [readLeads, markLabels, encode_decode_history, markHistory_leads, decode_encode_history]

private def markedPreparation (center : Option J → K) (cs : List J) :
    UnaryPreparation O (Labels (markedLength cs)) where
  label x := markLabels cs ((centerPreparation (O := O) center cs).label x)
  offset t := (centerPreparation (O := O) center cs).offset (readLeads cs t)
  lead t := (centerPreparation (O := O) center cs).lead (readLeads cs t)
  leading x := by rw [readLeads_markLabels]; exact (centerPreparation center cs).leading x
  constant_label h := congrArg (markLabels cs) ((centerPreparation center cs).constant_label
    (by simpa only [readLeads_markLabels] using h))

private theorem markedPreparation_mapGraph {A : RetainedFieldFamily M₀ S (n + 1) k}
    (center : (Fin n → K) → Option J → K) (cs : List J)
    (graph : SortedDefinableOver M₀ S.carrier
      {a : SortedAssignment (CanonicalSort O) (HistoryGraphVariables n cs.length) |
        (centerPreparation (O := O) (center (a .vf ∘ Sum.inr)) cs).map (a .vf (.inl 0)) =
          (a .vf (.inl 1), decodeHistory O _ (a .rv))})
    (h0 : (0 : RV0 O) ∈ S.carrier .rv) (h1 : rv O 1 ∈ S.carrier .rv)
    (h2 : rv O 2 ∈ S.carrier .rv) :
    SortedDefinableOver M₀ S.carrier
      {a : SortedAssignment (CanonicalSort O) (TaggedHistoryGraphVariables n (markedLength cs) A.tags) |
        (markedPreparation (O := O) (center (a .vf ∘ Sum.inr)) cs).map (a .vf (.inl 0)) =
          (a .vf (.inl 1), decodeHistory O _ (a .rv ∘ Sum.inl))} := by
  let ρ : (s : TCsort) → HistoryGraphVariables n cs.length s →
      TaggedHistoryGraphVariables n (markedLength cs) A.tags s
    | .vf => id
    | .rv => Sum.inl ∘ leadIndex cs
  let h := (graph.pullback_relabel ρ).inter
    (hasClauses_definable (X := Fin 2 ⊕ Fin n) cs (Sum.inl : HistoryIndex (markedLength cs) → _) h0 h1 h2)
  obtain ⟨φ, hφ⟩ := h
  refine ⟨φ, fun a => Iff.trans (Iff.symm ?_) (hφ a)⟩
  let T := centerPreparation (O := O) (center (a .vf ∘ Sum.inr)) cs
  let x := a .vf (.inl 0)
  let y := a .vf (.inl 1)
  let t := a .rv ∘ Sum.inl
  change (T.map x = (y, decodeHistory O _ (t ∘ leadIndex cs)) ∧ hasClauses cs t) ↔
    (markedPreparation (O := O) (center (a .vf ∘ Sum.inr)) cs).map x =
      (y, decodeHistory O _ t)
  have tagged : (markedPreparation (O := O) (center (a .vf ∘ Sum.inr)) cs).map x =
      ((T.map x).1, markLabels cs (T.label x)) := by
    simp only [T, UnaryPreparation.map, markedPreparation, readLeads_markLabels]
  have equivLabel : markLabels cs (T.label x) = decodeHistory O _ t ↔
      T.label x = decodeHistory O _ (t ∘ leadIndex cs) ∧ hasClauses cs t := by
    rw [hasClauses_iff]
    constructor
    · intro e
      have he : markHistory cs (encodeHistory O _ (T.label x)) = t := by
        simpa only [markLabels, encode_decode_history] using congrArg (encodeHistory O (markedLength cs)) e
      have hl := congrArg (· ∘ leadIndex cs) he
      rw [markHistory_leads] at hl
      rw [← hl, decode_encode_history]
      exact ⟨rfl, he⟩
    · rintro ⟨hl, ht⟩
      simp only [markLabels, hl, encode_decode_history, ht]
  rw [tagged, Prod.mk.injEq, Prod.mk.injEq, equivLabel]
  exact and_assoc

end IntegrationTCVF.Section5
