module

public import TCVFSection2.DefinableTerms
public import Section2.SortedDefinability
public import Section2.SortedQuantifierBlock
public import Section5.CanonicalVFRank

/-!
# Field-sort definability over a fixed base

Section 2 works over a base whose elements may be named in either sort. The following
operations on definable sets of field tuples preserve that base.
-/

public section

namespace IntegrationTCVF.Section2

open FirstOrder FirstOrder.Language Set
open GeneralizedEuler.Section2 GeneralizedEuler.Section5

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {L : Language.{u, u}} [L.Structure K] {E : Type u} {O : ValuationSubring K}
  [L.Structure (Residue O)] {hO : IsOrderConvex O} {power : E → RV0 O → RV0 O}

local notation "N" => canonicalStructure (L := L) O hO power
local notation "Z" => CanonicalSort O

/-- A set of field tuples is definable in the canonical two-sorted structure with
parameters from the field and RV parts of `B`. -/
@[expose]
def FixedDef (B : ∀ s, Set (Z s)) {n : ℕ} (D : Set (Fin n → K)) : Prop :=
  SortedDefinableOver N B {v : fieldAssignment n Z | v .vf ∈ D}

namespace FixedDef

variable {n m k : ℕ} {D F : Set (Fin n → K)}

/-- Enlarging either sort's parameter set preserves definability. -/
theorem mono {B B' : ∀ s, Set (Z s)}
    (hD : FixedDef (L := L) (O := O) (hO := hO) (power := power) B D)
    (hBB' : ∀ s, B s ⊆ B' s) : FixedDef (L := L) (O := O) (hO := hO) (power := power) B' D :=
  SortedDefinableOver.mono hD hBB'

/-- The complement of a definable set of field tuples is definable over the same base. -/
theorem compl {B : ∀ s, Set (Z s)}
    (hD : FixedDef (L := L) (O := O) (hO := hO) (power := power) B D) :
    FixedDef (L := L) (O := O) (hO := hO) (power := power) B Dᶜ :=
  SortedDefinableOver.compl hD

/-- The intersection of two definable sets of field tuples is definable over the same base. -/
theorem inter {B : ∀ s, Set (Z s)}
    (hD : FixedDef (L := L) (O := O) (hO := hO) (power := power) B D)
    (hF : FixedDef (L := L) (O := O) (hO := hO) (power := power) B F) :
    FixedDef (L := L) (O := O) (hO := hO) (power := power) B (D ∩ F) :=
  SortedDefinableOver.inter hD hF

/-- The union of two definable sets of field tuples is definable over the same base. -/
theorem union {B : ∀ s, Set (Z s)}
    (hD : FixedDef (L := L) (O := O) (hO := hO) (power := power) B D)
    (hF : FixedDef (L := L) (O := O) (hO := hO) (power := power) B F) :
    FixedDef (L := L) (O := O) (hO := hO) (power := power) B (D ∪ F) :=
  SortedDefinableOver.union hD hF

/-- The empty set of field tuples is definable over any base. -/
theorem empty {B : ∀ s, Set (Z s)} :
    FixedDef (L := L) (O := O) (hO := hO) (power := power) B (∅ : Set (Fin n → K)) :=
  ⟨.falsum, fun _ => Iff.rfl⟩

/-- The set of all field tuples is definable over any base. -/
theorem univ {B : ∀ s, Set (Z s)} :
    FixedDef (L := L) (O := O) (hO := hO) (power := power) B (Set.univ : Set (Fin n → K)) := by
  simpa only [compl_empty] using (empty (L := L) (hO := hO) (power := power) (B := B) (n := n)).compl

/-- A finite intersection of definable sets of field tuples is definable over the same base. -/
theorem iInter {B : ∀ s, Set (Z s)} {I : Type*} [Finite I] {D : I → Set (Fin n → K)}
    (hD : ∀ i, FixedDef (L := L) (O := O) (hO := hO) (power := power) B (D i)) :
    FixedDef (L := L) (O := O) (hO := hO) (power := power) B (⋂ i, D i) := by
  unfold FixedDef at hD ⊢
  convert SortedDefinableOver.iInter hD using 1
  ext v
  simp only [Set.mem_iInter, Set.mem_ofPred_eq]

/-- Reindexing field coordinates preserves definability over the same base. -/
theorem preimage {B : ∀ s, Set (Z s)} {D : Set (Fin m → K)}
    (hD : FixedDef (L := L) (O := O) (hO := hO) (power := power) B D) (σ : Fin m → Fin n) :
    FixedDef (L := L) (O := O) (hO := hO) (power := power) B {w : Fin n → K | w ∘ σ ∈ D} := by
  let rename : ∀ s, MixedVariables m Empty s → MixedVariables n Empty s
    | .vf => σ
    | .rv => id
  exact SortedDefinableOver.pullback_relabel hD rename

/-- Existential quantification over the last block of field coordinates preserves
definability over the same base. -/
theorem exists_coords {B : ∀ s, Set (Z s)} {D : Set (Fin (n + k) → K)}
    (hD : FixedDef (L := L) (O := O) (hO := hO) (power := power) B D) :
    FixedDef (L := L) (O := O) (hO := hO) (power := power) B
      {v : Fin n → K | ∃ z : Fin k → K, Fin.append v z ∈ D} := by
  obtain ⟨φ, hφ⟩ := hD
  let Var (s : TCsort) := (B s : Type u) ⊕ MixedVariables n Empty s
  let rename : ∀ s, (B s : Type u) ⊕ MixedVariables (n + k) Empty s →
      AddSortedBlock Var .vf k s
    | .vf => Sum.elim (fun b => .inl (.inl b))
        (Fin.addCases (fun i => .inl (.inr i)) (fun j => .inr ⟨j, ⟨rfl⟩⟩))
    | .rv => Sum.elim (fun b => .inl (.inl b)) Empty.elim
  refine ⟨(φ.relabel rename).exBlock .vf k, fun x => ?_⟩
  change (∃ z : Fin k → K, Fin.append (x .vf) z ∈ D) ↔ _
  rw [SortedFormula.realize_exBlock]
  refine exists_congr fun z => ?_
  rw [SortedFormula.realize_relabel]
  have hrename : (fun s => appendSortedBlock (fun t => Sum.elim Subtype.val (x t)) z s ∘
      rename s) = (fun s => Sum.elim Subtype.val (fieldTupleAssignment (Fin.append (x .vf) z) s)) := by
    funext s i
    cases s with
    | vf =>
      rcases i with b | i
      · rfl
      · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · simp [rename, appendSortedBlock, fieldTupleAssignment]
        · simp [rename, appendSortedBlock, fieldTupleAssignment]
    | rv =>
      rcases i with b | i
      · rfl
      · exact i.elim
  rw [hrename]
  exact hφ (fieldTupleAssignment (Fin.append (x .vf) z))

/-- Universal quantification over the last block of field coordinates preserves
definability over the same base. -/
theorem forall_coords {B : ∀ s, Set (Z s)} {D : Set (Fin (n + k) → K)}
    (hD : FixedDef (L := L) (O := O) (hO := hO) (power := power) B D) :
    FixedDef (L := L) (O := O) (hO := hO) (power := power) B
      {v : Fin n → K | ∀ z : Fin k → K, Fin.append v z ∈ D} := by
  have h := hD.compl.exists_coords.compl
  convert h using 1
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_exists, not_not]

set_option linter.style.haveILetI false in
/-- One-sorted valued-field definability over field parameters gives fixed-base definability
over any two-sorted base containing those parameters. -/
theorem of_definable (minusOne : L.Term Empty)
    (hm : minusOne.realize (Empty.elim : Empty → K) = -1) {Q : Set K}
    (hD : letI := convexStructure O L; Q.Definable (convexLanguage L) D)
    {B : ∀ s, Set (Z s)} (hQ : Q ⊆ B .vf) :
    FixedDef (L := L) (O := O) (hO := hO) (power := power) B D := by
  unfold FixedDef
  exact sortedDefinable_of_convexDefinable (O := O) (hO := hO) (power := power) minusOne hm hD B hQ

set_option linter.style.haveILetI false in
/-- A parameter-free valued-field definition gives a definition over any two-sorted base. -/
theorem of_def_empty (minusOne : L.Term Empty)
    (hm : minusOne.realize (Empty.elim : Empty → K) = -1)
    (hD : letI := convexStructure O L; (∅ : Set K).Definable (convexLanguage L) D)
    {B : ∀ s, Set (Z s)} :
    FixedDef (L := L) (O := O) (hO := hO) (power := power) B D :=
  of_definable minusOne hm hD (empty_subset _)

set_option linter.style.haveILetI false in
/-- A realization of the canonical two-sorted structure that represents each field point by
itself gives a one-sorted valued-field definition with field parameters. -/
theorem toDef {B : ∀ s, Set (Z s)}
    (hD : FixedDef (L := L) (O := O) (hO := hO) (power := power) B D)
    {I : QuotientInterpretation (convexLanguage L) L E}
    (R : letI := convexStructure O L; RealizesQuotientInterpretation I (A := K) N)
    (repVF : letI := convexStructure O L; ∀ x, R.rep .vf x = x) :
    letI := convexStructure O L
    Def (convexLanguage L) D := by
  letI := convexStructure O L
  have h := convexDefinable_of_sortedDefinable R repVF hD
  convert h using 1
  ext w
  rfl

end FixedDef

variable {F : OrderedFieldTerms L}

set_option linter.style.haveILetI false in
/-- The positivity of a field coordinate is definable over every base. -/
theorem fixedDef_positive {B : ∀ s, Set (Z s)}
    (hF : InterpretsOrderedFieldTerms (A := K) F) {n : ℕ} (i : Fin n) :
    FixedDef (L := L) (hO := hO) (power := power) B {w : Fin n → K | 0 < w i} := by
  apply FixedDef.of_def_empty F.minusOne hF.realize_minusOne
  letI := convexStructure O L
  letI : (LHom.sumInl : L →ᴸ convexLanguage L).IsExpansionOn K := convexStructure_expansion O
  refine Set.empty_definable_iff.mpr
    ⟨(LHom.sumInl : L →ᴸ convexLanguage L).onFormula
      (∼(Relations.formula₂ F.le (Term.var i) (F.zero.relabel Empty.elim))), ?_⟩
  ext w
  simp only [mem_ofPred_eq, LHom.realize_onFormula, Formula.realize_not, Formula.realize_rel₂,
    Term.realize_var, Term.realize_relabel, hF.le, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show w ∘ (Empty.elim : Empty → Fin n) = Empty.elim from Subsingleton.elim _ _, hF.zero]
  exact not_le.symm

set_option linter.style.haveILetI false in
/-- An upper bound on the absolute difference of two field coordinates is definable over
every base. -/
theorem fixedDef_abs_sub_lt {B : ∀ s, Set (Z s)}
    (hF : InterpretsOrderedFieldTerms (A := K) F) {n : ℕ} (i j k : Fin n) :
    FixedDef (L := L) (hO := hO) (power := power) B {w : Fin n → K | |w i - w j| < w k} := by
  apply FixedDef.of_def_empty F.minusOne hF.realize_minusOne
  letI := convexStructure O L
  letI : (LHom.sumInl : L →ᴸ convexLanguage L).IsExpansionOn K := convexStructure_expansion O
  refine Set.empty_definable_iff.mpr
    ⟨(LHom.sumInl : L →ᴸ convexLanguage L).onFormula
      (∼(Relations.formula₂ F.le (Term.var k) (F.sub.relabel ![i, j])) ⊓
        ∼(Relations.formula₂ F.le (Term.var k) (F.sub.relabel ![j, i]))), ?_⟩
  ext w
  simp only [mem_ofPred_eq, LHom.realize_onFormula, Formula.realize_inf, Formula.realize_not,
    Formula.realize_rel₂, Term.realize_var, Term.realize_relabel, hF.le, Matrix.cons_val_zero,
    Matrix.cons_val_one, hF.sub, Function.comp_apply, not_le]
  exact abs_sub_lt_iff

end IntegrationTCVF.Section2
