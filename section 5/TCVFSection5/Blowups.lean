module

public import TCVFSection3.Semirings
public import TCVFSection3.DoublyBoundedRV
public import TCVFSection3.CanonicalDefinability
public import TCVFSection3.Relabel
public import Section5.BlowupIteration
public import Section5.GradedBlowupLabels

/-!
# Blowups (Notation 5.1, Definition 5.2, Definition 5.8)

An elementary blowup of an object `(U, f, ω)` of `μRV[k]` in the `j`th coordinate replaces the
label coordinate `f_j(u)` by `s f_j(u)`, with `s` in the multiplier set of Notation 5.1, and keeps
the volume form `ω(u)`. The aperture is a definable function `t : U → RV₀` with `|vrv(t)| ≥ 0`:
`t = 0` gives the multiplier set `RV°°` (aperture `(∞, 0)`), and a nonzero `t(u)` gives
`(RV°° ∖ RV°°_{τ(u)}) ⊎ {t(u)}`, `τ(u) = |vrv(t(u))|` (Definition 5.2 allows a function in
`μRV^db[k]`). As in the remark after Definition 5.2, blowups in `μRV[k]` have aperture `(∞, 0)`
and blowups in `μRV^db[k]` are annular.

Lean uses Mathlib's multiplicative value group: `|vrv(t)| ≥ 0` is `unsignedValue t ≤ 1`, and
`RV°° = {s ≠ 0 | unsignedValue s < 1}`. The multiplier set is a set of pairs `(s, e)`, the tag `e`
being `1` on the shell and `0` at the extra point, so that the union is disjoint.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5
  IntegrationTCVF.Section2 IntegrationTCVF.Section3 FirstOrder Set

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language} [L.Structure K] [L.Structure (Residue O)]
  {E : Type*} {P : E → RV0 O → RV0 O} {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

/-! ### Notation 5.1 -/

variable (O) in
/-- The extra point of `RV°°(t)_γ`: `t`, or `1` if `γ = |vrv(t)| = 0`. -/
@[expose]
def markedPoint (t : RV0 O) : RV0 O := if unsignedValue O t = 1 then 1 else t

open Classical in
variable (O) in
/-- **Notation 5.1**: the multiplier set `RV°°(t)_γ`, `γ = |vrv(t)|`, as pairs `(s, e)`.
For `t = 0` (`γ = ∞`) it is `RV°° × {1}`; otherwise it is the shell
`RV°° ∖ RV°°_γ = {s | 0 < |vrv(s)| ≤ γ}`, tagged `1`, together with the extra point
`markedPoint t`, tagged `0` (for `γ = 0` the shell is empty and the set is `{1}`). -/
@[expose]
def multiplierSet (t : RV0 O) : Set (RV0 O × RV0 O) :=
  if t = 0 then {p | p.1 ≠ 0 ∧ unsignedValue O p.1 < 1 ∧ p.2 = 1}
  else {p | (p.1 ≠ 0 ∧ unsignedValue O t ≤ unsignedValue O p.1 ∧ unsignedValue O p.1 < 1 ∧
      p.2 = 1) ∨ (p.1 = markedPoint O t ∧ p.2 = 0)}

/-! ### Definition 5.2: elementary blowups -/

/-- The aperture `(τ, t)` of an elementary blowup of `U`: a definable function `t : U → RV₀` with
`τ = |vrv ∘ t| ≥ 0`. -/
structure Aperture {k : ℕ} (U : MuRVObject M₀ S k) where
  /-- The aperture point `t(u)`. -/
  point : U.carrier → RV0 O
  graph : SortedDefinableOver M₀ S.carrier
    (rvGraph (fun x : U.carrier => fun _ : Fin 1 => (point x : CanonicalSort O .rv)))
  nonneg : ∀ x, unsignedValue O (point x) ≤ 1

/-- The aperture `(∞, 0)`. -/
@[expose]
def Aperture.zero {k : ℕ} (U : MuRVObject M₀ S k) : Aperture U where
  point _ := 0
  graph := by
    have h := isRVSet_inter (isRVSet_precomp (M := M₀) (S := S)
      (Sum.inl : Fin U.arity → Fin U.arity ⊕ Fin 1) U.definable)
      (isRVSet_eq_param (S := S) (.inr 0) 0 zero_mem_base)
    unfold isRVSet at h
    convert h using 1
    ext a
    change (∃ x : U.carrier, x.val = a .rv ∘ Sum.inl ∧
      (fun _ : Fin 1 => (0 : RV0 O)) = a .rv ∘ Sum.inr) ↔
      a .rv ∘ Sum.inl ∈ U.carrier ∧ a .rv (.inr 0) = 0
    constructor
    · rintro ⟨x, hx, h₀⟩
      exact ⟨hx ▸ x.property, (congrFun h₀ 0).symm⟩
    · rintro ⟨hx, h₀⟩
      exact ⟨⟨_, hx⟩, rfl, funext fun j => by simpa [Fin.fin_one_eq_zero j] using h₀.symm⟩
  nonneg _ := by simpa only [map_zero] using (zero_le_one : (0 : O.ValueGroup) ≤ 1)

/-- An aperture is annular when `t(u) ≠ 0` for every `u`. -/
@[expose]
def Aperture.IsAnnular {k : ℕ} {U : MuRVObject M₀ S k} (t : Aperture U) : Prop :=
  ∀ x, t.point x ≠ 0

/-- The hypothesis of Definition 5.2: `pr_ĵ ↾ f(U)` is finite-to-one. -/
@[expose]
def FiniteDelete {d : ℕ} (U : MuRVObject M₀ S (d + 1)) (j : Fin (d + 1)) : Prop :=
  ∀ y : Fin d → RV0 O, {v ∈ Set.range U.label | v ∘ j.succAbove = y}.Finite

/-- The carrier of the elementary blowup: points `(u, s, e)` with `u ∈ U` and
`(s, e) ∈ RV°°(t(u))_{τ(u)}`. -/
@[expose]
def blowupCarrier {k : ℕ} (U : MuRVObject M₀ S k) (t : Aperture U) :
    Set (Fin (U.arity + 2) → RV0 O) :=
  {w | ∃ x : U.carrier, x.val = w ∘ Fin.castAdd 2 ∧
    (w (Fin.natAdd U.arity 0), w (Fin.natAdd U.arity 1)) ∈ multiplierSet O (t.point x)}

/-- The point of `U` below a point of the blowup carrier. -/
@[expose]
def blowupBase {k : ℕ} (U : MuRVObject M₀ S k) (t : Aperture U) (w : blowupCarrier U t) :
    U.carrier :=
  w.property.choose

theorem blowupBase_val {k : ℕ} (U : MuRVObject M₀ S k) (t : Aperture U) (w : blowupCarrier U t) :
    (blowupBase U t w).val = w.val ∘ Fin.castAdd 2 :=
  w.property.choose_spec.1

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem unsignedValue_mul_self_lt_iff (s t : RV0 O) :
    unsignedValue O (s * s) < unsignedValue O (t * t) ↔
      unsignedValue O s < unsignedValue O t := by
  rw [map_mul, map_mul]
  constructor
  · intro h
    contrapose! h
    exact mul_le_mul' h h
  · exact mul_self_lt_mul_self zero_le

/-- Compare unsigned values by comparing the squares in the signed RV order. -/
private theorem isRVSet_unsignedValue_lt {I : Type} (i j : I) :
    isRVSet M₀ S {x : I → RV0 O | unsignedValue O (x i) < unsignedValue O (x j)} := by
  let square (i : I) := rvMulTerm (rvVar (S := S) i) (rvVar (S := S) i)
  refine ⟨(rvLEFormula (square j) (square i)).neg.conjunction
    (rvSameUnsignedValueFormula (square i) (square j)).neg, fun a => ?_⟩
  simp only [SortedFormula.realize_conjunction, SortedFormula.realize_neg, realize_rvLEFormula,
    realize_rvSameUnsignedValueFormula, square, realize_rvMulTerm, SortedTerm.realize]
  let s := a .rv i
  let t := a .rv j
  change unsignedValue O s < unsignedValue O t ↔
    (¬ (rvLinearOrder O hO.out).le (t * t) (s * s)) ∧
      unsignedValue O (s * s) ≠ unsignedValue O (t * t)
  let _ := rvLinearOrder O hO.out
  change _ ↔ ¬ t * t ≤ s * s ∧ _
  rw [← unsignedValue_mul_self_lt_iff, not_le]
  constructor
  · intro h
    have ht : t ≠ 0 := fun hz => by simp [hz] at h
    have hp := (isPositiveRV_iff_pos O hO.out).mp (isPositiveRV_mul_self O ht)
    exact ⟨rv_lt_of_value_lt_positive O hO.out hp h, h.ne⟩
  · rintro ⟨h, hne⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hlt
    · have hs : s ≠ 0 := fun hz => by simp [hz] at hgt
      have hp := (isPositiveRV_iff_pos O hO.out).mp (isPositiveRV_mul_self O hs)
      exact (not_lt_of_gt (rv_lt_of_value_lt_positive O hO.out hp hgt) h).elim

private theorem isRVSet_unsignedValue_lt_one {I : Type} (i : I) :
    isRVSet M₀ S {x : I → RV0 O | unsignedValue O (x i) < 1} := by
  have h := isRVSet_project (isRVSet_inter
    (isRVSet_unsignedValue_lt (S := S) (.inl i : I ⊕ Unit) (.inr ()))
    (isRVSet_eq_param (S := S) (.inr ()) 1 one_mem_base))
  convert h using 1
  ext x
  change unsignedValue O (x i) < 1 ↔
    ∃ y : Unit → RV0 O, unsignedValue O (x i) < unsignedValue O (y ()) ∧ y () = 1
  constructor
  · intro hx
    exact ⟨fun _ => 1, by simpa using hx, rfl⟩
  · rintro ⟨y, hy, h1⟩
    simpa [h1] using hy

private theorem isRVSet_multiplierSet {I : Type} (a s e : I) :
    isRVSet M₀ S {w : I → RV0 O | (w s, w e) ∈ multiplierSet O (w a)} := by
  have zeroAt (i : I) := isRVSet_eq_param (S := S) i 0 zero_mem_base
  have oneAt (i : I) := isRVSet_eq_param (S := S) i 1 one_mem_base
  have hShell := isRVSet_inter (isRVSet_inter (isRVSet_compl (zeroAt s))
    (isRVSet_unsignedValue_lt_one (S := S) s))
    (isRVSet_inter (oneAt e) (isRVSet_compl (isRVSet_unsignedValue_lt (S := S) s a)))
  have hUnit := isRVSet_unit (S := S) a
  have hMark := (isRVSet_inter hUnit (oneAt s)).union
    (isRVSet_inter (isRVSet_compl hUnit) (isRVSet_eq (S := S) s a))
  have hExtra := isRVSet_inter (isRVSet_inter (isRVSet_compl (zeroAt a)) (zeroAt e))
    (show isRVSet M₀ S ({w : I → RV0 O | unsignedValue O (w a) = 1 ∧ w s = 1} ∪
      {w : I → RV0 O | unsignedValue O (w a) ≠ 1 ∧ w s = w a}) from hMark)
  unfold isRVSet
  convert hShell.union hExtra using 1
  ext w
  change (w .rv s, w .rv e) ∈ multiplierSet O (w .rv a) ↔
    (w .rv s ≠ 0 ∧ unsignedValue O (w .rv s) < 1) ∧
      w .rv e = 1 ∧ ¬ unsignedValue O (w .rv s) < unsignedValue O (w .rv a) ∨
    (w .rv a ≠ 0 ∧ w .rv e = 0) ∧
      ((unsignedValue O (w .rv a) = 1 ∧ w .rv s = 1) ∨
        (unsignedValue O (w .rv a) ≠ 1 ∧ w .rv s = w .rv a))
  classical
  by_cases ha : w .rv a = 0
  · simp [multiplierSet, ha, not_lt_zero, and_assoc]
  · by_cases hu : unsignedValue O (w .rv a) = 1 <;>
      simp only [multiplierSet, ha, hu, ite_false, ite_true, markedPoint, mem_ofPred_eq,
        false_and, true_and, false_or,
        not_lt] <;> tauto

private theorem isRVSet_blowupCarrier {k : ℕ} (U : MuRVObject M₀ S k) (t : Aperture U) :
    isRVSet M₀ S (blowupCarrier U t) := by
  let I := Fin (U.arity + 2)
  let p : Fin U.arity ⊕ Fin 1 → I ⊕ Fin 1 := Sum.elim (Sum.inl ∘ Fin.castAdd 2) Sum.inr
  have hA : isRVSet M₀ S {w : Fin U.arity ⊕ Fin 1 → RV0 O |
      ∃ x : U.carrier, x.val = w ∘ Sum.inl ∧ (fun _ : Fin 1 => t.point x) = w ∘ Sum.inr} :=
    t.graph
  have h := isRVSet_project (isRVSet_inter (isRVSet_precomp p hA)
    (isRVSet_multiplierSet (S := S) (.inr 0) (.inl (Fin.natAdd U.arity (0 : Fin 2)))
      (.inl (Fin.natAdd U.arity (1 : Fin 2)))))
  convert h using 1
  ext w
  change (∃ x : U.carrier, x.val = w ∘ Fin.castAdd 2 ∧
    (w (Fin.natAdd U.arity 0), w (Fin.natAdd U.arity 1)) ∈ multiplierSet O (t.point x)) ↔
    ∃ y : Fin 1 → RV0 O, (∃ x : U.carrier, x.val = w ∘ Fin.castAdd 2 ∧
      (fun _ : Fin 1 => t.point x) = y) ∧
        (w (Fin.natAdd U.arity 0), w (Fin.natAdd U.arity 1)) ∈ multiplierSet O (y 0)
  constructor
  · rintro ⟨x, hx, hm⟩
    exact ⟨fun _ => t.point x, ⟨x, hx, rfl⟩, hm⟩
  · rintro ⟨y, ⟨x, hx, hy⟩, hm⟩
    exact ⟨x, hx, (congrFun hy 0).symm ▸ hm⟩

private theorem blowupBase_graph {k m : ℕ} (U : MuRVObject M₀ S k) (t : Aperture U)
    (f : U.carrier → Fin m → RV0 O) (hf : SortedDefinableOver M₀ S.carrier (rvGraph f)) :
    SortedDefinableOver M₀ S.carrier (rvGraph (fun w : blowupCarrier U t => f (blowupBase U t w))) := by
  let p : Fin U.arity ⊕ Fin m → Fin (U.arity + 2) ⊕ Fin m :=
    Sum.elim (Sum.inl ∘ Fin.castAdd 2) Sum.inr
  have hg : isRVSet M₀ S {w : Fin U.arity ⊕ Fin m → RV0 O |
      ∃ x : U.carrier, x.val = w ∘ Sum.inl ∧ f x = w ∘ Sum.inr} := hf
  have h := isRVSet_inter (isRVSet_precomp Sum.inl (isRVSet_blowupCarrier U t)) (isRVSet_precomp p hg)
  unfold isRVSet at h
  convert h using 1
  ext a
  let w := a .rv ∘ Sum.inl
  change (∃ z : blowupCarrier U t, z.val = w ∧ f (blowupBase U t z) = a .rv ∘ Sum.inr) ↔
    w ∈ blowupCarrier U t ∧ (∃ x : U.carrier, x.val = w ∘ Fin.castAdd 2 ∧ f x = a .rv ∘ Sum.inr)
  constructor
  · rintro ⟨z, hz, hf⟩
    exact ⟨hz ▸ z.property, blowupBase U t z,
      (blowupBase_val U t z).trans (congrArg (· ∘ Fin.castAdd 2) hz), hf⟩
  · rintro ⟨hw, x, hx, hf⟩
    let z : blowupCarrier U t := ⟨w, hw⟩
    have he : blowupBase U t z = x := Subtype.ext ((blowupBase_val U t z).trans hx.symm)
    exact ⟨z, rfl, he.symm ▸ hf⟩

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem multiplierSet_nonzero_tag {a s e : RV0 O} (h : (s, e) ∈ multiplierSet O a) :
    s ≠ 0 ∧ (e = 0 ∨ e = 1) := by
  classical
  by_cases ha : a = 0
  · simp only [multiplierSet, ha, ite_true, mem_ofPred_eq] at h
    exact ⟨h.1, Or.inr h.2.2⟩
  · simp only [multiplierSet, ha, ite_false, mem_ofPred_eq] at h
    rcases h with h | ⟨rfl, he⟩
    · exact ⟨h.1, Or.inr h.2.2.2⟩
    · refine ⟨?_, Or.inl he⟩
      unfold markedPoint
      split
      · exact rv_one_ne_zero
      · exact ha

private theorem blowupLabel_graph {d : ℕ} (U : MuRVObject M₀ S (d + 1)) (j : Fin (d + 1))
    (t : Aperture U) :
    SortedDefinableOver M₀ S.carrier
      (rvGraph (fun w : blowupCarrier U t => Function.update (U.label (blowupBase U t w)) j
        (w.val (Fin.natAdd U.arity 0) * U.label (blowupBase U t w) j))) := by
  let B := Fin (U.arity + 2)
  let J := Fin (d + 1)
  let I := B ⊕ J
  let s : I ⊕ J := .inl (.inl (Fin.natAdd U.arity 0))
  let new (i : J) : I ⊕ J := .inl (.inr i)
  let p : I → I ⊕ J := Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr
  have hOld : isRVSet M₀ S {w : I → RV0 O | ∃ x : blowupCarrier U t,
      x.val = w ∘ Sum.inl ∧ U.label (blowupBase U t x) = w ∘ Sum.inr} :=
    blowupBase_graph U t U.label U.graph
  have hCoord (i : J) : isRVSet M₀ S {w : I ⊕ J → RV0 O |
      w (new i) = Function.update (w ∘ Sum.inr) j (w s * w (.inr j)) i} := by
    by_cases hi : i = j
    · subst i
      simpa only [Function.update_self] using isRVSet_mul (S := S) s (.inr j) (new j)
    · simpa only [Function.update_of_ne hi, Function.comp_apply] using
        isRVSet_eq (S := S) (new i) (.inr i)
  have h := isRVSet_project (isRVSet_inter (isRVSet_precomp p hOld) (isRVSet_iInter hCoord))
  unfold isRVSet at h
  convert h using 1
  ext a
  let w := a .rv ∘ Sum.inl
  let v := a .rv ∘ Sum.inr
  change (∃ x : blowupCarrier U t, x.val = w ∧
    Function.update (U.label (blowupBase U t x)) j
      (x.val (Fin.natAdd U.arity 0) * U.label (blowupBase U t x) j) = v) ↔
    ∃ y : J → RV0 O, (∃ x : blowupCarrier U t, x.val = w ∧ U.label (blowupBase U t x) = y) ∧ _
  simp only [mem_iInter, mem_ofPred_eq, new, s, Sum.elim_inl, Sum.elim_inr, Function.comp_def]
  change (∃ x : blowupCarrier U t, x.val = w ∧
    Function.update (U.label (blowupBase U t x)) j
      (x.val (Fin.natAdd U.arity 0) * U.label (blowupBase U t x) j) = v) ↔
    ∃ y : J → RV0 O, (∃ x : blowupCarrier U t, x.val = w ∧ U.label (blowupBase U t x) = y) ∧
      ∀ i : J, v i = Function.update y j (w (Fin.natAdd U.arity 0) * y j) i
  constructor
  · rintro ⟨x, hx, hv⟩
    refine ⟨U.label (blowupBase U t x), ⟨x, hx, rfl⟩, fun i => ?_⟩
    rw [← hx, ← hv]
  · rintro ⟨y, ⟨x, hx, rfl⟩, hv⟩
    exact ⟨x, hx, by rw [hx]; exact (funext hv).symm⟩

/-- **Definition 5.2**: the elementary blowup `U♭ = (U♭, f♭, ω♭)` of `U` in the `j`th coordinate
with aperture `t`: `f♭_i(u, s) = f_i(u)` for `i ≠ j`, `f♭_j(u, s) = s f_j(u)`, `ω♭(u, s) = ω(u)`. -/
@[expose]
def elementaryBlowup {d : ℕ} (U : MuRVObject M₀ S (d + 1)) (j : Fin (d + 1))
    (hj : FiniteDelete U j) (t : Aperture U) : MuRVObject M₀ S (d + 1) where
  arity := U.arity + 2
  carrier := blowupCarrier U t
  definable := by exact isRVSet_blowupCarrier U t
  label w := Function.update (U.label (blowupBase U t w)) j
    (w.val (Fin.natAdd U.arity 0) * U.label (blowupBase U t w) j)
  graph := by exact blowupLabel_graph U j t
  nonzero := by
    intro w i
    exact blowupLabel_nonzero O j U.label (blowupBase U t w, w.val (Fin.natAdd U.arity 0))
      (U.nonzero _) (multiplierSet_nonzero_tag w.property.choose_spec.2).1 i
  finiteFibers y := by
    have hdelete (r : {i : Fin (d + 1) // i ≠ j} → RV0 O) :
        ((deleteCoordinate j ∘ U.label) ⁻¹' {r}).Finite := by
      let q : Fin d → RV0 O := fun i => r ⟨j.succAbove i, Fin.succAbove_ne _ _⟩
      apply ((hj q).biUnion fun v _ => U.finiteFibers v).subset
      intro x hx
      have he : deleteCoordinate j (U.label x) = r := hx
      exact mem_iUnion₂.mpr ⟨U.label x, ⟨mem_range_self x, funext fun i =>
        congrFun he ⟨j.succAbove i, Fin.succAbove_ne _ _⟩⟩, rfl⟩
    let coordinates (w : blowupCarrier U t) : (U.carrier × RV0 O) × RV0 O :=
      ((blowupBase U t w, w.val (Fin.natAdd U.arity 0)), w.val (Fin.natAdd U.arity 1))
    have inj : Function.Injective coordinates := by
      intro w w' h
      apply Subtype.ext
      refine funext (Fin.addCases (fun i => ?_) (Fin.cases ?_ fun i => ?_))
      · have hb := congrArg (fun p => p.1.1.val) h
        exact congrFun ((blowupBase_val U t w).symm.trans (hb.trans (blowupBase_val U t w'))) i
      · exact congrArg (fun p => p.1.2) h
      · rw [Fin.fin_one_eq_zero i]
        exact congrArg Prod.snd h
    have hlabels := blowup_finite_fibers O j U.label (fun x => U.nonzero x j) hdelete y
    apply ((hlabels.prod ((finite_singleton (0 : RV0 O)).insert 1)).preimage inj.injOn).subset
    intro w hw
    exact ⟨hw, (multiplierSet_nonzero_tag w.property.choose_spec.2).2.elim Or.inr Or.inl⟩
  form w := U.form (blowupBase U t w)
  form_ne_zero _ := U.form_ne_zero _
  form_graph := by exact blowupBase_graph U t (fun x _ => U.form x) U.form_graph

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem multiplier_unsigned_bounds {t s e : RV0 O} (ht : t ≠ 0)
    (ht₁ : unsignedValue O t ≤ 1) (h : (s, e) ∈ multiplierSet O t) :
    unsignedValue O t ≤ unsignedValue O s ∧ unsignedValue O s ≤ 1 := by
  rw [multiplierSet, ite_eq_right ht] at h
  rcases h with h | ⟨hs, -⟩
  · exact ⟨h.2.1, h.2.2.1.le⟩
  · change s = markedPoint O t at hs
    subst s
    by_cases ht₁' : unsignedValue O t = 1
    · simp [markedPoint, ht₁']
    · simpa [markedPoint, ht₁'] using ht₁

/-- The remark after Definition 5.2, for `μRV^db[k]`: an annular blowup of a doubly bounded
object is doubly bounded, given a bound on `τ` (which Lemma 2.31 provides). -/
theorem elementaryBlowup_isDoublyBounded {d : ℕ} {U : MuRVObject M₀ S (d + 1)}
    (hU : U.IsDoublyBounded) (j : Fin (d + 1)) (hj : FiniteDelete U j) (t : Aperture U)
    (ht : t.IsAnnular) (hτ : ∃ γ : O.ValueGroup, γ ≠ 0 ∧ ∀ x, γ ≤ unsignedValue O (t.point x)) :
    (elementaryBlowup U j hj t).IsDoublyBounded := by
  obtain ⟨β, hβ⟩ := hU
  obtain ⟨γ, hγ, hτ⟩ := hτ
  let δ : Additive O.ValueGroupˣ := Additive.ofMul (Units.mk0 γ hγ)
  refine ⟨β + |δ|, fun w i => ?_⟩
  let x := blowupBase U t w
  let s := w.val (Fin.natAdd U.arity 0)
  change |labelValue O (Function.update (U.label x) j (s * U.label x j) i)| ≤ β + |δ|
  by_cases hi : i = j
  · subst i
    obtain ⟨hl, hu⟩ := multiplier_unsigned_bounds (ht x) (t.nonneg x) w.property.choose_spec.2
    have hγs : γ ≤ unsignedValue O s := (hτ x).trans hl
    have hs : s ≠ 0 := (multiplierSet_nonzero_tag w.property.choose_spec.2).1
    have hl' : δ ≤ labelValue O s := by
      change Units.mk0 γ hγ ≤ (signedLabel O hO.out s).2
      rw [← Units.val_le_val, signedLabel_snd hs]
      exact hγs
    have hu' : labelValue O s ≤ 0 := by
      change (signedLabel O hO.out s).2 ≤ 1
      rw [← Units.val_le_val, signedLabel_snd hs, Units.val_one]
      exact hu
    have hδ : |labelValue O s| ≤ |δ| := by
      rw [abs_of_nonpos hu']
      exact (neg_le_neg hl').trans (neg_le_abs _)
    rw [Function.update_self, labelValue_mul hs (U.nonzero x j), add_comm (labelValue O s)]
    exact (abs_add_le _ _).trans (add_le_add (hβ x j) hδ)
  · rw [Function.update_of_ne hi]
    exact (hβ x i).trans (le_add_of_nonneg_right (abs_nonneg δ))

/-! ### Disjoint unions -/

namespace tagSum

/-- The largest arity of a summand, with value `0` for an empty family. -/
@[expose]
def maxArity {k n : ℕ} (U : Fin n → MuRVObject M₀ S k) : ℕ :=
  Finset.univ.sup fun i => (U i).arity

/-- The coordinates occupied by the original point of the `i`th summand. -/
@[expose]
def baseCoord {k n : ℕ} (U : Fin n → MuRVObject M₀ S k) (i : Fin n) :
    Fin (U i).arity → Fin (maxArity U + n) :=
  Fin.castAdd n ∘ Fin.castLE (Finset.le_sup (f := fun i => (U i).arity) (Finset.mem_univ i))

/-- Coordinate `j` of the tag for summand `i`. -/
@[expose]
def tagValue {n : ℕ} (i j : Fin n) : RV0 O := if j = i then 1 else 0

/-- The carrier of one summand in the common coordinate space. -/
@[expose]
def pieceSet {k n : ℕ} (U : Fin n → MuRVObject M₀ S k) (i : Fin n) :
    Set (Fin (maxArity U + n) → RV0 O) :=
  {w | w ∘ baseCoord U i ∈ (U i).carrier ∧
    (∀ j : Fin (maxArity U), (U i).arity ≤ j.val → w (Fin.castAdd n j) = 0) ∧
    ∀ j, w (Fin.natAdd (maxArity U) j) = tagValue i j}

theorem isRVSet_pieceSet {k n : ℕ} (U : Fin n → MuRVObject M₀ S k) (i : Fin n) :
    isRVSet M₀ S (pieceSet U i) := by
  let J := {j : Fin (maxArity U) // (U i).arity ≤ j.val}
  have hpad (j : J) := isRVSet_eq_param (S := S) (Fin.castAdd n j.val) 0 zero_mem_base
  have htag (j : Fin n) : (tagValue i j : RV0 O) ∈ S.carrier .rv := by
    by_cases h : j = i
    · simpa [tagValue, h] using (one_mem_base (S := S))
    · simpa [tagValue, h] using (zero_mem_base (S := S))
  have h := isRVSet_inter (isRVSet_precomp (baseCoord U i) (U i).definable)
    (isRVSet_inter (isRVSet_iInter hpad) (isRVSet_iInter fun j =>
      isRVSet_eq_param (Fin.natAdd (maxArity U) j) (tagValue i j) (htag j)))
  convert h using 1
  ext w
  simp only [pieceSet, mem_ofPred_eq, mem_inter_iff, mem_iInter]
  exact and_congr_right fun _ => and_congr_left fun _ =>
    ⟨fun hp j => hp j.val j.property, fun hp j hj => hp ⟨j, hj⟩⟩

private theorem eq_of_pieceSet {k n : ℕ} (U : Fin n → MuRVObject M₀ S k)
    {i j : Fin n} {w : Fin (maxArity U + n) → RV0 O}
    (hi : w ∈ pieceSet U i) (hj : w ∈ pieceSet U j) : i = j := by
  by_contra h
  have eq := (hi.2.2 i).symm.trans (hj.2.2 i)
  exact rv_one_ne_zero (by simpa [tagValue, h] using eq)

/-- Recover a point of a summand by projecting onto its original coordinates. -/
@[expose]
def pieceBase {k n : ℕ} (U : Fin n → MuRVObject M₀ S k) (i : Fin n)
    (w : pieceSet U i) : (U i).carrier :=
  ⟨w.val ∘ baseCoord U i, w.property.1⟩

/-- Pad a point to the common arity and append its summand tag. -/
@[expose]
def pad {k n : ℕ} (U : Fin n → MuRVObject M₀ S k) (i : Fin n)
    (x : (U i).carrier) : pieceSet U i := by
  let a (j : Fin (maxArity U)) : RV0 O := if h : j.val < (U i).arity then x.val ⟨j, h⟩ else 0
  refine ⟨Fin.append a (tagValue i), ?_, ?_, ?_⟩
  · have hbase : Fin.append a (tagValue i) ∘ baseCoord U i = x.val := by
      funext j
      simp only [baseCoord, Function.comp_apply, Fin.append_left]
      exact dite_eq_left j.isLt
    rw [hbase]
    exact x.property
  · intro j hj
    simp only [Fin.append_left]
    exact dite_eq_right (Nat.not_lt.mpr hj)
  · intro j
    simp

theorem base_pad {k n : ℕ} (U : Fin n → MuRVObject M₀ S k) (i : Fin n)
    (x : (U i).carrier) : pieceBase U i (pad U i x) = x := by
  apply Subtype.ext
  funext j
  simp only [pieceBase, pad, baseCoord, Function.comp_apply, Fin.append_left]
  exact dite_eq_left j.isLt

theorem pad_base {k n : ℕ} (U : Fin n → MuRVObject M₀ S k) (i : Fin n)
    (w : pieceSet U i) : pad U i (pieceBase U i w) = w := by
  apply Subtype.ext
  refine funext (Fin.addCases (fun j => ?_) fun j => ?_)
  · by_cases hj : j.val < (U i).arity
    · simp only [pad, pieceBase, Fin.append_left, dite_eq_left hj, Function.comp_apply]
      rfl
    · simpa [pad, hj] using (w.property.2.1 j (Nat.le_of_not_gt hj)).symm
  · simpa [pad] using (w.property.2.2 j).symm

/-- Recover the summand index and original point from a point of the union. -/
@[expose]
def decode {k n : ℕ} (U : Fin n → MuRVObject M₀ S k)
    (w : (⋃ i, pieceSet U i : Set _)) : Σ i : Fin n, (U i).carrier :=
  let h := mem_iUnion.mp w.property
  ⟨h.choose, pieceBase U h.choose ⟨w.val, h.choose_spec⟩⟩

private theorem decode_eq {k n : ℕ} (U : Fin n → MuRVObject M₀ S k)
    (w : (⋃ i, pieceSet U i : Set _)) (i : Fin n) (hi : w.val ∈ pieceSet U i) :
    decode U w = ⟨i, pieceBase U i ⟨w.val, hi⟩⟩ := by
  let h := mem_iUnion.mp w.property
  have he := eq_of_pieceSet U h.choose_spec hi
  subst i
  rfl

/-- Evaluate the function belonging to a point's summand. -/
@[expose]
def eval {k n : ℕ} {U : Fin n → MuRVObject M₀ S k} {A : Type*}
    (f : ∀ i, (U i).carrier → A) (w : (⋃ i, pieceSet U i : Set _)) : A :=
  f (decode U w).1 (decode U w).2

theorem eval_eq {k n : ℕ} {U : Fin n → MuRVObject M₀ S k} {A : Type*}
    (f : ∀ i, (U i).carrier → A) (w : (⋃ i, pieceSet U i : Set _))
    (i : Fin n) (hi : w.val ∈ pieceSet U i) : eval f w = f i (pieceBase U i ⟨w.val, hi⟩) := by
  unfold eval
  rw [decode_eq U w i hi]

/-- Definable functions on the summands give a definable function on their tagged union. -/
theorem definable_eval_graph {k n m : ℕ} (U : Fin n → MuRVObject M₀ S k)
    (f : ∀ i, (U i).carrier → Fin m → RV0 O)
    (hf : ∀ i, SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) (f i))) :
    SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) (eval f)) := by
  let D (i : Fin n) : Set (Fin (maxArity U + n) ⊕ Fin m → RV0 O) :=
    {a | a ∘ Sum.inl ∈ pieceSet U i} ∩
    {a | ∃ x : (U i).carrier, x.val = a ∘ Sum.inl ∘ baseCoord U i ∧ f i x = a ∘ Sum.inr}
  have hg (i : Fin n) : isRVSet M₀ S {a : Fin (U i).arity ⊕ Fin m → RV0 O |
      ∃ x : (U i).carrier, x.val = a ∘ Sum.inl ∧ f i x = a ∘ Sum.inr} := hf i
  have hD (i) : isRVSet M₀ S (D i) :=
    isRVSet_inter (isRVSet_precomp Sum.inl (isRVSet_pieceSet U i))
      (isRVSet_precomp (Sum.map (baseCoord U i) id) (hg i))
  have h := isRVSet_iUnion hD
  unfold isRVSet at h
  convert h using 1
  ext a
  change (∃ w : (⋃ i, pieceSet U i : Set _), w.val = a .rv ∘ Sum.inl ∧
    eval f w = a .rv ∘ Sum.inr) ↔ a .rv ∈ ⋃ i, D i
  rw [mem_iUnion]
  constructor
  · rintro ⟨w, hw, he⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp w.property
    rw [eval_eq f w i hi] at he
    exact ⟨i, (show a .rv ∘ Sum.inl ∈ pieceSet U i from hw ▸ hi),
      pieceBase U i ⟨w.val, hi⟩, congrArg (· ∘ baseCoord U i) hw, he⟩
  · rintro ⟨i, hi, x, hx, he⟩
    let w : (⋃ i, pieceSet U i : Set _) := ⟨a .rv ∘ Sum.inl, mem_iUnion.mpr ⟨i, hi⟩⟩
    have hx' : x = pieceBase U i ⟨w.val, hi⟩ := Subtype.ext hx
    exact ⟨w, rfl, (eval_eq f w i hi).trans (hx' ▸ he)⟩

end tagSum

/-- The tagged disjoint union `⊎ᵢ Uᵢ` of finitely many objects of `μRV[k]`: a point of `Uᵢ`,
padded by `0` to the largest arity, followed by the tag coordinates `(0, …, 1, …, 0)` with the `1`
in place `i`. The labels and forms are those of the summands. -/
@[expose]
def tagSum {k n : ℕ} (U : Fin n → MuRVObject M₀ S k) : MuRVObject M₀ S k where
  arity := tagSum.maxArity U + n
  carrier := ⋃ i, tagSum.pieceSet U i
  definable := isRVSet_iUnion (tagSum.isRVSet_pieceSet U)
  label := tagSum.eval fun i => (U i).label
  graph := tagSum.definable_eval_graph U (fun i => (U i).label) fun i => (U i).graph
  nonzero w j := (U (tagSum.decode U w).1).nonzero (tagSum.decode U w).2 j
  finiteFibers y := by
    let lift (i : Fin n) (x : (U i).carrier) : (⋃ i, tagSum.pieceSet U i : Set _) :=
      ⟨(tagSum.pad U i x).val, mem_iUnion.mpr ⟨i, (tagSum.pad U i x).property⟩⟩
    apply (finite_iUnion fun i => ((U i).finiteFibers y).image (lift i)).subset
    intro w hw
    obtain ⟨i, hi⟩ := mem_iUnion.mp w.property
    refine mem_iUnion.mpr ⟨i, tagSum.pieceBase U i ⟨w.val, hi⟩, ?_, ?_⟩
    · exact (tagSum.eval_eq (fun i => (U i).label) w i hi).symm.trans hw
    · exact Subtype.ext
        (congrArg (fun z : tagSum.pieceSet U i => z.val) (tagSum.pad_base U i ⟨w.val, hi⟩))
  form := tagSum.eval fun i => (U i).form
  form_ne_zero w := (U (tagSum.decode U w).1).form_ne_zero (tagSum.decode U w).2
  form_graph := tagSum.definable_eval_graph U (fun i x _ => (U i).form x) fun i => (U i).form_graph

/-- The points of the `i`th summand of `⊎ᵢ Uᵢ`. -/
@[expose]
def tagSum.piece {k n : ℕ} (U : Fin n → MuRVObject M₀ S k) (i : Fin n) :
    Set (Fin (tagSum U).arity → RV0 O) := tagSum.pieceSet U i

theorem tagSum.isRVSet_piece {k n : ℕ} (U : Fin n → MuRVObject M₀ S k) (i : Fin n) :
    isRVSet M₀ S (tagSum.piece U i) := tagSum.isRVSet_pieceSet U i

theorem tagSum.piece_subset {k n : ℕ} (U : Fin n → MuRVObject M₀ S k) (i : Fin n) :
    tagSum.piece U i ⊆ (tagSum U).carrier := subset_iUnion (tagSum.pieceSet U) i

theorem tagSum.pairwise_disjoint {k n : ℕ} (U : Fin n → MuRVObject M₀ S k) :
    Pairwise fun i i' => Disjoint (tagSum.piece U i) (tagSum.piece U i') :=
  fun _ _ h => Set.disjoint_left.mpr fun _ hi hj => h (tagSum.eq_of_pieceSet U hi hj)

theorem tagSum.iUnion_piece {k n : ℕ} (U : Fin n → MuRVObject M₀ S k) :
    ⋃ i, tagSum.piece U i = (tagSum U).carrier := rfl

theorem tagSum.label_of_mem {k n : ℕ} (U : Fin n → MuRVObject M₀ S k) (i : Fin n)
    (w : (tagSum U).carrier) (h : w.val ∈ tagSum.pieceSet U i) :
    (tagSum U).label w = (U i).label (tagSum.pieceBase U i ⟨w.val, h⟩) :=
  tagSum.eval_eq (fun i => (U i).label) w i h

theorem tagSum.form_of_mem {k n : ℕ} (U : Fin n → MuRVObject M₀ S k) (i : Fin n)
    (w : (tagSum U).carrier) (h : w.val ∈ tagSum.pieceSet U i) :
    (tagSum U).form w = (U i).form (tagSum.pieceBase U i ⟨w.val, h⟩) :=
  tagSum.eval_eq (fun i => (U i).form) w i h

/-- The `i`th piece of `⊎ᵢ Uᵢ` is isomorphic to `Uᵢ`. -/
theorem tagSum.restrict_piece_isomorphic (laws : OrdinaryRVProjectionLaws M₀)
    (sat : RVCountableSaturation S) {k n : ℕ} (U : Fin n → MuRVObject M₀ S k) (i : Fin n) :
    ((tagSum U).restrict (tagSum.piece U i) (tagSum.isRVSet_piece U i)
      (tagSum.piece_subset U i)).Isomorphic (U i) := by
  let V := (tagSum U).restrict (tagSum.piece U i) (tagSum.isRVSet_piece U i)
    (tagSum.piece_subset U i)
  let F : V.carrier ≃ (U i).carrier :=
    { toFun := tagSum.pieceBase U i
      invFun := tagSum.pad U i
      left_inv := tagSum.pad_base U i
      right_inv := tagSum.base_pad U i }
  have hF : SortedDefinableOver M₀ S.carrier
      (rvGraph (X := CanonicalSort O) fun x : V.carrier => (F x).val) := by
    have h := isRVSet_inter (isRVSet_precomp (M := M₀) (S := S) Sum.inl V.definable)
      (isRVSet_iInter (S := S) fun j : Fin (U i).arity =>
        isRVSet_eq (S := S) (I := Fin V.arity ⊕ Fin (U i).arity)
          (.inr j) (.inl (tagSum.baseCoord U i j)))
    unfold isRVSet at h
    convert h using 1
    ext a
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
    constructor
    · rintro ⟨x, hx, hFx⟩
      exact ⟨hx ▸ x.property, fun j =>
        (congrFun hFx j).symm.trans (congrFun hx (tagSum.baseCoord U i j))⟩
    · rintro ⟨hx, hj⟩
      exact ⟨⟨a .rv ∘ Sum.inl, hx⟩, rfl, funext fun j => (hj j).symm⟩
  refine rvHom_of_perm laws sat V (U i) F hF 1 (fun x => ?_) (fun x => ?_)
  · exact (tagSum.label_of_mem U i ⟨x.val, tagSum.piece_subset U i x.property⟩ x.property).symm
  · rw [show ((Equiv.Perm.sign (1 : Equiv.Perm (Fin k)) : ℤ) : Residue O) = 1 by simp,
      residueRV_one]
    exact (tagSum.form_of_mem U i ⟨x.val, tagSum.piece_subset U i x.property⟩ x.property).trans
      (mul_one ((U i).form (F x))).symm

theorem tagSum_isDoublyBounded {k n : ℕ} {U : Fin n → MuRVObject M₀ S k}
    (hU : ∀ i, (U i).IsDoublyBounded) : (tagSum U).IsDoublyBounded := by
  choose γ hγ using hU
  obtain ⟨δ, hδ⟩ := (finite_range γ).bddAbove
  refine ⟨δ, fun w j => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp w.property
  change |Additive.ofMul (signedLabel O hO.out ((tagSum U).label w j)).2| ≤ δ
  rw [tagSum.label_of_mem U i w hi]
  exact (hγ i (tagSum.pieceBase U i ⟨w.val, hi⟩) j).trans (hδ (mem_range_self i))

/-! ### Definition 5.2: blowups along a locus, and their length -/

/-- **Definition 5.2**: the data of a blowup of `V`: finitely many pairwise disjoint definable
loci `Cᵢ ⊆ V`, morphisms `Fᵢ : Uᵢ → Cᵢ` of `μRV[k]` onto the subobjects `Cᵢ`, and elementary
blowups `Uᵢ♭` of the `Uᵢ`. -/
structure BlowupData {d : ℕ} (V : MuRVObject M₀ S (d + 1)) where
  /-- The number of loci. -/
  n : ℕ
  locus : Fin n → Set (Fin V.arity → RV0 O)
  definable : ∀ i, isRVSet M₀ S (locus i)
  subset : ∀ i, locus i ⊆ V.carrier
  disjoint : Pairwise fun i i' => Disjoint (locus i) (locus i')
  source : Fin n → MuRVObject M₀ S (d + 1)
  hom : ∀ i, (source i).Hom (V.restrict (locus i) (definable i) (subset i))
  coord : Fin n → Fin (d + 1)
  finiteDelete : ∀ i, FiniteDelete (source i) (coord i)
  aperture : ∀ i, Aperture (source i)

/-- The locus `C = ⋃ᵢ Cᵢ` of a blowup. -/
@[expose]
def BlowupData.locusUnion {d : ℕ} {V : MuRVObject M₀ S (d + 1)} (D : BlowupData V) :
    Set (Fin V.arity → RV0 O) :=
  ⋃ i, D.locus i

theorem BlowupData.isRVSet_compl {d : ℕ} {V : MuRVObject M₀ S (d + 1)} (D : BlowupData V) :
    isRVSet M₀ S (V.carrier \ D.locusUnion) :=
  isRVSet_inter V.definable (Section3.isRVSet_compl (isRVSet_iUnion D.definable))

/-- **Definition 5.2**: the blowup `V♭_F = (V ∖ C) ⊎ ⊎ᵢ Uᵢ♭` of `V` via `F`. The first summand is
`V ∖ C`, the summand `i + 1` is `Uᵢ♭`. -/
@[expose]
def BlowupData.result {d : ℕ} {V : MuRVObject M₀ S (d + 1)} (D : BlowupData V) :
    MuRVObject M₀ S (d + 1) :=
  tagSum (Fin.cons (V.restrict (V.carrier \ D.locusUnion) D.isRVSet_compl sdiff_subset)
    fun i => elementaryBlowup (D.source i) (D.coord i) (D.finiteDelete i) (D.aperture i))

/-- The blowups of `μRV[k]` have aperture `(∞, 0)` (the remark after Definition 5.2). -/
@[expose]
def BlowupData.IsOrdinary {d : ℕ} {V : MuRVObject M₀ S (d + 1)} (D : BlowupData V) : Prop :=
  ∀ i x, (D.aperture i).point x = 0

/-- The blowups of `μRV^db[k]` are annular, with doubly bounded sources. -/
@[expose]
def BlowupData.IsAnnular {d : ℕ} {V : MuRVObject M₀ S (d + 1)} (D : BlowupData V) : Prop :=
  ∀ i, (D.aperture i).IsAnnular ∧ (D.source i).IsDoublyBounded

/-- One blowup in `μRV[k]`: `W` is a blowup of `V` (Definition 5.2, aperture `(∞, 0)`). There are
no blowups in degree `0`. -/
@[expose]
def BlowupStep : ∀ {k : ℕ}, MuRVObject M₀ S k → MuRVObject M₀ S k → Prop
  | 0, _, _ => False
  | _ + 1, V, W => ∃ D : BlowupData V, D.IsOrdinary ∧ W = D.result

/-- One blowup in `μRV^db[k]` (Definition 5.2, annular). -/
@[expose]
def DbBlowupStep : ∀ {k : ℕ}, {V : MuRVObject M₀ S k // V.IsDoublyBounded} →
    {V : MuRVObject M₀ S k // V.IsDoublyBounded} → Prop
  | 0, _, _ => False
  | _ + 1, V, W => ∃ D : BlowupData V.1, D.IsAnnular ∧ W.1 = D.result

/-- In `μRV[k]`, `W` is a blowup of `V` of length `n` (Definition 5.2) if exactly `n` successive
blowup steps lead from `V` to `W`, each starting at the result of the preceding step. Length zero
means `V = W`. -/
abbrev IsBlowupOfLength {k : ℕ} (n : ℕ) (V W : MuRVObject M₀ S k) : Prop :=
  BlowupSteps BlowupStep n V W

/-- A blowup of length `n` in `μRV^db[k]`. -/
abbrev IsDbBlowupOfLength {k : ℕ} (n : ℕ) (V W : {V : MuRVObject M₀ S k // V.IsDoublyBounded}) :
    Prop :=
  BlowupSteps DbBlowupStep n V W

/-! ### Definition 5.8 -/

/-- **Definition 5.8**: `(U, V) ∈ μI_sp[k]`: there are isomorphic blowups `U♭`, `V♭`. -/
@[expose]
def Isp {k : ℕ} (U V : MuRVObject M₀ S k) : Prop :=
  ∃ (U' V' : MuRVObject M₀ S k) (m n : ℕ), IsBlowupOfLength m U U' ∧ IsBlowupOfLength n V V' ∧
    U'.Isomorphic V'

/-- **Definition 5.8**: `(U, V) ∈ μD_sp[k]`, the relation of `μRV^db[k]` itself: there are isomorphic
annular blowups `U♭`, `V♭` of the doubly bounded objects. It is defined intrinsically by annular blowups;
`remark_5_10` shows that it is contained in the restriction of `μI_sp` to doubly bounded objects
(written `μI_sp^db` in Remark 5.10). -/
@[expose]
def IspDb {k : ℕ} (U V : {V : MuRVObject M₀ S k // V.IsDoublyBounded}) : Prop :=
  ∃ (U' V' : {V : MuRVObject M₀ S k // V.IsDoublyBounded}) (m n : ℕ),
    IsDbBlowupOfLength m U U' ∧ IsDbBlowupOfLength n V V' ∧ U'.1.Isomorphic V'.1

end IntegrationTCVF.Section5
