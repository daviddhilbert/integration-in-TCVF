module

public import TCVFSection5.BlowupElementary
public import TCVFSection5.BlowupOrdinary
public import TCVFSection5.BlowupDoublyBounded
import all TCVFSection5.BlowupElementary
import all TCVFSection5.BlowupOrdinary
import all TCVFSection5.BlowupDoublyBounded

/-!
# The congruences `μI_sp` and `μD_sp`

Lemma 5.9 gives additive and graded semiring congruences on measured RV
classes. Remark 5.10 compares the annular and ordinary congruences under
the inclusion of doubly bounded objects.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5
  IntegrationTCVF.Section2 IntegrationTCVF.Section3 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O} {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

/-- After Definition 5.8: `μI_sp[k]` as a relation on `K₊ μRV[k]`. -/
@[expose]
def IspLevel (k : ℕ) (a b : (muRV M₀ S).LevelPlus k) : Prop :=
  ∃ U V : MuRVObject M₀ S k, (muRV M₀ S).lpcls U = a ∧ (muRV M₀ S).lpcls V = b ∧ Isp U V

/-- After Definition 5.8: `μD_sp[k]` as a relation on `K₊ μRV^db[k]`. -/
@[expose]
def IspDbLevel (k : ℕ) (a b : (muRVdb M₀ S).LevelPlus k) : Prop :=
  ∃ U V : (muRVdb M₀ S).Obj k, (muRVdb M₀ S).lpcls U = a ∧ (muRVdb M₀ S).lpcls V = b ∧ IspDb U V

private theorem level_class_surjective {C : GradedScissors.{u}} {k : ℕ}
    (D : SumData C k) (h₀ : C.IsEmpty D.empty)
    (hadd : ∀ U V, C.lpcls (D.sum U V) = C.lpcls U + C.lpcls V) :
    Function.Surjective (C.lpcls (k := k)) := by
  intro x
  obtain ⟨m, rfl⟩ := Quotient.exists_rep x
  induction m using Multiset.induction_on with
  | empty => exact ⟨D.empty, GradedScissors.lpcls_eq_zero h₀⟩
  | cons U m ih =>
    obtain ⟨V, hV⟩ := ih
    exact ⟨D.sum U V, (hadd U V).trans (by rw [hV]; rfl)⟩

private theorem lpcls_sumObj (I : RVAlgebraInputs S) {k : ℕ} (U V : MuRVObject M₀ S k) :
    (muRV M₀ S).lpcls (sumObj U V) = (muRV M₀ S).lpcls U + (muRV M₀ S).lpcls V := by
  simpa [sumObj, Fin.sum_univ_two] using lpcls_tagSum I ![U, V]

private theorem lpcls_dbSumObj (I : RVAlgebraInputs S) {k : ℕ} (U V : (muRVdb M₀ S).Obj k) :
    (muRVdb M₀ S).lpcls ((muRVdbSumData I k).sum U V) =
      (muRVdb M₀ S).lpcls U + (muRVdb M₀ S).lpcls V := by
  have hvec : (fun i => (![U, V] i).1) = ![U.1, V.1] := by
    funext i
    fin_cases i <;> rfl
  let F : Fin 2 → (muRVdb M₀ S).Obj k := ![U, V]
  let Z : (muRVdb M₀ S).Obj k := ⟨tagSum (fun i => (F i).1), tagSum_isDoublyBounded (fun i => (F i).2)⟩
  have he : (muRVdbSumData I k).sum U V = Z := Subtype.ext (congrArg tagSum hvec.symm)
  exact (congrArg ((muRVdb M₀ S).lpcls (k := k)) he).trans
    ((lpcls_tagSum_db I F).trans (Fin.sum_univ_two _))

private theorem rvClass_surjective (I : RVAlgebraInputs S) (k : ℕ) :
    Function.Surjective ((muRV M₀ S).lpcls (k := k)) :=
  level_class_surjective (muRVSumData I k) (emptyObj_carrier k) (lpcls_sumObj I)

private theorem dbClass_surjective (I : RVAlgebraInputs S) (k : ℕ) :
    Function.Surjective ((muRVdb M₀ S).lpcls (k := k)) :=
  level_class_surjective (muRVdbSumData I k) (emptyObj_carrier k) (lpcls_dbSumObj I)

private abbrev rvClassStep (k : ℕ) :=
  classBlowupStep ((muRV M₀ S).lpcls (k := k)) BlowupStep

private abbrev dbClassStep (k : ℕ) :=
  classBlowupStep ((muRVdb M₀ S).lpcls (k := k)) DbBlowupStep

private theorem rvClassStep_add (I : RVAlgebraInputs S) {k : ℕ}
    {a b : (muRV M₀ S).LevelPlus k} (w : (muRV M₀ S).LevelPlus k)
    (h : rvClassStep k a b) : rvClassStep k (a + w) (b + w) := by
  obtain ⟨U, V, rfl, rfl, ht⟩ := h
  obtain ⟨W, rfl⟩ := rvClass_surjective I k w
  cases k with
  | zero => exact ht.elim
  | succ d =>
    obtain ⟨D, hD, rfl⟩ := ht
    let R := sumObj D.remaining W
    let F : Fin (D.n + 1) → MuRVObject M₀ S (d + 1) := Fin.cons R D.source
    let D' := BlowupData.ofFamily I R D.source D.coord D.finiteDelete D.aperture
    have hR := GradedScissors.lpcls_eq_of_iso (C := muRV M₀ S)
      (BlowupData.remaining_ofFamily I R D.source D.coord D.finiteDelete D.aperture)
    have hsum : (muRV M₀ S).lpcls R = (muRV M₀ S).lpcls D.remaining + (muRV M₀ S).lpcls W :=
      lpcls_sumObj I D.remaining W
    refine ⟨tagSum F, D'.result, ?_, ?_, ⟨D', hD, rfl⟩⟩
    · rw [lpcls_tagSum I F, Fin.sum_univ_succ, D.source_lpcls I]
      change (muRV M₀ S).lpcls R + ∑ i, (muRV M₀ S).lpcls (D.source i) = _
      rw [hsum]
      ac_rfl
    · rw [D'.result_lpcls I, hR, D.result_lpcls I]
      change (muRV M₀ S).lpcls R + ∑ i, (muRV M₀ S).lpcls (D.changed i) = _
      rw [hsum]
      ac_rfl

private theorem dbClassStep_add (I : RVAlgebraInputs S) {k : ℕ}
    {a b : (muRVdb M₀ S).LevelPlus k} (w : (muRVdb M₀ S).LevelPlus k)
    (h : dbClassStep k a b) : dbClassStep k (a + w) (b + w) := by
  obtain ⟨U, V, rfl, rfl, ht⟩ := h
  obtain ⟨W, rfl⟩ := dbClass_surjective I k w
  cases k with
  | zero => exact ht.elim
  | succ d =>
    obtain ⟨D, hD, hV⟩ := ht
    let R := (muRVdbSumData I (d + 1)).sum (D.remainingDb (U := U)) W
    let F : Fin (D.n + 1) → (muRVdb M₀ S).Obj (d + 1) := Fin.cons R (D.sourcesDb (U := U) hD)
    have hF : (fun i => (F i).1) = Fin.cons R.1 D.source := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    have hU' : (tagSum (Fin.cons R.1 D.source)).IsDoublyBounded :=
      hF ▸ tagSum_isDoublyBounded (fun i => (F i).2)
    let U' : (muRVdb M₀ S).Obj (d + 1) := ⟨tagSum (Fin.cons R.1 D.source), hU'⟩
    let D' : BlowupData U'.1 := BlowupData.ofFamily I R.1 D.source D.coord D.finiteDelete D.aperture
    have hDb : D.result.IsDoublyBounded := hV ▸ V.2
    have hDb' : D'.result.IsDoublyBounded := by
      apply tagSum_isDoublyBounded
      exact Fin.cases (D'.remainingDb (U := U')).2 (fun i => (D.changedDb (U := U) hDb i).2)
    let V' : (muRVdb M₀ S).Obj (d + 1) := ⟨D'.result, hDb'⟩
    have hR : (muRVdb M₀ S).lpcls (D'.remainingDb (U := U')) = (muRVdb M₀ S).lpcls R :=
      GradedScissors.lpcls_eq_of_iso (C := muRVdb M₀ S)
        (BlowupData.remaining_ofFamily I R.1 D.source D.coord D.finiteDelete D.aperture)
    refine ⟨U', V', ?_, ?_, ⟨D', hD, rfl⟩⟩
    · have he : U' = ⟨tagSum (fun i => (F i).1), tagSum_isDoublyBounded (fun i => (F i).2)⟩ :=
        Subtype.ext (congrArg tagSum hF).symm
      rw [he, lpcls_tagSum_db I F, Fin.sum_univ_succ, D.source_lpcls_db I hD]
      change (muRVdb M₀ S).lpcls R + ∑ i, (muRVdb M₀ S).lpcls (D.sourcesDb (U := U) hD i) = _
      rw [lpcls_dbSumObj]
      ac_rfl
    · rw [D'.result_lpcls_db I (V := V') rfl, hR, D.result_lpcls_db I hV]
      change (muRVdb M₀ S).lpcls R + ∑ i, (muRVdb M₀ S).lpcls (D.changedDb (U := U) hDb i) = _
      rw [lpcls_dbSumObj]
      ac_rfl

private def commonBlowupAddCon {A : Type*} [AddCommMonoid A] (step : A → A → Prop)
    (diamond : ∀ {a b c}, step a b → step a c → ∃ d, step b d ∧ step c d)
    (addStable : ∀ w {a b}, step a b → step (a + w) (b + w)) : AddCon A where
  r := CommonBlowup step
  iseqv := commonBlowup_equivalence step diamond
  add' := by
    intro a b c d h g
    apply (commonBlowup_equivalence step diamond).trans
      (commonBlowup_map step (· + c) (fun _ _ => addStable c) h)
    rw [add_comm b c, add_comm b d]
    exact commonBlowup_map step (· + b) (fun _ _ => addStable b) g

private theorem commonBlowup_iff_level {X A : Type*} {cls : X → A} {step : A → A → Prop}
    {r : X → X → Prop} (surj : Function.Surjective cls)
    (h : ∀ x y, r x y ↔ CommonBlowup step (cls x) (cls y)) (a b : A) :
    CommonBlowup step a b ↔ ∃ x y, cls x = a ∧ cls y = b ∧ r x y := by
  constructor
  · obtain ⟨x, rfl⟩ := surj a
    obtain ⟨y, rfl⟩ := surj b
    exact fun hxy => ⟨x, y, rfl, rfl, (h x y).mpr hxy⟩
  · rintro ⟨x, y, rfl, rfl, hxy⟩
    exact (h x y).mp hxy

/-- **Lemma 5.9**: `μI_sp[k]` is a semigroup congruence relation on `K₊ μRV[k]`. -/
theorem lemma_5_9 (I : RVAlgebraInputs S) (k : ℕ) : ∃ c : AddCon ((muRV M₀ S).LevelPlus k),
    ∀ a b, c a b ↔ IspLevel k a b :=
  ⟨commonBlowupAddCon (rvClassStep k) (classBlowupStep_diamond (rvStep_diamond I))
    (fun w {_ _} h => rvClassStep_add I w h),
    commonBlowup_iff_level (rvClass_surjective I k) (isp_iff_common I)⟩

/-- **Lemma 5.9**: `μD_sp[k]` is a semigroup congruence relation on `K₊ μRV^db[k]`. -/
theorem lemma_5_9_db (I : RVAlgebraInputs S) (k : ℕ) : ∃ c : AddCon ((muRVdb M₀ S).LevelPlus k),
    ∀ a b, c a b ↔ IspDbLevel k a b :=
  ⟨commonBlowupAddCon (dbClassStep k) (classBlowupStep_diamond (dbStep_diamond I))
    (fun w {_ _} h => dbClassStep_add I w h),
    commonBlowup_iff_level (dbClass_surjective I k) (ispDb_iff_common I)⟩

private def Aperture.prodLeft {l k : ℕ} (W : MuRVObject M₀ S l) {U : MuRVObject M₀ S k}
    (t : Aperture U) : Aperture (W.prod U) where
  point x := t.point (RVObject.productRight W.toRVObject U.toRVObject x)
  nonneg x := t.nonneg _
  graph := by
    let p : Fin U.arity ⊕ Fin 1 → Fin (W.prod U).arity ⊕ Fin 1 :=
      Sum.map (finSumFinEquiv ∘ Sum.inr) id
    have h := isRVSet_inter (isRVSet_precomp (M := M₀) (S := S) Sum.inl (W.prod U).definable)
      (isRVSet_precomp p (show isRVSet M₀ S {w : Fin U.arity ⊕ Fin 1 → RV0 O |
        ∃ x : U.carrier, x.val = w ∘ Sum.inl ∧ (fun _ : Fin 1 => t.point x) = w ∘ Sum.inr}
        from t.graph))
    unfold isRVSet at h
    convert h using 1
    ext a
    change (∃ x : (W.prod U).carrier, x.val = a .rv ∘ Sum.inl ∧
        (fun _ : Fin 1 => t.point (RVObject.productRight W.toRVObject U.toRVObject x)) = a .rv ∘ Sum.inr) ↔
      a .rv ∘ Sum.inl ∈ (W.prod U).carrier ∧
        ∃ y : U.carrier, y.val = a .rv ∘ Sum.inl ∘ finSumFinEquiv ∘ Sum.inr ∧
          (fun _ : Fin 1 => t.point y) = a .rv ∘ Sum.inr
    constructor
    · rintro ⟨x, hx, ht⟩
      refine ⟨hx ▸ x.property, RVObject.productRight W.toRVObject U.toRVObject x, ?_, ht⟩
      exact congrArg (· ∘ finSumFinEquiv ∘ Sum.inr) hx
    · rintro ⟨ha, y, hy, ht⟩
      let x : (W.prod U).carrier := ⟨_, ha⟩
      have he : y = RVObject.productRight W.toRVObject U.toRVObject x := Subtype.ext hy
      exact ⟨x, rfl, he ▸ ht⟩

private theorem delete_prod_coord {l d : ℕ} {α : Type*} (a : Fin l → α) (b : Fin (d + 1) → α)
    (j : Fin (d + 1)) :
    combine a b ∘ (Fin.natAdd l j).succAbove = combine a (b ∘ j.succAbove) := by
  funext i
  refine Fin.addCases (fun q => ?_) (fun q => ?_) i
  · have hlt : (Fin.castAdd d q).castSucc < Fin.natAdd l j := by
      change q.val < l + j.val
      omega
    rw [Function.comp_apply, Fin.succAbove_of_castSucc_lt _ _ hlt]
    have he : (Fin.castAdd d q).castSucc = Fin.castAdd (d + 1) q := by ext; rfl
    rw [he, combine_castAdd, combine_castAdd]
  · have he : (Fin.natAdd l j).succAbove (Fin.natAdd l q) = Fin.natAdd l (j.succAbove q) := by
      by_cases h : q.castSucc < j
      · have h' : (Fin.natAdd l q).castSucc < Fin.natAdd l j := by
          change l + q.val < l + j.val
          exact Nat.add_lt_add_left h l
        rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.succAbove_of_castSucc_lt _ _ h']
        ext
        rfl
      · have h' : Fin.natAdd l j ≤ (Fin.natAdd l q).castSucc := by
          change l + j.val ≤ l + q.val
          exact Nat.add_le_add_left (Nat.le_of_not_gt h) l
        rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h), Fin.succAbove_of_le_castSucc _ _ h']
        ext
        simp [Nat.add_assoc]
    rw [Function.comp_apply, he, combine_natAdd, combine_natAdd]
    rfl

private theorem finiteDelete_prodLeft {l d : ℕ} (W : MuRVObject M₀ S l)
    {U : MuRVObject M₀ S (d + 1)} {j : Fin (d + 1)} (h : FiniteDelete U j) :
    FiniteDelete (d := l + d) (W.prod U) (Fin.natAdd l j) := by
  intro y
  apply ((h (y ∘ Fin.natAdd l)).image (combine (y ∘ Fin.castAdd d))).subset
  rintro _ ⟨⟨x, rfl⟩, hx⟩
  let a := W.label (RVObject.productLeft W.toRVObject U.toRVObject x)
  let b := U.label (RVObject.productRight W.toRVObject U.toRVObject x)
  change combine a b ∘ (Fin.natAdd l j).succAbove = y at hx
  rw [delete_prod_coord] at hx
  have ha : a = y ∘ Fin.castAdd d := funext fun i =>
    (combine_castAdd a (b ∘ j.succAbove) i).symm.trans (congrFun hx (Fin.castAdd d i))
  have hb : b ∘ j.succAbove = y ∘ Fin.natAdd l := funext fun i =>
    (combine_natAdd a (b ∘ j.succAbove) i).symm.trans (congrFun hx (Fin.natAdd l i))
  exact ⟨b, ⟨mem_range_self _, hb⟩, congrArg (fun c => combine c b) ha.symm⟩

private theorem update_prod_coord {l d : ℕ} {α : Type*} (a : Fin l → α)
    (b : Fin (d + 1) → α) (j : Fin (d + 1)) (t : α) :
    Function.update (combine a b) (Fin.natAdd l j) t = combine a (Function.update b j t) := by
  funext i
  refine Fin.addCases (fun q => ?_) (fun q => ?_) i
  · have hne : Fin.castAdd (d + 1) q ≠ Fin.natAdd l j := by
      intro h
      have := congrArg Fin.val h
      simp only [Fin.val_castAdd, Fin.val_natAdd] at this
      omega
    simp [Function.update_of_ne hne, combine_castAdd]
  · by_cases h : q = j
    · subst q
      simp [combine_natAdd]
    · have hn : Fin.natAdd l q ≠ Fin.natAdd l j := by
        intro he
        apply h
        apply Fin.ext
        have hv := congrArg Fin.val he
        simpa only [Fin.val_natAdd, Nat.add_left_cancel_iff] using hv
      simp [Function.update_of_ne h, Function.update_of_ne hn, combine_natAdd]

private theorem elementary_product_recoding {l d : ℕ} (W : MuRVObject M₀ S l)
    {U : MuRVObject M₀ S (d + 1)} {j : Fin (d + 1)} (hj : FiniteDelete U j) (t : Aperture U) :
    let X := elementaryBlowup (d := l + d) (W.prod U) (Fin.natAdd l j)
      (finiteDelete_prodLeft W hj) (t.prodLeft W)
    let Y := W.prod (elementaryBlowup U j hj t)
    ∃ e : X.carrier ≃ Y.carrier, SortedDefinableOver M₀ S.carrier
      (rvGraph (X := CanonicalSort O) fun x => (e x).val) ∧
        (∀ x, Y.label (e x) = X.label x) ∧ (∀ x, Y.form (e x) = X.form x) := by
  let a := W.arity
  let b := U.arity
  let X := elementaryBlowup (d := l + d) (W.prod U) (Fin.natAdd l j)
    (finiteDelete_prodLeft W hj) (t.prodLeft W)
  let B := elementaryBlowup U j hj t
  let Y := W.prod B
  let left (q : Fin (a + b) → RV0 O) := q ∘ Fin.castAdd b
  let right (q : Fin (a + b) → RV0 O) := q ∘ Fin.natAdd a
  let base (w : Fin (a + b + 2) → RV0 O) := w ∘ Fin.castAdd 2
  let tail (w : Fin (a + b + 2) → RV0 O) : Fin (b + 2) → RV0 O := w ∘ Fin.natAdd a
  have hleft (w : Fin (a + b + 2) → RV0 O) :
      left (base w) = w ∘ Fin.castAdd (b + 2) := rfl
  have hright (w : Fin (a + b + 2) → RV0 O) :
      right (base w) = tail w ∘ Fin.castAdd 2 := rfl
  have htail (w : Fin (a + b + 2) → RV0 O) (i : Fin 2) :
      tail w (Fin.natAdd b i) = w (Fin.natAdd (a + b) i) := by
    apply congrArg w
    ext
    simp [Nat.add_assoc]
  have hmult (w : Fin (a + b + 2) → RV0 O) (p : RV0 O) :
      (tail w (Fin.natAdd b 0), tail w (Fin.natAdd b 1)) ∈ multiplierSet O p ↔
        (w (Fin.natAdd (a + b) 0), w (Fin.natAdd (a + b) 1)) ∈ multiplierSet O p := by
    rw [htail w 0, htail w 1]
  have heq : X.carrier = Y.carrier := by
    ext w
    change (∃ x : (W.prod U).carrier, x.val = base w ∧
      (w (Fin.natAdd (a + b) 0), w (Fin.natAdd (a + b) 1)) ∈
        multiplierSet O (t.point (RVObject.productRight W.toRVObject U.toRVObject x))) ↔
      (w ∘ Fin.castAdd (b + 2)) ∈ W.carrier ∧
        ∃ y : U.carrier, y.val = tail w ∘ Fin.castAdd 2 ∧
          (tail w (Fin.natAdd b 0), tail w (Fin.natAdd b 1)) ∈ multiplierSet O (t.point y)
    constructor
    · rintro ⟨x, hx, hm⟩
      have hxL : left x.val = w ∘ Fin.castAdd (b + 2) :=
        (congrArg left hx).trans (hleft w)
      have hxR : right x.val = tail w ∘ Fin.castAdd 2 := (congrArg right hx).trans (hright w)
      refine ⟨hxL ▸ x.property.1, RVObject.productRight W.toRVObject U.toRVObject x, hxR, ?_⟩
      exact (hmult w _).mpr hm
    · rintro ⟨hW, y, hy, hm⟩
      have hRy : right (base w) = y.val := (hright w).trans hy.symm
      have hRmem : right (base w) ∈ U.carrier := hRy.symm ▸ y.property
      have hB : base w ∈ (W.prod U).carrier :=
        ⟨(hleft w).symm ▸ hW, hRmem⟩
      let x : (W.prod U).carrier := ⟨base w, hB⟩
      have hxy : RVObject.productRight W.toRVObject U.toRVObject x = y := Subtype.ext hRy
      refine ⟨x, rfl, ?_⟩
      exact hxy.symm ▸ (hmult w _).mp hm
  let e : X.carrier ≃ Y.carrier :=
    { toFun := fun x => ⟨x.val, heq ▸ x.property⟩
      invFun := fun y => ⟨y.val, heq.symm ▸ y.property⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }
  have baseLeft (x : X.carrier) :
      RVObject.productLeft W.toRVObject U.toRVObject (blowupBase (W.prod U) (t.prodLeft W) x) =
        RVObject.productLeft W.toRVObject B.toRVObject (e x) :=
    Subtype.ext ((congrArg left (blowupBase_val _ _ x)).trans (hleft x.val))
  have baseRight (x : X.carrier) :
      RVObject.productRight W.toRVObject U.toRVObject (blowupBase (W.prod U) (t.prodLeft W) x) =
        blowupBase U t (RVObject.productRight W.toRVObject B.toRVObject (e x)) :=
    Subtype.ext ((congrArg right (blowupBase_val _ _ x)).trans ((hright x.val).trans
      (blowupBase_val U t (RVObject.productRight W.toRVObject B.toRVObject (e x))).symm))
  refine ⟨e, definable_identity_label M₀ S X.definable, ?_, ?_⟩
  · intro x
    let w := blowupBase (W.prod U) (t.prodLeft W) x
    let v := RVObject.productRight W.toRVObject B.toRVObject (e x)
    let ω := W.label (RVObject.productLeft W.toRVObject U.toRVObject w)
    let u := U.label (RVObject.productRight W.toRVObject U.toRVObject w)
    change combine (W.label (RVObject.productLeft W.toRVObject B.toRVObject (e x)))
      (Function.update (U.label (blowupBase U t v)) j
        (v.val (Fin.natAdd b 0) * U.label (blowupBase U t v) j)) =
      Function.update (combine ω u) (Fin.natAdd l j)
        (x.val (Fin.natAdd (a+b) 0) * combine ω u (Fin.natAdd l j))
    rw [← baseLeft x, ← baseRight x, combine_natAdd, update_prod_coord]
    exact congrArg (fun s => combine ω (Function.update u j (s * u j))) (htail x.val 0)
  · intro x
    change W.form (RVObject.productLeft W.toRVObject B.toRVObject (e x)) *
      U.form (blowupBase U t (RVObject.productRight W.toRVObject B.toRVObject (e x))) =
      W.form (RVObject.productLeft W.toRVObject U.toRVObject (blowupBase (W.prod U) (t.prodLeft W) x)) *
        U.form (RVObject.productRight W.toRVObject U.toRVObject (blowupBase (W.prod U) (t.prodLeft W) x))
    rw [baseLeft x, baseRight x]

private theorem elementary_product_iso (I : RVAlgebraInputs S) {l d : ℕ}
    (W : MuRVObject M₀ S l) {U : MuRVObject M₀ S (d + 1)} {j : Fin (d + 1)}
    (hj : FiniteDelete U j) (t : Aperture U) :
    (elementaryBlowup (d := l + d) (W.prod U) (Fin.natAdd l j)
      (finiteDelete_prodLeft W hj) (t.prodLeft W)).Isomorphic
      (W.prod (elementaryBlowup U j hj t)) := by
  obtain ⟨e, he, hlabel, hform⟩ := elementary_product_recoding W hj t
  exact rvHom_of_perm I.laws I.sat _ _ e he 1 hlabel (fun x => by
    rw [hform x, residueRV_sign_one]
    exact (mul_one (_ : RV0 O)).symm)

private theorem elementary_product_db {l d : ℕ}
    (W : MuRVObject M₀ S l) {U : MuRVObject M₀ S (d + 1)} {j : Fin (d + 1)}
    (hj : FiniteDelete U j) (t : Aperture U)
    (h : (W.prod (elementaryBlowup U j hj t)).IsDoublyBounded) :
    (elementaryBlowup (d := l + d) (W.prod U) (Fin.natAdd l j)
      (finiteDelete_prodLeft W hj) (t.prodLeft W)).IsDoublyBounded := by
  obtain ⟨e, -, hlabel, -⟩ := elementary_product_recoding W hj t
  obtain ⟨δ, hδ⟩ := h
  exact ⟨δ, fun x i => by
    have h := hδ (e x) i
    change |Additive.ofMul (signedLabel O hO.out
      ((W.prod (elementaryBlowup U j hj t)).label (e x) i)).2| ≤ δ at h
    rw [hlabel x] at h
    exact h⟩

private theorem rv_lmul_lpcls (I : RVAlgebraInputs S) {k l : ℕ} (W : MuRVObject M₀ S l)
    (U : MuRVObject M₀ S k) :
    (muRVPlusProducts I.laws I.sat).lmulLevel W k ((muRV M₀ S).lpcls U) =
      (muRV M₀ S).lpcls (W.prod U) :=
  GradedScissors.LevelPlus.lift_lpcls (C := muRV M₀ S) _ _ _ _ U

private theorem db_lmul_lpcls (I : RVAlgebraInputs S) {k l : ℕ} (W : (muRVdb M₀ S).Obj l)
    (U : (muRVdb M₀ S).Obj k) :
    (muRVdbPlusProducts I.laws I.sat).lmulLevel W k ((muRVdb M₀ S).lpcls U) =
      (muRVdb M₀ S).lpcls ((muRVdbPlusProducts I.laws I.sat).prod W U) :=
  GradedScissors.LevelPlus.lift_lpcls (C := muRVdb M₀ S) _ _ _ _ U

private theorem rvClassStep_mul (I : RVAlgebraInputs S) {k l : ℕ}
    {a b : (muRV M₀ S).LevelPlus k} (W : MuRVObject M₀ S l) (h : rvClassStep k a b) :
    rvClassStep (l + k) ((muRVPlusProducts I.laws I.sat).lmulLevel W k a)
      ((muRVPlusProducts I.laws I.sat).lmulLevel W k b) := by
  obtain ⟨U, V, rfl, rfl, ht⟩ := h
  cases k with
  | zero => exact ht.elim
  | succ d =>
    obtain ⟨D, hD, rfl⟩ := ht
    let R := W.prod D.remaining
    let A (i : Fin D.n) := W.prod (D.source i)
    let F : Fin (D.n + 1) → MuRVObject M₀ S (l + d + 1) := Fin.cons R A
    let J (i : Fin D.n) := Fin.natAdd l (D.coord i)
    let H (i : Fin D.n) := finiteDelete_prodLeft W (D.finiteDelete i)
    let T (i : Fin D.n) := (D.aperture i).prodLeft W
    let D' : BlowupData (tagSum F) := BlowupData.ofFamily I (d := l + d) R A J H T
    have hR := GradedScissors.lpcls_eq_of_iso (C := muRV M₀ S)
      (BlowupData.remaining_ofFamily I R A J H T)
    have hchanged (i : Fin D.n) :
        (muRV M₀ S).lpcls (D'.changed i) = (muRV M₀ S).lpcls (W.prod (D.changed i)) :=
      GradedScissors.lpcls_eq_of_iso (C := muRV M₀ S) (elementary_product_iso I W (D.finiteDelete i) _)
    have hD' : D'.IsOrdinary := fun i x => hD i _
    refine ⟨tagSum F, D'.result, ?_, ?_, ⟨D', hD', rfl⟩⟩
    · rw [D.source_lpcls I, map_add, map_sum, rv_lmul_lpcls I, lpcls_tagSum I F, Fin.sum_univ_succ]
      exact congrArg ((muRV M₀ S).lpcls R + ·) (Finset.sum_congr rfl fun i _ => (rv_lmul_lpcls I W _).symm)
    · rw [D.result_lpcls I, map_add, map_sum, rv_lmul_lpcls I, D'.result_lpcls I, hR]
      exact congrArg ((muRV M₀ S).lpcls R + ·)
        (Finset.sum_congr rfl fun i _ => (hchanged i).trans (rv_lmul_lpcls I W _).symm)

private theorem dbClassStep_mul (I : RVAlgebraInputs S) {k l : ℕ}
    {a b : (muRVdb M₀ S).LevelPlus k} (W : (muRVdb M₀ S).Obj l) (h : dbClassStep k a b) :
    dbClassStep (l + k) ((muRVdbPlusProducts I.laws I.sat).lmulLevel W k a)
      ((muRVdbPlusProducts I.laws I.sat).lmulLevel W k b) := by
  obtain ⟨U, V, rfl, rfl, ht⟩ := h
  cases k with
  | zero => exact ht.elim
  | succ d =>
    obtain ⟨D, hD, hV⟩ := ht
    let P := muRVdbPlusProducts I.laws I.sat
    have hDb : D.result.IsDoublyBounded := hV ▸ V.2
    let R := P.prod W (D.remainingDb (U := U))
    let A (i : Fin D.n) := P.prod W (D.sourcesDb (U := U) hD i)
    let F : Fin (D.n + 1) → (muRVdb M₀ S).Obj (l + d + 1) := Fin.cons R A
    let J (i : Fin D.n) := Fin.natAdd l (D.coord i)
    let H (i : Fin D.n) := finiteDelete_prodLeft W.1 (D.finiteDelete i)
    let T (i : Fin D.n) := (D.aperture i).prodLeft W.1
    have hF : (fun i => (F i).1) = Fin.cons R.1 (fun i => (A i).1) := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    have hU' : (tagSum (Fin.cons R.1 fun i => (A i).1)).IsDoublyBounded :=
      hF ▸ tagSum_isDoublyBounded (fun i => (F i).2)
    let U' : (muRVdb M₀ S).Obj (l + d + 1) :=
      ⟨tagSum (Fin.cons R.1 fun i => (A i).1), hU'⟩
    let D' : BlowupData U'.1 := BlowupData.ofFamily I (d := l + d) R.1 (fun i => (A i).1) J H T
    have hD' : D'.IsAnnular := fun i => ⟨fun x => (hD i).1 _, (A i).2⟩
    have hDb' : D'.result.IsDoublyBounded := by
      apply tagSum_isDoublyBounded
      exact Fin.cases (D'.remainingDb (U := U')).2 (fun i =>
        elementary_product_db W.1 (D.finiteDelete i) (D.aperture i)
          (P.prod W (D.changedDb (U := U) hDb i)).2)
    let V' : (muRVdb M₀ S).Obj (l + d + 1) := ⟨D'.result, hDb'⟩
    have hR : (muRVdb M₀ S).lpcls (D'.remainingDb (U := U')) = (muRVdb M₀ S).lpcls R :=
      GradedScissors.lpcls_eq_of_iso (C := muRVdb M₀ S)
        (BlowupData.remaining_ofFamily I R.1 (fun i => (A i).1) J H T)
    have hchanged (i : Fin D.n) :
        (muRVdb M₀ S).lpcls (D'.changedDb (U := U') hDb' i) =
          (muRVdb M₀ S).lpcls (P.prod W (D.changedDb (U := U) hDb i)) :=
      GradedScissors.lpcls_eq_of_iso (C := muRVdb M₀ S)
        (elementary_product_iso I W.1 (D.finiteDelete i) (D.aperture i))
    refine ⟨U', V', ?_, ?_, ⟨D', hD', rfl⟩⟩
    · have he : U' = ⟨tagSum (fun i => (F i).1), tagSum_isDoublyBounded (fun i => (F i).2)⟩ :=
        Subtype.ext (congrArg tagSum hF).symm
      rw [D.source_lpcls_db I hD, map_add, map_sum, db_lmul_lpcls I, he, lpcls_tagSum_db I F, Fin.sum_univ_succ]
      exact congrArg ((muRVdb M₀ S).lpcls R + ·) (Finset.sum_congr rfl fun i _ => (db_lmul_lpcls I W _).symm)
    · rw [D.result_lpcls_db I hV, map_add, map_sum, db_lmul_lpcls I,
        D'.result_lpcls_db I (V := V') rfl, hR]
      exact congrArg ((muRVdb M₀ S).lpcls R + ·)
        (Finset.sum_congr rfl fun i _ => (hchanged i).trans (db_lmul_lpcls I W _).symm)

private def signVolume {l : ℕ} (W : MuRVObject M₀ S l) (s : ℤˣ) : MuRVObject M₀ S l where
  toRVObject := W.toRVObject
  form x := W.form x * rvSign s
  form_ne_zero x := mul_ne_zero (W.form_ne_zero x) (rvSign_ne_zero s)
  form_graph := by
    let I := Fin W.arity ⊕ Fin 1
    let J := I ⊕ Bool
    let p : I → J := Sum.elim (Sum.inl ∘ Sum.inl) (fun _ => .inr false)
    have hW : isRVSet M₀ S {z : I → RV0 O |
        ∃ x : W.carrier, x.val = z ∘ Sum.inl ∧ (fun _ : Fin 1 => W.form x) = z ∘ Sum.inr} :=
      W.form_graph
    have hh := isRVSet_project (isRVSet_inter (isRVSet_precomp p hW)
      (isRVSet_inter (isRVSet_eq_rvSign (S := S) (.inr true : J) s)
        (isRVSet_mul (S := S) (.inr false) (.inr true) (.inl (.inr 0) : J))))
    change isRVSet M₀ S {z : I → RV0 O |
      ∃ x : W.carrier, x.val = z ∘ Sum.inl ∧ (fun _ : Fin 1 => W.form x * rvSign s) = z ∘ Sum.inr}
    convert hh using 1
    ext z
    change (∃ x : W.carrier, x.val = z ∘ Sum.inl ∧
        (fun _ : Fin 1 => W.form x * rvSign s) = z ∘ Sum.inr) ↔
      ∃ q : Bool → RV0 O, (∃ x : W.carrier, x.val = z ∘ Sum.inl ∧
        (fun _ : Fin 1 => W.form x) = fun _ => q false) ∧
        q true = rvSign s ∧ z (.inr 0) = q false * q true
    constructor
    · rintro ⟨x, hx, hs⟩
      exact ⟨fun b => if b then rvSign s else W.form x, ⟨x, hx, rfl⟩, rfl, (congrFun hs 0).symm⟩
    · rintro ⟨q, ⟨x, hx, hform⟩, hs, hval⟩
      refine ⟨x, hx, funext fun i => ?_⟩
      rw [Fin.fin_one_eq_zero i, congrFun hform 0, ← hs]
      exact hval.symm

private abbrev swapVolumeSign (k l : ℕ) : ℤˣ := Equiv.Perm.sign (blockSwap k l)

private theorem product_signSwap (I : RVAlgebraInputs S) {k l : ℕ}
    (U : MuRVObject M₀ S k) (W : MuRVObject M₀ S l) :
    (U.prod W).Isomorphic
      (((signVolume W (swapVolumeSign k l)).prod U).relabel (finCongr (Nat.add_comm l k))) := by
  let V := signVolume W (swapVolumeSign k l)
  let τ : Fin (W.arity + U.arity) ≃ Fin (U.arity + W.arity) := finAddFlip
  have hW (x : Fin (U.arity + W.arity) → RV0 O) :
      (x ∘ τ) ∘ (finSumFinEquiv : Fin W.arity ⊕ Fin U.arity ≃ _) ∘ Sum.inl =
        x ∘ (finSumFinEquiv : Fin U.arity ⊕ Fin W.arity ≃ _) ∘ Sum.inr := by
    funext i
    simp [τ]
  have hU (x : Fin (U.arity + W.arity) → RV0 O) :
      (x ∘ τ) ∘ (finSumFinEquiv : Fin W.arity ⊕ Fin U.arity ≃ _) ∘ Sum.inr =
        x ∘ (finSumFinEquiv : Fin U.arity ⊕ Fin W.arity ≃ _) ∘ Sum.inl := by
    funext i
    simp [τ]
  have hmem (x : Fin (U.arity + W.arity) → RV0 O) :
      x ∈ (U.prod W).carrier ↔ x ∘ τ ∈ (V.prod U).carrier := by
    constructor
    · rintro ⟨hxU, hxW⟩
      exact ⟨(hW x).symm ▸ hxW, (hU x).symm ▸ hxU⟩
    · rintro ⟨hxW, hxU⟩
      exact ⟨hU x ▸ hxU, hW x ▸ hxW⟩
  refine MuRVObject.isomorphic_of_reindex I.laws I.sat _ _ τ hmem (blockSwap k l) ?_ ?_
  · intro x
    let y : (V.prod U).carrier := ⟨x.val ∘ τ, (hmem _).mp x.property⟩
    have eU : RVObject.productRight V.toRVObject U.toRVObject y =
        RVObject.productLeft U.toRVObject W.toRVObject x := Subtype.ext (hU x.val)
    have eW : RVObject.productLeft V.toRVObject U.toRVObject y =
        RVObject.productRight U.toRVObject W.toRVObject x := Subtype.ext (hW x.val)
    funext i
    obtain ⟨j, rfl⟩ := (finCongr (Nat.add_comm k l)).symm.surjective i
    change combine (W.label (RVObject.productLeft V.toRVObject U.toRVObject y))
      (U.label (RVObject.productRight V.toRVObject U.toRVObject y))
      ((finCongr (Nat.add_comm l k)).symm ((finCongr (Nat.add_comm k l)).symm j)) =
      combine (U.label (RVObject.productLeft U.toRVObject W.toRVObject x))
        (W.label (RVObject.productRight U.toRVObject W.toRVObject x))
        (blockSwap k l ((finCongr (Nat.add_comm k l)).symm j))
    rw [eU, eW, show (finCongr (Nat.add_comm l k)).symm ((finCongr (Nat.add_comm k l)).symm j) = j
      from Fin.ext rfl]
    induction j using Fin.addCases with
    | left a => rw [blockSwap_castAdd, combine_castAdd, combine_natAdd]
    | right b => rw [blockSwap_natAdd, combine_natAdd, combine_castAdd]
  · intro x
    let y : (V.prod U).carrier := ⟨x.val ∘ τ, (hmem _).mp x.property⟩
    have eU : RVObject.productRight V.toRVObject U.toRVObject y =
        RVObject.productLeft U.toRVObject W.toRVObject x := Subtype.ext (hU x.val)
    have eW : RVObject.productLeft V.toRVObject U.toRVObject y =
        RVObject.productRight U.toRVObject W.toRVObject x := Subtype.ext (hW x.val)
    change U.form (RVObject.productLeft U.toRVObject W.toRVObject x) *
      W.form (RVObject.productRight U.toRVObject W.toRVObject x) =
      (W.form (RVObject.productLeft V.toRVObject U.toRVObject y) * rvSign (swapVolumeSign k l)) *
        U.form (RVObject.productRight V.toRVObject U.toRVObject y) * rvSign (swapVolumeSign k l)
    rw [eU, eW]
    exact (rv_exchange_aux (rvSign_mul_self (O := O) (swapVolumeSign k l))).trans (by
      simp only [mul_assoc (G := RV0 O), mul_comm (G := RV0 O), mul_left_comm (G := RV0 O)])

private theorem cls_objCast_eq {C : GradedScissors} {k l : ℕ} (h : k = l) (U : C.Obj k) :
    C.cls (GradedScissors.objCast h U) = C.cls U := by
  subst l
  rfl

private theorem rv_cls_signSwap (I : RVAlgebraInputs S) {k l : ℕ}
    (U : MuRVObject M₀ S k) (W : MuRVObject M₀ S l) :
    (muRV M₀ S).cls U * (muRV M₀ S).cls W =
      (muRV M₀ S).cls (signVolume W (swapVolumeSign k l)) * (muRV M₀ S).cls U := by
  rw [← cls_prod_rv I.laws I.sat, ← cls_prod_rv I.laws I.sat]
  exact (GradedScissors.cls_eq_of_iso (C := muRV M₀ S) (product_signSwap I U W)).trans
    (cls_relabel_cast_rv I.laws I.sat _ _)

private def signVolumeDb {l : ℕ} (W : (muRVdb M₀ S).Obj l) (s : ℤˣ) :
    (muRVdb M₀ S).Obj l := ⟨signVolume W.1 s, W.2⟩

private theorem db_cls_signSwap (I : RVAlgebraInputs S) {k l : ℕ}
    (U : (muRVdb M₀ S).Obj k) (W : (muRVdb M₀ S).Obj l) :
    (muRVdb M₀ S).cls U * (muRVdb M₀ S).cls W =
      (muRVdb M₀ S).cls (signVolumeDb W (swapVolumeSign k l)) * (muRVdb M₀ S).cls U := by
  let C := muRVdb M₀ S
  let products := muRVdbPlusProducts I.laws I.sat
  let V := signVolumeDb W (swapVolumeSign k l)
  let h := Nat.add_comm l k
  have hIso : C.Iso (GradedScissors.objCast (C := C) h (products.prod V U)) (products.prod U W) :=
    iso_objCast_muRV_full (fun U => U.IsDoublyBounded) h _ _
      (MuRVObject.isomorphic_symm' I (product_signSwap I U.1 W.1))
  change C.cls U * C.cls W = C.cls V * C.cls U
  rw [← GradedScissors.cls_eq_mul (products.isProduct U W),
    ← GradedScissors.cls_eq_mul (products.isProduct V U)]
  exact (GradedScissors.cls_eq_of_iso hIso).symm.trans (cls_objCast_eq h _)

private theorem commonBlowup_map_between {A B : Type*} {r : A → A → Prop} {s : B → B → Prop}
    (f : A → B) (pres : ∀ {x y}, r x y → s (f x) (f y))
    {a b : A} (h : CommonBlowup r a b) : CommonBlowup s (f a) (f b) := by
  have lift {n : ℕ} {x y : A} (hxy : BlowupSteps r n x y) :
      BlowupSteps s n (f x) (f y) := by
    induction n generalizing x with
    | zero =>
      have he : x = y := hxy
      exact congrArg f he
    | succ n ih =>
      obtain ⟨z, hxz, hzy⟩ := hxy
      exact ⟨f z, pres hxz, ih hzy⟩
  obtain ⟨x, m, n, ha, hb⟩ := h
  exact ⟨f x, m, n, lift ha, lift hb⟩

private def gradedBlowupRingCon {C : GradedScissors} (P : C.PlusProducts)
    (c : ∀ k, AddCon (C.LevelPlus k))
    (represent : ∀ k, Function.Surjective (C.lpcls (k := k)))
    (leftStable : ∀ {k l : ℕ} (W : C.Obj l) {a b : C.LevelPlus k}, c k a b →
      c (l + k) (P.lmulLevel W k a) (P.lmulLevel W k b))
    (twist : (k : ℕ) → ∀ {l : ℕ}, C.Obj l → C.Obj l)
    (exchange : ∀ {k l : ℕ} (U : C.Obj k) (W : C.Obj l),
      C.cls U * C.cls W = C.cls (twist k W) * C.cls U) :
    RingCon C.Semiring := by
  classical
  let e := P.semiringEquiv
  let ι := C.levelPlusToSemiring
  let R (x y : C.Semiring) := ∀ k, c k (e x k) (e y k)
  have eqv : Equivalence R :=
    ⟨fun _ k => (c k).refl _,
      fun h k => (c k).symm (h k),
      fun h g k => (c k).trans (h k) (g k)⟩
  have hadd {a b x y : C.Semiring} (h : R a b) (g : R x y) : R (a + x) (b + y) := by
    intro k
    simp only [map_add, DirectSum.add_apply]
    exact (c k).add (h k) (g k)
  have hsum (s : Finset ℕ) (f g : ℕ → C.Semiring) (h : ∀ i ∈ s, R (f i) (g i)) :
      R (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      exact eqv.refl _
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact hadd (h i (Finset.mem_insert_self i s))
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
  have hp (k : ℕ) (a : C.LevelPlus k) :
      e (ι k a) = DirectSum.of (fun i => C.LevelPlus i) k a :=
    DFunLike.congr_fun (P.toPlusGraded_levelPlusToSemiring k) a
  have expand (x : C.Semiring) (s : Finset ℕ) (hs : (e x).support ⊆ s) :
      x = ∑ k ∈ s, ι k (e x k) := by
    apply e.injective
    rw [map_sum]
    simp only [hp]
    refine (DirectSum.sum_support_of (e x)).symm.trans (Finset.sum_subset hs ?_)
    intro k _ hk
    rw [DFinsupp.notMem_support_iff.mp hk, map_zero]
  have hhom (k : ℕ) {a b : C.LevelPlus k} (h : c k a b) : R (ι k a) (ι k b) := by
    intro i
    rw [hp, hp]
    by_cases hi : i = k
    · subst i
      simpa only [DirectSum.of_eq_same] using h
    · rw [DirectSum.of_eq_of_ne _ _ _ hi, DirectSum.of_eq_of_ne _ _ _ hi]
      exact (c i).refl _
  have hprod (k l : ℕ) (w : C.LevelPlus l) {a b : C.LevelPlus k} (h : c k a b) :
      R (ι l w * ι k a) (ι l w * ι k b) := by
    obtain ⟨W, rfl⟩ := represent l w
    have he (v : C.LevelPlus k) :
        ι l (C.lpcls W) * ι k v = ι (l + k) (P.lmulLevel W k v) := by
      obtain ⟨V, rfl⟩ := represent k v
      have hm : P.lmulLevel W k (C.lpcls V) = C.lpcls (P.prod W V) :=
        GradedScissors.LevelPlus.lift_lpcls _ _ _ _ V
      rw [hm]
      simpa only [ι, GradedScissors.levelPlusToSemiring_lpcls] using
        (GradedScissors.cls_eq_mul (P.isProduct W V)).symm
    rw [he, he]
    exact hhom (l + k) (leftStable W h)
  have hprodRight (k l : ℕ) (w : C.LevelPlus l) {a b : C.LevelPlus k} (h : c k a b) :
      R (ι k a * ι l w) (ι k b * ι l w) := by
    obtain ⟨W, rfl⟩ := represent l w
    have he (v : C.LevelPlus k) :
        ι k v * ι l (C.lpcls W) = ι l (C.lpcls (twist k W)) * ι k v := by
      obtain ⟨U, rfl⟩ := represent k v
      simpa only [ι, GradedScissors.levelPlusToSemiring_lpcls] using exchange U W
    rw [he, he]
    exact hprod k l (C.lpcls (twist k W)) h
  have hleft (z x y : C.Semiring) (h : R x y) : R (z * x) (z * y) := by
    let s := (e x).support ∪ (e y).support
    let t := (e z).support
    let terms (v : C.Semiring) (l k : ℕ) := ι l (e z l) * ι k (e v k)
    have each (l : ℕ) : R (∑ k ∈ s, terms x l k) (∑ k ∈ s, terms y l k) :=
      hsum s (terms x l) (terms y l) fun k _ => hprod k l (e z l) (h k)
    have sums : R (∑ l ∈ t, ∑ k ∈ s, terms x l k) (∑ l ∈ t, ∑ k ∈ s, terms y l k) :=
      hsum t (fun l => ∑ k ∈ s, terms x l k) (fun l => ∑ k ∈ s, terms y l k)
        (fun l _ => each l)
    have product_sum (v : C.Semiring) (hv : (e v).support ⊆ s) :
        z * v = ∑ l ∈ t, ∑ k ∈ s, terms v l k := by
      calc
        z * v = (∑ l ∈ t, ι l (e z l)) * (∑ k ∈ s, ι k (e v k)) :=
          congrArg₂ (· * ·) (expand z t (Subset.refl _)) (expand v s hv)
        _ = _ := by
          rw [Finset.sum_mul]
          simp only [Finset.mul_sum, terms]
    rw [product_sum x Finset.subset_union_left, product_sum y Finset.subset_union_right]
    exact sums
  have hright (z x y : C.Semiring) (h : R x y) : R (x * z) (y * z) := by
    let s := (e x).support ∪ (e y).support
    let t := (e z).support
    let terms (v : C.Semiring) (l k : ℕ) := ι k (e v k) * ι l (e z l)
    have each (l : ℕ) : R (∑ k ∈ s, terms x l k) (∑ k ∈ s, terms y l k) :=
      hsum s (terms x l) (terms y l) fun k _ => hprodRight k l (e z l) (h k)
    have sums : R (∑ l ∈ t, ∑ k ∈ s, terms x l k) (∑ l ∈ t, ∑ k ∈ s, terms y l k) :=
      hsum t (fun l => ∑ k ∈ s, terms x l k) (fun l => ∑ k ∈ s, terms y l k)
        (fun l _ => each l)
    have product_sum (v : C.Semiring) (hv : (e v).support ⊆ s) :
        v * z = ∑ l ∈ t, ∑ k ∈ s, terms v l k := by
      calc
        v * z = (∑ k ∈ s, ι k (e v k)) * (∑ l ∈ t, ι l (e z l)) :=
          congrArg₂ (· * ·) (expand v s hv) (expand z t (Subset.refl _))
        _ = _ := by
          rw [Finset.mul_sum]
          simp only [Finset.sum_mul, terms]
    rw [product_sum x Finset.subset_union_left, product_sum y Finset.subset_union_right]
    exact sums
  refine { r := R, iseqv := eqv, add' := hadd, mul' := ?_ }
  intro a b x y h g
  exact eqv.trans (hright x a b h) (hleft b x y g)

/-- **Lemma 5.9**: `μI_sp[*] = ⊕_k μI_sp[k]` is a semiring congruence relation on `K₊ μRV[*]`. -/
theorem lemma_5_9_graded (I : RVAlgebraInputs S) :
    ∃ c : RingCon (muRV M₀ S).Semiring, ∀ x y, c x y ↔
      ∀ k, IspLevel k ((muRVPlusProducts I.toRVRegularityInputs.laws I.toRVRegularityInputs.sat).semiringEquiv x k)
        ((muRVPlusProducts I.toRVRegularityInputs.laws I.toRVRegularityInputs.sat).semiringEquiv y k) := by
  let products := muRVPlusProducts I.laws I.sat
  let c (k : ℕ) :=
    commonBlowupAddCon (rvClassStep k) (classBlowupStep_diamond (rvStep_diamond I))
      (fun w {_ _} h => rvClassStep_add I w h)
  have hprod {k l : ℕ} (W : (muRV M₀ S).Obj l) {a b : (muRV M₀ S).LevelPlus k} (h : c k a b) :
      c (l + k) (products.lmulLevel W k a) (products.lmulLevel W k b) :=
    commonBlowup_map_between (products.lmulLevel W k) (fun {_ _} h => rvClassStep_mul I W h) h
  refine ⟨gradedBlowupRingCon products c (rvClass_surjective I) hprod
    (fun k {l} W => signVolume W (swapVolumeSign k l)) (rv_cls_signSwap I), ?_⟩
  intro x y
  exact forall_congr' fun i =>
    commonBlowup_iff_level (rvClass_surjective I i) (isp_iff_common I) _ _

/-- **Lemma 5.9**: `μD_sp[*]` is a semiring congruence relation on `K₊ μRV^db[*]`. -/
theorem lemma_5_9_graded_db (I : RVAlgebraInputs S) :
    ∃ c : RingCon (muRVdb M₀ S).Semiring, ∀ x y, c x y ↔
      ∀ k, IspDbLevel k ((muRVdbPlusProducts I.toRVRegularityInputs.laws I.toRVRegularityInputs.sat).semiringEquiv x k)
        ((muRVdbPlusProducts I.toRVRegularityInputs.laws I.toRVRegularityInputs.sat).semiringEquiv y k) := by
  let products := muRVdbPlusProducts I.laws I.sat
  let c (k : ℕ) :=
    commonBlowupAddCon (dbClassStep k) (classBlowupStep_diamond (dbStep_diamond I))
      (fun w {_ _} h => dbClassStep_add I w h)
  have hprod {k l : ℕ} (W : (muRVdb M₀ S).Obj l) {a b : (muRVdb M₀ S).LevelPlus k} (h : c k a b) :
      c (l + k) (products.lmulLevel W k a) (products.lmulLevel W k b) :=
    commonBlowup_map_between (products.lmulLevel W k) (fun {_ _} h => dbClassStep_mul I W h) h
  refine ⟨gradedBlowupRingCon products c (dbClass_surjective I) hprod
    (fun k {l} W => signVolumeDb W (swapVolumeSign k l)) (db_cls_signSwap I), ?_⟩
  intro x y
  exact forall_congr' fun i =>
    commonBlowup_iff_level (dbClass_surjective I i) (ispDb_iff_common I) _ _

/-- The map `K₊ μRV^db[k] → K₊ μRV[k]` induced by the inclusion. -/
@[expose]
def dbToLevel (k : ℕ) : (muRVdb M₀ S).LevelPlus k →+ (muRV M₀ S).LevelPlus k :=
  GradedScissors.levelPlusMap (muRV M₀ S) (fun U => U.1) (fun _ _ h => h) (fun _ _ _ h => h)
    (fun _ h => h)

theorem dbToLevel_lpcls {k : ℕ} (U : (muRVdb M₀ S).Obj k) :
    dbToLevel k ((muRVdb M₀ S).lpcls U) = (muRV M₀ S).lpcls U.1 :=
  GradedScissors.levelPlusMap_lpcls _ _ _ _ _ U


private def completeMark {d : ℕ} (U : MuRVObject M₀ S (d + 1)) (j : Fin (d + 1))
    (hj : FiniteDelete U j) (t : Aperture U) : MuRVObject M₀ S (d + 1) :=
  let A := markedObj U j hj t
  elementaryBlowup A j (markedObj_finiteDelete hj t) (Aperture.zero A)

private def flattenMarkedBlowup {d : ℕ} (U : MuRVObject M₀ S (d + 1))
    (j : Fin (d + 1)) (hj : FiniteDelete U j) (t : Aperture U)
    (ht : t.IsAnnular) (w : (completeMark U j hj t).carrier) :
    (elementaryBlowup U j hj (Aperture.zero U)).carrier := by
  let A := markedObj U j hj t
  let y := blowupBase A (Aperture.zero A) w
  let x := blowupBase U t ⟨y.val, y.property.1⟩
  let p := y.val (multiplierIndex U.arity)
  let s := w.val (multiplierIndex A.arity)
  have hp : p = markedPoint O (t.point x) := markedObj_multiplier y
  have hp0 : p ≠ 0 := hp ▸ markedPoint_ne_zero (ht x)
  have hpos : 0 < unsignedValue O p := pos_iff_ne_zero.mpr (unsignedValue_ne_zero O hp0)
  have hm : s ≠ 0 ∧ unsignedValue O s < 1 ∧ w.val (multiplierTagIndex A.arity) = 1 := by
    simpa only [Aperture.zero, multiplierSet, ite_true, mem_ofPred_eq] using w.property.choose_spec.2
  refine blowup_point U (Aperture.zero U) x (p * s) 1 (multiplier_shell_iff.mpr ⟨mul_ne_zero hp0 hm.1,
    by simp [Aperture.zero], ?_⟩)
  rw [map_mul]
  have hp1 : unsignedValue O p ≤ 1 := by rw [hp, markedPoint_value]; exact t.nonneg x
  exact (by simpa only [mul_one] using mul_lt_mul_of_pos_left hm.2.1 hpos :
    unsignedValue O p * unsignedValue O s < unsignedValue O p).trans_le hp1

private theorem flattenMarkedBlowup_base {d : ℕ} {U : MuRVObject M₀ S (d + 1)}
    {j : Fin (d + 1)} {hj : FiniteDelete U j} {t : Aperture U} (ht : t.IsAnnular)
    (w : (completeMark U j hj t).carrier) :
    let A := markedObj U j hj t
    let y := blowupBase A (Aperture.zero A) w
    blowupBase U (Aperture.zero U) (flattenMarkedBlowup U j hj t ht w) =
      blowupBase U t ⟨y.val, y.property.1⟩ := by
  dsimp only
  unfold flattenMarkedBlowup
  apply blowupBase_point

private theorem flattenMarkedBlowup_graph {d : ℕ} {U : MuRVObject M₀ S (d + 1)}
    {j : Fin (d + 1)} {hj : FiniteDelete U j} {t : Aperture U} (ht : t.IsAnnular) :
    SortedDefinableOver M₀ S.carrier
      (rvGraph (X := CanonicalSort O) fun w =>
        (flattenMarkedBlowup U j hj t ht w).val) := by
  let A := markedObj U j hj t
  let B := completeMark U j hj t
  let J := Fin B.arity ⊕ Fin (U.arity + 2)
  let base (i : Fin U.arity) : J := .inl (Fin.castAdd 2 (Fin.castAdd 2 i))
  let p : J := .inl (Fin.castAdd 2 (multiplierIndex U.arity))
  let s : J := .inl (multiplierIndex A.arity)
  let m : J := .inr (multiplierIndex U.arity)
  let e : J := .inr (multiplierTagIndex U.arity)
  have h := isRVSet_inter (isRVSet_precomp (M := M₀) (S := S) Sum.inl B.definable)
    (isRVSet_inter (isRVSet_iInter (S := S) fun i =>
      isRVSet_eq (base i) (.inr (Fin.castAdd 2 i)))
      (isRVSet_inter (isRVSet_mul p s m) (isRVSet_eq_param e 1 one_mem_base)))
  change isRVSet M₀ S {a : J → RV0 O | ∃ w : B.carrier, w.val = a ∘ Sum.inl ∧
    (flattenMarkedBlowup U j hj t ht w).val = a ∘ Sum.inr}
  convert h using 1
  ext a
  simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
  change (∃ w : B.carrier, w.val = a ∘ Sum.inl ∧
      (flattenMarkedBlowup U j hj t ht w).val = a ∘ Sum.inr) ↔
    (a ∘ Sum.inl ∈ B.carrier ∧
      (∀ i : Fin U.arity, a (base i) = a (.inr (Fin.castAdd 2 i))) ∧
      a m = a p * a s ∧ a e = 1)
  have hbase (w : B.carrier) (i : Fin U.arity) :
      (flattenMarkedBlowup U j hj t ht w).val (Fin.castAdd 2 i) =
        w.val (Fin.castAdd 2 (Fin.castAdd 2 i)) := by
    unfold flattenMarkedBlowup blowup_point
    simp only [Fin.append_left]
    rw [blowupBase_val]
    exact congrFun (blowupBase_val A (Aperture.zero A) w) (Fin.castAdd 2 i)
  have hmult (w : B.carrier) :
      (flattenMarkedBlowup U j hj t ht w).val (multiplierIndex U.arity) =
        w.val (Fin.castAdd 2 (multiplierIndex U.arity)) * w.val (multiplierIndex A.arity) := by
    unfold flattenMarkedBlowup blowup_point multiplierIndex
    simp only [Fin.append_right, Matrix.cons_val_zero]
    exact congrArg (fun r : RV0 O => r * w.val (multiplierIndex A.arity))
      (congrFun (blowupBase_val A (Aperture.zero A) w) (multiplierIndex U.arity))
  have htag (w : B.carrier) :
      (flattenMarkedBlowup U j hj t ht w).val (multiplierTagIndex U.arity) = 1 := by
    unfold flattenMarkedBlowup blowup_point multiplierTagIndex
    simp only [Fin.append_right, Matrix.cons_val_one, Matrix.cons_val_zero]
  constructor
  · rintro ⟨w, hw, he⟩
    exact ⟨hw ▸ w.property, fun i =>
      (congrFun hw _).symm.trans ((hbase w i).symm.trans (congrFun he _)),
      (congrFun he _).symm.trans ((hmult w).trans (congrArg₂ (· * ·) (congrFun hw _) (congrFun hw _))),
      (congrFun he _).symm.trans (htag w)⟩
  · rintro ⟨hw, hb, hm, he⟩
    let w : B.carrier := ⟨_, hw⟩
    refine ⟨w, rfl, funext (Fin.addCases (fun i => ?_) (Fin.cases ?_ fun i => ?_))⟩
    · exact (hbase w i).trans (hb i)
    · exact (hmult w).trans hm.symm
    · rw [Fin.fin_one_eq_zero i]
      exact (htag w).trans he.symm


private theorem ordinaryBlowup_split {d : ℕ} (I : RVAlgebraInputs S)
    (U : MuRVObject M₀ S (d + 1)) (j : Fin (d + 1)) (hj : FiniteDelete U j)
    (t : Aperture U) (ht : t.IsAnnular) :
    (muRV M₀ S).lpcls (elementaryBlowup U j hj (Aperture.zero U)) =
      (muRV M₀ S).lpcls (shellObj U j hj t) + (muRV M₀ S).lpcls (completeMark U j hj t) := by
  let C := elementaryBlowup U j hj (Aperture.zero U)
  let A := markedObj U j hj t
  let B := completeMark U j hj t
  let a := multiplierIndex U.arity
  let e := multiplierTagIndex U.arity
  let b := multiplierIndex A.arity
  let y (w : B.carrier) := blowupBase A (Aperture.zero A) w
  let x (w : B.carrier) := blowupBase U t ⟨(y w).val, (y w).property.1⟩
  let f := shellInclusion U j hj t
  let g := flattenMarkedBlowup U j hj t ht
  have hy (w : B.carrier) : (y w).val a = markedPoint O (t.point (x w)) :=
    markedObj_multiplier (y w)
  have hp (w : B.carrier) : (y w).val a ≠ 0 := hy w ▸ markedPoint_ne_zero (ht (x w))
  have hz (w : B.carrier) :
      w.val b ≠ 0 ∧ unsignedValue O (w.val b) < 1 ∧
        w.val (multiplierTagIndex A.arity) = 1 := by
    simpa only [Aperture.zero, multiplierSet, ite_true, mem_ofPred_eq] using
      w.property.choose_spec.2
  have hgb (w : B.carrier) : blowupBase U (Aperture.zero U) (g w) = x w :=
    flattenMarkedBlowup_base ht w
  have hgm (w : B.carrier) : (g w).val a = (y w).val a * w.val b := by
    change Fin.append (x w).val ![(y w).val a * w.val b, (1 : RV0 O)] a = _
    simp only [a, Fin.append_right, Matrix.cons_val_zero]
  have hge (w : B.carrier) : (g w).val e = 1 := by
    change Fin.append (x w).val ![(y w).val a * w.val b, (1 : RV0 O)] e = _
    simp only [e, Fin.append_right, Matrix.cons_val_one, Matrix.cons_val_zero]
  have hfdef : SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O)
      fun w => (f w).val) :=
    definable_identity_label M₀ S (shellObj U j hj t).definable
  have hgdef := flattenMarkedBlowup_graph (hj := hj) ht
  have hfi : Function.Injective f :=
    fun _ _ h => Subtype.ext (congrArg (fun v : C.carrier => v.val) h)
  have hgi : Function.Injective g := by
    intro w w' h
    have hx : x w = x w' := (hgb w).symm.trans
      ((congrArg (blowupBase U (Aperture.zero U)) h).trans (hgb w'))
    have hy' : y w = y w' := by
      apply Subtype.ext
      have hval := (hy w).trans ((congrArg (fun x => markedPoint O (t.point x)) hx).trans (hy w').symm)
      exact congrArg (fun v : blowupCarrier U t => v.val)
        (blowup_point_ext hx hval
          ((y w).property.2.trans (y w').property.2.symm))
    have hv := congrArg (fun v : C.carrier => v.val a) h
    rw [hgm, hgm, ← hy'] at hv
    have hv' := congrArg (fun r : RV0 O => r / (y w).val a) hv
    simp only [rv_mul_div_cancel_left O (hp w)] at hv'
    exact blowup_point_ext hy' hv'
      ((hz w).2.2.trans (hz w').2.2.symm)
  have houter (w : (shellObj U j hj t).carrier) :
      unsignedValue O (t.point (blowupBase U (Aperture.zero U) (f w))) ≤
        unsignedValue O ((f w).val a) := by
    rw [shellInclusion_base]
    let u : blowupCarrier U t := ⟨w.val, w.property.1⟩
    let x₀ := blowupBase U t u
    have hm : (w.val a, w.val e) ∈ multiplierSet O (t.point x₀) := u.property.choose_spec.2
    rw [w.property.2, multiplier_shell_iff] at hm
    exact hm.2.1
  have hinner (w : B.carrier) :
      unsignedValue O ((g w).val a) <
        unsignedValue O (t.point (blowupBase U (Aperture.zero U) (g w))) := by
    rw [hgb w, hgm w, map_mul, ← markedPoint_value (t.point (x w)), ← hy w]
    simpa only [mul_one] using
      mul_lt_mul_of_pos_left (hz w).2.1 (pos_iff_ne_zero.mpr (unsignedValue_ne_zero O (hp w)))
  let D := range fun w => (f w).val
  let F := range fun w => (g w).val
  have hd : isRVSet M₀ S D := definable_range_of_rvGraph _ hfdef
  have hf : isRVSet M₀ S F := definable_range_of_rvGraph _ hgdef
  have hdC : D ⊆ C.carrier := by rintro _ ⟨w, rfl⟩; exact (f w).property
  have hfC : F ⊆ C.carrier := by rintro _ ⟨w, rfl⟩; exact (g w).property
  have hdisj : Disjoint D F := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨w, rfl⟩ ⟨w', h⟩
    exact (not_lt_of_ge (houter w)) ((show g w' = f w from Subtype.ext h) ▸ hinner w')
  have hcover : D ∪ F = C.carrier := by
    apply Subset.antisymm (union_subset hdC hfC)
    intro v hv
    let w : C.carrier := ⟨v, hv⟩
    let u := blowupBase U (Aperture.zero U) w
    have hw : w.val a ≠ 0 ∧ unsignedValue O (w.val a) < 1 ∧ w.val e = 1 := by
      simpa only [Aperture.zero, multiplierSet, ite_true, mem_ofPred_eq] using
        w.property.choose_spec.2
    by_cases h : unsignedValue O (t.point u) ≤ unsignedValue O (w.val a)
    · have hd' : v ∈ blowupCarrier U t := by
        refine ⟨u, blowupBase_val _ _ w, ?_⟩
        change (w.val a, w.val e) ∈ multiplierSet O (t.point u)
        rw [hw.2.2, multiplier_shell_iff]
        exact ⟨hw.1, h, hw.2.1⟩
      exact Or.inl ⟨⟨v, hd', hw.2.2⟩, rfl⟩
    · let p := markedPoint O (t.point u)
      have hpn : p ≠ 0 := markedPoint_ne_zero (ht u)
      have hmark := multiplier_mark_iff.mpr ⟨ht u, rfl⟩
      let z₀ := blowup_point U t u p 0 hmark
      let z : A.carrier := ⟨z₀.val, z₀.property, by
        change Fin.append u.val ![p, (0 : RV0 O)] e = 0
        simp only [e, Fin.append_right, Matrix.cons_val_one, Matrix.cons_val_zero]⟩
      have hs : (w.val a / p, 1) ∈ multiplierSet O ((Aperture.zero A).point z) := by
        apply multiplier_shell_iff.mpr
        refine ⟨div_ne_zero (G₀ := RV0 O) hw.1 hpn, by simp [Aperture.zero], ?_⟩
        apply (mul_lt_mul_iff_of_pos_left (pos_iff_ne_zero.mpr (unsignedValue_ne_zero O hpn))).mp
        have hprod := congrArg (unsignedValue O) (mul_div_cancel₀ (G₀ := RV0 O) (w.val a) hpn)
        rw [map_mul] at hprod
        rw [hprod, mul_one]
        change unsignedValue O (w.val a) < unsignedValue O (markedPoint O (t.point u))
        simpa only [markedPoint_value] using lt_of_not_ge h
      let v' : B.carrier := blowup_point A (Aperture.zero A) z (w.val a / p) 1 hs
      have hvz : y v' = z := blowupBase_point _ _ _ _ _ hs
      have hx' : x v' = u := by
        have he : (⟨(y v').val, (y v').property.1⟩ : blowupCarrier U t) = z₀ :=
          Subtype.ext (congrArg (fun r : A.carrier => r.val) hvz)
        exact (congrArg (blowupBase U t) he).trans (blowupBase_point _ _ _ _ _ hmark)
      have hv' : g v' = w := by
        apply blowup_point_ext ((hgb v').trans hx') ?_ ((hge v').trans hw.2.2.symm)
        rw [hgm, hvz]
        change Fin.append u.val ![p, (0 : RV0 O)] a *
          Fin.append z.val ![w.val a / p, (1 : RV0 O)] b = w.val a
        simp only [a, b, Fin.append_right, Matrix.cons_val_zero]
        exact mul_div_cancel₀ (G₀ := RV0 O) _ hpn
      exact Or.inr ⟨v', congrArg (fun r : C.carrier => r.val) hv'⟩
  have hfLab (w : (shellObj U j hj t).carrier) : C.label (f w) = (shellObj U j hj t).label w := by
    change Function.update (U.label (blowupBase U (Aperture.zero U) (f w))) j _ =
      Function.update (U.label (blowupBase U t ⟨w.val, w.property.1⟩)) j _
    rw [shellInclusion_base]
    rfl
  have hgLab (w : B.carrier) : C.label (g w) = B.label w := by
    change Function.update (U.label (blowupBase U (Aperture.zero U) (g w))) j
        ((g w).val a * U.label (blowupBase U (Aperture.zero U) (g w)) j) =
      Function.update (Function.update (U.label (x w)) j ((y w).val a * U.label (x w) j)) j
        (w.val b * Function.update (U.label (x w)) j ((y w).val a * U.label (x w) j) j)
    rw [hgb, hgm]
    funext i
    by_cases hi : i = j
    · subst i
      simp only [Function.update_self]
      rw [mul_comm (G := RV0 O) ((y w).val a), mul_assoc (G := RV0 O)]
    · simp only [Function.update_of_ne hi]
  have hd' := lpcls_restrict_range I f hfdef hfi hfLab
    (fun w => congrArg U.form (shellInclusion_base w))
  have hf' := lpcls_restrict_range I g hgdef hgi hgLab
    (fun w => congrArg U.form (hgb w))
  have hcut : (muRV M₀ S).IsCut C (C.restrict D hd hdC) (C.restrict F hf hfC) :=
    ⟨D, F, hd, hf, hdC, hfC, hdisj, hcover, muRV_isomorphic_refl I.laws I.sat _,
      muRV_isomorphic_refl I.laws I.sat _⟩
  exact (GradedScissors.lpcls_eq_add hcut).trans (congrArg₂ (· + ·) hd' hf')


/-- **Remark 5.10**: if `V` is a blowup of `U` in `μRV^db[k]`, then `U`, `V` have isomorphic
blowups in `μRV[k]`. -/
theorem remark_5_10_blowup (I : RVAlgebraInputs S) {k : ℕ} {U V : (muRVdb M₀ S).Obj k} (h : DbBlowupStep U V) :
    ∃ U' V' : MuRVObject M₀ S k, IsBlowupOfLength 1 U.1 U' ∧ IsBlowupOfLength 1 V.1 V' ∧
      U'.Isomorphic V' := by
  cases k with
  | zero => exact h.elim
  | succ d =>
    obtain ⟨D, hD, hV⟩ := h
    let D₀ : BlowupData U.1 := { D with aperture := fun i => Aperture.zero (D.source i) }
    let A (i : Fin D.n) := markedObj (D.source i) (D.coord i) (D.finiteDelete i) (D.aperture i)
    let B (i : Fin D.n) := shellObj (D.source i) (D.coord i) (D.finiteDelete i) (D.aperture i)
    let R := tagSum (Fin.cons D.remaining B)
    let hj (i : Fin D.n) := markedObj_finiteDelete (D.finiteDelete i) (D.aperture i)
    let T := tagSum (Fin.cons R A)
    let E := BlowupData.ofFamily I R A D.coord hj (fun i => Aperture.zero (A i))
    have hR : (muRV M₀ S).lpcls R =
        (muRV M₀ S).lpcls D.remaining + ∑ i, (muRV M₀ S).lpcls (B i) := by
      simp only [R, lpcls_tagSum I, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    have hcls : (muRV M₀ S).lpcls T = (muRV M₀ S).lpcls V.1 := by
      rw [hV, D.result_lpcls I]
      change (muRV M₀ S).lpcls (tagSum (Fin.cons R A)) = _
      rw [lpcls_tagSum I, Fin.sum_univ_succ]
      change (muRV M₀ S).lpcls R + ∑ i, (muRV M₀ S).lpcls (A i) = _
      rw [hR, add_assoc, ← Finset.sum_add_distrib]
      exact congrArg ((muRV M₀ S).lpcls D.remaining + ·) (Finset.sum_congr rfl fun i _ =>
        (annularBlowup_split I (D.source i) (D.coord i) (D.finiteDelete i) (D.aperture i)).symm)
    obtain ⟨V', hv', hvcls⟩ := rvStep_transport I hcls
      (show BlowupStep T E.result from ⟨E, fun _ _ => rfl, rfl⟩)
    refine ⟨D₀.result, V', ⟨_, ⟨D₀, fun _ _ => rfl, rfl⟩, rfl⟩, ⟨_, hv', rfl⟩,
      (muRV_lpcls_eq_iff I).mp ?_⟩
    rw [hvcls, E.result_lpcls I, D₀.result_lpcls I]
    have hER : (muRV M₀ S).lpcls E.remaining = (muRV M₀ S).lpcls R :=
      GradedScissors.lpcls_eq_of_iso (C := muRV M₀ S)
        (BlowupData.remaining_ofFamily I R A D.coord hj (fun i => Aperture.zero (A i)))
    rw [hER, hR, add_assoc]
    change (muRV M₀ S).lpcls D.remaining + (∑ i, (muRV M₀ S).lpcls (D₀.changed i)) =
      (muRV M₀ S).lpcls D.remaining + ((∑ i, (muRV M₀ S).lpcls (B i)) +
        ∑ i, (muRV M₀ S).lpcls (completeMark (D.source i) (D.coord i) (D.finiteDelete i) (D.aperture i)))
    refine congrArg ((muRV M₀ S).lpcls D.remaining + ·) (?_ : _ = _)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ =>
      ordinaryBlowup_split I (D.source i) (D.coord i) (D.finiteDelete i) (D.aperture i) (hD i).1

/-- **Remark 5.10**, for blowups of any length: a blowup in `μRV^db[k]` gives a pair of
`μI_sp[k]`. -/
theorem remark_5_10_blowup_length (I : RVAlgebraInputs S) {k n : ℕ}
    {U V : (muRVdb M₀ S).Obj k} (h : IsDbBlowupOfLength n U V) : Isp U.1 V.1 := by
  induction n generalizing U with
  | zero =>
    have he : U = V := h
    subst U
    exact (isp_equivalence I k).refl _
  | succ n ih =>
    obtain ⟨W, hUW, hWV⟩ := h
    obtain ⟨U', W', hU', hW', he⟩ := remark_5_10_blowup I hUW
    exact (isp_equivalence I k).trans ⟨U', W', 1, 1, hU', hW', he⟩ (ih hWV)

/-- **Remark 5.10**: `μD_sp[k]` is contained in the congruence `μI_sp^db[k]` induced on
`K₊ μRV^db[k]` by `μI_sp[k]` through the inclusion. -/
theorem remark_5_10 (I : RVAlgebraInputs S) {k : ℕ} {a b : (muRVdb M₀ S).LevelPlus k} (h : IspDbLevel k a b) :
    IspLevel k (dbToLevel k a) (dbToLevel k b) := by
  obtain ⟨U, V, rfl, rfl, U', V', m, n, hU, hV, he⟩ := h
  rw [dbToLevel_lpcls, dbToLevel_lpcls]
  refine ⟨U.1, V.1, rfl, rfl, ?_⟩
  let eqv := isp_equivalence I k
  exact eqv.trans (remark_5_10_blowup_length I hU)
    (eqv.trans ⟨U'.1, V'.1, 0, 0, rfl, rfl, he⟩ (eqv.symm (remark_5_10_blowup_length I hV)))

end IntegrationTCVF.Section5
