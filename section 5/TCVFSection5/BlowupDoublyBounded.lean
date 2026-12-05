module

public import TCVFSection5.BlowupOrdinary
import all TCVFSection5.BlowupElementary
import all TCVFSection5.BlowupOrdinary

/-!
# Doubly bounded blowup comparisons

Annular pieces admit bounded completions that compare two apertures on a
common refinement. This yields the doubly bounded forms of Lemmas 5.4–5.7
and the equivalence relation given by common annular blowups.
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

private abbrev dbObject (k : ℕ) := (muRVdb M₀ S).Obj k

private structure AnnularPiece (d : ℕ) where
  source : dbObject (S := S) (d + 1)
  coord : Fin (d + 1)
  finiteDelete : FiniteDelete source.1 coord
  aperture : Aperture source.1
  annular : aperture.IsAnnular
  bounded : (elementaryBlowup source.1 coord finiteDelete aperture).IsDoublyBounded

private def AnnularPiece.changed {d : ℕ} (A : AnnularPiece (S := S) d) : dbObject (S := S) (d + 1) :=
  ⟨elementaryBlowup A.source.1 A.coord A.finiteDelete A.aperture, A.bounded⟩

private def dbTagged {k n : ℕ} (F : Fin n → dbObject (S := S) k) : dbObject (S := S) k :=
  ⟨tagSum (fun i => (F i).1), tagSum_isDoublyBounded (fun i => (F i).2)⟩

private theorem dbTagged_lpcls {k n : ℕ} (I : RVAlgebraInputs S) (F : Fin n → dbObject (S := S) k) :
    (muRVdb M₀ S).lpcls (dbTagged F) = ∑ i, (muRVdb M₀ S).lpcls (F i) :=
  lpcls_tagSum_db I F

private def DbStepPresentation {d : ℕ} (a b : (muRVdb M₀ S).LevelPlus (d + 1)) : Prop :=
  ∃ (n : ℕ) (R : dbObject (S := S) (d + 1)) (A : Fin n → AnnularPiece (S := S) d),
    a = (muRVdb M₀ S).lpcls R + (∑ i, (muRVdb M₀ S).lpcls (A i).source) ∧
    b = (muRVdb M₀ S).lpcls R + (∑ i, (muRVdb M₀ S).lpcls (A i).changed)

private theorem DbStepPresentation.ofStep {d : ℕ} (I : RVAlgebraInputs S)
    {U V : dbObject (S := S) (d + 1)} (h : DbBlowupStep U V) :
    DbStepPresentation ((muRVdb M₀ S).lpcls U) ((muRVdb M₀ S).lpcls V) := by
  obtain ⟨D, hD, hV⟩ := h
  let A (i : Fin D.n) : AnnularPiece (S := S) d :=
    ⟨D.sourcesDb (U := U) hD i, D.coord i, D.finiteDelete i, D.aperture i, (hD i).1,
      (D.changedDb (U := U) (hV ▸ V.2) i).2⟩
  exact ⟨D.n, D.remainingDb (U := U), A, D.source_lpcls_db I hD, D.result_lpcls_db I hV⟩

private theorem DbStepPresentation.realize {d : ℕ} (I : RVAlgebraInputs S)
    {U : dbObject (S := S) (d + 1)} {b : (muRVdb M₀ S).LevelPlus (d + 1)}
    (h : DbStepPresentation ((muRVdb M₀ S).lpcls U) b) :
    ∃ V, DbBlowupStep U V ∧ (muRVdb M₀ S).lpcls V = b := by
  obtain ⟨n, R, A, hU, hb⟩ := h
  let F : Fin (n + 1) → dbObject (S := S) (d + 1) := Fin.cons R (fun i => (A i).source)
  let X := dbTagged F
  have hF : X.1 = tagSum (Fin.cons R.1 (fun i => (A i).source.1)) := by
    change tagSum (fun i => (F i).1) = tagSum _
    apply congrArg tagSum
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  let D := BlowupData.ofFamily I R.1 (fun i => (A i).source.1)
    (fun i => (A i).coord) (fun i => (A i).finiteDelete) (fun i => (A i).aperture)
  have hAnn : D.IsAnnular := fun i => ⟨(A i).annular, (A i).source.2⟩
  let X' : dbObject (S := S) (d + 1) :=
    ⟨tagSum (Fin.cons R.1 (fun i => (A i).source.1)), hF ▸ X.2⟩
  let Y : dbObject (S := S) (d + 1) := ⟨D.result, by
    apply tagSum_isDoublyBounded
    exact Fin.cases (D.remainingDb (U := X')).2 (fun i => (A i).bounded)⟩
  have hDR : (muRVdb M₀ S).lpcls (D.remainingDb (U := X')) = (muRVdb M₀ S).lpcls R :=
    GradedScissors.lpcls_eq_of_iso (C := muRVdb M₀ S)
      (BlowupData.remaining_ofFamily I R.1 (fun i => (A i).source.1) _ _ _)
  have hX : (muRVdb M₀ S).lpcls X' = (muRVdb M₀ S).lpcls U := by
    have he : X' = X := Subtype.ext hF.symm
    rw [he, dbTagged_lpcls I F, Fin.sum_univ_succ, hU]
    rfl
  obtain ⟨V, hV, hv⟩ := dbStep_transport I hX
    (show DbBlowupStep X' Y from ⟨D, hAnn, rfl⟩)
  refine ⟨V, hV, ?_⟩
  rw [hv, D.result_lpcls_db I (U := X') (V := Y) rfl, hDR, hb]
  rfl

private theorem DbStepPresentation.refl {d : ℕ} (U : dbObject (S := S) (d + 1)) :
    DbStepPresentation ((muRVdb M₀ S).lpcls U) ((muRVdb M₀ S).lpcls U) :=
  ⟨0, U, Fin.elim0, by simp, by simp⟩

private theorem DbStepPresentation.zero {d : ℕ} :
    DbStepPresentation (S := S) (d := d) 0 0 := by
  let Z : dbObject (S := S) (d + 1) := ⟨emptyObj (d + 1), emptyObj_isDoublyBounded _⟩
  have hz : (muRVdb M₀ S).lpcls Z = 0 :=
    GradedScissors.lpcls_eq_zero (C := muRVdb M₀ S) (emptyObj_carrier _)
  simpa only [hz] using DbStepPresentation.refl Z

private theorem DbStepPresentation.single {d : ℕ} (A : AnnularPiece (S := S) d) :
    DbStepPresentation ((muRVdb M₀ S).lpcls A.source) ((muRVdb M₀ S).lpcls A.changed) := by
  let Z : dbObject (S := S) (d + 1) := ⟨emptyObj (d + 1), emptyObj_isDoublyBounded _⟩
  have hz : (muRVdb M₀ S).lpcls Z = 0 :=
    GradedScissors.lpcls_eq_zero (C := muRVdb M₀ S) (emptyObj_carrier _)
  exact ⟨1, Z, fun _ => A, by simp [hz], by simp [hz]⟩

private theorem DbStepPresentation.add {d : ℕ} (I : RVAlgebraInputs S)
    {a b c e : (muRVdb M₀ S).LevelPlus (d + 1)}
    (h : DbStepPresentation a b) (h' : DbStepPresentation c e) :
    DbStepPresentation (a + c) (b + e) := by
  obtain ⟨n, R, A, ha, hb⟩ := h
  obtain ⟨m, T, B, hc, he⟩ := h'
  refine ⟨n + m, dbTagged ![R, T], Fin.addCases A B, ?_, ?_⟩ <;>
    simp only [ha, hb, hc, he, dbTagged_lpcls I, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right] <;> ac_rfl

private theorem DbStepPresentation.sum {J : Type*} {d : ℕ} (I : RVAlgebraInputs S)
    {a b : J → (muRVdb M₀ S).LevelPlus (d + 1)} (s : Finset J)
    (h : ∀ i ∈ s, DbStepPresentation (a i) (b i)) :
    DbStepPresentation (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (DbStepPresentation.zero (S := S) (d := d))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add I (ih fun j hj => h j (Finset.mem_insert_of_mem hj))


private theorem BlowupData.changedOn_bounded {d : ℕ} {U : MuRVObject M₀ S (d + 1)}
    (D : BlowupData U) (i : Fin D.n) {A : Set (Fin U.arity → RV0 O)} (hA : isRVSet M₀ S A)
    (hB : (D.changed i).IsDoublyBounded) : (D.changedOn i hA).IsDoublyBounded := by
  let Z := D.sourceOn i hA
  let t := D.apertureOn i hA
  let V := D.source i
  let r := D.aperture i
  obtain ⟨γ, hγ⟩ := hB
  refine ⟨γ, fun w j => ?_⟩
  let z := blowupBase Z t w
  let x : V.carrier := ⟨z.val, D.preimage_subset i A z.property⟩
  let w' : (D.changed i).carrier := ⟨w.val, x, blowupBase_val Z t w, w.property.choose_spec.2⟩
  have hx : blowupBase V r w' = x := by
    apply Subtype.ext
    exact (blowupBase_val V r w').trans (blowupBase_val Z t w).symm
  have hl : (D.changed i).label w' = (D.changedOn i hA).label w := by
    change Function.update (V.label (blowupBase V r w')) (D.coord i)
      (w.val (multiplierIndex V.arity) * V.label (blowupBase V r w') (D.coord i)) =
      Function.update (V.label x) (D.coord i) (w.val (multiplierIndex V.arity) * V.label x (D.coord i))
    rw [hx]
  have h := hγ w' j
  change |labelValue O ((D.changed i).label w' j)| ≤ γ at h
  rw [hl] at h
  exact h

private def BlowupData.annularPieceOn {d : ℕ} {U : dbObject (S := S) (d + 1)}
    (D : BlowupData U.1) (hD : D.IsAnnular) (hDb : D.result.IsDoublyBounded)
    (i : Fin D.n) {A : Set (Fin U.1.arity → RV0 O)} (hA : isRVSet M₀ S A) :
    AnnularPiece (S := S) d where
  source := ⟨D.sourceOn i hA, MuRVObject.restrict_isDoublyBounded (hD i).2 _ _ _⟩
  coord := D.coord i
  finiteDelete := D.sourceOn_delete i hA
  aperture := D.apertureOn i hA
  annular x := (hD i).1 ⟨x.val, D.preimage_subset i _ x.property⟩
  bounded := D.changedOn_bounded i hA (D.changedDb (U := U) hDb i).2

private def BlowupData.exteriorDb {d : ℕ} {U : dbObject (S := S) (d + 1)}
    (D E : BlowupData U.1) : dbObject (S := S) (d + 1) :=
  ⟨D.exterior E, MuRVObject.restrict_isDoublyBounded U.2 _ _ _⟩

private theorem BlowupData.intersect_remaining_lpcls_db {d : ℕ} (I : RVAlgebraInputs S)
    {U : dbObject (S := S) (d + 1)} (D E : BlowupData U.1)
    (hE : E.IsAnnular) (hEb : E.result.IsDoublyBounded) :
    (muRVdb M₀ S).lpcls (D.remainingDb (U := U)) =
      (muRVdb M₀ S).lpcls (D.exteriorDb (U := U) E) +
      ∑ i, (muRVdb M₀ S).lpcls (E.annularPieceOn (U := U) hE hEb i D.remaining.definable).source := by
  let F : Fin (E.n + 1) → dbObject (S := S) (d + 1) := Fin.cons (D.exteriorDb (U := U) E)
    (fun i => (E.annularPieceOn (U := U) hE hEb i D.remaining.definable).source)
  have h := db_class_of_ordinary_sum I (D.remainingDb (U := U)) F (by
    rw [Fin.sum_univ_succ]
    exact D.intersect_remaining_lpcls I E)
  rwa [Fin.sum_univ_succ] at h

private theorem BlowupData.changed_partition_lpcls_db {d : ℕ} (I : RVAlgebraInputs S)
    {U : dbObject (S := S) (d + 1)} (D E : BlowupData U.1)
    (hD : D.IsAnnular) (hDb : D.result.IsDoublyBounded) (i : Fin D.n) :
    (muRVdb M₀ S).lpcls (D.changedDb (U := U) hDb i) =
      (muRVdb M₀ S).lpcls (D.annularPieceOn (U := U) hD hDb i E.remaining.definable).changed +
        ∑ j, (muRVdb M₀ S).lpcls (D.annularPieceOn (U := U) hD hDb i (E.definable j)).changed := by
  let F (j : Fin (E.n + 1)) := (D.annularPieceOn (U := U) hD hDb i (E.piece_def j)).changed
  have h := db_class_of_ordinary_sum I (D.changedDb (U := U) hDb i) F (D.changed_partition I E i)
  rwa [Fin.sum_univ_succ] at h

private theorem lpcls_restrict_range {k : ℕ} (I : RVAlgebraInputs S)
    {U V : MuRVObject M₀ S k} (f : U.carrier → V.carrier)
    (hdef : SortedDefinableOver M₀ S.carrier
      (rvGraph (X := CanonicalSort O) fun x => (f x).val))
    (hinj : Function.Injective f) (hlab : ∀ x, V.label (f x) = U.label x)
    (hform : ∀ x, V.form (f x) = U.form x) :
    (muRV M₀ S).lpcls
        (V.restrict (range (fun x => (f x).val)) (definable_range_of_rvGraph _ hdef)
          (by rintro _ ⟨x, rfl⟩; exact (f x).property)) =
      (muRV M₀ S).lpcls U := by
  let W := V.restrict (range (fun x => (f x).val)) (definable_range_of_rvGraph _ hdef)
    (by rintro _ ⟨x, rfl⟩; exact (f x).property)
  let e : U.carrier ≃ W.carrier := Equiv.ofInjective _ (Subtype.val_injective.comp hinj)
  exact ((muRV_lpcls_eq_iff I).mpr
    (rvHom_of_perm I.laws I.sat U W e hdef 1 (fun x => hlab x) (fun x => by
      change U.form x = V.form (f x) * residueRV O _
      rw [← hform x]
      simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, residueRV_one,
        mul_one (M := RV0 O)]))).symm

private theorem annularBlowup_split {d : ℕ} (I : RVAlgebraInputs S)
    (U : MuRVObject M₀ S (d + 1)) (j : Fin (d + 1)) (hj : FiniteDelete U j)
    (t : Aperture U) :
    (muRV M₀ S).lpcls (elementaryBlowup U j hj t) =
      (muRV M₀ S).lpcls (shellObj U j hj t) + (muRV M₀ S).lpcls (markedObj U j hj t) := by
  let A := shellObj U j hj t
  let C := markedObj U j hj t
  obtain ⟨hdisj, hcover⟩ := shell_mark_partition U j hj t
  exact GradedScissors.lpcls_eq_add (C := muRV M₀ S)
    ⟨A.carrier, C.carrier, A.definable, C.definable, inter_subset_left, inter_subset_left,
      hdisj, hcover, muRV_isomorphic_refl I.laws I.sat _, muRV_isomorphic_refl I.laws I.sat _⟩

private theorem annular_aperture_bound {d : ℕ} {U : MuRVObject M₀ S (d + 1)}
    (hU : U.IsDoublyBounded) (j : Fin (d + 1)) (hj : FiniteDelete U j)
    (t : Aperture U) (ht : t.IsAnnular) (hB : (elementaryBlowup U j hj t).IsDoublyBounded) :
    ∃ γ : O.ValueGroup, γ ≠ 0 ∧ ∀ x, γ ≤ unsignedValue O (t.point x) := by
  obtain ⟨β, hβ⟩ := hU
  obtain ⟨δ, hδ⟩ := hB
  let γ : O.ValueGroupˣ := Additive.toMul (-(δ + β))
  refine ⟨γ.val, Units.ne_zero γ, fun x => ?_⟩
  let y := markedAt (hj := hj) ht x
  let w : (elementaryBlowup U j hj t).carrier := ⟨y.val, y.property.1⟩
  let p := markedPoint O (t.point x)
  have hl := hδ w j
  change |labelValue O (Function.update (U.label (markedBase y)) j
    (y.val (multiplierIndex U.arity) * U.label (markedBase y) j) j)| ≤ δ at hl
  have hmy : y.val (multiplierIndex U.arity) = p := by
    rw [markedObj_multiplier y]
    change markedPoint O (t.point (markedBase y)) = p
    rw [markedBase_markedAt]
  rw [Function.update_self, hmy, show markedBase y = x from markedBase_markedAt ht x,
    labelValue_mul (markedPoint_ne_zero (ht x)) (U.nonzero x j)] at hl
  have hp : -(δ + β) ≤ labelValue O p := by
    have h := (abs_le.mp hl).1
    have hx := (abs_le.mp (hβ x j)).2
    calc
      -(δ + β) = -δ - β := by abel
      _ ≤ -δ - labelValue O (U.label x j) := sub_le_sub_left hx _
      _ ≤ labelValue O p := sub_le_iff_le_add.mpr h
  have hp' : γ.val ≤ unsignedValue O p := by
    change γ ≤ (signedLabel O hO.out p).2 at hp
    rw [← Units.val_le_val, signedLabel_snd (markedPoint_ne_zero (ht x))] at hp
    exact hp
  exact hp'.trans_eq (markedPoint_value (t.point x))

private def annularCompletionAperture {d : ℕ} {U : MuRVObject M₀ S (d + 1)}
    {j : Fin (d + 1)} {hj : FiniteDelete U j} (r t : Aperture U) (hr : r.IsAnnular)
    (hle : ∀ x, unsignedValue O (t.point x) ≤ unsignedValue O (r.point x)) :
    Aperture (markedObj U j hj r) where
  point y := t.point (markedBase y) / y.val (multiplierIndex U.arity)
  graph := by
    let A := markedObj U j hj r
    have hid := definable_identity_label M₀ S A.definable
    have hb : SortedDefinableOver M₀ S.carrier
        (rvGraph (X := CanonicalSort O) fun y : A.carrier => (markedBase y).val) := by
      have hproj : (fun y : A.carrier => (markedBase y).val) =
          (fun y : A.carrier => y.val ∘ Fin.castAdd 2) :=
        funext fun y => blowupBase_val U r ⟨y.val, y.property.1⟩
      rw [hproj]
      exact rvGraph_comp_coords (fun y : A.carrier => y.val) hid (Fin.castAdd 2)
    let g (x : U.carrier) : (univ : Set (Fin 1 → RV0 O)) := ⟨fun _ => t.point x, mem_univ _⟩
    exact rvGraph_scalar_op
      (definable_rvGraph_comp (fun y : A.carrier => markedBase y) g hb t.graph)
      (rvGraph_comp_coords _ hid (fun _ : Fin 1 => multiplierIndex U.arity))
      (fun a b => a / b) (fun i j l => isRVSet_div i j l)
  nonneg y := by
    let p : RV0 O := y.val (multiplierIndex U.arity)
    change unsignedValue O (t.point (markedBase y) / p) ≤ 1
    have hmark : p = markedPoint O (r.point (markedBase y)) := markedObj_multiplier y
    have hp₀ : p ≠ 0 := hmark ▸ markedPoint_ne_zero (hr (markedBase y))
    have hp : unsignedValue O p = unsignedValue O (r.point (markedBase y)) :=
      (congrArg (unsignedValue O) hmark).trans (markedPoint_value _)
    have hprod := congrArg (unsignedValue O) (mul_div_cancel₀ (G₀ := RV0 O)
      (t.point (markedBase y)) hp₀)
    rw [map_mul] at hprod
    apply (mul_le_mul_iff_of_pos_left (pos_iff_ne_zero.mpr (unsignedValue_ne_zero O hp₀))).mp
    rw [hprod, mul_one, hp]
    exact hle (markedBase y)

private theorem completion_mul_mem {p t s e : RV0 O} (hp : p ≠ 0) (ht : t ≠ 0)
    (hp₁ : unsignedValue O p ≤ 1)
    (hmark : p * markedPoint O (t / p) = markedPoint O t) :
    (s, e) ∈ multiplierSet O (t / p) ↔
      (p * s, e) ∈ multiplierSet O t ∧
        (e = 0 ∨ unsignedValue O (p * s) < unsignedValue O p) := by
  classical
  have hpv := pos_iff_ne_zero.mpr (unsignedValue_ne_zero O hp)
  have hq : unsignedValue O p * unsignedValue O (t / p) = unsignedValue O t := by
    rw [← map_mul, mul_div_cancel₀ (G₀ := RV0 O) t hp]
  by_cases he : e = 0
  · subst e
    rw [multiplier_mark_iff, multiplier_mark_iff]
    simp only [true_or, and_true]
    rw [← hmark]
    exact ⟨fun ⟨_, hs⟩ => ⟨ht, congrArg (p * ·) hs⟩,
      fun ⟨_, hs⟩ => ⟨div_ne_zero (G₀ := RV0 O) ht hp,
        (rv_mul_div_cancel_left O hp s).symm.trans
          ((congrArg (fun q : RV0 O => q / p) hs).trans (rv_mul_div_cancel_left O hp _))⟩⟩
  by_cases he' : e = 1
  · subst e
    rw [multiplier_shell_iff, multiplier_shell_iff]
    simp only [rv_one_ne_zero, false_or, map_mul]
    constructor
    · rintro ⟨hs, hlo, hhi⟩
      have hsmall : unsignedValue O p * unsignedValue O s < unsignedValue O p := by
        simpa only [mul_one] using mul_lt_mul_of_pos_left hhi hpv
      exact ⟨⟨mul_ne_zero hp hs, hq ▸ mul_le_mul_of_nonneg_left hlo hpv.le,
        hsmall.trans_le hp₁⟩, hsmall⟩
    · rintro ⟨⟨hs, hlo, -⟩, hsmall⟩
      have hs' : s ≠ 0 := by
        intro h
        apply unsignedValue_ne_zero O hs
        rw [map_mul, h, map_zero, mul_zero]
      exact ⟨hs',
        (mul_le_mul_iff_of_pos_left hpv).mp (hq.symm ▸ hlo),
        (mul_lt_mul_iff_of_pos_left hpv).mp (by simpa only [mul_one] using hsmall)⟩
  · exact ⟨fun h => ((multiplier_tag h).elim he he').elim,
      fun h => ((multiplier_tag h.1).elim he he').elim⟩

private theorem annular_completion_presentation {d : ℕ} (I : RVAlgebraInputs S)
    (U : dbObject (S := S) (d + 1)) (j : Fin (d + 1)) (hj : FiniteDelete U.1 j)
    (r t : Aperture U.1) (hr : r.IsAnnular) (ht : t.IsAnnular)
    (hBr : (elementaryBlowup U.1 j hj r).IsDoublyBounded)
    (hBt : (elementaryBlowup U.1 j hj t).IsDoublyBounded)
    (hle : ∀ x, unsignedValue O (t.point x) ≤ unsignedValue O (r.point x))
    (heq : ∀ x, unsignedValue O (t.point x) = unsignedValue O (r.point x) →
      markedPoint O (t.point x) = markedPoint O (r.point x)) :
    DbStepPresentation ((muRVdb M₀ S).lpcls ⟨elementaryBlowup U.1 j hj r, hBr⟩)
      ((muRVdb M₀ S).lpcls ⟨elementaryBlowup U.1 j hj t, hBt⟩) := by
  let V := U.1
  let C := elementaryBlowup V j hj t
  let A := markedObj V j hj r
  let a := annularCompletionAperture (hj := hj) r t hr hle
  let p (y : A.carrier) := y.val (multiplierIndex V.arity)
  let i := multiplierIndex V.arity
  let e := multiplierTagIndex V.arity
  let b := multiplierIndex A.arity
  let c := multiplierTagIndex A.arity
  have hp (y : A.carrier) : p y = markedPoint O (r.point (markedBase y)) :=
    markedObj_multiplier y
  have hp₀ (y : A.carrier) : p y ≠ 0 := hp y ▸ markedPoint_ne_zero (hr (markedBase y))
  have hpv (y : A.carrier) : unsignedValue O (p y) = unsignedValue O (r.point (markedBase y)) :=
    (congrArg (unsignedValue O) (hp y)).trans (markedPoint_value _)
  have hp₁ (y : A.carrier) : unsignedValue O (p y) ≤ 1 :=
    (hpv y).trans_le (r.nonneg (markedBase y))
  have ha : a.IsAnnular := fun y => div_ne_zero (G₀ := RV0 O) (ht (markedBase y)) (hp₀ y)
  have hprod (y : A.carrier) : p y * a.point y = t.point (markedBase y) :=
    mul_div_cancel₀ (G₀ := RV0 O) _ (hp₀ y)
  have hv (y : A.carrier) :
      unsignedValue O (p y) * unsignedValue O (a.point y) =
        unsignedValue O (t.point (markedBase y)) := by
    rw [← map_mul, hprod]
  have hmark (y : A.carrier) :
      p y * markedPoint O (a.point y) = markedPoint O (t.point (markedBase y)) := by
    classical
    by_cases h : unsignedValue O (a.point y) = 1
    · have hval := hv y
      rw [h, mul_one, hpv y] at hval
      rw [show markedPoint O (a.point y) = 1 from ite_eq_left h, mul_one (M := RV0 O)]
      exact (hp y).trans (heq (markedBase y) hval.symm).symm
    · have hlt := lt_of_le_of_ne (a.nonneg y) h
      have ht' : unsignedValue O (t.point (markedBase y)) < 1 := by
        rw [← hv y]
        have hpos := pos_iff_ne_zero.mpr (unsignedValue_ne_zero O (hp₀ y))
        have he : unsignedValue O (p y) * unsignedValue O (a.point y) < unsignedValue O (p y) := by
          simpa only [mul_one] using mul_lt_mul_of_pos_left hlt hpos
        exact he.trans_le (hp₁ y)
      simpa only [markedPoint, ite_eq_right h, ite_eq_right ht'.ne] using hprod y
  have hmul (y : A.carrier) (s tag : RV0 O) :
      (s, tag) ∈ multiplierSet O (a.point y) ↔
        (p y * s, tag) ∈ multiplierSet O (t.point (markedBase y)) ∧
          (tag = 0 ∨ unsignedValue O (p y * s) < unsignedValue O (p y)) :=
    completion_mul_mem (hp₀ y) (ht (markedBase y)) (hp₁ y) (hmark y)
  obtain ⟨γ, hγ, hγt⟩ := annular_aperture_bound U.2 j hj t ht hBt
  let T : AnnularPiece (S := S) d :=
    { source := ⟨A, MuRVObject.restrict_isDoublyBounded hBr _ _ _⟩
      coord := j
      finiteDelete := markedObj_finiteDelete hj r
      aperture := a
      annular := ha
      bounded := elementaryBlowup_isDoublyBounded
        (MuRVObject.restrict_isDoublyBounded hBr _ _ _) j (markedObj_finiteDelete hj r) a ha
        ⟨γ, hγ, fun y => (hγt (markedBase y)).trans (by
          rw [← hv y]
          simpa only [one_mul] using mul_le_mul_of_nonneg_right (hp₁ y)
            (zero_le : 0 ≤ unsignedValue O (a.point y)))⟩ }
  let R : dbObject (S := S) (d + 1) :=
    ⟨shellObj V j hj r, MuRVObject.restrict_isDoublyBounded hBr _ _ _⟩
  let B := T.changed.1
  let y (w : B.carrier) := blowupBase A a w
  let x (w : B.carrier) := markedBase (y w)
  let f (w : R.1.carrier) : C.carrier := by
    let u : blowupCarrier V r := ⟨w.val, w.property.1⟩
    have hw : (w.val i, w.val e) ∈ multiplierSet O (r.point (blowupBase V r u)) :=
      u.property.choose_spec.2
    rw [w.property.2, multiplier_shell_iff] at hw
    exact ⟨w.val, blowupBase V r u, blowupBase_val V r u, by
      rw [w.property.2, multiplier_shell_iff]
      exact ⟨hw.1, (hle _).trans hw.2.1, hw.2.2⟩⟩
  let g (w : B.carrier) : C.carrier :=
    blowup_point V t (x w) (p (y w) * w.val b) (w.val c)
      (((hmul (y w) (w.val b) (w.val c)).mp w.property.choose_spec.2).1)
  have hfb (w : R.1.carrier) : blowupBase V t (f w) = blowupBase V r ⟨w.val, w.property.1⟩ :=
    Subtype.ext ((blowupBase_val V t (f w)).trans (blowupBase_val V r ⟨w.val, w.property.1⟩).symm)
  have hgb (w : B.carrier) : blowupBase V t (g w) = x w := blowupBase_point _ _ _ _ _ _
  have hgm (w : B.carrier) : (g w).val i = p (y w) * w.val b := by
    change Fin.append (x w).val ![p (y w) * w.val b, w.val c] i = _
    simp only [i, Fin.append_right, Matrix.cons_val_zero]
  have hge (w : B.carrier) : (g w).val e = w.val c := by
    change Fin.append (x w).val ![p (y w) * w.val b, w.val c] e = _
    simp only [e, Fin.append_right, Matrix.cons_val_one, Matrix.cons_val_zero]
  have hfdef : SortedDefinableOver M₀ S.carrier
      (rvGraph (X := CanonicalSort O) fun w => (f w).val) :=
    definable_identity_label M₀ S R.1.definable
  have hgdef : SortedDefinableOver M₀ S.carrier
      (rvGraph (X := CanonicalSort O) fun w => (g w).val) := by
    let J := Fin B.arity ⊕ Fin C.arity
    let base (l : Fin V.arity) : J := .inl (Fin.castAdd 2 (Fin.castAdd 2 l))
    let h := isRVSet_inter (isRVSet_precomp (M := M₀) (S := S) Sum.inl B.definable)
      (isRVSet_inter (isRVSet_iInter (S := S) fun l =>
        isRVSet_eq (base l) (.inr (Fin.castAdd 2 l)))
        (isRVSet_inter (isRVSet_mul (.inl (Fin.castAdd 2 i)) (.inl b) (.inr i))
          (isRVSet_eq (.inr e) (.inl c))))
    change isRVSet M₀ S {z : J → RV0 O | ∃ w : B.carrier, w.val = z ∘ Sum.inl ∧
      (g w).val = z ∘ Sum.inr}
    convert h using 1
    ext z
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
    change (∃ w : B.carrier, w.val = z ∘ Sum.inl ∧ (g w).val = z ∘ Sum.inr) ↔
      (z ∘ Sum.inl ∈ B.carrier ∧
        (∀ l : Fin V.arity, z (base l) = z (.inr (Fin.castAdd 2 l))) ∧
        z (.inr i) = z (.inl (Fin.castAdd 2 i)) * z (.inl b) ∧ z (.inr e) = z (.inl c))
    have hbase (w : B.carrier) (l : Fin V.arity) :
        (g w).val (Fin.castAdd 2 l) = w.val (Fin.castAdd 2 (Fin.castAdd 2 l)) := by
      exact (congrFun (blowupBase_val V t (g w)) l).symm.trans
        ((congrArg (fun u : V.carrier => u.val l) (hgb w)).trans
          ((congrFun (blowupBase_val V r ⟨(y w).val, (y w).property.1⟩) l).trans
            (congrFun (blowupBase_val A a w) (Fin.castAdd 2 l))))
    have hmult (w : B.carrier) :
        (g w).val i = w.val (Fin.castAdd 2 i) * w.val b := by
      rw [hgm]
      exact congrArg (fun q => q * w.val b) (congrFun (blowupBase_val A a w) i)
    constructor
    · rintro ⟨w, hw, hg⟩
      exact ⟨hw ▸ w.property, fun l =>
        (congrFun hw _).symm.trans ((hbase w l).symm.trans (congrFun hg _)),
        (congrFun hg _).symm.trans ((hmult w).trans
          (congrArg₂ (· * ·) (congrFun hw _) (congrFun hw _))),
        (congrFun hg _).symm.trans ((hge w).trans (congrFun hw _))⟩
    · rintro ⟨hw, hb, hm, he⟩
      let w : B.carrier := ⟨_, hw⟩
      refine ⟨w, rfl, funext (Fin.addCases (fun l => ?_) (Fin.cases ?_ fun l => ?_))⟩
      · exact (hbase w l).trans (hb l)
      · exact (hmult w).trans hm.symm
      · rw [Fin.fin_one_eq_zero l]
        exact (hge w).trans he.symm
  have hfi : Function.Injective f :=
    fun _ _ h => Subtype.ext (congrArg (fun v : C.carrier => v.val) h)
  have hgi : Function.Injective g := by
    intro w w' h
    have hx := (hgb w).symm.trans ((congrArg (blowupBase V t) h).trans (hgb w'))
    have hy : y w = y w' := markedBase_injective hx
    have hm := congrArg (fun z : C.carrier => z.val i) h
    rw [hgm, hgm, ← hy] at hm
    have he := congrArg (fun z : C.carrier => z.val e) h
    rw [hge, hge] at he
    have hm' := congrArg (fun q : RV0 O => q / p (y w)) hm
    simp only [rv_mul_div_cancel_left O (hp₀ (y w))] at hm'
    exact blowup_point_ext hy hm' he
  let D := range fun w => (f w).val
  let F := range fun w => (g w).val
  have hd := definable_range_of_rvGraph _ hfdef
  have hf := definable_range_of_rvGraph _ hgdef
  have hdC : D ⊆ C.carrier := by rintro _ ⟨w, rfl⟩; exact (f w).property
  have hfC : F ⊆ C.carrier := by rintro _ ⟨w, rfl⟩; exact (g w).property
  have houter (w : R.1.carrier) : (f w).val e = 1 ∧
      unsignedValue O (r.point (blowupBase V t (f w))) ≤ unsignedValue O ((f w).val i) := by
    rw [hfb]
    let u : blowupCarrier V r := ⟨w.val, w.property.1⟩
    have hw : (w.val i, w.val e) ∈ multiplierSet O (r.point (blowupBase V r u)) :=
      u.property.choose_spec.2
    rw [w.property.2, multiplier_shell_iff] at hw
    exact ⟨w.property.2, hw.2.1⟩
  have hinner (w : B.carrier) : (g w).val e = 0 ∨ unsignedValue O ((g w).val i) <
      unsignedValue O (r.point (blowupBase V t (g w))) := by
    rw [hgb, hgm, hge, ← hpv (y w)]
    exact ((hmul (y w) (w.val b) (w.val c)).mp w.property.choose_spec.2).2
  have hdisj : Disjoint D F := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨w, rfl⟩ ⟨w', h⟩
    rcases (show g w' = f w from Subtype.ext h) ▸ hinner w' with h' | h'
    · exact rv_one_ne_zero ((houter w).1.symm.trans h')
    · exact (not_lt_of_ge (houter w).2) h'
  have hcover : D ∪ F = C.carrier := by
    apply Subset.antisymm (union_subset hdC hfC)
    intro v hv'
    let w : C.carrier := ⟨v, hv'⟩
    let u := blowupBase V t w
    have hm : (w.val i, w.val e) ∈ multiplierSet O (t.point u) := w.property.choose_spec.2
    by_cases h : w.val e = 1 ∧ unsignedValue O (r.point u) ≤ unsignedValue O (w.val i)
    · have hw := hm
      rw [h.1, multiplier_shell_iff] at hw
      have hv'' : v ∈ blowupCarrier V r := by
        refine ⟨u, blowupBase_val V t w, ?_⟩
        change (w.val i, w.val e) ∈ multiplierSet O (r.point u)
        rw [h.1, multiplier_shell_iff]
        exact ⟨hw.1, h.2, hw.2.2⟩
      exact Or.inl ⟨⟨v, hv'', h.1⟩, rfl⟩
    · let z : A.carrier := markedAt hr u
      have hz : markedBase z = u := markedBase_markedAt hr u
      have hinner' : w.val e = 0 ∨ unsignedValue O (w.val i) < unsignedValue O (p z) := by
        rw [hpv, hz]
        exact (multiplier_tag hm).imp id (fun he => lt_of_not_ge (fun hl => h ⟨he, hl⟩))
      have hcancel : p z * (w.val i / p z) = w.val i :=
        mul_div_cancel₀ (G₀ := RV0 O) _ (hp₀ z)
      have hs : (w.val i / p z, w.val e) ∈ multiplierSet O (a.point z) := by
        apply (hmul z _ _).mpr
        rw [hcancel, hz]
        exact ⟨hm, hinner'⟩
      let w' : B.carrier := blowup_point A a z (w.val i / p z) (w.val e) hs
      have hy : y w' = z := blowupBase_point _ _ _ _ _ hs
      have hw' : g w' = w := by
        apply blowup_point_ext ((hgb w').trans ((congrArg markedBase hy).trans hz))
        · rw [hgm, hy]
          change p z * Fin.append z.val ![w.val i / p z, w.val e] b = w.val i
          simpa only [b, Fin.append_right, Matrix.cons_val_zero] using hcancel
        · rw [hge]
          change Fin.append z.val ![w.val i / p z, w.val e] c = w.val e
          simp only [c, Fin.append_right, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact Or.inr ⟨w', congrArg (fun z : C.carrier => z.val) hw'⟩
  have hfLab (w : R.1.carrier) : C.label (f w) = R.1.label w := by
    change Function.update (V.label (blowupBase V t (f w))) j _ =
      Function.update (V.label (blowupBase V r ⟨w.val, w.property.1⟩)) j _
    rw [hfb]
    rfl
  have hgLab (w : B.carrier) : C.label (g w) = B.label w := by
    change Function.update (V.label (blowupBase V t (g w))) j
        ((g w).val i * V.label (blowupBase V t (g w)) j) =
      Function.update (Function.update (V.label (x w)) j (p (y w) * V.label (x w) j)) j
        (w.val b * Function.update (V.label (x w)) j (p (y w) * V.label (x w) j) j)
    rw [hgb, hgm]
    funext l
    by_cases hl : l = j
    · subst l
      simp only [Function.update_self]
      rw [mul_comm (G := RV0 O) (p (y w)), mul_assoc (G := RV0 O)]
    · simp only [Function.update_of_ne hl]
  have hd' := lpcls_restrict_range I f hfdef hfi hfLab (fun w => congrArg V.form (hfb w))
  have hf' := lpcls_restrict_range I g hgdef hgi hgLab (fun w => congrArg V.form (hgb w))
  have hcut : (muRV M₀ S).IsCut C (C.restrict D hd hdC) (C.restrict F hf hfC) :=
    ⟨D, F, hd, hf, hdC, hfC, hdisj, hcover, muRV_isomorphic_refl I.laws I.sat _,
      muRV_isomorphic_refl I.laws I.sat _⟩
  let Cr : dbObject (S := S) (d + 1) := ⟨elementaryBlowup V j hj r, hBr⟩
  let Ct : dbObject (S := S) (d + 1) := ⟨C, hBt⟩
  have hCr := db_class_of_ordinary_sum I Cr ![R, T.source] (by
    simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using
      annularBlowup_split I V j hj r)
  have hCt := db_class_of_ordinary_sum I Ct ![R, T.changed] (by
    rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact (GradedScissors.lpcls_eq_add hcut).trans (congrArg₂ (· + ·) hd' hf'))
  change DbStepPresentation ((muRVdb M₀ S).lpcls Cr) ((muRVdb M₀ S).lpcls Ct)
  rw [hCr, hCt]
  simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using
    (DbStepPresentation.refl R).add I (DbStepPresentation.single T)

private def AnnularPiece.restrict {d : ℕ} (A : AnnularPiece (S := S) d)
    {C : Set (Fin A.source.1.arity → RV0 O)} (hC : isRVSet M₀ S C)
    (hCA : C ⊆ A.source.1.carrier) :
    AnnularPiece (S := S) d where
  source := ⟨A.source.1.restrict C hC hCA, MuRVObject.restrict_isDoublyBounded A.source.2 C hC hCA⟩
  coord := A.coord
  finiteDelete := finiteDelete_restrict A.finiteDelete hC hCA
  aperture := restrictAperture A.aperture hC hCA
  annular x := A.annular ⟨x.val, hCA x.property⟩
  bounded := elementaryBlowup_isDoublyBounded
    (MuRVObject.restrict_isDoublyBounded A.source.2 C hC hCA) A.coord
    (finiteDelete_restrict A.finiteDelete hC hCA) (restrictAperture A.aperture hC hCA)
    (fun x => A.annular ⟨x.val, hCA x.property⟩)
    (by
      obtain ⟨γ, hγ, h⟩ := annular_aperture_bound A.source.2 A.coord A.finiteDelete
        A.aperture A.annular A.bounded
      exact ⟨γ, hγ, fun x => h ⟨x.val, hCA x.property⟩⟩)

private theorem AnnularPiece.partition {d n : ℕ} (I : RVAlgebraInputs S)
    (A : AnnularPiece (S := S) d) (C : Fin n → Set (Fin A.source.1.arity → RV0 O))
    (hC : ∀ i, isRVSet M₀ S (C i)) (hd : Pairwise fun i j => Disjoint (C i) (C j))
    (hc : (⋃ i, C i) = A.source.1.carrier) :
    (muRVdb M₀ S).lpcls A.changed = ∑ i,
      (muRVdb M₀ S).lpcls (A.restrict (hC i) (hc ▸ subset_iUnion C i)).changed :=
  db_class_of_ordinary_sum I A.changed _ (lpcls_elementaryBlowup_partition I
    A.coord A.finiteDelete A.aperture C hC hd hc)

private def Aperture.pullback {k : ℕ} {U V : MuRVObject M₀ S k}
    (t : Aperture V) (F : U.Hom V) : Aperture U where
  point x := t.point (F.toEquiv x)
  graph := by
    let f (y : V.carrier) : (univ : Set (Fin 1 → RV0 O)) := ⟨fun _ => t.point y, mem_univ _⟩
    exact definable_rvGraph_comp F.toEquiv f F.definable t.graph
  nonneg x := t.nonneg (F.toEquiv x)

private theorem AnnularPiece.equal_value {d : ℕ} (I : RVAlgebraInputs S)
    (A B : AnnularPiece (S := S) d) (F : A.source.1.Hom B.source.1)
    (hval : ∀ x, unsignedValue O (A.aperture.point x) =
      unsignedValue O (B.aperture.point (F.toEquiv x))) :
    (muRVdb M₀ S).lpcls A.changed = (muRVdb M₀ S).lpcls B.changed := by
  obtain ⟨n, C, hC, hd, hc, hi⟩ :=
    exists_delete_partition I.toRVRegularityInputs A.source.1 A.coord A.finiteDelete
  let D (i : Fin n) := rvHomImage F (C i)
  have hD (i : Fin n) : isRVSet M₀ S (D i) := isRVSet_rvHomImage F (hC i)
  obtain ⟨hd', hc'⟩ := rvHomImage_partition F C hd hc
  rw [A.partition I C hC hd hc, B.partition I D hD hd' hc']
  refine Finset.sum_congr rfl fun i _ => GradedScissors.lpcls_eq_of_iso (C := muRVdb M₀ S) ?_
  let hCA : C i ⊆ A.source.1.carrier := hc ▸ subset_iUnion C i
  let hDB : D i ⊆ B.source.1.carrier := rvHomImage_subset F (C i)
  let A' := A.restrict (hC i) hCA
  let B' := B.restrict (hD i) hDB
  obtain ⟨G, hG⟩ := exists_restrict_rvHom I.toRVRegularityInputs F (C i) (hC i) hCA
  exact elementaryBlowup_annular_isomorphic_of_injective I G A'.coord B'.coord
    A'.finiteDelete B'.finiteDelete A'.aperture B'.aperture A'.annular B'.annular
    (fun x => (hval ⟨x.val, hCA x.property⟩).trans
      (congrArg (fun y : B.source.1.carrier => unsignedValue O (B.aperture.point y))
        (Subtype.ext (hG x))).symm)
    (fun x y he => Subtype.ext (congrArg (fun z : A.source.1.carrier => z.val)
      (hi i ⟨x.val, hCA x.property⟩ ⟨y.val, hCA y.property⟩ x.property y.property he)))

private theorem AnnularPiece.extend_to {d : ℕ} (I : RVAlgebraInputs S)
    (A B : AnnularPiece (S := S) d) (F : A.source.1.Hom B.source.1)
    (hlt : ∀ x, unsignedValue O (B.aperture.point (F.toEquiv x)) <
      unsignedValue O (A.aperture.point x)) :
    DbStepPresentation ((muRVdb M₀ S).lpcls A.changed) ((muRVdb M₀ S).lpcls B.changed) := by
  let t := B.aperture.pullback F
  have ht : t.IsAnnular := fun x => B.annular (F.toEquiv x)
  have hbound : ∃ γ : O.ValueGroup, γ ≠ 0 ∧ ∀ x, γ ≤ unsignedValue O (t.point x) := by
    obtain ⟨γ, hγ, h⟩ := annular_aperture_bound B.source.2 B.coord B.finiteDelete
      B.aperture B.annular B.bounded
    exact ⟨γ, hγ, fun x => h (F.toEquiv x)⟩
  let A' : AnnularPiece (S := S) d :=
    ⟨A.source, A.coord, A.finiteDelete, t, ht,
      elementaryBlowup_isDoublyBounded A.source.2 A.coord A.finiteDelete t ht hbound⟩
  have h := annular_completion_presentation I A.source A.coord A.finiteDelete
    A.aperture t A.annular ht A.bounded A'.bounded (fun x => (hlt x).le)
    (fun x hx => ((hlt x).ne hx).elim)
  change DbStepPresentation ((muRVdb M₀ S).lpcls A.changed) ((muRVdb M₀ S).lpcls A'.changed) at h
  rw [A'.equal_value I B F (fun _ => rfl)] at h
  exact h

private theorem isRVSet_nonzero_value_lt {J : Type} (i j : J) :
    isRVSet M₀ S {w : J → RV0 O | w i ≠ 0 ∧ w j ≠ 0 ∧
      unsignedValue O (w i) < unsignedValue O (w j)} := by
  let a : J ⊕ Bool := .inr false
  let b : J ⊕ Bool := .inr true
  have h := isRVSet_project (I := J) (J := Bool)
    (isRVSet_inter (isRVSet_mul (S := S) (.inl i) (.inl i) a)
      (isRVSet_inter (isRVSet_mul (.inl j) (.inl j) b) (isRVSet_pos_unsignedValue_lt a b)))
  convert h using 1
  ext w
  change (w i ≠ 0 ∧ w j ≠ 0 ∧ unsignedValue O (w i) < unsignedValue O (w j)) ↔
    ∃ z : Bool → RV0 O, z false = w i * w i ∧ z true = w j * w j ∧
      IsPositiveRV O (z false) ∧ IsPositiveRV O (z true) ∧ unsignedValue O (z false) < unsignedValue O (z true)
  constructor
  · rintro ⟨hi, hj, hv⟩
    refine ⟨fun n => if n then w j * w j else w i * w i, rfl, rfl,
      isPositiveRV_mul_self O hi, isPositiveRV_mul_self O hj, ?_⟩
    change unsignedValue O (w i * w i) < unsignedValue O (w j * w j)
    rw [map_mul, map_mul]
    exact mul_self_lt_mul_self zero_le hv
  · rintro ⟨z, ha, hb, hi, hj, hv⟩
    rw [ha, hb, map_mul, map_mul] at hv
    have hn (s : RV0 O) (hs : IsPositiveRV O (s * s)) : s ≠ 0 := by
      rintro rfl
      let rvOrder := rvLinearOrder O hO.out
      change IsPositiveRV O (0 : RV0 O) at hs
      exact lt_irrefl (0 : RV0 O) ((isPositiveRV_iff_pos O hO.out).mp hs)
    exact ⟨hn _ (ha ▸ hi), hn _ (hb ▸ hj), lt_of_mul_self_lt_mul_self₀ zero_le hv⟩

private def apertureComparison (i : Fin 3) (a b : O.ValueGroup) : Prop :=
  ![a < b, a = b, b < a] i

private theorem isRVSet_apertureComparison {k : ℕ} {U : MuRVObject M₀ S k}
    (r t : Aperture U) (hr : r.IsAnnular) (ht : t.IsAnnular) (i : Fin 3) :
    isRVSet M₀ S {w | ∃ hw : w ∈ U.carrier, apertureComparison i
      (unsignedValue O (r.point ⟨w, hw⟩)) (unsignedValue O (t.point ⟨w, hw⟩))} := by
  let J := Fin U.arity ⊕ Bool
  let a : J := .inr false
  let b : J := .inr true
  have hdef : isRVSet M₀ S {w : J → RV0 O | w a ≠ 0 ∧ w b ≠ 0 ∧
      apertureComparison i (unsignedValue O (w a)) (unsignedValue O (w b))} := by
    fin_cases i
    · exact isRVSet_nonzero_value_lt a b
    · exact ((isRVSet_eq_param (S := S) a 0 zero_mem_base).compl).inter
        (((isRVSet_eq_param (S := S) b 0 zero_mem_base).compl).inter (isRVSet_unsignedValue_eq a b))
    · convert isRVSet_nonzero_value_lt (S := S) b a using 1
      ext w
      exact ⟨fun h => ⟨h.2.1, h.1, h.2.2⟩, fun h => ⟨h.2.1, h.1, h.2.2⟩⟩
  have hr' := r.graph
  have ht' := t.graph
  rw [DegreeZero.rvGraph_form_eq] at hr' ht'
  have h := isRVSet_project (I := Fin U.arity) (J := Bool)
    (isRVSet_inter (isRVSet_precomp (Sum.elim Sum.inl (fun _ : Fin 1 => a)) hr')
      (isRVSet_inter (isRVSet_precomp (Sum.elim Sum.inl (fun _ : Fin 1 => b)) ht') hdef))
  convert h using 1
  ext w
  change (∃ hw : w ∈ U.carrier, apertureComparison i
      (unsignedValue O (r.point ⟨w, hw⟩)) (unsignedValue O (t.point ⟨w, hw⟩))) ↔
    ∃ z : Bool → RV0 O, (∃ hw : w ∈ U.carrier, z false = r.point ⟨w, hw⟩) ∧
      (∃ hw : w ∈ U.carrier, z true = t.point ⟨w, hw⟩) ∧ z false ≠ 0 ∧ z true ≠ 0 ∧
      apertureComparison i (unsignedValue O (z false)) (unsignedValue O (z true))
  constructor
  · rintro ⟨hw, he⟩
    exact ⟨fun n => if n then t.point ⟨w, hw⟩ else r.point ⟨w, hw⟩,
      ⟨hw, rfl⟩, ⟨hw, rfl⟩, hr _, ht _, he⟩
  · rintro ⟨_, ⟨hw, ha⟩, ⟨_, hb⟩, -, -, he⟩
    refine ⟨hw, ?_⟩
    rwa [ha, hb] at he

private theorem AnnularPiece.compare {d : ℕ} (I : RVAlgebraInputs S)
    (A B : AnnularPiece (S := S) d) (F : A.source.1.Hom B.source.1)
    (i : Fin 3) (hcmp : ∀ x, apertureComparison i (unsignedValue O (A.aperture.point x))
      (unsignedValue O (B.aperture.point (F.toEquiv x)))) :
    ∃ q, DbStepPresentation ((muRVdb M₀ S).lpcls A.changed) q ∧
      DbStepPresentation ((muRVdb M₀ S).lpcls B.changed) q := by
  fin_cases i
  · obtain ⟨G, hG⟩ := exists_symm_rvHom I F
    refine ⟨_, DbStepPresentation.refl A.changed, B.extend_to I A G (fun y => ?_)⟩
    have hy := hcmp (F.toEquiv.symm y)
    change unsignedValue O (A.aperture.point (F.toEquiv.symm y)) <
      unsignedValue O (B.aperture.point (F.toEquiv (F.toEquiv.symm y))) at hy
    rw [hG]
    simpa only [F.toEquiv.apply_symm_apply] using hy
  · refine ⟨_, DbStepPresentation.refl A.changed, ?_⟩
    rw [A.equal_value I B F hcmp]
    exact DbStepPresentation.refl B.changed
  · exact ⟨_, A.extend_to I B F hcmp, DbStepPresentation.refl B.changed⟩

/-- **Lemma 5.4**, in `μRV^db[k]`: if `[U] = [V]` and `U♭`, `V♭` are annular elementary blowups,
there are blowups `U♭♭`, `V♭♭` of `U♭`, `V♭` of length `1` with `[U♭♭] = [V♭♭]`. -/
theorem lemma_5_4_db (I : RVAlgebraInputs S) {d : ℕ} {U V : (muRVdb M₀ S).Obj (d + 1)}
    (h : (muRVdb M₀ S).lpcls U = (muRVdb M₀ S).lpcls V) (j j' : Fin (d + 1))
    (hj : FiniteDelete U.1 j) (hj' : FiniteDelete V.1 j') (t : Aperture U.1) (t' : Aperture V.1)
    (ht : t.IsAnnular) (ht' : t'.IsAnnular)
    (Ub Vb : (muRVdb M₀ S).Obj (d + 1)) (hUb : Ub.1 = elementaryBlowup U.1 j hj t)
    (hVb : Vb.1 = elementaryBlowup V.1 j' hj' t') :
    ∃ Ubb Vbb : (muRVdb M₀ S).Obj (d + 1), IsDbBlowupOfLength 1 Ub Ubb ∧
      IsDbBlowupOfLength 1 Vb Vbb ∧ (muRVdb M₀ S).lpcls Ubb = (muRVdb M₀ S).lpcls Vbb := by
  classical
  obtain ⟨F⟩ := (muRVdb_lpcls_eq_iff I).mp h
  let A : AnnularPiece (S := S) d := ⟨U, j, hj, t, ht, hUb ▸ Ub.2⟩
  let B : AnnularPiece (S := S) d := ⟨V, j', hj', t', ht', hVb ▸ Vb.2⟩
  let C (i : Fin 3) := {w | ∃ hw : w ∈ U.1.carrier, apertureComparison i
    (unsignedValue O (t.point ⟨w, hw⟩)) (unsignedValue O ((t'.pullback F).point ⟨w, hw⟩))}
  have hC (i : Fin 3) : isRVSet M₀ S (C i) :=
    isRVSet_apertureComparison t (t'.pullback F) ht (fun x => ht' (F.toEquiv x)) i
  have hd : Pairwise fun i j => Disjoint (C i) (C j) := by
    intro i l hil
    refine Set.disjoint_left.mpr ?_
    rintro w ⟨hw, hi⟩ ⟨_, hl⟩
    fin_cases i <;> fin_cases l <;> simp [apertureComparison] at hi hl hil <;> grind
  have hc : (⋃ i, C i) = U.1.carrier := by
    refine Subset.antisymm (iUnion_subset fun i w ⟨hw, _⟩ => hw) ?_
    intro w hw
    rcases lt_trichotomy (unsignedValue O (t.point ⟨w, hw⟩))
        (unsignedValue O ((t'.pullback F).point ⟨w, hw⟩)) with hv | hv | hv
    · exact mem_iUnion.mpr ⟨0, hw, hv⟩
    · exact mem_iUnion.mpr ⟨1, hw, hv⟩
    · exact mem_iUnion.mpr ⟨2, hw, hv⟩
  let D (i : Fin 3) := rvHomImage F (C i)
  have hD (i : Fin 3) : isRVSet M₀ S (D i) := isRVSet_rvHomImage F (hC i)
  obtain ⟨hd', hc'⟩ := rvHomImage_partition F C hd hc
  let X (i : Fin 3) := A.restrict (hC i) (hc ▸ subset_iUnion C i)
  let Y (i : Fin 3) := B.restrict (hD i) (hc' ▸ subset_iUnion D i)
  have hp (i : Fin 3) : ∃ q, DbStepPresentation ((muRVdb M₀ S).lpcls (X i).changed) q ∧
      DbStepPresentation ((muRVdb M₀ S).lpcls (Y i).changed) q := by
    let hCU : C i ⊆ U.1.carrier := hc ▸ subset_iUnion C i
    let hDV : D i ⊆ V.1.carrier := hc' ▸ subset_iUnion D i
    obtain ⟨Fi, hFi⟩ := exists_restrict_rvHom I.toRVRegularityInputs F (C i) (hC i) hCU
    refine (X i).compare I (Y i) Fi i ?_
    intro x
    have he : (⟨(Fi.toEquiv x).val, hDV (Fi.toEquiv x).property⟩ : V.1.carrier) =
        F.toEquiv ⟨x.val, hCU x.property⟩ := Subtype.ext (hFi x)
    change apertureComparison i (unsignedValue O (t.point ⟨x.val, hCU x.property⟩))
      (unsignedValue O (t'.point ⟨(Fi.toEquiv x).val, hDV (Fi.toEquiv x).property⟩))
    rw [he]
    obtain ⟨_, hx⟩ := x.property
    exact hx
  choose q hx hy using hp
  have hX := DbStepPresentation.sum I Finset.univ (fun i _ => hx i)
  have hY := DbStepPresentation.sum I Finset.univ (fun i _ => hy i)
  have heX : Ub = A.changed := Subtype.ext hUb
  have heY : Vb = B.changed := Subtype.ext hVb
  rw [← A.partition I C hC hd hc, ← heX] at hX
  rw [← B.partition I D hD hd' hc', ← heY] at hY
  obtain ⟨Ubb, hUbb, hqU⟩ := hX.realize I
  obtain ⟨Vbb, hVbb, hqV⟩ := hY.realize I
  exact ⟨Ubb, Vbb, single_blowup_iff.mpr hUbb, single_blowup_iff.mpr hVbb, hqU.trans hqV.symm⟩

private theorem BlowupData.overlap_presentation {d : ℕ} (I : RVAlgebraInputs S)
    {U : dbObject (S := S) (d + 1)} (D E : BlowupData U.1)
    (hD : D.IsAnnular) (hDb : D.result.IsDoublyBounded) (hE : E.IsAnnular) (hEb : E.result.IsDoublyBounded)
    (i : Fin D.n) (j : Fin E.n) :
    ∃ q : (muRVdb M₀ S).LevelPlus (d + 1),
      DbStepPresentation
        ((muRVdb M₀ S).lpcls (D.annularPieceOn (U := U) hD hDb i (E.definable j)).changed) q ∧
      DbStepPresentation
        ((muRVdb M₀ S).lpcls (E.annularPieceOn (U := U) hE hEb j (D.definable i)).changed) q := by
  let A := D.annularPieceOn (U := U) hD hDb i (E.definable j)
  let B := E.annularPieceOn (U := U) hE hEb j (D.definable i)
  have hu := GradedScissors.lpcls_eq_of_iso (C := muRV M₀ S)
    (D.sourceOn_iso I i (E.definable j))
  have hv := GradedScissors.lpcls_eq_of_iso (C := muRV M₀ S)
    (E.sourceOn_iso I j (D.definable i))
  have hmid := lpcls_restrict_set_eq U.1 (A := D.locus i ∩ E.locus j) (B := E.locus j ∩ D.locus i)
    (isRVSet_inter (D.definable i) (E.definable j))
    (isRVSet_inter (E.definable j) (D.definable i)) (inter_subset_left.trans (D.subset i))
    (inter_subset_left.trans (E.subset j)) (Set.inter_comm _ _)
  have h : (muRVdb M₀ S).lpcls A.source = (muRVdb M₀ S).lpcls B.source :=
    (muRVdb_lpcls_eq_iff I).mpr ((muRV_lpcls_eq_iff I).mp (hu.trans (hmid.trans hv.symm)))
  obtain ⟨X, Y, hX, hY, hXY⟩ := lemma_5_4_db I h A.coord B.coord A.finiteDelete B.finiteDelete
    A.aperture B.aperture A.annular B.annular A.changed B.changed rfl rfl
  have h1 := DbStepPresentation.ofStep I (single_blowup_iff.mp hX)
  have h2 := DbStepPresentation.ofStep I (single_blowup_iff.mp hY)
  exact ⟨(muRVdb M₀ S).lpcls X, h1, hXY.symm ▸ h2⟩



private theorem BlowupData.finish_db_side {d : ℕ} (I : RVAlgebraInputs S)
    {U : dbObject (S := S) (d + 1)} (D E : BlowupData U.1)
    (hD : D.IsAnnular) (hDb : D.result.IsDoublyBounded) (hE : E.IsAnnular) (hEb : E.result.IsDoublyBounded)
    (q : Fin D.n → Fin E.n → (muRVdb M₀ S).LevelPlus (d + 1))
    (hq : ∀ i j, DbStepPresentation
      ((muRVdb M₀ S).lpcls (D.annularPieceOn (U := U) hD hDb i (E.definable j)).changed) (q i j)) :
    DbStepPresentation ((muRVdb M₀ S).lpcls ⟨D.result, hDb⟩)
      ((muRVdb M₀ S).lpcls (D.exteriorDb (U := U) E) +
        (∑ i, (muRVdb M₀ S).lpcls (D.annularPieceOn (U := U) hD hDb i E.remaining.definable).changed) +
        (∑ j, (muRVdb M₀ S).lpcls (E.annularPieceOn (U := U) hE hEb j D.remaining.definable).changed) +
        ∑ i, ∑ j, q i j) := by
  let cls := (muRVdb M₀ S).lpcls (k := d + 1)
  let X := D.exteriorDb (U := U) E
  let A (i : Fin D.n) := D.annularPieceOn (U := U) hD hDb i E.remaining.definable
  let B (j : Fin E.n) := E.annularPieceOn (U := U) hE hEb j D.remaining.definable
  let C (i : Fin D.n) (j : Fin E.n) := D.annularPieceOn (U := U) hD hDb i (E.definable j)
  have h₀ := DbStepPresentation.refl X
  have h₁ := DbStepPresentation.sum I (J := Fin D.n) Finset.univ
    (fun i _ => DbStepPresentation.refl (A i).changed)
  have h₂ := DbStepPresentation.sum I (J := Fin E.n) Finset.univ
    (fun j _ => DbStepPresentation.single (B j))
  have h₃ := DbStepPresentation.sum I (J := Fin D.n) Finset.univ
    (fun i _ => DbStepPresentation.sum I (J := Fin E.n) Finset.univ (fun j _ => hq i j))
  have h := ((h₀.add I h₁).add I h₂).add I h₃
  have hs : (∑ i, cls (D.changedDb (U := U) hDb i)) =
      (∑ i, cls (A i).changed) + ∑ i, ∑ j, cls (C i j).changed := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => D.changed_partition_lpcls_db I E hD hDb i
  rw [D.result_lpcls_db I (U := U) (V := ⟨D.result, hDb⟩) rfl,
    D.intersect_remaining_lpcls_db I E hE hEb]
  change DbStepPresentation
    (cls X + (∑ j, cls (B j).source) + (∑ i, cls (D.changedDb (U := U) hDb i))) _
  rw [hs]
  convert h using 1 <;> ac_rfl

private theorem BlowupData.complete_both_db {d : ℕ} (I : RVAlgebraInputs S)
    {U : dbObject (S := S) (d + 1)} (D E : BlowupData U.1)
    (hD : D.IsAnnular) (hDb : D.result.IsDoublyBounded) (hE : E.IsAnnular) (hEb : E.result.IsDoublyBounded) :
    ∃ X Y, DbBlowupStep (⟨D.result, hDb⟩ : dbObject (S := S) (d + 1)) X ∧
      DbBlowupStep (⟨E.result, hEb⟩ : dbObject (S := S) (d + 1)) Y ∧
      (muRVdb M₀ S).lpcls X = (muRVdb M₀ S).lpcls Y := by
  choose q hqD hqE using D.overlap_presentation I E hD hDb hE hEb
  have hD' := D.finish_db_side I E hD hDb hE hEb q hqD
  have hE' := E.finish_db_side I D hE hEb hD hDb (fun j i => q i j) fun j i => hqE i j
  obtain ⟨X, hX, heX⟩ := hD'.realize I
  obtain ⟨Y, hY, heY⟩ := hE'.realize I
  have hext : (muRVdb M₀ S).lpcls (D.exteriorDb (U := U) E) =
      (muRVdb M₀ S).lpcls (E.exteriorDb (U := U) D) := by
    apply (muRVdb_lpcls_eq_iff I).mpr
    apply (muRV_lpcls_eq_iff I).mp
    exact lpcls_restrict_set_eq U.1
      (isRVSet_inter E.remaining.definable D.remaining.definable)
      (isRVSet_inter D.remaining.definable E.remaining.definable) _ _ (Set.inter_comm _ _)
  refine ⟨X, Y, hX, hY, ?_⟩
  rw [heX, heY, hext, show (∑ i, ∑ j, q i j) = ∑ j, ∑ i, q i j from Finset.sum_comm]
  ac_rfl


/-- **Corollary 5.5**, in `μRV^db[k]`. -/
theorem corollary_5_5_db (I : RVAlgebraInputs S) {k : ℕ} {U V U₁ V₁ : (muRVdb M₀ S).Obj k} (F : U.1.Hom V.1)
    (hU : IsDbBlowupOfLength 1 U U₁) (hV : IsDbBlowupOfLength 1 V V₁) :
    ∃ U₂ V₂ : (muRVdb M₀ S).Obj k, IsDbBlowupOfLength 1 U₁ U₂ ∧ IsDbBlowupOfLength 1 V₁ V₂ ∧
      (muRVdb M₀ S).lpcls U₂ = (muRVdb M₀ S).lpcls V₂ := by
  have hU' : DbBlowupStep U U₁ := single_blowup_iff.mp hU
  have hV' : DbBlowupStep V V₁ := single_blowup_iff.mp hV
  cases k with
  | zero => exact hU'.elim
  | succ d =>
    obtain ⟨D, hD, hu⟩ := hU'
    obtain ⟨E, hE, hv⟩ := hV'
    let D' := D.transport I F
    have hDb : D.result.IsDoublyBounded := hu ▸ U₁.2
    have hD'b : D'.result.IsDoublyBounded := D.transport_result_db I F V.2 hDb
    have hEb : E.result.IsDoublyBounded := hv ▸ V₁.2
    obtain ⟨X, Y, hX, hY, he⟩ := D'.complete_both_db I E hD hD'b hE hEb
    have hc : (muRVdb M₀ S).lpcls (⟨D'.result, hD'b⟩ : dbObject (S := S) (d + 1)) =
        (muRVdb M₀ S).lpcls U₁ := by
      apply (muRVdb_lpcls_eq_iff I).mpr
      apply (muRV_lpcls_eq_iff I).mp
      rw [hu]
      exact D.transport_result_class I F
    obtain ⟨X', hX', hcX⟩ := dbStep_transport I hc hX
    have hv' : (⟨E.result, hEb⟩ : dbObject (S := S) (d + 1)) = V₁ := Subtype.ext hv.symm
    exact ⟨X', Y, single_blowup_iff.mpr hX', single_blowup_iff.mpr (hv' ▸ hY), hcX.trans he⟩

private theorem dbStep_diamond (I : RVAlgebraInputs S) {k : ℕ}
    {U V W X : (muRVdb M₀ S).Obj k}
    (h : (muRVdb M₀ S).lpcls U = (muRVdb M₀ S).lpcls V) (hW : DbBlowupStep U W)
    (hX : DbBlowupStep V X) :
    ∃ W' X', DbBlowupStep W W' ∧ DbBlowupStep X X' ∧
      (muRVdb M₀ S).lpcls W' = (muRVdb M₀ S).lpcls X' := by
  obtain ⟨F⟩ := (muRVdb_lpcls_eq_iff I).mp h
  obtain ⟨W', X', hW', hX', he⟩ := corollary_5_5_db I F
    (single_blowup_iff.mpr hW) (single_blowup_iff.mpr hX)
  exact ⟨W', X', single_blowup_iff.mp hW', single_blowup_iff.mp hX', he⟩

private theorem ispDb_iff_common (I : RVAlgebraInputs S) {k : ℕ}
    (U V : (muRVdb M₀ S).Obj k) :
    IspDb U V ↔ CommonBlowup (classBlowupStep
      (fun X : (muRVdb M₀ S).Obj k => (muRVdb M₀ S).lpcls X) DbBlowupStep)
        ((muRVdb M₀ S).lpcls U) ((muRVdb M₀ S).lpcls V) :=
  classCommon_iff (dbStep_transport I) (muRVdb_lpcls_eq_iff I) U V

/-- Common annular blowups form an equivalence on doubly bounded measured RV objects. -/
theorem ispDb_equivalence (I : RVAlgebraInputs S) (k : ℕ) :
    Equivalence (IspDb (S := S) (k := k)) :=
  classCommon_equivalence (ispDb_iff_common I (k := k))
    (classBlowupStep_diamond (dbStep_diamond I))

/-- **Lemma 5.6**, in `μRV^db[k]`. -/
theorem lemma_5_6_db (I : RVAlgebraInputs S) {k : ℕ} {U V U₁ V₁ : (muRVdb M₀ S).Obj k} {m n : ℕ}
    (h : (muRVdb M₀ S).lpcls U = (muRVdb M₀ S).lpcls V)
    (hU : IsDbBlowupOfLength m U U₁) (hV : IsDbBlowupOfLength n V V₁) :
    ∃ U₂ V₂ : (muRVdb M₀ S).Obj k, IsDbBlowupOfLength n U₁ U₂ ∧ IsDbBlowupOfLength m V₁ V₂ ∧
      (muRVdb M₀ S).lpcls U₂ = (muRVdb M₀ S).lpcls V₂ := by
  exact blowup_grid_of_class (dbStep_transport I) (dbStep_diamond I) h hU hV

/-- **Corollary 5.7**, in `μRV^db[k]`. -/
theorem corollary_5_7_db (I : RVAlgebraInputs S) {k : ℕ} {U U' V V' : (muRVdb M₀ S).Obj k}
    (hU : (muRVdb M₀ S).lpcls U = (muRVdb M₀ S).lpcls U')
    (hV : (muRVdb M₀ S).lpcls V = (muRVdb M₀ S).lpcls V') (h : IspDb U V) : IspDb U' V' := by
  apply (ispDb_iff_common I U' V').mpr
  rw [← hU, ← hV]
  exact (ispDb_iff_common I U V).mp h

end IntegrationTCVF.Section5
