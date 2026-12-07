module

public import TCVFSection4.RelativePaperSpecial

import all TCVFSection4.RelativePaperSpecial
import all TCVFSection4.RelativeProperSpecial
import all TCVFSection4.SpecialCovariantChain

/-!
# Relative decomposition up to RV recoding

Definition 4.21 decomposes paper special covariant bijections into relatively special
covariant steps. The two-coordinate counterexamples in `RelativePaperSpecial` show
why the decomposition is stated up to recoding: the steps can require different
numbers of RV coordinates. The field coordinates agree, and the original RV tuple
is recovered from the final polydisc label.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section4

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3 FirstOrder
  FirstOrder.Language Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O} {n r p : ℕ}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Pt[" k ", " s "]" => ((Fin k → K) × (Fin s → RV0 O))
local notation "Label[" s "]" => ((Fin (n + 1) → RV0 O) × (Fin s → RV0 O))
local notation "Fiber[" s ", " i ", " A ", " a "]" =>
  Set.ofPred (fun z : Pt[1, s] => (Fin.insertNth i (Prod.fst z 0) a, Prod.snd z) ∈ A)
local notation "Base[" S ", " a "]" =>
  SortedStructure.termGenerated M₀ (centerAssignment O hO.out P S a)

private theorem recoding_graph_id {S : SortedSubstructure M₀} {A : Set Pt[n + 1, r]}
    (hA : MixedPred (J := L) S (fun v t => (v, t) ∈ A)) :
    MixedPred (J := L) S (Section4.GraphOn A _root_.id) := by
  have hV : MixedPred (J := L) S (I := Fin (n + 1) ⊕ Fin (n + 1)) (R := Fin r ⊕ Fin r)
      (fun v _ => ∀ i : Fin (n + 1), v (.inl i) = v (.inr i)) :=
    MixedPred.iInter fun i => MixedPred.eq_vf _ _
  have hR : MixedPred (J := L) S (I := Fin (n + 1) ⊕ Fin (n + 1)) (R := Fin r ⊕ Fin r)
      (fun _ t => ∀ j : Fin r, t (.inl j) = t (.inr j)) :=
    MixedPred.iInter fun j => MixedPred.eq_rv _ _
  exact ((hA.comap Sum.inl Sum.inl).and (hV.and hR)).congr fun _ _ =>
    and_congr_right fun _ => by simp [funext_iff, Prod.ext_iff]

private theorem pseudoLiftOnFiber {S : SortedSubstructure M₀}
    {A : Set Pt[n + 1, r]} {T : Centripetal O n r} (hT : T.Valid .pseudo A)
    (hd : CentripetalDefinable S T) (hA : MixedPred (J := L) S (fun v t => (v, t) ∈ A))
    (a : Fin n → K) :
    ∃ U : Centripetal O 0 r, U.Valid .pseudo (Fiber[r, T.coord, A, a]) ∧
      CentripetalDefinable Base[S, a] U ∧
      EqOn U.lift (fun z => let w := T.lift (T.coord.insertNth (z.1 0) a, z.2)
        ((fun _ => w.1 T.coord), w.2)) (Fiber[r, T.coord, A, a]) := by
  classical
  let i := T.coord
  let vname (j : Fin n) : Base[S, a].carrier .vf :=
    ⟨a j, ⟨.var (.inr j), rfl⟩⟩
  let rname (j : Fin n) : Base[S, a].carrier .rv :=
    ⟨rv O (a j), by
      simpa only [canonicalStructure_rvMap] using
        (Base[S, a]).rvMap_mem (vname j).property⟩
  let av (x : K) : Fin (n + 1) → K := i.insertNth x a
  let ar (x : RV0 O) : Fin (n + 1) → RV0 O := i.insertNth x (rv O ∘ a)
  have hrv (x : K) : rv O ∘ av x = ar (rv O x) := by
    funext j
    refine Fin.succAboveCases i ?_ (fun k => ?_) j
    · simp [av, ar]
    · simp [av, ar]
  let B : Set Pt[1, r] := {z | (av (z.1 0), z.2) ∈ A}
  let e : ((Fin 1 → RV0 O) × (Fin r → RV0 O)) → Label[r] := fun u => (ar (u.1 0), u.2)
  have he (z : Pt[1, r]) :
      e (polydiscRVMap O z) = polydiscRVMap O (av (z.1 0), z.2) :=
    Prod.ext (hrv (z.1 0)).symm rfl
  let U : Centripetal O 0 r :=
    { coord := 0
      lead := T.lead
      locus := {u | e u ∈ T.locus} ∩ polydiscRVMap O '' B
      focus := fun z => T.focus (av (z.1 0), z.2)
      radiusOther := T.radiusOther ∘ e
      radiusFocus := T.radiusFocus ∘ e
      aperture := T.aperture
      center := T.center
      liftPoint := T.liftPoint }
  have hloc (z : Pt[1, r]) (hz : z ∈ B) :
      Centripetal.InLocus U z ↔ Centripetal.InLocus T (av (z.1 0), z.2) := by
    change (e (polydiscRVMap O z) ∈ T.locus ∧ polydiscRVMap O z ∈ _) ↔ _
    rw [he, and_iff_left (mem_image_of_mem _ hz)]
    rfl
  have hfocus (s : Fin r → RV0 O) (x y : K) : T.focus (av x, s) = T.focus (av y, s) := by
    simpa only [av, i, Fin.update_insertNth] using hT.focus_update (av y, s) x
  have hU : Centripetal.Valid U .pseudo B := {
    regular := fun z hz => by
      simpa only [U, av, i, Fin.insertNth_apply_same] using hT.regular _ hz
    locus_subset := fun _ hu => hu.2
    focus_update := fun z x => by
      simp only [U, Function.update_self]
      exact hfocus z.2 x (z.1 0)
    focus_rv := fun z hz hu => by
      simpa only [U, av, i, Fin.insertNth_apply_same] using hT.focus_rv
        (av (z.1 0), z.2) hz ((hloc z hz).mp hu)
    invariant := fun u hu => by
      simpa only [U, (hT.kind_spec.2 (e u) hu.1).1, (hT.kind_spec.2 (e u) hu.1).2,
        Section4.Centripetal.polydiscPart, Function.comp_apply, ite_self] using
        Section4.isInvariant_infty (O := O) (Centripetal.polydiscPart B u)
    covariant := fun u hu => by
      simpa only [U, (hT.kind_spec.2 (e u) hu.1).1, Section4.Centripetal.polydiscPart,
        Function.comp_apply, ite_self] using
        Section4.isCovariant_infty (O := O) (fun _ : Unit => U.radiusFocus u)
          (Centripetal.polydiscPart B u) (fun w _ => U.focus (w, u.2))
    aperture_le := hT.aperture_le
    aperture_radius := fun u hu => by
      simpa only [U, e, ar, i, Fin.insertNth_apply_same, Function.comp_apply] using
        hT.aperture_radius (e u) hu.1
    center_value := hT.center_value
    liftPoint_rv := hT.liftPoint_rv
    kind_spec := ⟨hT.kind_spec.1, fun u hu => hT.kind_spec.2 (e u) hu.1⟩ }
  let fv : Fin (n + 1) → (Base[S, a].carrier .vf : Type u) ⊕ Fin 1 :=
    i.insertNth (.inr 0) (Sum.inl ∘ vname)
  let fr : Fin (n + 1) → (Base[S, a].carrier .rv : Type u) ⊕ (Fin 1 ⊕ Fin r) :=
    i.insertNth (.inr (.inl 0)) (Sum.inl ∘ rname)
  have hv {J : Type} (v : J → K) (g : Fin 1 → J) :
      Sum.elim Subtype.val (v ∘ g) ∘ fv = av (v (g 0)) := by
    funext j
    refine Fin.succAboveCases i ?_ (fun k => ?_) j <;> simp [fv, av, vname]
  have hr {J : Type} (t : J → RV0 O) (g : Fin 1 ⊕ Fin r → J) :
      Sum.elim Subtype.val (t ∘ g) ∘ fr = ar (t (g (.inl 0))) := by
    funext j
    refine Fin.succAboveCases i ?_ (fun k => ?_) j <;> simp [fr, ar, rname]
  have hBd : MixedPred (J := L) Base[S, a] (fun v t => (v, t) ∈ B) :=
    (mixedPred_relabelWithParameters (mem_centerBase a) hA fv Sum.inr).congr fun v t => by
      change (Sum.elim Subtype.val v ∘ fv, t) ∈ A ↔ (av (v 0), t) ∈ A
      rw [show Sum.elim Subtype.val v ∘ fv = av (v 0) from hv v id]
  have hLd := Section4.Centripetal.mixedPred_mem_polydiscImage (n := 0) hBd
  let lr := Sum.elim fr (fun j => Sum.inr (Sum.inr j))
  have hlD : MixedPred (J := L) Base[S, a] (I := Empty) (R := Fin 1 ⊕ Fin r)
      (fun _ t => e (t ∘ Sum.inl, t ∘ Sum.inr) ∈ T.locus) :=
    (mixedPred_relabelWithParameters (mem_centerBase a) hd.locus
      (fun j => Sum.inr j) lr).congr fun _ t => by
        change ((Sum.elim Subtype.val t ∘ fr, t ∘ Sum.inr) ∈ T.locus) ↔ _
        rw [show Sum.elim Subtype.val t ∘ fr = ar (t (.inl 0)) from hr t id]
        rfl
  have hFocus (v : Fin 1 ⊕ Unit → K) :
      Sum.elim Subtype.val v ∘ (Sum.map id Sum.inl ∘ fv) = av (v (.inl 0)) := by
    rw [← hv v Sum.inl]
    funext j
    cases h : fv j <;> simp [Function.comp_apply, h]
  let fRadius : Fin (n + 1) →
      (Base[S, a].carrier .rv : Type u) ⊕ ((Fin 1 ⊕ Fin r) ⊕ Unit) :=
    Sum.map id Sum.inl ∘ fr
  have hRadius (t : (Fin 1 ⊕ Fin r) ⊕ Unit → RV0 O) :
      Sum.elim Subtype.val t ∘ fRadius = ar (t (.inl (.inl 0))) := by
    rw [← hr t Sum.inl]
    funext j
    cases h : fr j <;> simp [fRadius, Function.comp_apply, h]
  have hradD (ρ : Label[r] → O.ValueGroup)
      (hρ : MixedPred (J := L) S (I := Empty) (R := (Fin (n + 1) ⊕ Fin r) ⊕ Unit)
        (fun _ t => (t ∘ Sum.inl ∘ Sum.inl, t ∘ Sum.inl ∘ Sum.inr) ∈ T.locus ∧
          unsignedValue O (t (.inr ())) =
            ρ (t ∘ Sum.inl ∘ Sum.inl, t ∘ Sum.inl ∘ Sum.inr))) :
      MixedPred (J := L) Base[S, a] (I := Empty) (R := (Fin 1 ⊕ Fin r) ⊕ Unit)
        (fun _ t => (t ∘ Sum.inl ∘ Sum.inl, t ∘ Sum.inl ∘ Sum.inr) ∈ U.locus ∧
          unsignedValue O (t (.inr ())) =
            ρ (e (t ∘ Sum.inl ∘ Sum.inl, t ∘ Sum.inl ∘ Sum.inr))) := by
    refine ((mixedPred_relabelWithParameters (mem_centerBase a) hρ
      (fun j => Sum.inr j)
      (Sum.elim (Sum.elim fRadius (fun j => Sum.inr (.inl (.inr j))))
        (fun j => Sum.inr (Sum.inr j)))).and (hLd.comap id Sum.inl)).congr fun _ t => ?_
    change (((Sum.elim Subtype.val t ∘ fRadius, t ∘ Sum.inl ∘ Sum.inr) ∈ T.locus ∧
      unsignedValue O (t (.inr ())) =
        ρ (Sum.elim Subtype.val t ∘ fRadius, t ∘ Sum.inl ∘ Sum.inr)) ∧ _) ↔ _
    rw [hRadius]
    exact ⟨fun ⟨⟨ha, hb⟩, hc⟩ => ⟨⟨ha, hc⟩, hb⟩,
      fun ⟨⟨ha, hc⟩, hb⟩ => ⟨⟨ha, hb⟩, hc⟩⟩
  have huD : CentripetalDefinable Base[S, a] U := {
    locus := hlD.and hLd
    focus := (mixedPred_relabelWithParameters (mem_centerBase a) hd.focus
      (Sum.elim (Sum.map id Sum.inl ∘ fv) (fun j => Sum.inr (Sum.inr j)))
      Sum.inr).congr fun v t => by
        change (v (.inr ()) = T.focus (Sum.elim Subtype.val v ∘
          (Sum.map id Sum.inl ∘ fv), t)) ↔ _
        rw [hFocus]
        rfl
    radiusOther := hradD _ hd.radiusOther
    radiusFocus := hradD _ hd.radiusFocus
    center := mem_centerBase a .rv hd.center
    liftPoint := mem_centerBase a .vf hd.liftPoint }
  have hcol (z : Pt[1, r]) (hz : z ∈ B) :
      Centripetal.Collapsed U z ↔ Centripetal.Collapsed T (av (z.1 0), z.2) := by
    rw [Centripetal.Collapsed, Centripetal.Collapsed, hloc z hz]
    simp only [Centripetal.collapseRadius, U, av, i, Fin.insertNth_apply_same]
  refine ⟨U, hU, huD, ?_⟩
  intro z hz
  refine Prod.ext (funext fun j => ?_) ?_
  · rw [Fin.fin_one_eq_zero j]
    simp only [Centripetal.lift, U, Function.update_self, av, i, Fin.insertNth_apply_same,
      hcol z hz, hloc z hz]
  · simp only [Centripetal.lift, hcol z hz, av, i]

private theorem pseudoPair {S : SortedSubstructure M₀} {A : Set Pt[1, r]} {U : Centripetal O 0 r}
    (hU : U.Valid .pseudo A) (hd : CentripetalDefinable S U) :
    Section4.IsPaperSpecialCovariant S .pseudo A (Section4.regularize O ∘ U.lift) := by
  classical
  let J (z : Pt[1, 1 + (r + 1)]) : Finset (Fin 1) :=
    if z.2 (Fin.natAdd 1 (Fin.last r)) = rv O 2 then ∅ else Finset.univ
  refine ⟨1, J, .cons (Section4.IsLiftedSpecialChain.nil (kind := .pseudo) A _ trivial)
    U ?_ hd trivial ?_ J ?_⟩
  · simpa only [image_id] using hU
  · simpa only [image_id] using Section4.centripetal_descends_all_live (S := S) U A
  · intro x _
    simp only [J, Section4.regularize, Fin.append_right, Section4.Centripetal.lift, Fin.snoc_last]
    by_cases hx : U.Collapsed x
    · simp [hx, Fin.fin_one_eq_zero U.coord]
    · simp only [hx, ite_false, Ne.symm (Section4.rv_two_ne_rv_one O)]

private theorem pseudoRelativeStep {S : SortedSubstructure M₀}
    {F : OrderedFieldTerms L} (hF : InterpretsOrderedFieldTerms (A := K) F)
    {A : Set Pt[n + 1, r]} {T : Centripetal O n r} (hT : T.Valid .pseudo A)
    (hd : CentripetalDefinable S T) (hA : MixedPred (J := L) S (fun v t => (v, t) ∈ A)) :
    ∃ g : Pt[n + 1, r] → Pt[n + 1, 1 + (r + 1)],
      Section4.IsRelativelyPaperPseudoSpecialChain (S := S) A g ∧
      EqOn g (Section4.regularizeSelected (S := S) (fun _ : Fin 1 => T.coord) ∘ T.lift) A ∧
      MixedPred (J := L) S (Section4.GraphOn A g) := by
  classical
  let i := T.coord
  let y (x : Pt[n + 1, r]) : Pt[1, r] := (fun _ => x.1 i, x.2)
  let f := Section4.regularizeSelected (S := S) (fun _ : Fin 1 => i) ∘ T.lift
  have hv (x : Pt[n + 1, r]) : i.insertNth ((y x).1 0) (i.removeNth x.1) = x.1 := by
    simp [y, Fin.insertNth_removeNth]
  have hw (a : Fin n → K) (z : Pt[1, r]) :
      y (i.insertNth (z.1 0) a, z.2) = z := by
    exact Prod.ext (funext fun j => by rw [Fin.fin_one_eq_zero j]; simp [y]) rfl
  -- The unary witness specifies a total map, including its values off the fiber domain.
  choose U hU hUd hEq using Section4.pseudoLiftOnFiber hT hd hA
  let g (x : Pt[n + 1, r]) : Pt[n + 1, 1 + (r + 1)] :=
    let z := Section4.regularize O ((U (i.removeNth x.1)).lift (y x))
    (i.insertNth (z.1 0) (i.removeNth x.1), z.2)
  have he : EqOn g f A := by
    intro x hx
    have h := @hEq (i.removeNth x.1) (y x) (by change (_, _) ∈ A; rwa [hv])
    have h₂ : (U (i.removeNth x.1)).lift (y x) =
        ((fun _ => (T.lift x).1 i), (T.lift x).2) := by
      change _ = ((fun _ => (T.lift (i.insertNth ((y x).1 0) (i.removeNth x.1), (y x).2)).1 i),
        (T.lift (i.insertNth ((y x).1 0) (i.removeNth x.1), (y x).2)).2) at h
      rw [hv] at h
      exact h
    simp only [g, f, h₂, Function.comp_apply, Section4.regularize,
      Section4.regularizeSelected]
    refine Prod.ext ?_ rfl
    rw [Fin.insertNth_removeNth]
    refine funext fun j => ?_
    by_cases hj : j = i
    · subst j
      simp
    · simp [Section4.Centripetal.lift, i, hj]
  have hgDef : MixedPred (J := L) S (Section4.GraphOn A g) := by
    have hTDef := Section4.IsSpecialCovariant.mixedPred_graph hF
      (Section4.IsSpecialCovariant.centripetal A T hT hd trivial) hA
    exact (Section4.mixedPred_graph_comp hTDef
      (Section4.mixedPred_regularizeSelected_graph _ (Section4.mixedPred_image hTDef))).congr
      fun _ _ => and_congr_right fun hx => by rw [he hx]
  refine ⟨g, .step i ⟨?_, ?_⟩ hgDef, he, hgDef⟩
  · intro x _ j hj
    simp [g, Fin.insertNth_removeNth, Function.update_of_ne hj]
  · intro a _
    have heq : (fun z : Pt[1, r] => let w := g (i.insertNth (z.1 0) a, z.2)
          ((fun _ : Fin 1 => w.1 i), w.2)) = Section4.regularize O ∘ (U a).lift := by
      funext z
      simp only [g, Fin.removeNth_insertNth, hw, Function.comp_apply, Fin.insertNth_apply_same]
      exact Prod.ext (funext fun j => congrArg (Section4.regularize O ((U a).lift z)).1
        (Fin.fin_one_eq_zero j).symm) rfl
    change Section4.IsPaperSpecialCovariant Base[S, a] .pseudo (Fiber[r, i, A, a])
      (fun z => let w := g (i.insertNth (z.1 0) a, z.2); ((fun _ => w.1 i), w.2))
    rw [heq]
    exact Section4.pseudoPair (hU a) (hUd a)

private theorem pseudoExtend {S : SortedSubstructure M₀}
    {F : OrderedFieldTerms L} (hF : InterpretsOrderedFieldTerms (A := K) F)
    {ℓ s t : ℕ} {A : Set Pt[n + 1, s]} {f : Pt[n + 1, s] → Pt[n + 1, t]}
    {J : Pt[n + 1, s] → Finset (Fin (n + 1))} {J' : Pt[n + 1, t] → Finset (Fin (n + 1))}
    (hf : Section4.IsLiftedSpecialChain S .pseudo ℓ A J f J') {B : Set Pt[n + 1, r]} :
    ∀ (b : Pt[n + 1, r] → Pt[n + 1, s]), b '' B = A →
      ∀ (g : Pt[n + 1, r] → Pt[n + 1, p]),
        Section4.IsRelativelyPaperPseudoSpecialChain (S := S) B g →
        MixedPred (J := L) S (Section4.GraphOn B g) →
        (∃ lead : Fin (n + 1) → Fin p,
          ∀ x ∈ B, ∀ i, (g x).2 (lead i) = rv O ((g x).1 i)) →
        (∃ e : LabelRecoding (n + 1) s p, ∀ x ∈ B, e.Agrees (b x) (g x)) →
        ∃ (q : ℕ) (g' : Pt[n + 1, r] → Pt[n + 1, q]),
          Section4.IsRelativelyPaperPseudoSpecialChain (S := S) B g' ∧
          MixedPred (J := L) S (Section4.GraphOn B g') ∧
          (∃ lead : Fin (n + 1) → Fin q,
            ∀ x ∈ B, ∀ i, (g' x).2 (lead i) = rv O ((g' x).1 i)) ∧
          ∃ e : LabelRecoding (n + 1) t q, ∀ x ∈ B, e.Agrees (f (b x)) (g' x) := by
  classical
  induction hf with
  | nil => exact fun b _ g hg hd lead e => ⟨p, g, hg, hd, lead, e⟩
  | @cons m s t A J f J' hf T hT hd _ _ _ _ ih =>
    intro b hb g hg hgD hlead he
    obtain ⟨q, v, hv, hvD, ⟨lead, hlead⟩, e, he⟩ := ih b hb g hg hgD hlead he
    have hImage : (f ∘ b) '' B = f '' A := (image_image f b B).symm.trans
      (congrArg (f '' ·) hb)
    have hT' := LabelRecoding.valid e (kind := .pseudo) (f := f ∘ b)
      he (hImage.symm ▸ hT) trivial
    obtain ⟨w, hw, hwEq, hwD⟩ := Section4.pseudoRelativeStep hF hT'
      (LabelRecoding.definable e hd) (Section4.mixedPred_image hvD)
    let q' := 1 + (q + 1)
    let i := T.coord
    let j : Fin q' → Fin (n + 1 + (q + 1)) :=
      Fin.addCases (fun _ => Fin.castAdd (q + 1) i) (Fin.natAdd (n + 1))
    let e' : LabelRecoding (n + 1) (t + 1) q' :=
      ⟨Fin.natAdd 1 ∘ Fin.lastCases (Fin.last q) (Fin.castSucc ∘ e.old),
        (LabelRecoding.addStep e T).extra ∘ j⟩
    -- Keep the stored leading terms of the fixed coordinates and refresh the moved one.
    let lead' (k : Fin (n + 1)) : Fin q' :=
      if k = i then Fin.castAdd (q + 1) 0 else Fin.natAdd 1 (lead k).castSucc
    have hregular x (hx : x ∈ B) (k : Fin (n + 1)) :
        (w (v x)).2 (lead' k) = rv O ((w (v x)).1 k) := by
      rw [hwEq (mem_image_of_mem v hx)]
      by_cases hk : k = T.coord
      · subst k
        simp [lead', Section4.regularizeSelected, LabelRecoding.centripetal, i]
      · simpa [lead', Section4.regularizeSelected, LabelRecoding.centripetal,
          Section4.Centripetal.lift, Function.update_of_ne hk, hk, i] using hlead x hx k
    have hAgree x (hx : x ∈ B) :
        e'.Agrees (T.lift (f (b x))) (w (v x)) := by
      have h := LabelRecoding.agrees_step e (he x hx) (hT.regular _ ⟨b x, hb ▸
        mem_image_of_mem b hx, rfl⟩)
      rw [hwEq (mem_image_of_mem v hx)]
      constructor
      · have hp : e'.pull
            (Section4.regularizeSelected (S := S) (fun _ : Fin 1 => (e.centripetal T).coord)
              ((e.centripetal T).lift (v x))) =
            (e.addStep T).pull (Section4.regularize O ((e.centripetal T).lift (v x))) := by
          refine Prod.ext rfl (funext fun l => ?_)
          simp [e', LabelRecoding.pull, LabelRecoding.addStep, Section4.regularize,
            Section4.regularizeSelected, Function.comp_apply]
        exact hp.trans h.1
      · have hp := congrArg (fun z : Pt[n + 1, n + 1 + (q + 1)] => (z.1, z.2 ∘ j)) h.2
        refine hp.trans (Prod.ext rfl (funext (Fin.addCases (fun _ => ?_) (fun _ => ?_))))
        all_goals simp [j, i, LabelRecoding.centripetal, Section4.regularize,
          Section4.regularizeSelected]
    exact ⟨q', w ∘ v, .comp hv hw, Section4.mixedPred_graph_comp hvD hwD,
      ⟨lead', hregular⟩, e'.addRegularization lead', fun x hx =>
        LabelRecoding.agrees_regularize e' (hAgree x hx) lead' (hregular x hx)⟩

set_option linter.unusedVariables false in
private theorem agrees_initialRegularize {S : SortedSubstructure M₀} (x : Pt[n + 1, r]) :
    (⟨Fin.natAdd (n + 1), Fin.addCases Sum.inl Sum.inr⟩ :
      LabelRecoding (n + 1) r (n + 1 + r)).Agrees x (Section4.regularize O x) := by
  refine ⟨Prod.ext rfl (funext fun j => Fin.append_right _ _ j),
    Prod.ext rfl (funext (Fin.addCases (fun i => ?_) (fun j => ?_)))⟩
  all_goals simp [LabelRecoding.push, LabelRecoding.extend, polydiscRVMap, Section4.regularize]

/-- **Definition 4.21.** After regularization, a pseudo special covariant bijection on a
definable domain decomposes into a relative pseudo special chain up to RV recoding. -/
theorem IsPaperSpecialCovariant.exists_relativelyPaperPseudoSpecialChain
    {S : SortedSubstructure M₀}
    {F : OrderedFieldTerms L} (hF : InterpretsOrderedFieldTerms (A := K) F)
    {s : ℕ} {A : Set Pt[n + 1, r]} {f : Pt[n + 1, r] → Pt[n + 1, s]}
    (hf : Section4.IsPaperSpecialCovariant S .pseudo A f)
    (hA : MixedPred (J := L) S (fun v t => (v, t) ∈ A)) :
    ∃ (q : ℕ) (g : Pt[n + 1, n + 1 + r] → Pt[n + 1, q]) (ρ : Label[q] → Fin s → RV0 O),
      Section4.IsRelativelyPaperPseudoSpecialChain (S := S) (Section4.regularize O '' A) g ∧
      ∀ x ∈ A, let y := g (Section4.regularize O x)
        f x = (y.1, ρ (polydiscRVMap O y)) := by
  obtain ⟨ℓ, J, hf⟩ := hf
  let B := Section4.regularize O '' A
  let b : Pt[n + 1, n + 1 + r] → Pt[n + 1, r] :=
    fun y => (y.1, y.2 ∘ Fin.natAdd (n + 1))
  have hb (x : Pt[n + 1, r]) : b (Section4.regularize O x) = x :=
    (Section4.agrees_initialRegularize (S := S) x).1
  have hbB : b '' B = A := by
    rw [show B = Section4.regularize O '' A from rfl, image_image]
    exact (EqOn.image_eq (f₁ := b ∘ Section4.regularize O) (f₂ := _root_.id)
      fun x _ => hb x).trans (image_id A)
  have hB := Section4.mixedPred_image
    (Section4.IsSpecialCovariant.mixedPred_graph hF
      (Section4.IsSpecialCovariant.regularize (kind := .pseudo) A trivial) hA)
  obtain ⟨q, g, hg, _, _, e, he⟩ := Section4.pseudoExtend hF hf b hbB _root_.id (.nil B)
    (Section4.recoding_graph_id hB)
    ⟨Fin.castAdd r, by rintro _ ⟨x, hx, rfl⟩ i; exact Fin.append_left _ _ i⟩
    ⟨_, by
      rintro _ ⟨x, hx, rfl⟩
      rw [hb]
      exact Section4.agrees_initialRegularize (S := S) x⟩
  exact ⟨q, g, fun t => t.2 ∘ e.old, hg, fun x hx => by
    change f x = e.pull (g (Section4.regularize O x))
    simpa only [hb] using (he (Section4.regularize O x) ⟨x, hx, rfl⟩).1.symm⟩

private theorem properRecode {S : SortedSubstructure M₀}
    {ℓ s t : ℕ} {A : Set Pt[n + 1, s]} {f : Pt[n + 1, s] → Pt[n + 1, t]}
    (hf : Section4.IsSpecialCovariantOfLength S .proper ℓ A f) :
    ∀ {p : ℕ} (e : LabelRecoding (n + 1) s p)
      {B : Set Pt[n + 1, p]} (b : Pt[n + 1, p] → Pt[n + 1, s]),
      b '' B = A → (∀ x ∈ B, e.Agrees (b x) x) →
      ∃ (q : ℕ) (g : Pt[n + 1, p] → Pt[n + 1, q]),
        Section4.IsSpecialCovariantOfLength S .proper ℓ B g ∧
        ∃ e' : LabelRecoding (n + 1) t q, ∀ x ∈ B, e'.Agrees (f (b x)) (g x) := by
  induction hf with
  | id A hA =>
    intro p e B b hb he
    have hImage : e.push '' A = B := by
      rw [← hb, LabelRecoding.image_eq e (f := b) (g := _root_.id) he, image_id]
    exact ⟨p, _root_.id, .id _ (hImage ▸ LabelRecoding.domain_push e hA), e, he⟩
  | regularize A hA =>
    intro p e B b hb he
    have hImage : e.push '' A = B := by
      rw [← hb, LabelRecoding.image_eq e (f := b) (g := _root_.id) he, image_id]
    let e₀ : LabelRecoding (n + 1) _ (n + 1 + p) :=
      ⟨Fin.natAdd (n + 1) ∘ e.old, Fin.addCases Sum.inl e.extra⟩
    have h₀ x (hx : x ∈ B) : e₀.Agrees (b x) (Section4.regularize O x) := by
      obtain ⟨hp, hq⟩ := he x hx
      refine ⟨?_, ?_⟩
      · have hP : e₀.pull (Section4.regularize O x) = e.pull x :=
          Prod.ext rfl (funext fun j => Fin.append_right _ _ (e.old j))
        exact hP.trans hp
      · refine Prod.ext (congrArg (fun z : Pt[n + 1, p] => z.1) hq)
          (funext (Fin.addCases (fun i => ?_) (fun j => ?_)))
        · simpa [e₀, LabelRecoding.push, LabelRecoding.extend, Section4.regularize,
            polydiscRVMap] using congrArg (fun z : Pt[n + 1, p] => rv O (z.1 i)) hq
        · simpa [e₀, LabelRecoding.push, LabelRecoding.extend, Section4.regularize] using
            congrFun (congrArg Prod.snd hq) j
    exact ⟨_, _, .regularize B (hImage ▸ LabelRecoding.domain_push e hA),
      e₀.addRegularization (Fin.castAdd p), fun x hx =>
        LabelRecoding.agrees_regularize e₀ (h₀ x hx) _ (fun _ => Fin.append_left _ _ _)⟩
  | @centripetal s A T hT hd hA =>
    intro p e B b hb he
    have hImage : e.push '' A = B := by
      rw [← hb, LabelRecoding.image_eq e (f := b) (g := _root_.id) he, image_id]
    have hDom := hImage ▸ LabelRecoding.domain_push e hA
    have hT' : (e.centripetal T).Valid .proper B := by
      have h := LabelRecoding.valid e (f := b) (g := _root_.id) he (hb.symm ▸ hT)
        (show Section4.SpecialKind.Domain O .proper (_root_.id '' B) by rwa [image_id])
      simpa only [image_id] using h
    let e' : LabelRecoding (n + 1) (s + 1) (p + 1) :=
      ⟨Fin.lastCases (Fin.last p) (Fin.castSucc ∘ e.old),
        (LabelRecoding.addStep e T).extra ∘ Fin.natAdd (n + 1)⟩
    refine ⟨_, _, .centripetal B _ hT' (LabelRecoding.definable e hd) hDom, e', fun x hx => ?_⟩
    have h := LabelRecoding.agrees_step e (he x hx) (hT.regular _ (hb ▸ mem_image_of_mem b hx))
    refine ⟨?_, ?_⟩
    · have hP : (e.addStep T).pull (Section4.regularize O ((e.centripetal T).lift x)) =
          e'.pull ((e.centripetal T).lift x) :=
        Prod.ext rfl (funext fun j => Fin.append_right _ _ _)
      exact hP.symm.trans h.1
    · exact (congrArg (fun z : Pt[n + 1, n + 1 + (p + 1)] =>
        (z.1, z.2 ∘ Fin.natAdd (n + 1))) h.2).trans
        (Prod.ext rfl (funext fun j => Fin.append_right _ _ j))
  | @comp _ _ _ _ _ A f _ _ _ ihf ihg =>
    intro p e B b hb he
    obtain ⟨q, g, hg', e', he'⟩ := ihf e b hb he
    have him : e'.pull '' (g '' B) = f '' A := by
      rw [image_image, ← hb, image_image]
      exact EqOn.image_eq fun x hx => (he' x hx).1
    obtain ⟨q', g', hg'', e'', he''⟩ := ihg e' e'.pull him (by
      rintro _ ⟨x, hx, rfl⟩
      simpa only [(he' x hx).1] using he' x hx)
    exact ⟨q', g' ∘ g, .comp hg' hg'', e'', fun x hx => by
      simpa only [Function.comp_apply, (he' x hx).1] using he'' (g x) (mem_image_of_mem g hx)⟩
  | congr _ he ih =>
    intro p e B b hb he'
    obtain ⟨q, g, hg, e', h⟩ := ih e b hb he'
    exact ⟨q, g, hg, e', fun x hx => he (hb ▸ mem_image_of_mem b hx) ▸ h x hx⟩

open Classical in
private def prepareOne {S : SortedSubstructure M₀} {N : ℕ} {A : Set Pt[n + 1, r]}
    (D : Section4.ProperPreparationPartition (S := S) A N) (i : Fin (n + 1))
    (x : Pt[n + 1, r]) : Pt[n + 1, r + 1 + 1] :=
  if h : ∃ j, x ∈ D.piece j then
    let z := Section4.prepareCoordinate (S := S) (D.point h.choose) i x
    (z.1, Fin.snoc z.2 (natRVEmbedding O hO.out (h.choose.val + 1)))
  else (x.1, fun _ => 0)

private theorem prepareOne_piece {S : SortedSubstructure M₀} {N : ℕ} {A : Set Pt[n + 1, r]}
    (D : Section4.ProperPreparationPartition (S := S) A N)
    (i : Fin (n + 1)) {a : Fin N} {x : Pt[n + 1, r]} (hx : x ∈ D.piece a) :
    let z := Section4.prepareCoordinate (S := S) (D.point a) i x
    Section4.prepareOne D i x = (z.1, Fin.snoc z.2 (natRVEmbedding O hO.out (a.val + 1))) := by
  have h : ∃ j, x ∈ D.piece j := ⟨a, hx⟩
  have he : h.choose = a := by
    by_contra hne
    exact Set.disjoint_left.mp (D.disjoint hne) h.choose_spec hx
  simp only [Section4.prepareOne, dite_eq_left h, he]

private theorem prepareOne_graph {S : SortedSubstructure M₀}
    {F : OrderedFieldTerms L} (hF : InterpretsOrderedFieldTerms (A := K) F)
    {N : ℕ} {A : Set Pt[n + 1, r]} (D : Section4.ProperPreparationPartition (S := S) A N)
    (i : Fin (n + 1)) (a : Fin N) :
    MixedPred (J := L) S (Section4.GraphOn (D.piece a) (Section4.prepareOne D i)) := by
  have htag : natRVEmbedding O hO.out (a.val + 1) ∈ S.carrier .rv := by
    let B := subfieldOfFieldSubstructure F hF (vfReductOfSortedSubstructure O hO.out P S)
    refine natRVEmbedding_mem_base O hO.out P S (fun j => ?_) (a.val + 1)
    exact (mem_subfieldOfFieldSubstructure F hF _ _).mp (natCast_mem B j)
  have h := (Section4.prepareCoordinate_graph hF (D.point_mem a) i (D.definable a)).comap
    id (Sum.map id Fin.castSucc)
  have ht := Section4.mixedPred_rv_eq_param (I := Fin (n + 1) ⊕ Fin (n + 1))
    (Sum.inr (Fin.last (r + 1)) : Fin r ⊕ Fin (r + 1 + 1)) _ htag
  refine (h.and ht).congr fun v t => ?_
  let x : Pt[n + 1, r] := (v ∘ Sum.inl, t ∘ Sum.inl)
  let y : Pt[n + 1, r + 1 + 1] := (v ∘ Sum.inr, t ∘ Sum.inr)
  change ((x ∈ D.piece a ∧ _ = (y.1, Fin.init y.2)) ∧ _) ↔
    x ∈ D.piece a ∧ Section4.prepareOne D i x = y
  constructor
  · rintro ⟨⟨hx, hq⟩, hlast⟩
    refine ⟨hx, ?_⟩
    change Section4.prepareCoordinate (S := S) (D.point a) i x = _ at hq
    change y.2 (Fin.last (r + 1)) = _ at hlast
    rw [Section4.prepareOne_piece D i hx, hq, ← hlast, Fin.snoc_init_self]
  · rintro ⟨hx, he⟩
    rw [Section4.prepareOne_piece D i hx] at he
    exact ⟨⟨hx, by change Section4.prepareCoordinate (S := S) (D.point a) i x = _
                   rw [← he]
                   simp only [Fin.init_snoc]⟩, by
      change y.2 (Fin.last (r + 1)) = _
      rw [← he]
      simp only [Fin.snoc_last]⟩

private theorem prepareOne_relative {S : SortedSubstructure M₀}
    {N : ℕ} {A : Set Pt[n + 1, r]} (D : Section4.ProperPreparationPartition (S := S) A N)
    (i : Fin (n + 1)) :
    Section4.IsRelativelyPaperProperSpecialOn (S := S) i A (Section4.prepareOne D i) := by
  refine ⟨?_, fun a _ => ?_⟩
  · intro x hx j hj
    obtain ⟨l, hl⟩ := mem_iUnion.mp (D.cover.symm ▸ hx)
    rw [Section4.prepareOne_piece D i hl]
    simp [Section4.prepareCoordinate, hj]
  let B := Fiber[r, i, A, a]
  let b (j : Fin n) : Base[S, a].carrier .vf := ⟨a j, ⟨.var (.inr j), rfl⟩⟩
  let f : Fin (n + 1) → (Base[S, a].carrier .vf : Type u) ⊕ Fin 1 :=
    i.insertNth (Sum.inr (0 : Fin 1)) (Sum.inl ∘ b)
  have hf (v : Fin 1 → K) : Sum.elim Subtype.val v ∘ f = i.insertNth (v 0) a := by
    funext j
    refine Fin.succAboveCases i ?_ (fun k => ?_) j <;> simp [f, b]
  let piece (j : Fin N) : Set Pt[1, r] := Fiber[r, i, D.piece j, a]
  let D' : Section4.ProperPreparationPartition (S := Base[S, a]) B N :=
    { piece := piece
      point := D.point
      definable := fun j =>
        (Section4.mixedPred_relabelWithParameters (Section4.mem_centerBase a)
          (D.definable j) f Sum.inr).congr fun v t => by rw [hf]; rfl
      disjoint := by
        intro j k hj
        refine Set.disjoint_left.mpr fun z hx hy => ?_
        exact Set.disjoint_left.mp (D.disjoint hj)
          (show (i.insertNth (z.1 0) a, z.2) ∈ D.piece j from hx)
          (show (i.insertNth (z.1 0) a, z.2) ∈ D.piece k from hy)
      cover := by
        ext z
        simp only [mem_iUnion]
        change (∃ j, (i.insertNth (z.1 0) a, z.2) ∈ D.piece j) ↔
          (i.insertNth (z.1 0) a, z.2) ∈ A
        have he := congrArg (fun C : Set Pt[n + 1, r] => (i.insertNth (z.1 0) a, z.2) ∈ C)
          D.cover
        exact mem_iUnion.symm.trans (Iff.of_eq he)
      proper := fun j => Section4.isProperInvariant_unaryFiber (S := S) i (D.proper j) a
      point_mem := fun j => Section4.mem_centerBase a .vf (D.point_mem j)
      point_ne_zero := D.point_ne_zero
      invariant := fun j t => by
        have he : Section4.vfFiber (piece j) t =
            {v : Fin 1 → K | i.insertNth (v 0) a ∈ Section4.vfFiber (D.piece j) t} := rfl
        rw [he]
        exact Section4.isInvariant_unaryFiber (S := S) (i := i) (D.invariant j t) a }
  obtain ⟨hi, hv⟩ := Section4.partitionPreparation_image_bounds D'
  refine .prepared D' (.id _ ⟨hi, hv, hi.doublyBounded⟩ (fun _ _ => rfl)) ?_
  intro z hz
  change z ∈ B at hz
  obtain ⟨l, hl⟩ := mem_iUnion.mp (D'.cover.symm ▸ hz)
  let x : Pt[n + 1, r] := (i.insertNth (z.1 0) a, z.2)
  change Section4.partitionPreparation D' z =
    ((fun _ => (Section4.prepareOne D i x).1 i), (Section4.prepareOne D i x).2)
  have hl' : x ∈ D.piece l := hl
  rw [Section4.partitionPreparation_piece_eq D' hl, Section4.prepareOne_piece D i hl']
  have he := Section4.prepareCoordinate_fiber (S := S) (D.point l) i
    (i.insertNth (z.1 0) a, z.2)
  simp only [Fin.insertNth_apply_same] at he
  have hz' : (fun _ : Fin 1 => z.1 0) = z.1 := by
    funext j
    rw [Fin.fin_one_eq_zero j]
  rw [hz'] at he
  rw [← he]

private theorem prepareOne_next {S : SortedSubstructure M₀}
    {N : ℕ} {A : Set Pt[n + 1, r]} (D : Section4.ProperPreparationPartition (S := S) A N)
    {F : OrderedFieldTerms L} (hF : InterpretsOrderedFieldTerms (A := K) F) (i : Fin (n + 1)) :
    let g := Section4.prepareOne D i
    ∃ D' : Section4.ProperPreparationPartition (S := S) (g '' A) N,
      D'.point = D.point ∧ ∀ j, D'.piece j = g '' D.piece j := by
  let g := Section4.prepareOne D i
  let tag (j : Fin N) := natRVEmbedding O hO.out (j.val + 1)
  let appendTag (j : Fin N) (z : Pt[n + 1, r + 1]) : Pt[n + 1, r + 1 + 1] :=
    (z.1, Fin.snoc z.2 (tag j))
  have him (j : Fin N) : g '' D.piece j =
      appendTag j '' (Section4.prepareCoordinate (S := S) (D.point j) i '' D.piece j) := by
    rw [image_image]
    exact image_congr fun _ hx => Section4.prepareOne_piece D i hx
  have hinv (j : Fin N) (t : Fin (r + 1 + 1) → RV0 O) :
      Section4.IsInvariant O (fun _ : Fin (n + 1) => O.valuation (D.point j))
        (Section4.vfFiber (g '' D.piece j) t) := by
    have hb := (map_ne_zero O.valuation).mpr (D.point_ne_zero j)
    rw [him]
    refine (Section4.isInvariant_const_iff hb).mpr ?_
    rintro a ⟨z, hz, he⟩ v hv
    have ha : z.1 = a := congrArg Prod.fst he
    have ht : (appendTag j z).2 = t := congrArg Prod.snd he
    rw [← ha] at hv
    exact ⟨(v, z.2), (Section4.isInvariant_const_iff hb).mp
      (Section4.prepareCoordinate_invariant (S := S) (D.point_ne_zero j) i (D.invariant j) z.2)
      z.1 hz hv, Prod.ext rfl ht⟩
  refine ⟨{ piece := fun j => g '' D.piece j
            point := D.point
            definable := fun j => Section4.mixedPred_image (Section4.prepareOne_graph hF D i j)
            disjoint := ?_
            cover := by rw [← image_iUnion, D.cover]
            proper := ?_
            point_mem := D.point_mem
            point_ne_zero := D.point_ne_zero
            invariant := hinv }, rfl, fun _ => rfl⟩
  · intro a b hab
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    change Section4.prepareOne D i y = Section4.prepareOne D i x at he
    rw [Section4.prepareOne_piece D i hy, Section4.prepareOne_piece D i hx] at he
    have hv := congrArg (fun z : Pt[n + 1, r + 1 + 1] => z.2 (Fin.last (r + 1))) he
    simp only [Fin.snoc_last] at hv
    exact hab (Fin.ext (Nat.add_right_cancel ((natRVEmbedding O hO.out).injective hv)).symm)
  · intro j
    have hp := Section4.prepareCoordinate_properInvariant (S := S) (D.point_ne_zero j) i
      (D.proper j) (D.invariant j)
    have hval : unsignedValue O (tag j) = 1 := by
      let _ := residueLinearOrder O hO.out
      let _ := residue_isOrderedRing O hO.out
      dsimp only [tag]
      rw [natRVEmbedding_apply, rv_natCast O hO.out]
      exact unsignedValue_residueRV_of_ne_zero O (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
    have hfst : Prod.fst '' (g '' D.piece j) =
        Prod.fst '' (Section4.prepareCoordinate (S := S) (D.point j) i '' D.piece j) := by
      rw [him, image_image]
    refine ⟨hfst.symm ▸ hp.bounded, ?_, O.valuation (D.point j),
      (map_ne_zero _).mpr (D.point_ne_zero j), hinv j⟩
    obtain ⟨δ, hδ, hbound⟩ := (isDoublyBoundedRV_iff _).mp hp.doublyBounded
    have hmin : 0 < min δ 1 := lt_min (zero_lt_iff.mpr hδ) zero_lt_one
    rw [him]
    refine (isDoublyBoundedRV_iff _).mpr ⟨min δ 1, hmin.ne', ?_⟩
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩ l
    refine Fin.lastCases ?_ (fun k => ?_) l
    · simpa only [appendTag, Fin.snoc_last, hval] using
        And.intro (min_le_right δ 1) ((one_le_inv₀ hmin).mpr (min_le_right δ 1))
    · have h := hbound z.2 ⟨z, hz, rfl⟩ k
      simpa only [appendTag, Fin.snoc_castSucc] using
        And.intro ((min_le_left δ 1).trans h.1)
          (h.2.trans (inv_anti₀ hmin (min_le_left _ _)))

private theorem partitionPreparation_relative {S : SortedSubstructure M₀}
    {F : OrderedFieldTerms L} (hF : InterpretsOrderedFieldTerms (A := K) F)
    {N : ℕ} {A : Set Pt[n + 1, r]} (D : Section4.ProperPreparationPartition (S := S) A N)
    (hA : MixedPred (J := L) S (fun v t => (v, t) ∈ A)) :
    ∃ (p : ℕ) (g : Pt[n + 1, r] → Pt[n + 1, p]),
      Section4.IsRelativelyPaperProperSpecialChain (S := S) A g ∧
      MixedPred (J := L) S (Section4.GraphOn A g) ∧
      ∃ e : LabelRecoding (n + 1) (r + (n + 1) + 1) p,
        ∀ x ∈ A, e.Agrees (Section4.partitionPreparation D x) (g x) := by
  let tag (l : Fin N) := natRVEmbedding O hO.out (l.val + 1)
  let step (k : ℕ) (hk : k ≤ n + 1) (l : Fin N) :=
    Section4.prepareInitialCoordinates (S := S) (r := r) (D.point l) k hk
  have run (k : ℕ) (hk : k ≤ n + 1) :
      ∃ (p : ℕ) (g : Pt[n + 1, r] → Pt[n + 1, p])
        (D' : Section4.ProperPreparationPartition (S := S) (g '' A) N)
        (e : Fin p → Fin (r + k + 1)) (a : Fin (r + k) → Fin p) (b : 0 < k → Fin p),
        Section4.IsRelativelyPaperProperSpecialChain (S := S) A g ∧
        MixedPred (J := L) S (Section4.GraphOn A g) ∧ D'.point = D.point ∧
        (∀ l, D'.piece l = g '' D.piece l) ∧
        ∀ l x, x ∈ D.piece l →
          g x = ((step k hk l x).1, Fin.snoc (step k hk l x).2 (tag l) ∘ e) ∧
          (g x).2 ∘ a = (step k hk l x).2 ∧ ∀ h, (g x).2 (b h) = tag l := by
    induction k with
    | zero =>
      let D₀ : Section4.ProperPreparationPartition (S := S) (_root_.id '' A) N :=
        { D with cover := D.cover.trans (image_id A).symm }
      refine ⟨r, _root_.id, D₀, Fin.castSucc, _root_.id,
        fun h => by omega, .nil A, Section4.recoding_graph_id hA, ?_⟩
      refine ⟨rfl, fun _ => (image_id _).symm, fun l x _ => ?_⟩
      have hs : step 0 hk l x = x := by
        refine Prod.ext (funext fun j => by simp [step, Section4.prepareInitialCoordinates]) ?_
        have he : (fun j : Fin 0 =>
            if O.valuation (x.1 (j.castLE hk)) < O.valuation (D.point l)
            then rv O 2 else rv O 1) = Fin.elim0 := funext fun j => j.elim0
        simp only [step, Section4.prepareInitialCoordinates, he, Fin.append_elim0]
        rfl
      rw [hs]
      refine ⟨Prod.ext rfl (funext fun j => ?_), rfl, fun h => by omega⟩
      change x.2 j = Fin.snoc (α := fun _ => RV0 O) x.2 (tag l) j.castSucc
      simp only [Fin.snoc_castSucc]
    | succ k ih =>
      obtain ⟨p, g, D', e, a, _, hg, hgraph, hpoint, hpiece, hEq⟩ := ih (Nat.le_of_succ_le hk)
      let i : Fin (n + 1) := ⟨k, hk⟩
      let w := Section4.prepareOne D' i
      obtain ⟨D'', hpoint', hpiece'⟩ := Section4.prepareOne_next D' hF i
      have hDef : MixedPred (J := L) S (Section4.GraphOn (g '' A) w) := by
        refine (MixedPred.iInter fun j => (Section4.prepareOne_graph hF D' i j).not).not.congr
          fun v t => ?_
        simp only [not_forall, not_not, Section4.GraphOn, ← D'.cover, mem_iUnion]
        exact exists_and_right
      let em : Fin (r + k + 1) → Fin (r + (k + 1) + 1) :=
        Fin.lastCases (Fin.last _) (Fin.castSucc ∘ Fin.castSucc)
      let e' : Fin (p + 1 + 1) → Fin (r + (k + 1) + 1) :=
        Fin.lastCases (Fin.last _) (Fin.lastCases (Fin.last (r + k)).castSucc (em ∘ e))
      let a' : Fin (r + (k + 1)) → Fin (p + 1 + 1) :=
        Fin.lastCases (Fin.last p).castSucc (Fin.castSucc ∘ Fin.castSucc ∘ a)
      let D₁ : Section4.ProperPreparationPartition (S := S) ((w ∘ g) '' A) N :=
        { D'' with cover := D''.cover.trans (image_image w g A) }
      refine ⟨_, w ∘ g, D₁, e', a', fun _ => Fin.last _,
        .comp hg (.step i (Section4.prepareOne_relative D' i) hDef),
        Section4.mixedPred_graph_comp hgraph hDef, hpoint'.trans hpoint, fun l => ?_, ?_⟩
      · exact (hpiece' l).trans ((congrArg (w '' ·) (hpiece l)).trans (image_image w g _))
      · intro l x hx
        obtain ⟨hEg, hEa, _⟩ := hEq l x hx
        have hw := Section4.prepareOne_piece D' i (hpiece l ▸ mem_image_of_mem g hx)
        rw [congrFun hpoint l] at hw
        have hs : step (k + 1) hk l x =
            Section4.prepareCoordinate (S := S) (D.point l) i (step k (Nat.le_of_succ_le hk) l x) :=
          congrFun (Section4.prepareInitialCoordinates_succ (S := S) (D.point l) k hk) x
        simp only [Function.comp_apply, hs, show w (g x) = _ from hw]
        constructor
        · refine Prod.ext ?_ (funext (Fin.lastCases ?_ (Fin.lastCases ?_ fun j => ?_)))
          · simp only [Section4.prepareCoordinate, congrArg Prod.fst hEg]
          · simp [e', tag]
          · simp [e', Section4.prepareCoordinate, congrArg Prod.fst hEg]
          · have h := congrFun (congrArg Prod.snd hEg) j
            cases hj : e j using Fin.lastCases <;>
              simpa [e', em, Section4.prepareCoordinate, Function.comp_apply, hj] using h
        · constructor
          · refine funext (Fin.lastCases ?_ fun j => ?_)
            · simp [a', Section4.prepareCoordinate, congrArg Prod.fst hEg]
            · simpa [a', Section4.prepareCoordinate, Function.comp_apply] using congrFun hEa j
          · intro _
            simp only [Fin.snoc_last, tag]
  obtain ⟨p, g, _, e, a, b, hg, hgraph, _, _, he⟩ := run (n + 1) le_rfl
  refine ⟨p, g, hg, hgraph, ⟨Fin.lastCases (b (Nat.succ_pos n)) a, Sum.inr ∘ e⟩, ?_⟩
  intro x hx
  obtain ⟨l, hl⟩ := mem_iUnion.mp (D.cover.symm ▸ hx)
  obtain ⟨hg', ha, hb⟩ := he l x hl
  have hs : step (n + 1) le_rfl l x = Section4.boundedPreparation O (D.point l) x := by
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
    · simp [step, Section4.prepareInitialCoordinates, Section4.boundedPreparation,
        Nat.le_of_lt_succ j.isLt]
    · rfl
  rw [Section4.partitionPreparation_piece_eq D hl]
  rw [hs] at hg' ha
  constructor
  · refine Prod.ext (congrArg (fun z : Pt[n + 1, p] => z.1) hg')
      (funext (Fin.lastCases ?_ fun j => ?_))
    · simpa [LabelRecoding.pull, tag] using hb (Nat.succ_pos n)
    · simpa [LabelRecoding.pull, Function.comp_apply] using congrFun ha j
  · exact hg'.symm

/-- **Definition 4.21.** A proper special covariant bijection on a definable domain
decomposes into a relative proper special chain up to RV recoding, including when
the original map starts with the preparation of Remark 4.9. -/
theorem IsPaperProperSpecialCovariant.exists_relativelyPaperProperSpecialChain
    {S : SortedSubstructure M₀} {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := K) F)
    {good : ∀ {s}, Centripetal O n s → Set Pt[n + 1, s] → Prop}
    {s : ℕ} {A : Set Pt[n + 1, r]} {f : Pt[n + 1, r] → Pt[n + 1, s]}
    (hf : Section4.IsPaperProperSpecialCovariant S (@good) A f)
    (hA : MixedPred (J := L) S (fun v t => (v, t) ∈ A)) :
    ∃ (q : ℕ) (g : Pt[n + 1, r] → Pt[n + 1, q]) (ρ : Label[q] → Fin s → RV0 O),
      Section4.IsRelativelyPaperProperSpecialChain (S := S) A g ∧
      ∀ x ∈ A, f x = ((g x).1, ρ (polydiscRVMap O (g x))) := by
  cases hf with
  | special hf =>
    exact ⟨s, f, Prod.snd,
      Section4.IsDescendingSpecialOfLength.exists_relativelyPaperProperSpecialChain hF hf hA,
      fun _ _ => rfl⟩
  | prepared D hf he =>
    obtain ⟨p, g, hg, hgD, e, hEg⟩ := Section4.partitionPreparation_relative hF D hA
    have hB : e.pull '' (g '' A) = Section4.partitionPreparation D '' A := by
      rw [image_image]
      exact EqOn.image_eq fun x hx => (hEg x hx).1
    obtain ⟨q, w, hw, e', hEw⟩ := Section4.properRecode
      (Section4.IsDescendingSpecialOfLength.toOfLength hf) e e.pull hB (by
        rintro _ ⟨x, hx, rfl⟩
        simpa only [(hEg x hx).1] using hEg x hx)
    refine ⟨q, w ∘ g, fun l => l.2 ∘ e'.old,
      .comp hg (Section4.paper_proper_direct_chain hF hw (Section4.mixedPred_image hgD)),
      fun x hx => ?_⟩
    rw [← he hx]
    change _ = e'.pull (w (g x))
    simpa only [Function.comp_apply, (hEg x hx).1] using (hEw (g x) (mem_image_of_mem g hx)).1.symm

end IntegrationTCVF.Section4
