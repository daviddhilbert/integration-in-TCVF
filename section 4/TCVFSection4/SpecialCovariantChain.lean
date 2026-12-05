module

public import TCVFSection4.CentripetalImage

/-!
# Alternating special covariant transformations

A chain pairs each lifted centripetal transformation with a regularization. A chain starts
with the identity. A special covariant transformation may need an initial regularization
to supply the first step's leading coordinate.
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
  {E : Type u} {P : E → RV0 O → RV0 O} {n : ℕ}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Pt[" r "]" => ((Fin (n + 1) → K) × (Fin r → RV0 O))
local notation "Label[" r "]" => ((Fin (n + 1) → RV0 O) × (Fin r → RV0 O))

/-- A length-indexed chain of lifted centripetal transformations followed by regularizations. -/
inductive IsSpecialCovariantChain (S : SortedSubstructure M₀) (kind : SpecialKind) :
    ℕ → {r r' : ℕ} → Set Pt[r] → (Pt[r] → Pt[r']) → Prop
  | nil {r : ℕ} (A : Set Pt[r]) (hA : kind.Domain O A) :
      IsSpecialCovariantChain S kind 0 A id
  | cons {ℓ r r' : ℕ} {A : Set Pt[r]} {f : Pt[r] → Pt[r']}
      (hf : IsSpecialCovariantChain S kind ℓ A f) (T : Centripetal O n r')
      (hT : T.Valid kind (f '' A)) (hdef : CentripetalDefinable S T)
      (hA : kind.Domain O (f '' A)) :
      IsSpecialCovariantChain S kind (ℓ + 1) A
        (regularize O ∘ T.lift ∘ f)

/-- An alternating chain gives a special covariant bijection of the same length. -/
theorem IsSpecialCovariantChain.toOfLength {S : SortedSubstructure M₀}
    {F : OrderedFieldTerms L} (I : CovarianceInputs (L := L) O P F)
    {kind : SpecialKind} {ℓ r r' : ℕ} {A : Set Pt[r]} {f : Pt[r] → Pt[r']}
    (h : IsSpecialCovariantChain S kind ℓ A f) :
    IsSpecialCovariantOfLength S kind ℓ A f := by
  induction h with
  | nil A hA => exact .id A hA
  | @cons m s p B g hf T hT hdef hA ih =>
    have hB : kind.Domain O (T.lift '' (g '' B)) := by
      cases kind with
      | pseudo => trivial
      | proper =>
        obtain ⟨hi, hb⟩ := Centripetal.isProperInvariant_lift_image I hT hdef
        exact ⟨hi, hb, hi.doublyBounded⟩
    simpa only [Nat.add_zero, Function.comp_assoc] using
      ih.comp ((IsSpecialCovariantOfLength.centripetal _ T hT hdef hA).comp (.regularize _ hB))

/-- The old RV tuple is a subtuple of the new one, and every new coordinate
is read from the old polydisc label. -/
private structure LabelRecoding (k r p : ℕ) where
  old : Fin r → Fin p
  extra : Fin p → Fin k ⊕ Fin r

namespace LabelRecoding

variable {r p : ℕ}

private def recover (e : LabelRecoding (n + 1) r p) (u : Label[p]) : Label[r] :=
  (u.1, u.2 ∘ e.old)

private def extend (e : LabelRecoding (n + 1) r p) (u : Label[r]) : Label[p] :=
  (u.1, Sum.elim u.1 u.2 ∘ e.extra)

private def pull (e : LabelRecoding (n + 1) r p) (y : Pt[p]) : Pt[r] := (y.1, y.2 ∘ e.old)

private def push (e : LabelRecoding (n + 1) r p) (y : Pt[r]) : Pt[p] :=
  (y.1, (e.extend (polydiscRVMap O y)).2)

private def Agrees (e : LabelRecoding (n + 1) r p) (y : Pt[r]) (z : Pt[p]) : Prop :=
  e.pull z = y ∧ e.push y = z

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem recover_label (e : LabelRecoding (n + 1) r p)
    {y : Pt[r]} {z : Pt[p]} (h : e.Agrees y z) :
    e.recover (polydiscRVMap O z) = polydiscRVMap O y :=
  congrArg (polydiscRVMap O) h.1

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem extend_label (e : LabelRecoding (n + 1) r p)
    {y : Pt[r]} {z : Pt[p]} (h : e.Agrees y z) :
    e.extend (polydiscRVMap O y) = polydiscRVMap O z :=
  congrArg (polydiscRVMap O) h.2

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem image_eq (e : LabelRecoding (n + 1) r p)
    {s : ℕ} {A : Set Pt[s]} {f : Pt[s] → Pt[r]} {g : Pt[s] → Pt[p]}
    (h : ∀ x ∈ A, e.Agrees (f x) (g x)) : e.push '' (f '' A) = g '' A := by
  rw [image_image]
  exact EqOn.image_eq (fun x hx => (h x hx).2)

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem part_eq (e : LabelRecoding (n + 1) r p)
    {s : ℕ} {A : Set Pt[s]} {f : Pt[s] → Pt[r]} {g : Pt[s] → Pt[p]}
    (h : ∀ x ∈ A, e.Agrees (f x) (g x)) {u : Label[r]} {v : Label[p]}
    (h₁ : e.recover v = u) (h₂ : e.extend u = v) :
    Centripetal.polydiscPart (g '' A) v = Centripetal.polydiscPart (f '' A) u := by
  ext a
  change ((a, v.2) ∈ g '' A ∧ rv O ∘ a = v.1) ↔
    ((a, u.2) ∈ f '' A ∧ rv O ∘ a = u.1)
  have hlabel : v.1 = u.1 := congrArg Prod.fst h₁
  constructor
  · rintro ⟨⟨x, hx, he⟩, ha⟩
    refine ⟨⟨x, hx, ?_⟩, ha.trans hlabel⟩
    rw [← (h x hx).1, he]
    exact Prod.ext rfl (show v.2 ∘ e.old = u.2 from congrArg Prod.snd h₁)
  · rintro ⟨⟨x, hx, he⟩, ha⟩
    refine ⟨⟨x, hx, ?_⟩, ha.trans hlabel.symm⟩
    rw [← (h x hx).2, he]
    exact Prod.ext rfl (show Sum.elim (rv O ∘ a) u.2 ∘ e.extra = v.2 by
      rw [ha]
      exact congrArg Prod.snd h₂)

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem domain_push (e : LabelRecoding (n + 1) r p)
    {kind : SpecialKind} {B : Set Pt[r]} (hB : kind.Domain O B) :
    kind.Domain O (e.push '' B) := by
  cases kind with
  | pseudo => trivial
  | proper =>
    let π : Pt[n + 1 + r] → Pt[p] := fun z =>
      (z.1, z.2 ∘ Sum.elim (Fin.castAdd r) (Fin.natAdd (n + 1)) ∘ e.extra)
    have he : π ∘ regularize O = e.push := by
      funext z
      refine Prod.ext rfl (funext fun j => ?_)
      cases hj : e.extra j <;> simp [π, push, extend, polydiscRVMap, regularize, hj]
    rw [← he]
    change SpecialKind.Domain O .proper ((fun x => π (regularize O x)) '' B)
    rw [← image_image π (regularize O) B]
    obtain ⟨hi, hb, -⟩ := hB
    have hreg := hi.regularize hb
    have hfst : Prod.fst '' (π '' (regularize O '' B)) = Prod.fst '' B := by
      simp only [image_image]
      rfl
    have hrv : IsDoublyBoundedRV O (Prod.snd '' (π '' (regularize O '' B))) := by
      obtain ⟨δ, hδ, hδb⟩ := (isDoublyBoundedRV_iff _).mp hreg.doublyBounded
      refine (isDoublyBoundedRV_iff _).mpr ⟨δ, hδ, ?_⟩
      rintro t ⟨_, ⟨z, hz, rfl⟩, rfl⟩ j
      exact hδb z.2 ⟨z, hz, rfl⟩ (Sum.elim (Fin.castAdd r) (Fin.natAdd (n + 1)) (e.extra j))
    refine ⟨⟨by rw [hfst]; exact hi.bounded, hrv, ?_⟩, by rw [hfst]; exact hb, hrv⟩
    obtain ⟨γ, hγ, hinv⟩ := hreg.radius
    refine ⟨γ, hγ, fun t => (isInvariant_const_iff hγ).mpr ?_⟩
    rintro a ⟨z, hz, hz'⟩ b hab
    have hza : z.1 = a := congrArg Prod.fst hz'
    have hb' : (b, z.2) ∈ regularize O '' B := (isInvariant_const_iff hγ).mp
      (hinv z.2) z.1 hz (by simpa only [hza] using hab)
    exact ⟨(b, z.2), hb', Prod.ext rfl
      (show (π z).2 = t from congrArg Prod.snd hz')⟩

private def centripetal (e : LabelRecoding (n + 1) r p)
    (T : Centripetal O n r) : Centripetal O n p where
  coord := T.coord
  lead := e.old T.lead
  locus := {u | e.recover u ∈ T.locus ∧ e.extend (e.recover u) = u}
  focus := T.focus ∘ e.pull
  radiusOther := T.radiusOther ∘ e.recover
  radiusFocus := T.radiusFocus ∘ e.recover
  aperture := T.aperture
  center := T.center
  liftPoint := T.liftPoint

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem inLocus_iff (e : LabelRecoding (n + 1) r p)
    {T : Centripetal O n r} {y : Pt[r]} {z : Pt[p]}
    (h : e.Agrees y z) : (e.centripetal T).InLocus z ↔ T.InLocus y := by
  change (_ ∈ T.locus ∧ _) ↔ _
  rw [e.recover_label h, e.extend_label h]
  exact ⟨And.left, fun hl => ⟨hl, rfl⟩⟩

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem collapsed_iff (e : LabelRecoding (n + 1) r p)
    {T : Centripetal O n r} {y : Pt[r]} {z : Pt[p]}
    (h : e.Agrees y z) : (e.centripetal T).Collapsed z ↔ T.Collapsed y := by
  have hVF : z.1 = y.1 := congrArg Prod.fst h.1
  rw [Centripetal.Collapsed, Centripetal.Collapsed, e.inLocus_iff h]
  simp only [Centripetal.collapseRadius, centripetal, hVF, Function.comp_apply, h.1]

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem valid (e : LabelRecoding (n + 1) r p)
    {kind : SpecialKind} {T : Centripetal O n r} {s : ℕ} {A : Set Pt[s]}
    {f : Pt[s] → Pt[r]} {g : Pt[s] → Pt[p]} (h : ∀ x ∈ A, e.Agrees (f x) (g x))
    (hT : T.Valid kind (f '' A)) (hB : kind.Domain O (g '' A)) :
    (e.centripetal T).Valid kind (g '' A) where
  regular z := by
    rintro ⟨x, hx, rfl⟩
    simpa only [centripetal, ← (h x hx).1, pull, Function.comp_apply] using
      hT.regular (f x) ⟨x, hx, rfl⟩
  locus_subset := by
    intro u hu
    have hu' : e.recover u ∈ T.locus := hu.1
    obtain ⟨_, ⟨x, hx, rfl⟩, he⟩ := hT.locus_subset hu'
    exact ⟨g x, ⟨x, hx, rfl⟩, (e.extend_label (h x hx)).symm.trans
      ((congrArg e.extend he).trans hu.2)⟩
  focus_update := fun y a => hT.focus_update (e.pull y) a
  focus_rv z := by
    rintro ⟨x, hx, rfl⟩ hl
    have hVF : (g x).1 = (f x).1 := congrArg Prod.fst (h x hx).1
    simpa only [centripetal, Function.comp_apply, (h x hx).1, hVF] using
      hT.focus_rv (f x) ⟨x, hx, rfl⟩ ((e.inLocus_iff (h x hx)).mp hl)
  invariant u hu := by
    change IsInvariant O _ (Centripetal.polydiscPart (g '' A) u)
    rw [e.part_eq h rfl hu.2]
    exact hT.invariant (e.recover u) hu.1
  covariant u hu := by
    change IsCovariant O _ _ (Centripetal.polydiscPart (g '' A) u) _
    rw [e.part_eq h rfl hu.2]
    exact hT.covariant (e.recover u) hu.1
  aperture_le := hT.aperture_le
  aperture_radius u hu := hT.aperture_radius (e.recover u) hu.1
  center_value := hT.center_value
  liftPoint_rv := hT.liftPoint_rv
  kind_spec := by
    cases kind with
    | pseudo => exact ⟨hT.kind_spec.1, fun u hu => hT.kind_spec.2 (e.recover u) hu.1⟩
    | proper =>
      exact ⟨hT.kind_spec.1, fun u hu => hT.kind_spec.2.1 (e.recover u) hu.1, hB.1, hB.2.1⟩

private theorem locus_definable (e : LabelRecoding (n + 1) r p)
    {S : SortedSubstructure M₀} {T : Centripetal O n r}
    (hdef : CentripetalDefinable S T) :
    MixedPred (O := O) (J := L) (P := P) S (I := Empty) (R := Fin (n + 1) ⊕ Fin p)
      (fun _ t => (t ∘ Sum.inl, t ∘ Sum.inr) ∈ (e.centripetal T).locus) := by
  have hp := hdef.locus.comap id (Sum.map id e.old)
  have hq := MixedPred.iInter fun j =>
    MixedPred.eq_rv (O := O) (J := L) (P := P) (S := S) (I := Empty)
      (Sum.map id e.old (e.extra j)) (Sum.inr j)
  exact (hp.and hq).congr fun _ t => by
    change (_ ∧ (∀ j, t (Sum.map id e.old (e.extra j)) = t (Sum.inr j))) ↔ (_ ∧ _)
    constructor
    · rintro ⟨hl, ht⟩
      refine ⟨hl, Prod.ext rfl (funext fun j => ?_)⟩
      have hj := ht j
      cases he : e.extra j <;> simpa [extend, recover, he, Function.comp_apply] using hj
    · rintro ⟨hl, ht⟩
      refine ⟨hl, fun j => ?_⟩
      have hj := congrFun (congrArg Prod.snd ht) j
      cases he : e.extra j <;> simpa [extend, recover, he, Function.comp_apply] using hj

private theorem definable (e : LabelRecoding (n + 1) r p)
    {S : SortedSubstructure M₀} {T : Centripetal O n r}
    (hdef : CentripetalDefinable S T) : CentripetalDefinable S (e.centripetal T) where
  locus := e.locus_definable hdef
  focus := (hdef.focus.comap id e.old).congr fun _ _ => Iff.rfl
  radiusOther := by
    refine ((hdef.radiusOther.comap id (Sum.map (Sum.map id e.old) id)).and
      ((e.locus_definable hdef).comap id Sum.inl)).congr fun _ _ => ?_
    exact ⟨fun ⟨⟨_, hv⟩, hl⟩ => ⟨hl, hv⟩,
      fun ⟨hl, hv⟩ => ⟨⟨hl.1, hv⟩, hl⟩⟩
  radiusFocus := by
    refine ((hdef.radiusFocus.comap id (Sum.map (Sum.map id e.old) id)).and
      ((e.locus_definable hdef).comap id Sum.inl)).congr fun _ _ => ?_
    exact ⟨fun ⟨⟨_, hv⟩, hl⟩ => ⟨hl, hv⟩,
      fun ⟨hl, hv⟩ => ⟨⟨hl.1, hv⟩, hl⟩⟩
  center := hdef.center
  liftPoint := hdef.liftPoint

private def addRegularization (e : LabelRecoding (n + 1) r p) (lead : Fin (n + 1) → Fin p) :
    LabelRecoding (n + 1) (n + 1 + r) p where
  old := Fin.addCases lead e.old
  extra := Sum.map id (Fin.natAdd (n + 1)) ∘ e.extra

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem agrees_regularize (e : LabelRecoding (n + 1) r p)
    {y : Pt[r]} {z : Pt[p]} (h : e.Agrees y z)
    (lead : Fin (n + 1) → Fin p) (hlead : ∀ i, z.2 (lead i) = rv O (z.1 i)) :
    (e.addRegularization lead).Agrees (regularize O y) z := by
  have hVF : z.1 = y.1 := congrArg Prod.fst h.1
  have hold : z.2 ∘ e.old = y.2 := congrArg Prod.snd h.1
  have hextra : Sum.elim (rv O ∘ y.1) y.2 ∘ e.extra = z.2 := congrArg Prod.snd h.2
  constructor
  · refine Prod.ext hVF (funext (Fin.addCases (fun i => ?_) (fun j => ?_)))
    · simpa [pull, addRegularization, regularize, ← hVF] using hlead i
    · simpa [pull, addRegularization, regularize, Function.comp_apply] using congrFun hold j
  · refine Prod.ext hVF.symm (funext fun j => ?_)
    have hj := congrFun hextra j
    cases he : e.extra j <;>
      simpa [push, extend, polydiscRVMap, addRegularization, regularize, he, Function.comp_apply]
        using hj

private def addStep (e : LabelRecoding (n + 1) r p) (T : Centripetal O n r) : LabelRecoding
    (n + 1) (r + 1) (n + 1 + (p + 1)) where
  old := Fin.natAdd (n + 1) ∘ Fin.lastCases (Fin.last p) (Fin.castSucc ∘ e.old)
  extra := Fin.addCases Sum.inl <| Fin.lastCases (.inr (Fin.last r)) fun j =>
    Sum.elim (fun i => if i = T.coord then .inr (Fin.castSucc T.lead) else .inl i)
      (fun i => .inr (Fin.castSucc i)) (e.extra j)

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem agrees_step (e : LabelRecoding (n + 1) r p)
    {T : Centripetal O n r} {y : Pt[r]} {z : Pt[p]}
    (h : e.Agrees y z) (hlead : y.2 T.lead = rv O (y.1 T.coord)) :
    (e.addStep T).Agrees (T.lift y) (regularize O ((e.centripetal T).lift z)) := by
  classical
  have hVF : z.1 = y.1 := congrArg Prod.fst h.1
  have hold : z.2 ∘ e.old = y.2 := congrArg Prod.snd h.1
  have hextra : Sum.elim (rv O ∘ y.1) y.2 ∘ e.extra = z.2 := congrArg Prod.snd h.2
  have hcol := e.collapsed_iff (T := T) h
  have hloc := e.inLocus_iff (T := T) h
  have htag : ((e.centripetal T).lift z).2 (Fin.last p) = (T.lift y).2 (Fin.last r) := by
    simp only [Centripetal.lift, Fin.snoc_last, hcol]
  have hnew : ((e.centripetal T).lift z).1 = (T.lift y).1 := by
    simp only [Centripetal.lift]
    simp only [hcol, hloc]
    simp only [centripetal, Function.comp_apply, h.1, hVF]
  constructor
  · refine Prod.ext hnew (funext (Fin.lastCases ?_ fun j => ?_))
    · simpa only [pull, addStep, Function.comp_apply, Fin.lastCases_last, regularize,
        Fin.append_right] using htag
    · simpa [pull, addStep, regularize, Centripetal.lift, Function.comp_apply] using
        congrFun hold j
  · refine Prod.ext hnew.symm (funext (Fin.addCases (fun i => ?_) (Fin.lastCases ?_ fun j => ?_)))
    · simp [push, extend, polydiscRVMap, addStep, regularize, hnew]
    · simpa only [push, extend, addStep, regularize, Function.comp_apply, Fin.addCases_right,
        Fin.lastCases_last, Sum.elim_inr, polydiscRVMap, Fin.append_right] using htag.symm
    · have hj := congrFun hextra j
      cases he : e.extra j with
      | inr i =>
        simpa [push, extend, polydiscRVMap, addStep, regularize, Centripetal.lift, he,
          Function.comp_apply] using hj
      | inl i =>
        by_cases hi : i = T.coord
        · subst i
          simpa [push, extend, polydiscRVMap, addStep, regularize, Centripetal.lift, he,
            Function.comp_apply, hlead] using hj
        · simpa [push, extend, polydiscRVMap, addStep, regularize, Centripetal.lift, he,
            Function.comp_apply, Function.update_of_ne hi, hi] using hj

end LabelRecoding

private theorem IsSpecialCovariantOfLength.extend_chain {S : SortedSubstructure M₀}
    {kind : SpecialKind} {ℓ r r' : ℕ} {B : Set Pt[r]} {f : Pt[r] → Pt[r']}
    (hf : IsSpecialCovariantOfLength S kind ℓ B f) {s : ℕ} {A : Set Pt[s]} :
    ∀ {m p : ℕ} {b : Pt[s] → Pt[r]} {g : Pt[s] → Pt[p]},
      b '' A = B → IsSpecialCovariantChain S kind m A g →
      (∃ lead : Fin (n + 1) → Fin p,
        ∀ x ∈ A, ∀ i, (g x).2 (lead i) = rv O ((g x).1 i)) →
      (∃ e : LabelRecoding (n + 1) r p, ∀ x ∈ A, e.Agrees (b x) (g x)) →
      ∃ (p' : ℕ) (g' : Pt[s] → Pt[p']), IsSpecialCovariantChain S kind (m + ℓ) A g' ∧
        (∃ lead : Fin (n + 1) → Fin p',
          ∀ x ∈ A, ∀ i, (g' x).2 (lead i) = rv O ((g' x).1 i)) ∧
        ∃ e : LabelRecoding (n + 1) r' p', ∀ x ∈ A, e.Agrees (f (b x)) (g' x) := by
  induction hf with
  | id B hB =>
    intro m p b g hb hg hreg he
    exact ⟨p, g, hg, hreg, he⟩
  | regularize B hB =>
    rintro m p b g hb hg ⟨lead, hlead⟩ ⟨e, he⟩
    exact ⟨p, g, hg, ⟨lead, hlead⟩, e.addRegularization lead,
      fun x hx => e.agrees_regularize (he x hx) lead (hlead x hx)⟩
  | centripetal B T hT hdef hB =>
    rintro m p b g hb hg hreg ⟨e, he⟩
    subst B
    have hgdom : kind.Domain O (g '' A) := by
      rw [← e.image_eq he]
      exact e.domain_push hB
    let T' := e.centripetal T
    let g' := Section4.regularize O ∘ T'.lift ∘ g
    refine ⟨_, g', hg.cons T' (e.valid he hT hgdom) (e.definable hdef) hgdom, ?_, ?_⟩
    · exact ⟨Fin.castAdd _, fun x hx i => Fin.append_left _ _ i⟩
    · exact ⟨e.addStep T, fun x hx => e.agrees_step (he x hx) (hT.regular _ ⟨x, hx, rfl⟩)⟩
  | @comp ℓ₁ ℓ₂ r₁ r₂ r₃ B₁ f₁ f₂ hf₁ hf₂ ih₁ ih₂ =>
    intro m p b g hb hg hreg he
    obtain ⟨p', g', hg', hreg', he'⟩ := ih₁ hb hg hreg he
    have hb' : (f₁ ∘ b) '' A = f₁ '' B₁ := by
      change (fun x => f₁ (b x)) '' A = _
      rw [← image_image, hb]
    obtain ⟨p'', g'', hg'', hreg'', he''⟩ := ih₂ hb' hg' hreg' he'
    exact ⟨p'', g'', by simpa only [Nat.add_assoc] using hg'', hreg'', he''⟩
  | congr hf₁ he₁ ih =>
    intro m p b g hb hg hreg he
    obtain ⟨p', g', hg', hreg', e', he'⟩ := ih hb hg hreg he
    refine ⟨p', g', hg', hreg', e', fun x hx => ?_⟩
    exact he₁ (hb ▸ mem_image_of_mem b hx) ▸ he' x hx

/-- On a domain with RV coordinates recording all VF leading terms, an alternating chain
of the same length gives the original map up to a recoding of its RV coordinates. -/
theorem IsSpecialCovariantOfLength.exists_chain_of_regular {S : SortedSubstructure M₀}
    {kind : SpecialKind} {ℓ r r' : ℕ} {A : Set Pt[r]} {f : Pt[r] → Pt[r']}
    (hf : IsSpecialCovariantOfLength S kind ℓ A f) (lead : Fin (n + 1) → Fin r)
    (hlead : ∀ x ∈ A, ∀ i, x.2 (lead i) = rv O (x.1 i)) :
    ∃ (r'' : ℕ) (g : Pt[r] → Pt[r'']) (ρ : Label[r''] → Fin r' → RV0 O),
      IsSpecialCovariantChain S kind ℓ A g ∧
        ∀ x ∈ A, f x = ((g x).1, ρ (polydiscRVMap O (g x))) := by
  obtain ⟨r'', g, hg, -, e, he⟩ := hf.extend_chain
    (b := _root_.id) (g := _root_.id) (m := 0) (A := A) (image_id' A) (.nil A hf.domain)
    ⟨lead, hlead⟩ ⟨⟨_root_.id, Sum.inr⟩, fun x _ => ⟨rfl, rfl⟩⟩
  exact ⟨r'', g, fun t => t.2 ∘ e.old, by simpa only [Nat.zero_add] using hg,
    fun x hx => (he x hx).1.symm⟩

/-- After an initial regularization, any special covariant bijection agrees on its domain
with a same-length alternating chain up to a recoding of its RV coordinates. -/
theorem IsSpecialCovariantOfLength.exists_chain {S : SortedSubstructure M₀}
    {kind : SpecialKind} {ℓ r r' : ℕ} {A : Set Pt[r]} {f : Pt[r] → Pt[r']}
    (hf : IsSpecialCovariantOfLength S kind ℓ A f) :
    ∃ (r'' : ℕ) (g : Pt[n + 1 + r] → Pt[r'']) (ρ : Label[r''] → Fin r' → RV0 O),
      IsSpecialCovariantChain S kind ℓ (Section4.regularize O '' A) g ∧ ∀ x ∈ A,
        f x =
          let y := g (Section4.regularize O x)
          (y.1, ρ (polydiscRVMap O y)) := by
  let b : Pt[n + 1 + r] → Pt[r] := fun x => (x.1, x.2 ∘ Fin.natAdd (n + 1))
  have hb : b ∘ Section4.regularize O = _root_.id := by
    funext x
    exact Prod.ext rfl (funext fun j => Fin.append_right _ _ j)
  have hbA : b '' (Section4.regularize O '' A) = A := by
    rw [image_image]
    change (b ∘ Section4.regularize O) '' A = _
    rw [hb, image_id]
  obtain ⟨r'', g, hg, -, e, he⟩ := hf.extend_chain
    (b := b) (g := _root_.id) (m := 0) hbA (.nil _ hf.domain.regularize)
    ⟨Fin.castAdd r, by rintro _ ⟨x, hx, rfl⟩ i; exact Fin.append_left _ _ i⟩
    ⟨⟨Fin.natAdd (n + 1), Fin.addCases Sum.inl Sum.inr⟩, by
      rintro _ ⟨x, hx, rfl⟩
      have hx' : b (Section4.regularize O x) = x := congrFun hb x
      refine ⟨rfl, ?_⟩
      rw [hx']
      refine Prod.ext rfl (funext (Fin.addCases (fun i => ?_) (fun j => ?_))) <;>
        simp [LabelRecoding.push, LabelRecoding.extend, polydiscRVMap, Section4.regularize]⟩
  refine ⟨r'', g, fun t => t.2 ∘ e.old, by simpa only [Nat.zero_add] using hg, fun x hx => ?_⟩
  change f x = e.pull (g (Section4.regularize O x))
  simpa only [show b (Section4.regularize O x) = x from congrFun hb x] using
    (he (Section4.regularize O x) ⟨x, hx, rfl⟩).1.symm

local notation "UnaryPoint[" r "]" => ((Fin 1 → K) × (Fin r → RV0 O))

/-- An initial regularization makes a length-one transformation possible with no input RV
coordinates. No positive-length alternating chain starts on this domain. -/
theorem exists_length_one_without_chain {S : SortedSubstructure M₀}
    {F : OrderedFieldTerms L} (hF : InterpretsOrderedFieldTerms (A := K) F) :
    ∃ f : UnaryPoint[0] → UnaryPoint[2],
      IsSpecialCovariantOfLength (n := 0) S .pseudo 1 univ f ∧
        ¬ ∃ (r : ℕ) (g : UnaryPoint[0] → UnaryPoint[r]),
          IsSpecialCovariantChain (n := 0) S .pseudo 1 univ g := by
  let T : Centripetal O 0 1 :=
    ⟨0, 0, ∅, fun _ => 0, fun _ => 0, fun _ => 0, 0, 0, 0⟩
  have hT : T.Valid .pseudo (regularize O '' (univ : Set (UnaryPoint[0]))) := by
    refine ⟨?_, empty_subset _, (fun _ _ => rfl), ?_, ?_, ?_, zero_le, ?_, ?_, ?_, rfl, ?_⟩
    · rintro _ ⟨x, _, rfl⟩
      change (Fin.append (rv O ∘ x.1) x.2) (Fin.castAdd 0 0) = rv O (x.1 0)
      exact Fin.append_left _ _ _
    · simp [Centripetal.InLocus, T]
    · simp [T]
    · simp [T]
    · simp [T]
    · simp [T]
    · simp [T]
    · simp [T]
  have hdef : CentripetalDefinable S T := by
    have hfalse (R : Type) (j : R) :
        MixedPred (O := O) (J := L) (P := P) S (fun (_ : Empty → K) (_ : R → RV0 O) =>
          False) :=
      (MixedPred.eq_rv (S := S) (I := Empty) j j).not.congr fun _ _ => by simp
    refine ⟨?_, MixedPred.eq_zero hF _, ?_, ?_, ?_, ?_⟩
    · exact (hfalse _ (.inl 0)).congr fun _ _ => by simp [T]
    · exact (hfalse _ (.inr ())).congr fun _ _ => by simp [T]
    · exact (hfalse _ (.inr ())).congr fun _ _ => by simp [T]
    · exact S.closed .rvZero (fun i => i.elim0) (fun i => i.elim0)
    · let B := subfieldOfFieldSubstructure F hF (vfReductOfSortedSubstructure O hO.out P S)
      exact (mem_subfieldOfFieldSubstructure F hF _ _).mp B.zero_mem
  refine ⟨T.lift ∘ regularize O, ?_, ?_⟩
  · exact (.regularize _ trivial : IsSpecialCovariantOfLength S .pseudo 0 univ _).comp
      (.centripetal _ T hT hdef trivial)
  · rintro ⟨r, g, hg⟩
    cases hg with
    | cons hf U _ _ _ =>
      cases hf with
      | nil => exact Fin.elim0 U.lead

end IntegrationTCVF.Section4
