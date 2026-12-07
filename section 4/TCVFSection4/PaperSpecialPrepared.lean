module

public import TCVFSection4.PaperSpecialChain
public import TCVFSection4.ProperPreparation
public import TCVFSection4.ContinuousSpecial
public import TCVFSection4.CentripetalGeometry
public import TCVFSection4.SpecialRestriction
public import TCVFSection4.RelativeProperSpecial
public import TCVFSection4.Proposition413

import all TCVFSection4.SpecialCovariantChain

/-!
# Descending special covariant bijections and finite preparation

Definition 4.8 allows regularizations to be moved into an alternating chain. A flexible
certificate records the live field coordinates and the descent condition at each centripetal
step, together with a chosen property of the steps. Remark 4.9 supplies a preparation on
each piece of a finite definable partition. The prepared points retain the piece index
and the set of field coordinates left live by the preparation.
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
local notation "Mask[" r "]" => (Pt[r] → Finset (Fin (n + 1)))

open Classical in
/-- **Definition 4.8.** A lifted special covariant bijection with `ℓ` centripetal steps, input
mask `J` and output mask `J'`. Regularizations preserve the live coordinates. Each centripetal
step satisfies `good`, descends to the unlifted points, and removes the collapsed coordinate
from the mask. -/
inductive IsDescendingSpecialOfLength (S : SortedSubstructure M₀) (kind : SpecialKind)
    (good : ∀ {r}, Centripetal O n r → Set Pt[r] → Prop) :
    ℕ → {r r' : ℕ} → Set Pt[r] → Mask[r] → (Pt[r] → Pt[r']) → Mask[r'] → Prop
  /-- The identity preserves the live coordinates on the domain. -/
  | id {r : ℕ} {J J' : Mask[r]} (A : Set Pt[r]) (hA : kind.Domain O A)
      (hJ : ∀ x ∈ A, J' x = J x) :
      IsDescendingSpecialOfLength S kind (@good) 0 A J _root_.id J'
  /-- Regularization adds leading terms and preserves the live coordinates. -/
  | regularize {r : ℕ} {J : Mask[r]} {J' : Mask[(n + 1) + r]} (A : Set Pt[r])
      (hA : kind.Domain O A) (hJ : ∀ x ∈ A, J' (Section4.regularize O x) = J x) :
      IsDescendingSpecialOfLength S kind (@good) 0 A J (Section4.regularize O) J'
  /-- A lifted centripetal step descends and removes its moved coordinate on collapse. -/
  | centripetal {r : ℕ} {J : Mask[r]} {J' : Mask[r + 1]} (A : Set Pt[r]) (T : Centripetal O n r)
      (hT : T.Valid kind A) (hdef : CentripetalDefinable S T) (hA : kind.Domain O A)
      (hgood : good T A) (hdesc : T.DescendsOn A J)
      (hJ : ∀ y ∈ A, J' (T.lift y) = if T.Collapsed y then (J y).erase T.coord else J y) :
      IsDescendingSpecialOfLength S kind (@good) 1 A J T.lift J'
  /-- Composition uses the output mask of the first map as the input mask of the second map. -/
  | comp {ℓ m r r' r'' : ℕ} {A : Set Pt[r]} {J : Mask[r]} {f : Pt[r] → Pt[r']}
      {J' : Mask[r']} {g : Pt[r'] → Pt[r'']} {J'' : Mask[r'']}
      (hf : IsDescendingSpecialOfLength S kind (@good) ℓ A J f J')
      (hg : IsDescendingSpecialOfLength S kind (@good) m (f '' A) J' g J'') :
      IsDescendingSpecialOfLength S kind (@good) (ℓ + m) A J (g ∘ f) J''
  /-- Agreement of maps and their output masks on the domain transports the certificate. -/
  | congr {ℓ r r' : ℕ} {A : Set Pt[r]} {J : Mask[r]} {f g : Pt[r] → Pt[r']}
      {J' J'' : Mask[r']}
      (hf : IsDescendingSpecialOfLength S kind (@good) ℓ A J f J') (he : EqOn f g A)
      (hJ : ∀ x ∈ A, J'' (g x) = J' (f x)) :
      IsDescendingSpecialOfLength S kind (@good) ℓ A J g J''

namespace IsDescendingSpecialOfLength

/-- **Definition 4.8.** Forgetting the masks and step condition gives a special covariant
bijection of the same length. -/
theorem toOfLength {S : SortedSubstructure M₀}
    {kind : SpecialKind} {good : ∀ {s}, Centripetal O n s → Set Pt[s] → Prop}
    {ℓ r r' : ℕ} {A : Set Pt[r]} {J : Mask[r]} {f : Pt[r] → Pt[r']} {J' : Mask[r']}
    (h : IsDescendingSpecialOfLength S kind (@good) ℓ A J f J') :
    IsSpecialCovariantOfLength S kind ℓ A f := by
  induction h with
  | id A hA _ => exact .id A hA
  | regularize A hA _ => exact .regularize A hA
  | centripetal A T hT hdef hA _ _ _ => exact .centripetal A T hT hdef hA
  | comp _ _ ihf ihg => exact .comp ihf ihg
  | congr _ he _ ih => exact .congr ih he

open Classical in
/-- **Definition 4.8.** The lifted map induces a map on unlifted points with their live masks. -/
theorem unliftPoint_eq {S : SortedSubstructure M₀}
    {kind : SpecialKind} {good : ∀ {r}, Centripetal O n r → Set Pt[r] → Prop}
    {ℓ r r' : ℕ} {A : Set Pt[r]} {J : Mask[r]} {f : Pt[r] → Pt[r']} {J' : Mask[r']}
    (h : IsDescendingSpecialOfLength S kind (@good) ℓ A J f J') {x y : Pt[r]}
    (hx : x ∈ A) (hy : y ∈ A) (hJ : J x = J y)
    (hu : unliftPoint (J x) x = unliftPoint (J y) y) :
    J' (f x) = J' (f y) ∧ unliftPoint (J' (f x)) (f x) = unliftPoint (J' (f y)) (f y) := by
  have unliftPoint_regularize_eq_iff {s : ℕ}
      {x y : Pt[s]} {I : Finset (Fin (n + 1))} :
      unliftPoint I (Section4.regularize O x) = unliftPoint I (Section4.regularize O y) ↔
      unliftPoint I x = unliftPoint I y := by
    constructor
    · intro h
      have hv := congrArg Prod.fst h
      have ht := congrArg (fun z => z.2.1) h
      refine Prod.ext hv (Prod.ext ht ?_)
      exact funext fun j => by
        have he := congrArg (fun z => z.2.2 (Fin.natAdd (n + 1) j)) h
        simpa [unliftPoint, Section4.regularize] using he
    · intro h
      have hv := congrArg Prod.fst h
      have ht := congrArg (fun z => z.2.1) h
      refine Prod.ext hv (Prod.ext ht ?_)
      have hrv := congrArg Prod.fst (Section4.polydiscRVMap_eq_of_unliftPoint h)
      have hsnd := Section4.snd_eq_of_unliftPoint h
      exact congrArg₂ Fin.append hrv hsnd
  induction h with
  | id _ _ hm =>
    exact ⟨by simpa only [_root_.id, hm x hx, hm y hy] using hJ,
      by simpa only [_root_.id, hm x hx, hm y hy] using hu⟩
  | regularize _ _ hm =>
    refine ⟨by simpa only [hm x hx, hm y hy] using hJ, ?_⟩
    rw [hm x hx, hm y hy, ← hJ] at ⊢
    rw [← hJ] at hu
    exact unliftPoint_regularize_eq_iff.mpr hu
  | @centripetal s J J' A T hT hdef hA hgood hdesc hm =>
    let post : Mask[(n + 1) + (s + 1)] := fun z => J' (z.1, z.2 ∘ Fin.natAdd (n + 1))
    have hpost (z : Pt[s + 1]) : post (Section4.regularize O z) = J' z := by
      simp [post, Section4.regularize, Function.comp_def]
    have hchain : IsLiftedSpecialChain S kind 1 A J
        (Section4.regularize O ∘ T.lift) post := by
      apply IsLiftedSpecialChain.cons (.nil A J hA) T
      · simpa only [image_id] using hT
      · exact hdef
      · simpa only [image_id] using hA
      · simpa only [image_id] using hdesc
      · simpa only [image_id, hpost] using hm
    obtain ⟨he, hu'⟩ := IsLiftedSpecialChain.unliftPoint_eq hchain hx hy hJ hu
    simp only [Function.comp_apply, hpost] at he hu'
    refine ⟨he, ?_⟩
    rw [← he] at hu' ⊢
    exact unliftPoint_regularize_eq_iff.mp hu'
  | comp hf _ ihf ihg =>
    obtain ⟨he, hu'⟩ := ihf hx hy hJ hu
    exact ihg (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) he hu'
  | congr _ he hm ih =>
    rw [hm x hx, hm y hy, ← he hx, ← he hy]
    exact ih hx hy hJ hu

/-- **Definition 4.8.** A certificate restricts to a subset when its images along the chain
are admissible domains and the centripetal steps with their loci cut down stay valid, definable,
and satisfy the step condition. The masks on the subset and its image are inherited. -/
theorem restrict {S : SortedSubstructure M₀}
    {kind : SpecialKind} {good : ∀ {s}, Centripetal O n s → Set Pt[s] → Prop}
    {ℓ r r' : ℕ} {A : Set Pt[r]} {J : Mask[r]} {f : Pt[r] → Pt[r']} {J' : Mask[r']}
    (h : IsDescendingSpecialOfLength S kind (@good) ℓ A J f J') {B : Set Pt[r]} (hBA : B ⊆ A)
    (hdom : ∀ {m s : ℕ} {p : Pt[r] → Pt[s]},
      IsSpecialCovariantOfLength S kind m A p → kind.Domain O (p '' B))
    (hstep : ∀ {m s : ℕ} {p : Pt[r] → Pt[s]}, IsSpecialCovariantOfLength S kind m A p →
      ∀ T : Centripetal O n s, T.Valid kind (p '' A) → CentripetalDefinable S T →
        good T (p '' A) →
        (T.restrictLocus (p '' B)).Valid kind (p '' B) ∧
          CentripetalDefinable S (T.restrictLocus (p '' B)) ∧
          good (T.restrictLocus (p '' B)) (p '' B)) :
    IsDescendingSpecialOfLength S kind (@good) ℓ B J f J' := by
  induction h with
  | id A hA hm =>
    exact .id B (by simpa only [image_id] using hdom (.id A hA)) (fun x hx => hm x (hBA hx))
  | regularize A hA hm =>
    exact .regularize B (by simpa only [image_id] using hdom (.id A hA))
      (fun x hx => hm x (hBA hx))
  | @centripetal s J J' A T hT hdef hA hgood hdesc hm =>
    have hB : kind.Domain O B := by simpa only [image_id] using hdom (.id A hA)
    have hr := hstep (.id A hA) T (by simpa only [image_id] using hT) hdef
      (by simpa only [image_id] using hgood)
    simp only [image_id] at hr
    obtain ⟨hval, hdef', hgood'⟩ := hr
    have he : EqOn (T.restrictLocus B).lift T.lift B :=
      Section4.Centripetal.restrictLocus_lift_eqOn
    refine .congr (.centripetal B (T.restrictLocus B) hval hdef' hB hgood' ?_ ?_)
      he (fun x hx => congrArg J' (he hx).symm)
    · exact ⟨fun x hx hl => hdesc.live_coord x (hBA hx) hl.1,
        fun x hx y hy hl => hdesc.focus_eq x (hBA hx) y (hBA hy) hl.1⟩
    · intro x hx
      rw [he hx, Section4.Centripetal.collapsed_restrictLocus_iff hx]
      exact hm x (hBA hx)
  | @comp l m r s t A J f J' g J'' hf hg ihf ihg =>
    refine .comp (ihf hBA hdom hstep) (ihg (image_mono hBA) ?_ ?_)
    · intro k u p hp
      simpa only [image_comp] using hdom (.comp (toOfLength hf) hp)
    · intro k u p hp T hT hdef hgood
      simpa only [image_comp] using hstep (.comp (toOfLength hf) hp) T
        (by simpa only [image_comp] using hT) hdef (by simpa only [image_comp] using hgood)
  | congr _ he hm ih =>
    exact .congr (ih hBA hdom hstep) (he.mono hBA) (fun x hx => hm x (hBA hx))

end IsDescendingSpecialOfLength

namespace IsDescendingSpecialOfLength

open Classical in
private theorem extend_liftedChain {S : SortedSubstructure M₀}
    {kind : SpecialKind} {good : ∀ {r}, Centripetal O n r → Set Pt[r] → Prop}
    {ℓ r r' : ℕ} {B : Set Pt[r]} {J : Mask[r]}
    {f : Pt[r] → Pt[r']} {J' : Mask[r']}
    (hf : IsDescendingSpecialOfLength S kind good ℓ B J f J')
    {s : ℕ} {A : Set Pt[s]} {J₀ : Mask[s]} :
    ∀ {m p : ℕ} {b : Pt[s] → Pt[r]} {g : Pt[s] → Pt[p]}
      {Jg : Mask[p]},
      b '' A = B → IsLiftedSpecialChain S kind m A J₀ g Jg →
      (∃ lead : Fin (n + 1) → Fin p,
        ∀ x ∈ A, ∀ i, (g x).2 (lead i) = rv O ((g x).1 i)) →
      (∃ e : LabelRecoding (n + 1) r p, ∀ x ∈ A, e.Agrees (b x) (g x)) →
      (∀ x ∈ A, J (b x) = Jg (g x)) →
      ∃ (p' : ℕ) (g' : Pt[s] → Pt[p']) (Jg' : Mask[p']),
        IsLiftedSpecialChain S kind (m + ℓ) A J₀ g' Jg' ∧
        (∃ lead : Fin (n + 1) → Fin p',
          ∀ x ∈ A, ∀ i, (g' x).2 (lead i) = rv O ((g' x).1 i)) ∧
        (∃ e : LabelRecoding (n + 1) r' p', ∀ x ∈ A, e.Agrees (f (b x)) (g' x)) ∧
        (∀ x ∈ A, J' (f (b x)) = Jg' (g' x)) := by
  induction hf with
  | id B _ hJ =>
    intro m p b g Jg hb hg hreg he hmask
    exact ⟨p, g, Jg, hg, hreg, he, fun x hx =>
      (hJ _ (hb ▸ mem_image_of_mem b hx)).trans (hmask x hx)⟩
  | regularize B _ hJ =>
    rintro m p b g Jg hb hg ⟨lead, hlead⟩ ⟨e, he⟩ hmask
    exact ⟨p, g, Jg, hg, ⟨lead, hlead⟩, ⟨e.addRegularization lead,
      fun x hx => LabelRecoding.agrees_regularize e (he x hx) lead (hlead x hx)⟩,
      fun x hx => (hJ _ (hb ▸ mem_image_of_mem b hx)).trans (hmask x hx)⟩
  | @centripetal r J J' B T hT hdef hB _ hdesc hJ =>
    rintro m p b g Jg hb hg hreg ⟨e, he⟩ hmask
    subst B
    have hgdom : kind.Domain O (g '' A) := by
      rw [← LabelRecoding.image_eq e he]
      exact LabelRecoding.domain_push e hB
    let T' := e.centripetal T
    have hdesc' : T'.DescendsOn (g '' A) Jg := by
      constructor
      · rintro _ ⟨x, hx, rfl⟩ hl
        rw [← hmask x hx]
        exact hdesc.live_coord _ ⟨x, hx, rfl⟩
          ((LabelRecoding.inLocus_iff e (he x hx)).mp hl)
      · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hl hM hu
        change T.focus (e.pull (g x)) = T.focus (e.pull (g y))
        rw [(he x hx).1, (he y hy).1]
        rw [← hmask x hx, ← hmask y hy] at hM hu
        apply hdesc.focus_eq _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
          ((LabelRecoding.inLocus_iff e (he x hx)).mp hl) hM
        have hpull := congrArg (fun d => (d.1, d.2.1, d.2.2 ∘ e.old)) hu
        change unliftPoint (J (b x)) (e.pull (g x)) =
          unliftPoint (J (b y)) (e.pull (g y)) at hpull
        simpa only [(he x hx).1, (he y hy).1] using hpull
    let g' := Section4.regularize O ∘ T'.lift ∘ g
    let e' := e.addStep T
    let Jg' := J' ∘ e'.pull
    have he' : ∀ x ∈ A, e'.Agrees (T.lift (b x)) (g' x) :=
      fun x hx => LabelRecoding.agrees_step e (he x hx) (hT.regular _ ⟨x, hx, rfl⟩)
    have hmask' : ∀ x ∈ A, J' (T.lift (b x)) = Jg' (g' x) :=
      fun x hx => congrArg J' (he' x hx).1.symm
    have hstep : ∀ z ∈ g '' A, Jg' (Section4.regularize O (T'.lift z)) =
        if T'.Collapsed z then (Jg z).erase T'.coord else Jg z := by
      rintro _ ⟨x, hx, rfl⟩
      change Jg' (g' x) = if T'.Collapsed (g x) then (Jg (g x)).erase T'.coord else Jg (g x)
      rw [← hmask' x hx, hJ _ ⟨x, hx, rfl⟩,
        LabelRecoding.collapsed_iff e (he x hx), hmask x hx]
      rfl
    refine ⟨_, g', Jg', ?_,
      ⟨Fin.castAdd _, fun x hx i => Fin.append_left _ _ i⟩, ⟨e', he'⟩, hmask'⟩
    exact IsLiftedSpecialChain.cons hg T' (LabelRecoding.valid e he hT hgdom)
      (LabelRecoding.definable e hdef) hgdom hdesc' Jg' hstep
  | @comp ℓ₁ ℓ₂ r₁ r₂ r₃ B₁ J₁ f₁ J₂ f₂ J₃ hf₁ hf₂ ih₁ ih₂ =>
    intro m p b g Jg hb hg hreg he hmask
    obtain ⟨p', g', Jg', hg', hreg', he', hmask'⟩ := ih₁ hb hg hreg he hmask
    have hb' : (f₁ ∘ b) '' A = f₁ '' B₁ := by
      change (fun x => f₁ (b x)) '' A = _
      rw [← image_image, hb]
    obtain ⟨p'', g'', Jg'', hg'', hreg'', he'', hmask''⟩ := ih₂ hb' hg' hreg' he' hmask'
    exact ⟨p'', g'', Jg'', by simpa only [Nat.add_assoc] using hg'', hreg'', he'', hmask''⟩
  | congr hf₁ he₁ hJ ih =>
    intro m p b g Jg hb hg hreg he hmask
    obtain ⟨p', g', Jg', hg', hreg', ⟨e', he'⟩, hmask'⟩ := ih hb hg hreg he hmask
    exact ⟨p', g', Jg', hg', hreg',
      ⟨e', fun x hx => he₁ (hb ▸ mem_image_of_mem b hx) ▸ he' x hx⟩,
      fun x hx => (hJ _ (hb ▸ mem_image_of_mem b hx)).trans (hmask' x hx)⟩

/-- **Definition 4.8.** After an initial regularization, a descending special covariant bijection
is given by a same-length alternating chain up to recoding its RV coordinates, with the original
live coordinates at the input and output. -/
theorem exists_liftedChain {S : SortedSubstructure M₀}
    {kind : SpecialKind} {good : ∀ {r}, Centripetal O n r → Set Pt[r] → Prop}
    {ℓ r r' : ℕ} {A : Set Pt[r]} {J : Mask[r]}
    {f : Pt[r] → Pt[r']} {J' : Mask[r']}
    (hf : IsDescendingSpecialOfLength S kind good ℓ A J f J') :
    ∃ (r'' : ℕ) (J₀ : Mask[n + 1 + r]) (g : Pt[n + 1 + r] → Pt[r''])
      (J'' : Mask[r'']) (ρ : Label[r''] → Fin r' → RV0 O),
      IsLiftedSpecialChain S kind ℓ (Section4.regularize O '' A) J₀ g J'' ∧
      ∀ x ∈ A, J₀ (Section4.regularize O x) = J x ∧
        f x = (let y := g (Section4.regularize O x)
          (y.1, ρ (polydiscRVMap O y))) ∧
        J' (f x) = J'' (g (Section4.regularize O x)) := by
  let e : LabelRecoding (n + 1) r (n + 1 + r) :=
    ⟨Fin.natAdd (n + 1), Fin.addCases Sum.inl Sum.inr⟩
  let b := e.pull (O := O)
  let J₀ := J ∘ b
  have hb (x : Pt[r]) : b (Section4.regularize O x) = x :=
    Prod.ext rfl (funext fun j => Fin.append_right _ _ j)
  have hbA : b '' (Section4.regularize O '' A) = A := by
    rw [image_image]
    change (b ∘ Section4.regularize O) '' A = A
    rw [show b ∘ Section4.regularize O = _root_.id from funext hb, image_id]
  have he (x : Pt[r]) : e.Agrees x (Section4.regularize O x) := by
    refine ⟨hb x, Prod.ext rfl (funext (Fin.addCases (fun i => ?_) (fun j => ?_)))⟩ <;>
      simp [e, LabelRecoding.push, LabelRecoding.extend, polydiscRVMap, Section4.regularize]
  have hdom : kind.Domain O (Section4.regularize O '' A) :=
    SpecialKind.Domain.regularize (IsSpecialCovariantOfLength.domain (toOfLength hf))
  obtain ⟨r'', g, J'', hg, -, ⟨ρ, hρ⟩, hmask⟩ := extend_liftedChain hf (m := 0) (b := b)
    (g := _root_.id) hbA (.nil _ J₀ hdom)
    ⟨Fin.castAdd r, by rintro _ ⟨x, hx, rfl⟩ i; exact Fin.append_left _ _ i⟩
    ⟨e, by rintro _ ⟨x, hx, rfl⟩; simpa only [hb, _root_.id] using he x⟩ (fun _ _ => rfl)
  refine ⟨r'', J₀, g, J'', fun t => t.2 ∘ ρ.old, by simpa only [Nat.zero_add] using hg, ?_⟩
  intro x hx
  have hx' : Section4.regularize O x ∈ Section4.regularize O '' A := mem_image_of_mem _ hx
  refine ⟨congrArg J (hb x), ?_, ?_⟩
  · change f x = ρ.pull (g (Section4.regularize O x))
    simpa only [hb] using (hρ _ hx').1.symm
  · simpa only [hb] using hmask _ hx'

end IsDescendingSpecialOfLength

section PartitionPreparation

local notation "PrepPt[" k ", " r "]" => ((Fin k → K) × (Fin r → RV0 O))

/-- **Remark 4.9.** A finite definable partition into proper invariant pieces, each with a
nonzero base point whose value is a radius of invariance for its field fibers. -/
structure ProperPreparationPartition {S : SortedSubstructure M₀} {k r : ℕ}
    (A : Set PrepPt[k, r]) (N : ℕ) where
  /-- The pieces of the partition. -/
  piece : Fin N → Set PrepPt[k, r]
  /-- The base point used to translate the origin discs on each piece. -/
  point : Fin N → K
  /-- Each piece is definable over the base. -/
  definable : ∀ i, MixedPred (J := L) S (fun v t => (v, t) ∈ piece i)
  /-- Distinct pieces are disjoint. -/
  disjoint : Pairwise fun i j => Disjoint (piece i) (piece j)
  /-- The pieces cover the domain. -/
  cover : (⋃ i, piece i) = A
  /-- Each piece is proper invariant. -/
  proper : ∀ i, IntegrationTCVF.Section4.IsProperInvariant O (piece i)
  /-- The translation points belong to the base. -/
  point_mem : ∀ i, point i ∈ S.carrier .vf
  /-- Each translation point represents a nonzero valuation radius. -/
  point_ne_zero : ∀ i, point i ≠ 0
  /-- The field fibers of each piece are invariant at its translation radius. -/
  invariant : ∀ i t, IntegrationTCVF.Section4.IsInvariant O
    (fun _ : Fin k => O.valuation (point i)) (IntegrationTCVF.Section4.vfFiber (piece i) t)

/-- **Remark 4.9.** Prepare the origin discs on each piece and append a nonzero RV tag for
the piece, in addition to the tags for moved coordinates. -/
@[expose]
def partitionPreparation {S : SortedSubstructure M₀}
    {k r N : ℕ} {A : Set PrepPt[k, r]}
    (D : ProperPreparationPartition (S := S) A N) (y : PrepPt[k, r]) : PrepPt[k, r + k + 1] := by
  classical
  exact if h : ∃ i, y ∈ D.piece i then
    let z := IntegrationTCVF.Section4.boundedPreparation O (D.point h.choose) y
    (z.1, Fin.snoc z.2 (natRVEmbedding O hO.out (h.choose.val + 1)))
  else (y.1, fun _ => 0)

/-- **Remark 4.9.** On a given piece the partition preparation is the translation preparation
at that piece's radius with its RV tag appended. -/
theorem partitionPreparation_piece_eq {S : SortedSubstructure M₀}
    {k r N : ℕ} {A : Set PrepPt[k, r]}
    (D : ProperPreparationPartition (S := S) A N) {i : Fin N} {y : PrepPt[k, r]}
    (hy : y ∈ D.piece i) :
    let z := IntegrationTCVF.Section4.boundedPreparation O (D.point i) y
    partitionPreparation D y = (z.1, Fin.snoc z.2 (natRVEmbedding O hO.out (i.val + 1))) := by
  have h : ∃ j, y ∈ D.piece j := ⟨i, hy⟩
  have hi : h.choose = i := by
    by_contra hne
    exact Set.disjoint_left.mp (D.disjoint hne) h.choose_spec hy
  simp only [partitionPreparation, dite_eq_left h, hi]

/-- **Remark 4.9.** The live field coordinates after preparation are read from the RV tags
that mark the unmoved coordinates. -/
@[expose]
def partitionPreparationMask {S : SortedSubstructure M₀}
    {k r N : ℕ} {A : Set PrepPt[k, r]}
    (_D : ProperPreparationPartition (S := S) A N) (z : PrepPt[k, r + k + 1]) :
    Finset (Fin k) := by
  classical
  exact Finset.univ.filter (fun j => z.2 (Fin.natAdd r j).castSucc = rv O 1)

/-- **Remark 4.9.** The mask on a prepared point consists of exactly the coordinates outside
the open zero-centred disc at the piece's radius. -/
theorem mem_partitionPreparationMask {S : SortedSubstructure M₀}
    {k r N : ℕ} {A : Set PrepPt[k, r]}
    (D : ProperPreparationPartition (S := S) A N) {i : Fin N} {y : PrepPt[k, r]}
    (hy : y ∈ D.piece i) (j : Fin k) :
    j ∈ partitionPreparationMask D (partitionPreparation D y) ↔
      ¬ O.valuation (y.1 j) < O.valuation (D.point i) := by
  classical
  rw [IntegrationTCVF.Section4.partitionPreparation_piece_eq D hy]
  simp only [partitionPreparationMask, Finset.mem_filter, Finset.mem_univ, true_and,
    IntegrationTCVF.Section4.boundedPreparation, Fin.snoc_castSucc, Fin.append_right]
  split_ifs with hj
  · simpa only [hj, not_true_eq_false, iff_false] using IntegrationTCVF.Section4.rv_two_ne_rv_one O
  · simp [hj]

/-- **Remark 4.9.** The RV piece tag and coordinate tags make the preparation injective on
the whole partition. -/
theorem partitionPreparation_injOn {S : SortedSubstructure M₀}
    {k r N : ℕ} {A : Set PrepPt[k, r]}
    (D : ProperPreparationPartition (S := S) A N) : InjOn (partitionPreparation D) A := by
  intro x hx y hy he
  obtain ⟨i, hi⟩ := mem_iUnion.mp (D.cover.symm ▸ hx)
  obtain ⟨j, hj⟩ := mem_iUnion.mp (D.cover.symm ▸ hy)
  rw [IntegrationTCVF.Section4.partitionPreparation_piece_eq D hi,
    IntegrationTCVF.Section4.partitionPreparation_piece_eq D hj] at he
  have htag := congrArg (fun z : PrepPt[k, r + k + 1] => z.2 (Fin.last (r + k))) he
  simp only [Fin.snoc_last] at htag
  have hij := Fin.ext (Nat.add_right_cancel ((natRVEmbedding O hO.out).injective htag))
  subst j
  apply IntegrationTCVF.Section4.boundedPreparation_injective (D.point i)
  simpa only [Fin.init_snoc] using
    congrArg (fun z : PrepPt[k, r + k + 1] => (z.1, Fin.init z.2)) he

/-- **Remark 4.9.** The graph of the partition preparation is definable over the base. -/
theorem mixedPred_partitionPreparation_graph {S : SortedSubstructure M₀}
    {k r N : ℕ} {A : Set PrepPt[k, r]}
    {F : OrderedFieldTerms L} (hF : InterpretsOrderedFieldTerms (A := K) F)
    (D : ProperPreparationPartition (S := S) A N) :
    MixedPred (J := L) S (IntegrationTCVF.Section4.GraphOn A (partitionPreparation D)) := by
  let R := Fin r ⊕ Fin (r + k + 1)
  let rename : Fin r ⊕ Fin (r + k) → R := Sum.map id Fin.castSucc
  have htag (i : Fin N) : natRVEmbedding O hO.out (i.val + 1) ∈ S.carrier .rv := by
    let B := subfieldOfFieldSubstructure F hF (vfReductOfSortedSubstructure O hO.out P S)
    refine natRVEmbedding_mem_base O hO.out P S (fun j => ?_) (i.val + 1)
    exact (mem_subfieldOfFieldSubstructure F hF _ _).mp (natCast_mem B j)
  have hpiece (i : Fin N) := (D.definable i).comap
    (Sum.inl : Fin k → Fin k ⊕ Fin k) (Sum.inl : Fin r → R)
  have hprep (i : Fin N) :=
    (IntegrationTCVF.Section4.mixedPred_boundedPreparation_graph
      (n := k) (r := r) hF (D.point_mem i)).comap id rename
  have hlast (i : Fin N) :=
    IntegrationTCVF.Section4.mixedPred_rv_eq_param (I := Fin k ⊕ Fin k)
      ((Sum.inr (Fin.last (r + k))) : R) _ (htag i)
  refine (MixedPred.iInter fun i => ((hpiece i).and ((hprep i).and (hlast i))).not).not.congr
    fun v t => ?_
  classical
  simp only [not_forall, not_not]
  let x : PrepPt[k, r] := (v ∘ Sum.inl, t ∘ Sum.inl)
  let y : PrepPt[k, r + k + 1] := (v ∘ Sum.inr, t ∘ Sum.inr)
  change (∃ i, x ∈ D.piece i ∧
      IntegrationTCVF.Section4.boundedPreparation O (D.point i) x = (y.1, Fin.init y.2) ∧
      y.2 (Fin.last (r + k)) = natRVEmbedding O hO.out (i.val + 1)) ↔
    x ∈ A ∧ partitionPreparation D x = y
  constructor
  · rintro ⟨i, hi, hp, ht⟩
    refine ⟨D.cover ▸ mem_iUnion.mpr ⟨i, hi⟩, ?_⟩
    rw [IntegrationTCVF.Section4.partitionPreparation_piece_eq D hi, hp, ← ht, Fin.snoc_init_self]
  · rintro ⟨hx, hy⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (D.cover.symm ▸ hx)
    rw [IntegrationTCVF.Section4.partitionPreparation_piece_eq D hi] at hy
    refine ⟨i, hi, ?_, ?_⟩
    · simpa only [Fin.init_snoc] using
        congrArg (fun z : PrepPt[k, r + k + 1] => (z.1, Fin.init z.2)) hy
    · simpa only [Fin.snoc_last] using
        (congrArg (fun z : PrepPt[k, r + k + 1] => z.2 (Fin.last (r + k))) hy).symm

private theorem partitionPreparation_piece_image_eq {S : SortedSubstructure M₀}
    {k r N : ℕ} {A : Set PrepPt[k, r]}
    (D : ProperPreparationPartition (S := S) A N) (i : Fin N)
    {C : Set PrepPt[k, r]} (hC : C ⊆ D.piece i) :
    partitionPreparation D '' C =
      (fun z : PrepPt[k, r + k] => (z.1, Fin.snoc z.2 (natRVEmbedding O hO.out (i.val + 1)))) ''
        (IntegrationTCVF.Section4.boundedPreparation O (D.point i) '' C) := by
  conv_rhs => rw [image_image]
  exact image_congr fun y hy => IntegrationTCVF.Section4.partitionPreparation_piece_eq D (hC hy)

private theorem partitionPreparation_piece_invariant {S : SortedSubstructure M₀}
    {k r N : ℕ} {A : Set PrepPt[k, r]}
    (D : ProperPreparationPartition (S := S) A N) (i : Fin N) :
    ∀ t, IntegrationTCVF.Section4.IsInvariant O (fun _ : Fin k => O.valuation (D.point i))
      (IntegrationTCVF.Section4.vfFiber (partitionPreparation D '' D.piece i) t) := by
  intro t
  have hb : O.valuation (D.point i) ≠ 0 := (map_ne_zero _).mpr (D.point_ne_zero i)
  let B := IntegrationTCVF.Section4.boundedPreparation O (D.point i) '' D.piece i
  let tag := natRVEmbedding O hO.out (i.val + 1)
  let addTag (z : PrepPt[k, r + k]) : PrepPt[k, r + k + 1] := (z.1, Fin.snoc z.2 tag)
  rw [partitionPreparation_piece_image_eq D i Subset.rfl]
  change IntegrationTCVF.Section4.IsInvariant O (fun _ : Fin k => O.valuation (D.point i))
    (IntegrationTCVF.Section4.vfFiber (addTag '' B) t)
  refine (IntegrationTCVF.Section4.isInvariant_const_iff hb).mpr ?_
  intro a ha w hw
  obtain ⟨z, hz, he⟩ := ha
  have ha' : a = z.1 := (congrArg Prod.fst he).symm
  have ht : Fin.snoc z.2 tag = t := congrArg Prod.snd he
  have hwB : (w, z.2) ∈ B :=
    (IntegrationTCVF.Section4.isInvariant_const_iff hb).mp
      (IntegrationTCVF.Section4.isInvariant_boundedPreparation_image
        (D.point_ne_zero i) (D.invariant i) z.2) a
      (show (a, z.2) ∈ B from ha' ▸ hz) hw
  exact ⟨(w, z.2), hwB, Prod.ext rfl ht⟩

private theorem partitionPreparation_piece_bounds {S : SortedSubstructure M₀}
    {k r N : ℕ} {A : Set PrepPt[k, r]}
    (D : ProperPreparationPartition (S := S) A N) (i : Fin N) :
    IntegrationTCVF.Section4.IsProperInvariant O (partitionPreparation D '' D.piece i) ∧
    IsDoublyBoundedVF O (Prod.fst '' (partitionPreparation D '' D.piece i)) := by
  let B := IntegrationTCVF.Section4.boundedPreparation O (D.point i) '' D.piece i
  have hB := IntegrationTCVF.Section4.isProperInvariant_boundedPreparation_image
    (D.point_ne_zero i) (D.proper i) (D.invariant i)
  have hfst : Prod.fst '' (partitionPreparation D '' D.piece i) = Prod.fst '' B := by
    rw [partitionPreparation_piece_image_eq D i Subset.rfl, image_image]
  have hRV : IsDoublyBoundedRV O (Prod.snd '' (partitionPreparation D '' D.piece i)) := by
    have htag : unsignedValue O (natRVEmbedding O hO.out (i.val + 1)) = 1 := by
      let _ := residueLinearOrder O hO.out
      let _ := residue_isOrderedRing O hO.out
      rw [natRVEmbedding_apply, rv_natCast O hO.out]
      exact unsignedValue_residueRV_of_ne_zero O (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
    obtain ⟨δ, hδ, hbound⟩ := (isDoublyBoundedRV_iff _).mp hB.doublyBounded
    have hmin : 0 < min δ 1 := lt_min (zero_lt_iff.mpr hδ) zero_lt_one
    have hle : δ⁻¹ ≤ (min δ 1)⁻¹ := inv_anti₀ hmin (min_le_left _ _)
    rw [partitionPreparation_piece_image_eq D i Subset.rfl]
    refine (isDoublyBoundedRV_iff _).mpr ⟨min δ 1, hmin.ne', ?_⟩
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩ j
    refine Fin.lastCases ?_ (fun l => ?_) j
    · simpa only [Fin.snoc_last, htag] using
        And.intro (min_le_right δ 1) ((one_le_inv₀ hmin).mpr (min_le_right δ 1))
    · have hb := hbound z.2 ⟨z, hz, rfl⟩ l
      simpa only [Fin.snoc_castSucc] using
        And.intro ((min_le_left δ 1).trans hb.1) (hb.2.trans hle)
  refine ⟨⟨hfst.symm ▸ hB.bounded, hRV, O.valuation (D.point i),
    (map_ne_zero _).mpr (D.point_ne_zero i), partitionPreparation_piece_invariant D i⟩, ?_⟩
  exact hfst.symm ▸ IntegrationTCVF.Section4.isDoublyBoundedVF_boundedPreparation_image
    (D.point_ne_zero i) (D.proper i).bounded

/-- **Remark 4.9.** The prepared partition has proper invariant image and doubly bounded field
and RV projections. -/
theorem partitionPreparation_image_bounds {S : SortedSubstructure M₀}
    {k r N : ℕ} {A : Set PrepPt[k, r]}
    (D : ProperPreparationPartition (S := S) A N) :
    IntegrationTCVF.Section4.IsProperInvariant O (partitionPreparation D '' A) ∧
    IsDoublyBoundedVF O (Prod.fst '' (partitionPreparation D '' A)) := by
  have hcover : partitionPreparation D '' A = ⋃ i, partitionPreparation D '' D.piece i :=
    (congrArg (fun C => partitionPreparation D '' C) D.cover.symm).trans image_iUnion
  rw [hcover]
  refine ⟨IntegrationTCVF.Section4.properInvariant_iUnion
    (fun i => (partitionPreparation_piece_bounds D i).1), ?_⟩
  choose γ hγ hbound using fun i =>
    (isDoublyBoundedVF_iff _).mp (partitionPreparation_piece_bounds D i).2
  obtain ⟨δ, hδ, hle⟩ := IntegrationTCVF.Section4.exists_common_radius γ hγ
  refine (isDoublyBoundedVF_iff _).mpr ⟨δ, hδ, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ j
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  obtain ⟨hl, hu⟩ := hbound i _ ⟨x, hi, rfl⟩ j
  exact ⟨(hle i).trans hl, hu.trans (inv_anti₀ (zero_lt_iff.mpr hδ) (hle i))⟩

private theorem partitionPreparation_piece_fiber_image {S : SortedSubstructure M₀}
    {k r N : ℕ} {A : Set PrepPt[k, r]}
    (D : ProperPreparationPartition (S := S) A N) (i : Fin N) (y : PrepPt[k, r])
    (hy : y ∈ D.piece i) :
    let b := D.point i
    partitionPreparation D '' {w ∈ D.piece i | w.2 = y.2 ∧ ∀ j,
        if O.valuation (y.1 j) < O.valuation b then O.valuation (w.1 j) < O.valuation b
        else w.1 j = y.1 j} =
      {z | z.2 = (partitionPreparation D y).2 ∧ ∀ j,
        if O.valuation (y.1 j) < O.valuation b then rv O (z.1 j) = rv O b
        else z.1 j = y.1 j} := by
  dsimp only
  rw [partitionPreparation_piece_image_eq D i (fun _ h => h.1),
    (IntegrationTCVF.Section4.boundedPreparation_fiber_image_of_ne_zero
      (D.point_mem i) (D.point_ne_zero i) (D.proper i) (D.invariant i)).2.2.2.2 y hy]
  rw [IntegrationTCVF.Section4.partitionPreparation_piece_eq D hy]
  let tag := natRVEmbedding O hO.out (i.val + 1)
  let s := (IntegrationTCVF.Section4.boundedPreparation O (D.point i) y).2
  change (fun p : PrepPt[k, r + k] => (p.1, Fin.snoc p.2 tag)) ''
    {p | p.2 = s ∧ ∀ j, if O.valuation (y.1 j) < O.valuation (D.point i)
        then rv O (p.1 j) = rv O (D.point i) else p.1 j = y.1 j} =
    {z : PrepPt[k, r + k + 1] | z.2 = Fin.snoc s tag ∧ ∀ j,
      if O.valuation (y.1 j) < O.valuation (D.point i) then rv O (z.1 j) = rv O (D.point i)
      else z.1 j = y.1 j}
  ext z
  constructor
  · rintro ⟨p, ⟨hp, hfield⟩, rfl⟩
    refine ⟨?_, hfield⟩
    change Fin.snoc (α := fun _ => RV0 O) p.2 tag = Fin.snoc s tag
    rw [hp]
  · rintro ⟨hz, hfield⟩
    exact ⟨(z.1, s), ⟨rfl, hfield⟩, Prod.ext rfl hz.symm⟩

private theorem partitionPreparation_unlifted_definable {S : SortedSubstructure M₀}
    {k r N : ℕ} {A : Set PrepPt[k, r]}
    {F : OrderedFieldTerms L} (hF : InterpretsOrderedFieldTerms (A := K) F)
    (D : ProperPreparationPartition (S := S) A N) (i : Fin N) (J : Set (Fin k)) :
    MixedPred (J := L) S (fun v t => (v, t) ∈
      IntegrationTCVF.Section4.boundedPreparation_unliftedPiece (S := S) (D.point i) J
        (D.piece i)) := by
  classical
  let b := D.point i
  let X := {j // j ∉ J}
  let Y := Fin r ⊕ {j // j ∈ J}
  have hb : ({b} : Set K) ⊆ S.carrier .vf := singleton_subset_iff.mpr (D.point_mem i)
  let q : ({b} : Set K) := ⟨b, rfl⟩
  have hrb : rv O b ∈ S.carrier .rv := by
    rw [← canonicalStructure_rvMap (L := L) O hO.out P]
    exact S.rvMap_mem (D.point_mem i)
  have hval (j : Fin k) : MixedPred (J := L) S (I := X ⊕ Fin k) (R := Y)
      (fun v _ => O.valuation (v (.inr j)) < O.valuation b) :=
    ((IntegrationTCVF.Section4.mixedPredS_val_le hF hb
      (.var (.inl q)) (.var (.inr 0)) (fun _ : Fin 1 => Sum.inr j)).not).congr
      (fun _ _ => by simp [q, not_le])
  have hpattern (j : Fin k) : MixedPred (J := L) S (I := X ⊕ Fin k) (R := Y)
      (fun v _ => O.valuation (v (.inr j)) < O.valuation b ↔ j ∈ J) := by
    by_cases hj : j ∈ J
    · exact (hval j).congr fun _ _ => by simp [hj]
    · exact (hval j).not.congr fun _ _ => by simp [hj]
  have hfield : MixedPred (J := L) S (I := X ⊕ Fin k) (R := Y)
      (fun v _ => ∀ j : X, v (Sum.inr j.val) = v (Sum.inl j)) :=
    MixedPred.iInter fun j => MixedPred.eq_vf (Sum.inr j.val) (Sum.inl j)
  have htag : MixedPred (J := L) S (I := X ⊕ Fin k) (R := Y)
      (fun _ t => ∀ j : {j // j ∈ J}, t (.inr j) = rv O b) :=
    MixedPred.iInter fun j => IntegrationTCVF.Section4.mixedPred_rv_eq_param (Sum.inr j) _ hrb
  refine ((((D.definable i).comap Sum.inr Sum.inl).and ((MixedPred.iInter hpattern).and
    (hfield.and htag))).exists_vf (I := X) (Y := Fin k)).congr fun v t => ?_
  constructor
  · rintro ⟨a, ha, hpat, hv, ht⟩
    exact ⟨(a, t ∘ Sum.inl), ⟨ha, hpat⟩, Prod.ext (funext hv)
      (funext (Sum.rec (fun _ => rfl) (fun j => (ht j).symm)))⟩
  · rintro ⟨⟨a, s⟩, ⟨ha, hpat⟩, he⟩
    have hs : s = t ∘ Sum.inl := funext fun j => congrFun (congrArg Prod.snd he) (Sum.inl j)
    exact ⟨a, hs ▸ ha, hpat, fun j => congrFun (congrArg Prod.fst he) j,
      fun j => (congrFun (congrArg Prod.snd he) (Sum.inr j)).symm⟩

/-- **Remark 4.9.** A finite definable partition with prescribed radii has an injective definable
preparation with proper invariant, doubly bounded image. Each piece keeps its radius of
invariance. Its origin discs translate onto the corresponding RV discs with derivative one,
and its unlifted pieces retain exactly the unmoved field coordinates. -/
theorem remark_4_9_partition {S : SortedSubstructure M₀}
    {k r N : ℕ} {A : Set PrepPt[k, r]}
    {F : OrderedFieldTerms L} (hF : InterpretsOrderedFieldTerms (A := K) F)
    (D : ProperPreparationPartition (S := S) A N) :
    let p := partitionPreparation D
    InjOn p A ∧ MixedPred (J := L) S (IntegrationTCVF.Section4.GraphOn A p) ∧
    IntegrationTCVF.Section4.IsProperInvariant O (p '' A) ∧
    IsDoublyBoundedVF O (Prod.fst '' (p '' A)) ∧ IsDoublyBoundedRV O (Prod.snd '' (p '' A)) ∧
    ∀ i,
      let b := D.point i
      MixedPred (J := L) S (fun v t => (v, t) ∈ p '' D.piece i) ∧
      IntegrationTCVF.Section4.IsProperInvariant O (p '' D.piece i) ∧
      IsDoublyBoundedVF O (Prod.fst '' (p '' D.piece i)) ∧
      (∀ t, IntegrationTCVF.Section4.IsInvariant O (fun _ : Fin k => O.valuation b)
        (IntegrationTCVF.Section4.vfFiber (p '' D.piece i) t)) ∧
      (∀ y ∈ D.piece i, p '' {w ∈ D.piece i | w.2 = y.2 ∧ ∀ j,
          if O.valuation (y.1 j) < O.valuation b then O.valuation (w.1 j) < O.valuation b
          else w.1 j = y.1 j} =
        {z | z.2 = (p y).2 ∧ ∀ j,
          if O.valuation (y.1 j) < O.valuation b then rv O (z.1 j) = rv O b
          else z.1 j = y.1 j}) ∧
      (∀ J : Set (Fin k),
        let B := IntegrationTCVF.Section4.boundedPreparation_unliftedPiece (S := S) b J (D.piece i)
        MixedPred (J := L) S (fun v t => (v, t) ∈ B) ∧
        IsDoublyBoundedVF O (Prod.fst '' B) ∧ IsDoublyBoundedRV O (Prod.snd '' B) ∧
        ∀ t, IntegrationTCVF.Section4.IsInvariant O
          (fun _ : {j // j ∉ J} => O.valuation b) (IntegrationTCVF.Section4.vfFiber B t)) ∧
      (∀ (J : Set (Fin k)) (y : PrepPt[k, r]), y ∈ D.piece i →
        (∀ j, O.valuation (y.1 j) < O.valuation b ↔ j ∈ J) →
        ∃ z ∈ IntegrationTCVF.Section4.boundedPreparation_unliftedPiece
            (S := S) b J (D.piece i),
          (∀ j : {j // j ∉ J}, (p y).1 j = z.1 j) ∧
          (∀ l : Fin r, (p y).2 (Fin.castAdd k l).castSucc = z.2 (Sum.inl l)) ∧
          ∀ j : {j // j ∈ J},
            rv O ((p y).1 j) = z.2 (Sum.inr j) ∧ z.2 (Sum.inr j) = rv O b) ∧
      Set.BijOn (fun a : K => a + b) {a | O.valuation a < O.valuation b}
        {a | rv O a = rv O b} ∧ ∀ a, HasOrderDerivativeAt (fun x : K => x + b) a 1 := by
  obtain ⟨hI, hVF⟩ := IntegrationTCVF.Section4.partitionPreparation_image_bounds D
  have hgraph := IntegrationTCVF.Section4.mixedPred_partitionPreparation_graph hF D
  refine ⟨IntegrationTCVF.Section4.partitionPreparation_injOn D, hgraph,
    hI, hVF, hI.doublyBounded, fun i => ?_⟩
  obtain ⟨hpieceI, hpieceVF⟩ := partitionPreparation_piece_bounds D i
  refine ⟨?_, hpieceI, hpieceVF, partitionPreparation_piece_invariant D i,
    partitionPreparation_piece_fiber_image D i, ?_, ?_, ?_⟩
  · apply IntegrationTCVF.Section4.mixedPred_image
    refine ((D.definable i).comap Sum.inl Sum.inl |>.and hgraph).congr fun v t => ?_
    exact ⟨fun ⟨hi, _, hp⟩ => ⟨hi, hp⟩,
      fun ⟨hi, hp⟩ => ⟨hi, D.cover ▸ mem_iUnion.mpr ⟨i, hi⟩, hp⟩⟩
  · intro J
    obtain ⟨hVF', hRV'⟩ :=
      IntegrationTCVF.Section4.boundedPreparation_unliftedPiece_doublyBounded
        (S := S) (D.point_ne_zero i) J (D.proper i)
    exact ⟨partitionPreparation_unlifted_definable hF D i J, hVF', hRV',
      IntegrationTCVF.Section4.boundedPreparation_unliftedPiece_invariant (S := S)
        (D.point_ne_zero i) J (D.invariant i)⟩
  · intro J y hy hJ
    rw [IntegrationTCVF.Section4.partitionPreparation_piece_eq D hy]
    simpa only [Fin.snoc_castSucc] using
      IntegrationTCVF.Section4.boundedPreparation_unliftedPiece_lift (S := S) hy hJ
  · exact IntegrationTCVF.Section4.boundedPreparation_translation_of_ne_zero
      (D.point_mem i) (D.point_ne_zero i)

end PartitionPreparation

/-- **Remark 4.9.** If the base supplies field points for nonempty definable sets, a definable
proper invariant set admits a preparation partition with one piece. -/
theorem ProperPreparationPartition.nonempty_of_baseVFPoints {S : SortedSubstructure M₀}
    {F : OrderedFieldTerms L} (hF : InterpretsOrderedFieldTerms (A := K) F)
    (pts : BaseVFPoints S) {k r : ℕ} {A : Set ((Fin k → K) × (Fin r → RV0 O))}
    (hA : Section4.IsProperInvariant O A)
    (hdef : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ A)) :
    Nonempty (ProperPreparationPartition (S := S) A 1) := by
  obtain ⟨δ, hδ, hδA⟩ := hA.radius
  obtain ⟨b, hb⟩ := O.valuation_surjective δ
  obtain ⟨c, hc, hc0, hcA⟩ := Section4.exists_base_point_ne_zero pts hF
    (Φ := fun b => ∀ t, Section4.IsInvariant O (fun _ : Fin k => O.valuation b)
      (Section4.vfFiber A t))
    (Section4.mixedPred_isInvariant_radius hF hdef)
    ⟨b, (map_ne_zero _).mp (hb.trans_ne hδ), hb.symm ▸ hδA⟩
  exact ⟨{
    piece := fun _ => A
    point := fun _ => c
    definable := fun _ => hdef
    disjoint := fun i j hij => (hij (Subsingleton.elim i j)).elim
    cover := by
      ext x
      exact ⟨fun hx => (mem_iUnion.mp hx).choose_spec, fun hx => mem_iUnion.mpr ⟨0, hx⟩⟩
    proper := fun _ => hA
    point_mem := fun _ => hc
    point_ne_zero := fun _ => hc0
    invariant := fun _ => hcA }⟩

/-- **Definition 4.8 and Remark 4.9.** A proper special covariant bijection starts with all
field coordinates live. It can act directly on an admissible domain, or act on the image of
a finite definable preparation, where the moved coordinates have been removed from the mask.
The centripetal steps satisfy `good`. -/
inductive IsPaperProperSpecialCovariant (S : SortedSubstructure M₀)
    (good : ∀ {r}, Centripetal O n r → Set Pt[r] → Prop) {r r' : ℕ}
    (A : Set Pt[r]) (f : Pt[r] → Pt[r']) : Prop
  /-- The descending chain acts directly on the original domain. -/
  | special {ℓ : ℕ} {J' : Mask[r']}
      (hf : IsDescendingSpecialOfLength S .proper (@good) ℓ A (fun _ => Finset.univ) f J') :
      IsPaperProperSpecialCovariant S (@good) A f
  /-- The descending chain acts on the prepared domain with its mask of unmoved coordinates. -/
  | prepared {N ℓ : ℕ} (D : ProperPreparationPartition (S := S) A N)
      {g : Pt[(r + (n + 1)) + 1] → Pt[r']} {J' : Mask[r']}
      (hg : IsDescendingSpecialOfLength S .proper (@good) ℓ (partitionPreparation D '' A)
        (partitionPreparationMask D) g J')
      (he : EqOn (g ∘ partitionPreparation D) f A) :
      IsPaperProperSpecialCovariant S (@good) A f

/-- **Definition 4.8 and Remark 4.9.** The lifted map is a bijection onto its image, including
when the domain is prepared piece by piece. -/
theorem IsPaperProperSpecialCovariant.injOn {S : SortedSubstructure M₀}
    {good : ∀ {s}, Centripetal O n s → Set Pt[s] → Prop}
    {r r' : ℕ} {A : Set Pt[r]} {f : Pt[r] → Pt[r']}
    (h : IsPaperProperSpecialCovariant S (@good) A f) : InjOn f A := by
  cases h with
  | special hf =>
    exact IsSpecialCovariantOfLength.injOn (IsDescendingSpecialOfLength.toOfLength hf)
  | prepared D hg he =>
    exact ((IsSpecialCovariantOfLength.injOn (IsDescendingSpecialOfLength.toOfLength hg)).comp
      (Section4.partitionPreparation_injOn D) (mapsTo_image _ _)).congr he

/-- **Definition 4.8 and Remark 4.9.** On a definable domain, the graph of the lifted map is
definable over `S`, including when a finite partition is used to prepare the domain. -/
theorem IsPaperProperSpecialCovariant.mixedPred_graph {S : SortedSubstructure M₀}
    {F : OrderedFieldTerms L} (hF : InterpretsOrderedFieldTerms (A := K) F)
    {good : ∀ {s}, Centripetal O n s → Set Pt[s] → Prop}
    {r r' : ℕ} {A : Set Pt[r]} {f : Pt[r] → Pt[r']}
    (h : IsPaperProperSpecialCovariant S (@good) A f)
    (hA : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ A)) :
    MixedPred (O := O) (J := L) (P := P) S (GraphOn A f) := by
  cases h with
  | special hf =>
    exact IsSpecialCovariant.mixedPred_graph hF ⟨_, IsDescendingSpecialOfLength.toOfLength hf⟩ hA
  | prepared D hg he =>
    have hp := Section4.mixedPred_partitionPreparation_graph hF D
    have hgraph := IsSpecialCovariant.mixedPred_graph hF
      ⟨_, IsDescendingSpecialOfLength.toOfLength hg⟩ (Section4.mixedPred_image hp)
    exact (Section4.mixedPred_graph_comp hp hgraph).congr fun v t =>
      and_congr_right fun hx => by rw [he hx]

end IntegrationTCVF.Section4
