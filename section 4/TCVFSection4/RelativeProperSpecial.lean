module

public import TCVFSection4.CentripetalGeometry
public import TCVFSection4.DiamondPreparation

import all TCVFSection4.CenterPreparation
import Section5.SpecialChainFocusFiniteness

/-!
# Prescribed preparation radii and relative special covariance

Remark 4.9 prepares a proper invariant set at its given radius. Definition 4.21
tests proper special covariance on each unary fiber, allowing that preparation.
The observation after Definition 4.21 decomposes pseudo and proper special covariant
bijections into relatively special covariant steps of the corresponding kind.
Lemma 4.18 uses one pseudo special covariant map on the hull of the form graph.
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
  {E : Type u} {P : E → RV0 O → RV0 O}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Pt[" n ", " r "]" => ((Fin n → K) × (Fin r → RV0 O))

/-! ### Preparation at the prescribed radius -/

/-- **Remark 4.9.** At any radius represented by a nonzero base point `b`, translation by `b`
bijects the zero-centred open disc of radius `v(b)` with the field fiber of `rv(b)` and has
order derivative one. -/
theorem boundedPreparation_translation_of_ne_zero {S : SortedSubstructure M₀} {b : K}
    (_hb : b ∈ S.carrier .vf) (hb₀ : b ≠ 0) :
    BijOn (fun a : K => a + b) {a | O.valuation a < O.valuation b}
      {a | rv O a = rv O b} ∧
    ∀ a : K, HasOrderDerivativeAt (fun x : K => x + b) a 1 := by
  refine ⟨⟨?_, fun _ _ _ _ h => add_right_cancel h, ?_⟩, ?_⟩
  · intro a ha
    change rv O (a + b) = rv O b
    exact (rv_eq_rv_iff_valuation O hb₀).mpr (by simpa using ha)
  · intro a ha
    exact ⟨a - b, (rv_eq_rv_iff_valuation O hb₀).mp ha, sub_add_cancel _ _⟩
  · intro a
    simpa [add_comm b] using
      (hasOrderDerivativeAt_id a).affine_change 1 1 0 b one_ne_zero one_ne_zero

local notation "prepare" => IntegrationTCVF.Section4.boundedPreparation
local notation "δInvariant" => IntegrationTCVF.Section4.IsInvariant
local notation "fieldFiber" => IntegrationTCVF.Section4.vfFiber

/-- **Remark 4.9.** Preparation at `v(b)` preserves proper invariance and gives doubly bounded
field and `RV` projections. With the old `RV` labels and unmoved field coordinates fixed, its
image is exactly the product of the field fibers of `rv(b)` in the moved coordinates with the
prescribed tags. This holds at every radius represented by a nonzero base point `b`. -/
theorem boundedPreparation_fiber_image_of_ne_zero {S : SortedSubstructure M₀}
    [CharZero K] {n r : ℕ} {A : Set Pt[n, r]} {b : K} (hb : b ∈ S.carrier .vf)
    (hb₀ : b ≠ 0) (hA : IntegrationTCVF.Section4.IsProperInvariant O A)
    (hinv : ∀ t, δInvariant O (fun _ : Fin n => O.valuation b) (fieldFiber A t)) :
    IntegrationTCVF.Section4.IsProperInvariant O (prepare O b '' A) ∧
    (∀ t, δInvariant O (fun _ : Fin n => O.valuation b) (fieldFiber (prepare O b '' A) t)) ∧
    IsDoublyBoundedVF O (Prod.fst '' (prepare O b '' A)) ∧
    IsDoublyBoundedRV O (Prod.snd '' (prepare O b '' A)) ∧
    ∀ y ∈ A, prepare O b '' {w ∈ A | w.2 = y.2 ∧ ∀ i,
        if O.valuation (y.1 i) < O.valuation b then O.valuation (w.1 i) < O.valuation b
        else w.1 i = y.1 i} =
      {z | z.2 = Fin.append y.2
        (fun i => if O.valuation (y.1 i) < O.valuation b then rv O 2 else rv O 1) ∧ ∀ i,
        if O.valuation (y.1 i) < O.valuation b then rv O (z.1 i) = rv O b
        else z.1 i = y.1 i} := by
  classical
  have hδ : O.valuation b ≠ 0 := (map_ne_zero _).mpr hb₀
  have htranslate :=
    (IntegrationTCVF.Section4.boundedPreparation_translation_of_ne_zero hb hb₀).1
  refine ⟨IntegrationTCVF.Section4.isProperInvariant_boundedPreparation_image hb₀ hA hinv,
    IntegrationTCVF.Section4.isInvariant_boundedPreparation_image hb₀ hinv,
    IntegrationTCVF.Section4.isDoublyBoundedVF_boundedPreparation_image hb₀ hA.bounded,
    IntegrationTCVF.Section4.isDoublyBoundedRV_boundedPreparation_image hA.doublyBounded, ?_⟩
  rintro ⟨a, t⟩ ha
  ext z
  constructor
  · rintro ⟨⟨w, s⟩, ⟨_, hst, hw⟩, rfl⟩
    change s = t at hst
    subst s
    have hm : ∀ i, O.valuation (w i) < O.valuation b ↔ O.valuation (a i) < O.valuation b := by
      intro i
      have hi := hw i
      split_ifs at hi with h
      · exact iff_of_true hi h
      · change w i = a i at hi
        rw [hi]
    rw [IntegrationTCVF.Section4.boundedPreparation_of_moved_iff (y := (a, t)) hm]
    refine ⟨rfl, fun i => ?_⟩
    have hi := hw i
    by_cases h : O.valuation (a i) < O.valuation b
    · simpa only [ite_true, h, mem_ofPred_eq] using
        htranslate.1 (show w i ∈ _ from by simpa [h] using hi)
    · simpa [h] using hi
  · rintro ⟨ht, hz⟩
    let w : Fin n → K := fun i =>
      if O.valuation (a i) < O.valuation b then z.1 i - b else a i
    have hw : ∀ i, if O.valuation (a i) < O.valuation b then O.valuation (w i) < O.valuation b
        else w i = a i := by
      intro i
      by_cases h : O.valuation (a i) < O.valuation b
      · have hrv : rv O (z.1 i) = rv O b := by simpa [h] using hz i
        simpa [w, h] using (rv_eq_rv_iff_valuation O hb₀).mp hrv
      · simp [w, h]
    have hclose : w ∈ openPolydisc O a (O.valuation b) := by
      intro i
      have hi := hw i
      split_ifs at hi with h
      · exact Valuation.map_sub_lt _ hi h
      · simpa [hi] using zero_lt_iff.mpr hδ
    have hwA : (w, t) ∈ A :=
      (IntegrationTCVF.Section4.isInvariant_const_iff hδ).mp (hinv t) a ha hclose
    have hm : ∀ i, O.valuation (w i) < O.valuation b ↔ O.valuation (a i) < O.valuation b :=
      fun i => IntegrationTCVF.Section4.moved_iff_of_close (hclose i)
    refine ⟨(w, t), ⟨hwA, rfl, hw⟩, ?_⟩
    rw [IntegrationTCVF.Section4.boundedPreparation_of_moved_iff (y := (a, t)) hm]
    refine Prod.ext (funext fun i => ?_) ht.symm
    by_cases h : O.valuation (a i) < O.valuation b
    · simp [w, h]
    · simpa [w, h, eq_comm] using hz i

section Relative

variable {n r r' : ℕ}

set_option linter.unusedVariables false in
/-- Fixing the other field coordinates preserves invariance at the radius of the retained
coordinate. -/
private theorem isInvariant_unaryFiber {S : SortedSubstructure M₀} {i : Fin (n + 1)}
    {D : Set (Fin (n + 1) → K)} {α : Fin (n + 1) → O.ValueGroup}
    (hD : IntegrationTCVF.Section4.IsInvariant O α D) (a : Fin n → K) :
    IntegrationTCVF.Section4.IsInvariant O (fun _ : Fin 1 => α i)
      {v | i.insertNth (v 0) a ∈ D} := by
  refine IntegrationTCVF.Section4.isInvariant_iff.mpr fun v w hvw => ?_
  refine IntegrationTCVF.Section4.isInvariant_iff.mp hD _ _ (fun j => ?_)
  refine Fin.succAboveCases i ?_ (fun k => ?_) j
  · simpa only [Fin.insertNth_apply_same] using hvw 0
  · simp only [Fin.insertNth_apply_succAbove]
    exact IntegrationTCVF.Section4.sameClass_refl _ _

/-- Every unary fiber of a proper invariant set is proper invariant, with the same uniform
invariance radius. -/
private theorem isProperInvariant_unaryFiber {S : SortedSubstructure M₀} (i : Fin (n + 1))
    {A : Set Pt[n + 1, r]} (hA : IntegrationTCVF.Section4.IsProperInvariant O A)
    (a : Fin n → K) :
    IntegrationTCVF.Section4.IsProperInvariant O
      {z : Pt[1, r] | (i.insertNth (z.1 0) a, z.2) ∈ A} := by
  obtain ⟨β, hβ, hbounded⟩ := (isBoundedVF_iff _).mp hA.bounded
  obtain ⟨δ, hδ, hinv⟩ := hA.radius
  refine ⟨(isBoundedVF_iff _).mpr ⟨β, hβ, ?_⟩, ?_,
    ⟨δ, hδ, fun t => IntegrationTCVF.Section4.isInvariant_unaryFiber
      (S := S) (i := i) (hinv t) a⟩⟩
  · rintro _ ⟨⟨v, t⟩, hv, rfl⟩ j
    rw [Fin.fin_one_eq_zero j]
    simpa only [Fin.insertNth_apply_same] using
      hbounded _ ⟨(i.insertNth (v 0) a, t), hv, rfl⟩ i
  · obtain ⟨β', hβ', hdb⟩ := (isDoublyBoundedRV_iff _).mp hA.doublyBounded
    refine (isDoublyBoundedRV_iff _).mpr ⟨β', hβ', ?_⟩
    rintro _ ⟨⟨v, t⟩, hv, rfl⟩ j
    exact hdb t ⟨(i.insertNth (v 0) a, t), hv, rfl⟩ j

/-- Unary fibers of a domain for Definition 4.8 are admissible domains of the same kind. -/
private theorem specialKind_domain_unaryFiber {S : SortedSubstructure M₀}
    {kind : IntegrationTCVF.Section4.SpecialKind} (i : Fin (n + 1))
    {A : Set Pt[n + 1, r]} (hA : IntegrationTCVF.Section4.SpecialKind.Domain O kind A)
    (a : Fin n → K) :
    IntegrationTCVF.Section4.SpecialKind.Domain O kind
      {z : Pt[1, r] | (i.insertNth (z.1 0) a, z.2) ∈ A} := by
  cases kind with
  | pseudo => trivial
  | proper =>
    have hF := IntegrationTCVF.Section4.isProperInvariant_unaryFiber (S := S) i hA.1 a
    refine ⟨hF, ?_, hF.doublyBounded⟩
    obtain ⟨β, hβ, hdb⟩ := (isDoublyBoundedVF_iff _).mp hA.2.1
    refine (isDoublyBoundedVF_iff _).mpr ⟨β, hβ, ?_⟩
    rintro _ ⟨⟨v, t⟩, hv, rfl⟩ j
    rw [Fin.fin_one_eq_zero j]
    simpa only [Fin.insertNth_apply_same] using
      hdb _ ⟨(i.insertNth (v 0) a, t), hv, rfl⟩ i

/-- **Definition 4.21.** The map fixes all other field coordinates. On each nonempty unary fiber
it is a proper special covariant bijection over the base with the fixed coordinates adjoined,
allowing the preparation of Remark 4.9. -/
@[expose]
def IsRelativelyProperSpecialCovariantOn {S : SortedSubstructure M₀}
    (i : Fin (n + 1)) (A : Set Pt[n + 1, r]) (G : Pt[n + 1, r] → Pt[n + 1, r']) : Prop :=
  IntegrationTCVF.Section4.RelativelyUnaryOn i A G ∧
    ∀ a ∈ (fun y : Pt[n + 1, r] => i.removeNth y.1) '' A,
      IntegrationTCVF.Section4.IsProperSpecialCovariant
        (SortedStructure.termGenerated M₀ (centerAssignment O hO.out P S a))
        {z : Pt[1, r] | (i.insertNth (z.1 0) a, z.2) ∈ A}
        (fun z => let w := G (i.insertNth (z.1 0) a, z.2)
                  ((fun _ : Fin 1 => w.1 i), w.2))

/-- A relatively proper special covariant map fixes the other field coordinates. -/
theorem IsRelativelyProperSpecialCovariantOn.relativelyUnaryOn {S : SortedSubstructure M₀}
    {i : Fin (n + 1)} {A : Set Pt[n + 1, r]} {G : Pt[n + 1, r] → Pt[n + 1, r']}
    (hG : IntegrationTCVF.Section4.IsRelativelyProperSpecialCovariantOn (S := S) i A G) :
    IntegrationTCVF.Section4.RelativelyUnaryOn i A G :=
  hG.1

/-- The identity on an admissible proper domain is relatively proper special covariant in
every field coordinate. -/
theorem IsRelativelyProperSpecialCovariantOn.id {S : SortedSubstructure M₀}
    (i : Fin (n + 1)) {A : Set Pt[n + 1, r]}
    (hA : IntegrationTCVF.Section4.SpecialKind.Domain O .proper A) :
    IntegrationTCVF.Section4.IsRelativelyProperSpecialCovariantOn (S := S) i A id := by
  refine ⟨fun _ _ _ _ => rfl, fun a _ => .special ?_⟩
  refine IntegrationTCVF.Section4.IsSpecialCovariant.congr
    (IntegrationTCVF.Section4.IsSpecialCovariant.id _
      (IntegrationTCVF.Section4.specialKind_domain_unaryFiber (S := S) i hA a)) ?_
  intro z _
  refine Prod.ext (funext fun j => ?_) rfl
  rw [Fin.fin_one_eq_zero j]
  simp

/-- A relatively proper special covariant map restricts to a piece that is a union of
its source unary fibers. -/
theorem IsRelativelyProperSpecialCovariantOn.restrict {S : SortedSubstructure M₀}
    {i : Fin (n + 1)} {A B : Set Pt[n + 1, r]} {G : Pt[n + 1, r] → Pt[n + 1, r']}
    (hG : IntegrationTCVF.Section4.IsRelativelyProperSpecialCovariantOn (S := S) i A G)
    (hBA : B ⊆ A)
    (hB : ∀ x ∈ A, ∀ y ∈ B, i.removeNth x.1 = i.removeNth y.1 → x ∈ B) :
    IntegrationTCVF.Section4.IsRelativelyProperSpecialCovariantOn (S := S) i B G := by
  refine ⟨fun x hx => hG.1 x (hBA hx), fun a ha => ?_⟩
  have he :
      {z : Pt[1, r] | (i.insertNth (z.1 0) a, z.2) ∈ B} =
      {z : Pt[1, r] | (i.insertNth (z.1 0) a, z.2) ∈ A} := by
    obtain ⟨y, hy, hya⟩ := ha
    ext z
    change (i.insertNth (z.1 0) a, z.2) ∈ B ↔ (i.insertNth (z.1 0) a, z.2) ∈ A
    refine ⟨fun hz => hBA hz, fun hz => hB (i.insertNth (z.1 0) a, z.2) hz y hy ?_⟩
    simpa only [Fin.removeNth_insertNth] using hya.symm
  rw [he]
  exact hG.2 a (image_mono hBA ha)

end Relative

/-- The composition in Definition 4.21, with a definable graph for each relatively proper special
step, and with intermediate domains given by the successive images. -/
inductive IsRelativelyProperSpecialCovariantChain {S : SortedSubstructure M₀} {n : ℕ} :
    {r r' : ℕ} → (A : Set Pt[n + 1, r]) → (Pt[n + 1, r] → Pt[n + 1, r']) → Prop
  /-- The empty composition is the identity. -/
  | nil {r : ℕ} (A : Set Pt[n + 1, r]) : IsRelativelyProperSpecialCovariantChain (S := S) A id
  /-- One definable relatively proper special covariant bijection. -/
  | step {r r' : ℕ} {A : Set Pt[n + 1, r]} {f : Pt[n + 1, r] → Pt[n + 1, r']}
      (i : Fin (n + 1)) (hf : IsRelativelyProperSpecialCovariantOn (S := S) i A f)
      (hgraph : MixedPred (J := L) S (GraphOn A f)) :
      IsRelativelyProperSpecialCovariantChain (S := S) A f
  /-- Compose with a chain on the image. -/
  | comp {r r' r'' : ℕ} {A : Set Pt[n + 1, r]}
      {f : Pt[n + 1, r] → Pt[n + 1, r']} {g : Pt[n + 1, r'] → Pt[n + 1, r'']}
      (hf : IsRelativelyProperSpecialCovariantChain (S := S) A f)
      (hg : IsRelativelyProperSpecialCovariantChain (S := S) (f '' A) g) :
      IsRelativelyProperSpecialCovariantChain (S := S) A (g ∘ f)
  /-- A chain represents any map that agrees with its composite on the source. -/
  | congr {r r' : ℕ} {A : Set Pt[n + 1, r]} {f g : Pt[n + 1, r] → Pt[n + 1, r']}
      (hf : IsRelativelyProperSpecialCovariantChain (S := S) A f) (he : EqOn f g A) :
      IsRelativelyProperSpecialCovariantChain (S := S) A g

/-- The pseudo composition in the observation after Definition 4.21, with a definable graph
for each relatively pseudo special covariant step and successive images as intermediate domains. -/
inductive IsRelativelyPseudoSpecialCovariantChain {S : SortedSubstructure M₀} {n : ℕ} :
    {r r' : ℕ} → (A : Set Pt[n + 1, r]) → (Pt[n + 1, r] → Pt[n + 1, r']) → Prop
  /-- The empty composition is the identity. -/
  | nil {r : ℕ} (A : Set Pt[n + 1, r]) : IsRelativelyPseudoSpecialCovariantChain (S := S) A id
  /-- One definable relatively pseudo special covariant bijection. -/
  | step {r r' : ℕ} {A : Set Pt[n + 1, r]} {f : Pt[n + 1, r] → Pt[n + 1, r']}
      (i : Fin (n + 1)) (hf : IsRelativelySpecialCovariantOn (S := S) .pseudo i A f)
      (hgraph : MixedPred (J := L) S (GraphOn A f)) :
      IsRelativelyPseudoSpecialCovariantChain (S := S) A f
  /-- Compose with a chain on the image. -/
  | comp {r r' r'' : ℕ} {A : Set Pt[n + 1, r]}
      {f : Pt[n + 1, r] → Pt[n + 1, r']} {g : Pt[n + 1, r'] → Pt[n + 1, r'']}
      (hf : IsRelativelyPseudoSpecialCovariantChain (S := S) A f)
      (hg : IsRelativelyPseudoSpecialCovariantChain (S := S) (f '' A) g) :
      IsRelativelyPseudoSpecialCovariantChain (S := S) A (g ∘ f)
  /-- A chain represents any map that agrees with its composite on the source. -/
  | congr {r r' : ℕ} {A : Set Pt[n + 1, r]} {f g : Pt[n + 1, r] → Pt[n + 1, r']}
      (hf : IsRelativelyPseudoSpecialCovariantChain (S := S) A f) (he : EqOn f g A) :
      IsRelativelyPseudoSpecialCovariantChain (S := S) A g

/-- A composite from Definition 4.21 has a definable graph on a definable source. -/
theorem IsRelativelyProperSpecialCovariantChain.mixedPred_graph {S : SortedSubstructure M₀}
    {n r r' : ℕ} {A : Set Pt[n + 1, r]} {f : Pt[n + 1, r] → Pt[n + 1, r']}
    (h : IsRelativelyProperSpecialCovariantChain (S := S) A f)
    (hA : MixedPred (J := L) S (fun v t => (v, t) ∈ A)) :
    MixedPred (J := L) S (GraphOn A f) := by
  induction h with
  | nil A =>
    refine (((hA.comap Sum.inl Sum.inl).and
      (MixedPred.iInter fun i => MixedPred.eq_vf (Sum.inl i) (Sum.inr i))).and
      (MixedPred.iInter fun j => MixedPred.eq_rv (Sum.inl j) (Sum.inr j))).congr ?_
    intro v t
    simp only [GraphOn, id_eq, Prod.mk.injEq, funext_iff, Function.comp_apply]
    tauto
  | step _ _ hg => exact hg
  | comp _ _ ihf ihg =>
    exact IntegrationTCVF.Section4.mixedPred_graph_comp (ihf hA)
      (ihg (IntegrationTCVF.Section4.mixedPred_image (ihf hA)))
  | congr _ he ih =>
    exact (ih hA).congr fun v t => and_congr_right fun hx => by rw [he hx]

section RelativeIdentity

variable {n r r' : ℕ}

private theorem specialCovariantOfLength_arity_mono {S : SortedSubstructure M₀}
    {kind : IntegrationTCVF.Section4.SpecialKind} {ℓ : ℕ}
    {A : Set Pt[n + 1, r]} {f : Pt[n + 1, r] → Pt[n + 1, r']}
    (h : IntegrationTCVF.Section4.IsSpecialCovariantOfLength S kind ℓ A f) : r ≤ r' := by
  induction h with
  | id => exact le_rfl
  | regularize => omega
  | centripetal => omega
  | comp _ _ ihf ihg => exact ihf.trans ihg
  | congr _ _ ih => exact ih

private theorem properSpecial_domain_of_sameArity {S : SortedSubstructure M₀}
    {A : Set Pt[n + 1, r]} {f : Pt[n + 1, r] → Pt[n + 1, r']}
    (h : IntegrationTCVF.Section4.IsProperSpecialCovariant S A f) (hr : r' = r) :
    IntegrationTCVF.Section4.SpecialKind.Domain O .proper A := by
  cases h with
  | special hs =>
    obtain ⟨_, hlen⟩ := hs
    exact IntegrationTCVF.Section4.IsSpecialCovariantOfLength.domain hlen
  | prepared _ _ _ _ _ hg =>
    obtain ⟨_, hlen⟩ := hg
    have hle := specialCovariantOfLength_arity_mono hlen
    omega

/-- **Definition 4.21.** The identity is relatively proper special covariant exactly when every
nonempty unary fiber is an admissible proper domain for Definition 4.8. -/
theorem IsRelativelyProperSpecialCovariantOn.id_iff {S : SortedSubstructure M₀}
    (i : Fin (n + 1)) (A : Set Pt[n + 1, r]) :
    IntegrationTCVF.Section4.IsRelativelyProperSpecialCovariantOn (S := S) i A _root_.id ↔
      ∀ a ∈ (fun y : Pt[n + 1, r] => i.removeNth y.1) '' A,
        IntegrationTCVF.Section4.SpecialKind.Domain O .proper
          {z : Pt[1, r] | (i.insertNth (z.1 0) a, z.2) ∈ A} := by
  constructor
  · exact fun h a ha => properSpecial_domain_of_sameArity (h.2 a ha) rfl
  · intro hA
    refine ⟨fun _ _ _ _ => rfl, fun a ha => .special ?_⟩
    refine IntegrationTCVF.Section4.IsSpecialCovariant.congr
      (IntegrationTCVF.Section4.IsSpecialCovariant.id _ (hA a ha)) ?_
    intro z _
    refine Prod.ext (funext fun j => ?_) rfl
    rw [Fin.fin_one_eq_zero j]
    simp

end RelativeIdentity

section CentripetalFiber

variable {n r : ℕ}

local notation "Label[" n ", " r "]" => ((Fin n → RV0 O) × (Fin r → RV0 O))
local notation "CenterBase[" S ", " a "]" =>
  SortedStructure.termGenerated M₀ (centerAssignment O hO.out P S a)

private theorem mem_centerBase {S : SortedSubstructure M₀} (a : Fin n → K) :
    ∀ s, S.carrier s ⊆ CenterBase[S, a].carrier s := by
  intro s x hx
  cases s <;> exact ⟨.var (.inl ⟨x, hx⟩), rfl⟩

/-- Substitute named parameters and free coordinates into a definable predicate. -/
private theorem mixedPred_relabelWithParameters {S B : SortedSubstructure M₀}
    (hSB : ∀ s, S.carrier s ⊆ B.carrier s) {I R I' R' : Type}
    {Q : (I → K) → (R → RV0 O) → Prop}
    (hQ : MixedPred (J := L) S Q)
    (f : I → (B.carrier .vf : Type u) ⊕ I') (g : R → (B.carrier .rv : Type u) ⊕ R') :
    MixedPred (J := L) B (fun v t => Q (Sum.elim Subtype.val v ∘ f)
      (Sum.elim Subtype.val t ∘ g)) := by
  obtain ⟨φ, hφ⟩ := hQ
  let σ : ∀ s, (S.carrier s : Type u) ⊕ VRVars I R s →
      (B.carrier s : Type u) ⊕ VRVars I' R' s
    | .vf => Sum.elim (fun x => .inl ⟨x.val, hSB .vf x.property⟩) f
    | .rv => Sum.elim (fun x => .inl ⟨x.val, hSB .rv x.property⟩) g
  refine ⟨φ.relabel σ, fun v => ?_⟩
  rw [SortedFormula.realize_relabel]
  let w := vrPoint (Sum.elim Subtype.val (v .vf) ∘ f)
    (Sum.elim Subtype.val (v .rv) ∘ g)
  have he : (fun s => Sum.elim Subtype.val (v s) ∘ σ s) =
      fun s => Sum.elim Subtype.val (w s) := by
    funext s j
    cases s <;> cases j <;> rfl
  rw [he]
  exact hφ w

private theorem centripetal_relativelySpecial {S : SortedSubstructure M₀}
    {kind : SpecialKind} {T : Centripetal O n r}
    {A : Set Pt[n + 1, r]} (hT : Centripetal.Valid T kind A)
    (hd : CentripetalDefinable S T) (hA : MixedPred (J := L) S (fun v t => (v, t) ∈ A)) :
    IntegrationTCVF.Section4.IsRelativelySpecialCovariantOn (S := S)
      kind T.coord A (Centripetal.lift T) := by
  classical
  refine ⟨?_, fun a _ => ?_⟩
  · intro x _ j hj
    exact Function.update_of_ne hj _ _
  let i := T.coord
  let vname (j : Fin n) : CenterBase[S, a].carrier .vf :=
    ⟨a j, ⟨.var (.inr j), rfl⟩⟩
  let rname (j : Fin n) : CenterBase[S, a].carrier .rv :=
    ⟨rv O (a j), by
      simpa only [canonicalStructure_rvMap] using
        (CenterBase[S, a]).rvMap_mem (vname j).property⟩
  let av (x : K) : Fin (n + 1) → K := i.insertNth x a
  let ar (x : RV0 O) : Fin (n + 1) → RV0 O := i.insertNth x (rv O ∘ a)
  have hrv (x : K) : rv O ∘ av x = ar (rv O x) := by
    funext j
    refine Fin.succAboveCases i ?_ (fun k => ?_) j
    · simp [av, ar]
    · simp [av, ar]
  let B : Set Pt[1, r] := {z | (av (z.1 0), z.2) ∈ A}
  let e : Label[1, r] → Label[n + 1, r] := fun u => (ar (u.1 0), u.2)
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
  have hpart (u : Label[1, r]) (w : Fin 1 → K) :
      (w, u.2) ∈ B ∧ rv O ∘ w = u.1 ↔
        (av (w 0), (e u).2) ∈ A ∧ rv O ∘ av (w 0) = (e u).1 := by
    change ((av (w 0), u.2) ∈ A ∧ _) ↔ ((av (w 0), u.2) ∈ A ∧ _)
    rw [hrv]
    have hr : rv O ∘ w = u.1 ↔ rv O (w 0) = u.1 0 := by
      refine ⟨fun h => congrFun h 0, fun h => funext fun j => ?_⟩
      rw [Fin.fin_one_eq_zero j]
      exact h
    simp only [hr, e, ar,
      (Fin.insertNth_left_injective (α := fun _ => RV0 O) (p := i) (rv O ∘ a)).eq_iff]
  have hfocus (s : Fin r → RV0 O) (x y : K) : T.focus (av x, s) = T.focus (av y, s) := by
    simpa only [av, i, Fin.update_insertNth] using hT.focus_update (av y, s) x
  have hDom := IntegrationTCVF.Section4.specialKind_domain_unaryFiber
    (S := S) i (IntegrationTCVF.Section4.Centripetal.Valid.domain T hT) a
  have hU : Centripetal.Valid U kind B := {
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
      have hinv := IntegrationTCVF.Section4.isInvariant_unaryFiber
        (S := S) (i := i) (hT.invariant (e u) hu.1) a
      have hrad :
          (fun j : Fin 1 => if j = U.coord then U.radiusFocus u else U.radiusOther u) =
            fun _ => T.radiusFocus (e u) := by
        funext j
        rw [Fin.fin_one_eq_zero j]
        simp [U]
      rw [hrad, Set.ext (hpart u)]
      simpa [i] using hinv
    covariant := fun u _ w _ w' _ _ _ => by
      change IntegrationTCVF.Section4.SameClass O _ (T.focus (av (w 0), u.2))
        (T.focus (av (w' 0), u.2))
      rw [hfocus u.2 (w 0) (w' 0)]
      exact IntegrationTCVF.Section4.sameClass_refl _ _
    aperture_le := hT.aperture_le
    aperture_radius := fun u hu => by
      simpa only [U, e, ar, i, Fin.insertNth_apply_same, Function.comp_apply] using
        hT.aperture_radius (e u) hu.1
    center_value := hT.center_value
    liftPoint_rv := hT.liftPoint_rv
    kind_spec := by
      cases kind with
      | pseudo => exact ⟨hT.kind_spec.1, fun u hu => hT.kind_spec.2 (e u) hu.1⟩
      | proper =>
        exact ⟨hT.kind_spec.1, fun u hu => hT.kind_spec.2.1 (e u) hu.1, hDom.1, hDom.2.1⟩ }
  let fv : Fin (n + 1) → (CenterBase[S, a].carrier .vf : Type u) ⊕ Fin 1 :=
    i.insertNth (.inr 0) (Sum.inl ∘ vname)
  let fr : Fin (n + 1) → (CenterBase[S, a].carrier .rv : Type u) ⊕ (Fin 1 ⊕ Fin r) :=
    i.insertNth (.inr (.inl 0)) (Sum.inl ∘ rname)
  have hv {J : Type} (v : J → K) (g : Fin 1 → J) :
      Sum.elim Subtype.val (v ∘ g) ∘ fv = av (v (g 0)) := by
    funext j
    refine Fin.succAboveCases i ?_ (fun k => ?_) j <;> simp [fv, av, vname]
  have hr {J : Type} (t : J → RV0 O) (g : Fin 1 ⊕ Fin r → J) :
      Sum.elim Subtype.val (t ∘ g) ∘ fr = ar (t (g (.inl 0))) := by
    funext j
    refine Fin.succAboveCases i ?_ (fun k => ?_) j <;> simp [fr, ar, rname]
  have hBd : MixedPred (J := L) CenterBase[S, a] (fun v t => (v, t) ∈ B) :=
    (mixedPred_relabelWithParameters (mem_centerBase a) hA fv Sum.inr).congr fun v t => by
      change (Sum.elim Subtype.val v ∘ fv, t) ∈ A ↔ (av (v 0), t) ∈ A
      rw [show Sum.elim Subtype.val v ∘ fv = av (v 0) from hv v id]
  have hLd := IntegrationTCVF.Section4.Centripetal.mixedPred_mem_polydiscImage (n := 0) hBd
  let lr := Sum.elim fr (fun j => Sum.inr (Sum.inr j))
  have hlD : MixedPred (J := L) CenterBase[S, a] (I := Empty) (R := Fin 1 ⊕ Fin r)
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
      (CenterBase[S, a].carrier .rv : Type u) ⊕ ((Fin 1 ⊕ Fin r) ⊕ Unit) :=
    Sum.map id Sum.inl ∘ fr
  have hRadius (t : (Fin 1 ⊕ Fin r) ⊕ Unit → RV0 O) :
      Sum.elim Subtype.val t ∘ fRadius = ar (t (.inl (.inl 0))) := by
    rw [← hr t Sum.inl]
    funext j
    cases h : fr j <;> simp [fRadius, Function.comp_apply, h]
  have hradD (ρ : Label[n + 1, r] → O.ValueGroup)
      (hρ : MixedPred (J := L) S (I := Empty) (R := (Fin (n + 1) ⊕ Fin r) ⊕ Unit)
        (fun _ t => (t ∘ Sum.inl ∘ Sum.inl, t ∘ Sum.inl ∘ Sum.inr) ∈ T.locus ∧
          unsignedValue O (t (.inr ())) =
            ρ (t ∘ Sum.inl ∘ Sum.inl, t ∘ Sum.inl ∘ Sum.inr))) :
      MixedPred (J := L) CenterBase[S, a] (I := Empty) (R := (Fin 1 ⊕ Fin r) ⊕ Unit)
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
  have huD : CentripetalDefinable CenterBase[S, a] U := {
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
  refine IntegrationTCVF.Section4.IsSpecialCovariant.congr
    (IntegrationTCVF.Section4.IsSpecialCovariant.centripetal B U hU huD hDom) ?_
  intro z hz
  refine Prod.ext (funext fun j => ?_) ?_
  · rw [Fin.fin_one_eq_zero j]
    simp only [Centripetal.lift, U, Function.update_self, av, i, Fin.insertNth_apply_same,
      hcol z hz, hloc z hz]
  · simp only [Centripetal.lift, hcol z hz, av, i]

private theorem centripetal_relativelyProper {S : SortedSubstructure M₀} {T : Centripetal O n r}
    {A : Set Pt[n + 1, r]} (hT : Centripetal.Valid T .proper A)
    (hd : CentripetalDefinable S T) (hA : MixedPred (J := L) S (fun v t => (v, t) ∈ A)) :
    IntegrationTCVF.Section4.IsRelativelyProperSpecialCovariantOn (S := S)
      T.coord A (Centripetal.lift T) := by
  have h := IntegrationTCVF.Section4.centripetal_relativelySpecial hT hd hA
  exact ⟨h.1, fun a ha => IntegrationTCVF.Section4.IsProperSpecialCovariant.special (h.2 a ha)⟩

end CentripetalFiber

section RelativeRegularization

variable {n r : ℕ}

set_option linter.unusedVariables false in
private def regularizeSelected {S : SortedSubstructure M₀} {k : ℕ}
    (p : Fin k → Fin (n + 1)) (x : Pt[n + 1, r]) : Pt[n + 1, k + r] :=
  (x.1, Fin.append (fun j => rv O (x.1 (p j))) x.2)

private theorem regularizeSelected_domain {S : SortedSubstructure M₀} {k : ℕ}
    (p : Fin k → Fin (n + 1)) {A : Set Pt[n + 1, r]}
    (hA : IntegrationTCVF.Section4.SpecialKind.Domain O .proper A) :
    IntegrationTCVF.Section4.SpecialKind.Domain O .proper
      (regularizeSelected (S := S) p '' A) := by
  let B := IntegrationTCVF.Section4.regularize O '' A
  have hB : IntegrationTCVF.Section4.SpecialKind.Domain O .proper B :=
    IntegrationTCVF.Section4.SpecialKind.Domain.regularize hA
  let e : Fin (k + r) → Fin (n + 1 + r) :=
    Fin.addCases (Fin.castAdd r ∘ p) (Fin.natAdd (n + 1))
  let project : Pt[n + 1, n + 1 + r] → Pt[n + 1, k + r] := fun x => (x.1, x.2 ∘ e)
  have hEq : project '' B = regularizeSelected (S := S) p '' A := by
    rw [show B = IntegrationTCVF.Section4.regularize O '' A from rfl, image_image]
    refine EqOn.image_eq fun x _ => Prod.ext rfl (funext fun j => ?_)
    refine Fin.addCases (fun l => ?_) (fun q => ?_) j
    · simp [project, e, regularizeSelected, IntegrationTCVF.Section4.regularize]
    · simp [project, e, regularizeSelected, IntegrationTCVF.Section4.regularize]
  rw [← hEq]
  have hVF : Prod.fst '' (project '' B) = Prod.fst '' B := by rw [image_image]
  have hRV : IsDoublyBoundedRV O (Prod.snd '' (project '' B)) := by
    obtain ⟨β, hβ, hdb⟩ := (isDoublyBoundedRV_iff _).mp hB.2.2
    refine (isDoublyBoundedRV_iff _).mpr ⟨β, hβ, ?_⟩
    rintro _ ⟨_, ⟨⟨v, t⟩, hv, rfl⟩, rfl⟩ j
    exact hdb t ⟨(v, t), hv, rfl⟩ (e j)
  obtain ⟨δ, hδ, hδinv⟩ := hB.1.radius
  refine ⟨⟨hVF.symm ▸ hB.1.bounded, hRV, ⟨δ, hδ, fun t => ?_⟩⟩,
    hVF.symm ▸ hB.2.1, hRV⟩
  refine (IntegrationTCVF.Section4.isInvariant_const_iff hδ).mpr ?_
  rintro v ⟨⟨w, s⟩, hw, hws⟩ v' hv'
  change (w, s ∘ e) = (v, t) at hws
  obtain ⟨hwv, hst⟩ := Prod.mk.inj hws
  rw [← hwv] at hv'
  exact ⟨(v', s), (IntegrationTCVF.Section4.isInvariant_const_iff hδ).mp
    (hδinv s) w hw hv', Prod.ext rfl hst⟩

private theorem mixedPred_regularizeSelected_graph {S : SortedSubstructure M₀} {k : ℕ}
    (p : Fin k → Fin (n + 1)) {A : Set Pt[n + 1, r]}
    (hA : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ A)) :
    MixedPred (O := O) (J := L) (P := P) S (GraphOn A (regularizeSelected (S := S) p)) := by
  have h1 : MixedPred (O := O) (J := L) (P := P) S
      (I := Fin (n + 1) ⊕ Fin (n + 1)) (R := Fin r ⊕ Fin (k + r))
      (fun v _ => ∀ i, v (Sum.inl i) = v (Sum.inr i)) :=
    MixedPred.iInter fun i => MixedPred.eq_vf _ _
  have h2 : MixedPred (O := O) (J := L) (P := P) S
      (I := Fin (n + 1) ⊕ Fin (n + 1)) (R := Fin r ⊕ Fin (k + r))
      (fun v t => ∀ i, t (Sum.inr (Fin.castAdd r i)) = rv O (v (Sum.inl (p i)))) :=
    MixedPred.iInter fun i => mixedPred_rv_eq _ _
  have h3 : MixedPred (O := O) (J := L) (P := P) S
      (I := Fin (n + 1) ⊕ Fin (n + 1)) (R := Fin r ⊕ Fin (k + r))
      (fun _ t => ∀ j, t (Sum.inr (Fin.natAdd k j)) = t (Sum.inl j)) :=
    MixedPred.iInter fun j => MixedPred.eq_rv _ _
  refine (hA.comap Sum.inl Sum.inl).and (((h1.and h2).and h3).congr fun v t => ?_)
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine Prod.ext (funext fun i => h1 i) (funext fun j => ?_)
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp [regularizeSelected, h2 i]
    · simp [regularizeSelected, h3 i]
  · intro h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    refine ⟨⟨fun i => congrFun h1 i, fun i => ?_⟩, fun j => ?_⟩
    · simpa only [regularizeSelected, Fin.append_left, Function.comp_apply] using
        (congrFun h2 (Fin.castAdd r i)).symm
    · simpa only [regularizeSelected, Fin.append_right, Function.comp_apply] using
        (congrFun h2 (Fin.natAdd k j)).symm

private theorem regularizeOne_relative {S : SortedSubstructure M₀} (i : Fin (n + 1))
    {kind : IntegrationTCVF.Section4.SpecialKind} {A : Set Pt[n + 1, r]}
    (hA : IntegrationTCVF.Section4.SpecialKind.Domain O kind A) :
    IntegrationTCVF.Section4.IsRelativelySpecialCovariantOn (S := S) kind i A
      (regularizeSelected (S := S) (fun _ : Fin 1 => i)) := by
  refine ⟨fun _ _ _ _ => rfl, fun a _ => ?_⟩
  refine IntegrationTCVF.Section4.IsSpecialCovariant.congr
    (IntegrationTCVF.Section4.IsSpecialCovariant.regularize _
      (IntegrationTCVF.Section4.specialKind_domain_unaryFiber (S := S) i hA a)) ?_
  intro z _
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
  · rw [Fin.fin_one_eq_zero j]
    simp [IntegrationTCVF.Section4.regularize, regularizeSelected]
  · refine Fin.addCases (fun u => ?_) (fun q => ?_) j
    · rw [Fin.fin_one_eq_zero u]
      simp [IntegrationTCVF.Section4.regularize, regularizeSelected]
    · simp [IntegrationTCVF.Section4.regularize, regularizeSelected]

private theorem regularizeSelected_succ {S : SortedSubstructure M₀} {k : ℕ}
    (p : Fin (k + 1) → Fin (n + 1)) (h : 1 + (k + r) = k + 1 + r) (y : Pt[n + 1, r]) :
    let f := regularizeSelected (S := S) (p ∘ Fin.succ) y
    let g := regularizeSelected (S := S) (fun _ : Fin 1 => p 0) f
    g.2 ∘ Fin.cast h.symm = (regularizeSelected (S := S) p y).2 := by
  let b : Fin 1 → RV0 O := fun _ => rv O (y.1 (p 0))
  let c : Fin k → RV0 O := fun j => rv O (y.1 (p j.succ))
  change Fin.append b (Fin.append c y.2) ∘ Fin.cast h.symm =
    Fin.append (fun j => rv O (y.1 (p j))) y.2
  have hp : (fun j => rv O (y.1 (p j))) =
      Fin.append b c ∘ Fin.cast (Nat.add_comm k 1) := by
    rw [Fin.append_left_eq_cons]
    change (fun j => rv O (y.1 (p j))) = Fin.cons (b 0) c
    funext j
    exact Fin.cases (by simp [b]) (fun l => by simp [c]) j
  rw [hp, Fin.append_cast_left, Fin.append_assoc]
  rfl

private theorem relativeChain_castArity {S : SortedSubstructure M₀} {s s' : ℕ}
    {A : Set Pt[n + 1, r]} {f : Pt[n + 1, r] → Pt[n + 1, s]} (h : s = s')
    (hf : IntegrationTCVF.Section4.IsRelativelyProperSpecialCovariantChain (S := S) A f) :
    IntegrationTCVF.Section4.IsRelativelyProperSpecialCovariantChain (S := S) A
      (fun y => ((f y).1, (f y).2 ∘ Fin.cast h.symm)) := by
  subst s'
  exact .congr hf (fun _ _ => rfl)

private theorem regularizeSelected_chain {S : SortedSubstructure M₀} {k : ℕ}
    (p : Fin k → Fin (n + 1)) {A : Set Pt[n + 1, r]}
    (hA : IntegrationTCVF.Section4.SpecialKind.Domain O .proper A)
    (hAdef : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ A)) :
    IntegrationTCVF.Section4.IsRelativelyProperSpecialCovariantChain (S := S) A
      (regularizeSelected (S := S) p) := by
  induction k generalizing r with
  | zero =>
    refine .congr (relativeChain_castArity (Nat.zero_add r).symm (.nil A)) (fun y _ => ?_)
    exact Prod.ext rfl (Fin.append_left_nil
      (fun j : Fin 0 => rv O (y.1 (p j))) y.2 rfl).symm
  | succ k ih =>
    let i := p 0
    let q : Fin k → Fin (n + 1) := p ∘ Fin.succ
    let f := regularizeSelected (S := S) q (r := r)
    let g := regularizeSelected (S := S) (fun _ : Fin 1 => i) (r := k + r)
    have hf : IntegrationTCVF.Section4.IsRelativelyProperSpecialCovariantChain (S := S) A f :=
      ih q hA hAdef
    have hi := IntegrationTCVF.Section4.regularizeOne_relative (S := S) i
      (IntegrationTCVF.Section4.regularizeSelected_domain (S := S) q hA)
    have hg : IntegrationTCVF.Section4.IsRelativelyProperSpecialCovariantChain (S := S)
        (f '' A) g :=
      .step i ⟨hi.1, fun a ha => .special (hi.2 a ha)⟩
        (mixedPred_regularizeSelected_graph _
          (IntegrationTCVF.Section4.mixedPred_image (mixedPred_regularizeSelected_graph q hAdef)))
    have hk : 1 + (k + r) = k + 1 + r := by omega
    exact .congr (relativeChain_castArity hk (.comp hf hg))
      (fun y _ => Prod.ext rfl (IntegrationTCVF.Section4.regularizeSelected_succ (S := S) p hk y))

private theorem regularize_chain {S : SortedSubstructure M₀}
    {A : Set Pt[n + 1, r]} (hA : IntegrationTCVF.Section4.SpecialKind.Domain O .proper A)
    (hAdef : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ A)) :
    IntegrationTCVF.Section4.IsRelativelyProperSpecialCovariantChain (S := S) A
      (IntegrationTCVF.Section4.regularize O) :=
  regularizeSelected_chain _root_.id hA hAdef

private theorem relativePseudoChain_castArity {S : SortedSubstructure M₀} {s s' : ℕ}
    {A : Set Pt[n + 1, r]} {f : Pt[n + 1, r] → Pt[n + 1, s]} (h : s = s')
    (hf : IntegrationTCVF.Section4.IsRelativelyPseudoSpecialCovariantChain (S := S) A f) :
    IntegrationTCVF.Section4.IsRelativelyPseudoSpecialCovariantChain (S := S) A
      (fun y => ((f y).1, (f y).2 ∘ Fin.cast h.symm)) := by
  subst s'
  exact .congr hf (fun _ _ => rfl)

private theorem regularizeSelected_pseudoChain {S : SortedSubstructure M₀} {k : ℕ}
    (p : Fin k → Fin (n + 1)) {A : Set Pt[n + 1, r]}
    (hA : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ A)) :
    IntegrationTCVF.Section4.IsRelativelyPseudoSpecialCovariantChain (S := S) A
      (regularizeSelected (S := S) p) := by
  induction k generalizing r with
  | zero =>
    refine .congr (IntegrationTCVF.Section4.relativePseudoChain_castArity
      (Nat.zero_add r).symm (.nil A)) (fun y _ => ?_)
    exact Prod.ext rfl (Fin.append_left_nil
      (fun j : Fin 0 => rv O (y.1 (p j))) y.2 rfl).symm
  | succ k ih =>
    let i := p 0
    let q : Fin k → Fin (n + 1) := p ∘ Fin.succ
    let f := regularizeSelected (S := S) q (r := r)
    let g := regularizeSelected (S := S) (fun _ : Fin 1 => i) (r := k + r)
    have hf : IntegrationTCVF.Section4.IsRelativelyPseudoSpecialCovariantChain (S := S) A f :=
      ih q hA
    have hg : IntegrationTCVF.Section4.IsRelativelyPseudoSpecialCovariantChain (S := S)
        (f '' A) g :=
      .step i (IntegrationTCVF.Section4.regularizeOne_relative (S := S) (kind := .pseudo) i trivial)
        (IntegrationTCVF.Section4.mixedPred_regularizeSelected_graph _
          (IntegrationTCVF.Section4.mixedPred_image
            (IntegrationTCVF.Section4.mixedPred_regularizeSelected_graph q hA)))
    have hk : 1 + (k + r) = k + 1 + r := by omega
    exact .congr (IntegrationTCVF.Section4.relativePseudoChain_castArity hk (.comp hf hg))
      (fun y _ => Prod.ext rfl (IntegrationTCVF.Section4.regularizeSelected_succ (S := S) p hk y))

private theorem regularize_pseudoChain {S : SortedSubstructure M₀}
    {A : Set Pt[n + 1, r]}
    (hA : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ A)) :
    IntegrationTCVF.Section4.IsRelativelyPseudoSpecialCovariantChain (S := S) A
      (IntegrationTCVF.Section4.regularize O) :=
  IntegrationTCVF.Section4.regularizeSelected_pseudoChain _root_.id hA

end RelativeRegularization

/-! ### Decomposing the initial preparation -/

set_option linter.unusedVariables false in
private def prepareCoordinate {S : SortedSubstructure M₀} {n r : ℕ}
    (b : K) (i : Fin (n + 1)) (y : Pt[n + 1, r]) : Pt[n + 1, r + 1] :=
  (fun j => if j = i ∧ O.valuation (y.1 i) < O.valuation b then y.1 j + b else y.1 j,
    Fin.snoc y.2 (if O.valuation (y.1 i) < O.valuation b then rv O 2 else rv O 1))

private theorem prepareCoordinate_fiber {S : SortedSubstructure M₀}
    {n r : ℕ} (b : K) (i : Fin (n + 1))
    (y : Pt[n + 1, r]) :
    ((fun _ : Fin 1 => (prepareCoordinate (S := S) b i y).1 i),
      (prepareCoordinate (S := S) b i y).2) =
      IntegrationTCVF.Section4.boundedPreparation O b ((fun _ : Fin 1 => y.1 i), y.2) := by
  simp [prepareCoordinate, IntegrationTCVF.Section4.boundedPreparation, Fin.append_right_eq_snoc]

private theorem prepareCoordinate_invariant {S : SortedSubstructure M₀}
    {n r : ℕ} {A : Set Pt[n + 1, r]} {b : K}
    (hb : b ≠ 0) (i : Fin (n + 1))
    (hinv : ∀ t, IntegrationTCVF.Section4.IsInvariant O (fun _ : Fin (n + 1) => O.valuation b)
      (IntegrationTCVF.Section4.vfFiber A t)) (t : Fin (r + 1) → RV0 O) :
    IntegrationTCVF.Section4.IsInvariant O (fun _ : Fin (n + 1) => O.valuation b)
      (IntegrationTCVF.Section4.vfFiber (prepareCoordinate (S := S) b i '' A) t) := by
  have hvb : O.valuation b ≠ 0 := (map_ne_zero _).mpr hb
  refine (IntegrationTCVF.Section4.isInvariant_const_iff hvb).mpr ?_
  rintro a ⟨y, hy, he⟩ w hw
  have ha : (prepareCoordinate (S := S) b i y).1 = a := congrArg Prod.fst he
  let z : Fin (n + 1) → K := fun j =>
    if j = i ∧ O.valuation (y.1 i) < O.valuation b then w j - b else w j
  have hclose : z ∈ openPolydisc O y.1 (O.valuation b) := by
    intro j
    have hj : O.valuation (w j - a j) < O.valuation b := hw j
    rw [← ha] at hj
    simp only [prepareCoordinate, z] at hj ⊢
    split_ifs at hj ⊢
    · rwa [show w j - b - y.1 j = w j - (y.1 j + b) by ring]
    · exact hj
  have hzA : (z, y.2) ∈ A :=
    (IntegrationTCVF.Section4.isInvariant_const_iff hvb).mp (hinv y.2) y.1 hy hclose
  have hm := IntegrationTCVF.Section4.moved_iff_of_close (hclose i)
  refine ⟨(z, y.2), hzA, Prod.ext (funext fun j => ?_) ?_⟩
  · change (if j = i ∧ O.valuation (z i) < O.valuation b then z j + b else z j) = w j
    by_cases h : j = i ∧ O.valuation (y.1 i) < O.valuation b
    · have h' : j = i ∧ O.valuation (z i) < O.valuation b := ⟨h.1, hm.mpr h.2⟩
      rw [ite_eq_left h']
      simp only [z, ite_eq_left h, sub_add_cancel]
    · have h' : ¬(j = i ∧ O.valuation (z i) < O.valuation b) := fun hn =>
        h ⟨hn.1, hm.mp hn.2⟩
      rw [ite_eq_right h']
      simp only [z, ite_eq_right h]
  · simpa only [prepareCoordinate, hm] using congrArg Prod.snd he

private theorem prepareCoordinate_properInvariant {S : SortedSubstructure M₀} [CharZero K]
    {n r : ℕ}
    {A : Set Pt[n + 1, r]} {b : K} (hb : b ≠ 0) (i : Fin (n + 1))
    (hA : IntegrationTCVF.Section4.IsProperInvariant O A)
    (hinv : ∀ t, IntegrationTCVF.Section4.IsInvariant O (fun _ : Fin (n + 1) => O.valuation b)
      (IntegrationTCVF.Section4.vfFiber A t)) :
    IntegrationTCVF.Section4.IsProperInvariant O (prepareCoordinate (S := S) b i '' A) := by
  have hvb : O.valuation b ≠ 0 := (map_ne_zero _).mpr hb
  refine ⟨?_, ?_, O.valuation b, hvb, prepareCoordinate_invariant (S := S) hb i hinv⟩
  · obtain ⟨γ, hγ, hbound⟩ := (isBoundedVF_iff _).mp hA.bounded
    have hmax : max γ (O.valuation b) ≠ 0 :=
      ((zero_lt_iff.mpr hγ).trans_le (le_max_left ..)).ne'
    refine (isBoundedVF_iff _).mpr ⟨max γ (O.valuation b), hmax, ?_⟩
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩ j
    simp only [prepareCoordinate]
    split_ifs with hj
    · rw [Valuation.map_add_eq_of_lt_right _ (by simpa only [hj.1] using hj.2)]
      exact le_max_right _ _
    · exact (hbound y.1 ⟨y, hy, rfl⟩ j).trans (le_max_left ..)
  · let p : Pt[n + 1, r] → Pt[1, r] := fun y => ((fun _ => y.1 i), y.2)
    have hp : IsDoublyBoundedRV O (Prod.snd '' (p '' A)) := by
      rw [Set.image_image]
      exact hA.doublyBounded
    have he : Prod.snd '' (prepareCoordinate (S := S) b i '' A) =
        Prod.snd '' (IntegrationTCVF.Section4.boundedPreparation O b '' (p '' A)) := by
      simp only [Set.image_image]
      exact EqOn.image_eq fun y _ => congrArg Prod.snd (prepareCoordinate_fiber (S := S) b i y)
    rw [he]
    exact IntegrationTCVF.Section4.isDoublyBoundedRV_boundedPreparation_image hp

private theorem prepareCoordinate_graph {S : SortedSubstructure M₀} {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := K) F) {n r : ℕ} {A : Set Pt[n + 1, r]} {b : K}
    (hb : b ∈ S.carrier .vf) (i : Fin (n + 1))
    (hA : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ A)) :
    MixedPred (O := O) (J := L) (P := P) S (GraphOn A (prepareCoordinate (S := S) b i)) := by
  have hPrep := (IntegrationTCVF.Section4.mixedPred_boundedPreparation_graph
    (n := 1) (r := r) hF hb).comap (Sum.map (fun _ => i) (fun _ => i)) id
  have hFix := MixedPred.iInter fun j : Fin n =>
    MixedPred.eq_vf (O := O) (J := L) (P := P) (S := S) (R := Fin r ⊕ Fin (r + 1))
      (Sum.inr (i.succAbove j)) (Sum.inl (i.succAbove j))
  refine ((hA.comap Sum.inl Sum.inl).and (hPrep.and hFix)).congr fun v t => ?_
  let x : Pt[n + 1, r] := (v ∘ Sum.inl, t ∘ Sum.inl)
  let y : Pt[n + 1, r + 1] := (v ∘ Sum.inr, t ∘ Sum.inr)
  change (x ∈ A ∧ IntegrationTCVF.Section4.boundedPreparation O b
      ((fun _ : Fin 1 => x.1 i), x.2) = ((fun _ : Fin 1 => y.1 i), y.2) ∧
      (∀ j : Fin n, y.1 (i.succAbove j) = x.1 (i.succAbove j))) ↔
    x ∈ A ∧ prepareCoordinate (S := S) b i x = y
  rw [← prepareCoordinate_fiber (S := S)]
  constructor
  · rintro ⟨hx, hPrep', hFix'⟩
    have hr : (prepareCoordinate (S := S) b i x).2 = y.2 :=
      congrArg (fun p : Pt[1, r + 1] => p.2) hPrep'
    refine ⟨hx, Prod.ext (funext fun j => ?_) hr⟩
    refine Fin.succAboveCases i ?_ (fun j => ?_) j
    · exact congrArg (fun p : Pt[1, r + 1] => p.1 0) hPrep'
    · simpa [prepareCoordinate] using (hFix' j).symm
  · rintro ⟨hx, he⟩
    refine ⟨hx, ?_, fun j => ?_⟩
    · rw [he]
    · rw [← he]
      simp [prepareCoordinate]

private theorem prepareCoordinate_relativelySpecial {S : SortedSubstructure M₀} [CharZero K]
    {n r : ℕ} {A : Set Pt[n + 1, r]} {b : K} (hb : b ∈ S.carrier .vf) (hb₀ : b ≠ 0)
    (i : Fin (n + 1)) (hA : IntegrationTCVF.Section4.IsProperInvariant O A)
    (hinv : ∀ t, IntegrationTCVF.Section4.IsInvariant O (fun _ : Fin (n + 1) => O.valuation b)
      (IntegrationTCVF.Section4.vfFiber A t)) :
    IntegrationTCVF.Section4.IsRelativelyProperSpecialCovariantOn (S := S)
      i A (prepareCoordinate (S := S) b i) := by
  refine ⟨?_, ?_⟩
  · intro x _ j hj
    simp [prepareCoordinate, hj]
  · intro a _
    let B := SortedStructure.termGenerated M₀ (centerAssignment O hO.out P S a)
    let D : Set Pt[1, r] := {z | (i.insertNth (z.1 0) a, z.2) ∈ A}
    have hbB : b ∈ B.carrier .vf := ⟨.var (.inl ⟨b, hb⟩), rfl⟩
    have hD : IntegrationTCVF.Section4.IsProperInvariant O D :=
      IntegrationTCVF.Section4.isProperInvariant_unaryFiber (S := S) i hA a
    have hδ : ∀ t, IntegrationTCVF.Section4.IsInvariant O (fun _ : Fin 1 => O.valuation b)
        (IntegrationTCVF.Section4.vfFiber D t) := fun t =>
      IntegrationTCVF.Section4.isInvariant_unaryFiber (S := S) (i := i) (hinv t) a
    have hIm := IntegrationTCVF.Section4.isProperInvariant_boundedPreparation_image hb₀ hD hδ
    have hg : IntegrationTCVF.Section4.IsSpecialCovariant B .proper
        (IntegrationTCVF.Section4.boundedPreparation O b '' D) id :=
      IntegrationTCVF.Section4.IsSpecialCovariant.id _
        ⟨hIm,
          IntegrationTCVF.Section4.isDoublyBoundedVF_boundedPreparation_image hb₀ hD.bounded,
          hIm.doublyBounded⟩
    have he : (fun z : Pt[1, r] =>
        let w := prepareCoordinate (S := S) b i (i.insertNth (z.1 0) a, z.2)
        ((fun _ : Fin 1 => w.1 i), w.2)) = IntegrationTCVF.Section4.boundedPreparation O b := by
      funext z
      rw [prepareCoordinate_fiber]
      apply congrArg (IntegrationTCVF.Section4.boundedPreparation O b)
      exact Prod.ext (funext fun j => by rw [Fin.fin_one_eq_zero j]; simp) rfl
    rw [he]
    exact .prepared b hbB hb₀ hD hδ hg

set_option linter.unusedVariables false in
private def prepareInitialCoordinates {S : SortedSubstructure M₀} {n r : ℕ}
    (b : K) (k : ℕ) (hk : k ≤ n + 1) (y : Pt[n + 1, r]) : Pt[n + 1, r + k] :=
  (fun j => if j.val < k ∧ O.valuation (y.1 j) < O.valuation b then y.1 j + b else y.1 j,
    Fin.append y.2 (fun j =>
      if O.valuation (y.1 (j.castLE hk)) < O.valuation b then rv O 2 else rv O 1))

private theorem prepareInitialCoordinates_succ {S : SortedSubstructure M₀} {n r : ℕ}
    (b : K) (k : ℕ) (hk : k + 1 ≤ n + 1) :
    prepareInitialCoordinates (S := S) (r := r) b (k + 1) hk =
      prepareCoordinate (S := S) b ⟨k, hk⟩ ∘
        prepareInitialCoordinates (S := S) b k (Nat.le_of_succ_le hk) := by
  let i : Fin (n + 1) := ⟨k, hk⟩
  let prev := prepareInitialCoordinates (S := S) (r := r) b k (Nat.le_of_succ_le hk)
  change prepareInitialCoordinates (S := S) b (k + 1) hk = prepareCoordinate (S := S) b i ∘ prev
  funext y
  have hi : (prev y).1 i = y.1 i := by simp [prev, prepareInitialCoordinates, i]
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
  · by_cases hj : j = i
    · subst j
      simp [prepareCoordinate, prepareInitialCoordinates, hi, i]
    · have hlt : j.val ≤ k ↔ j.val < k := by
        have hne : j.val ≠ k := fun h => hj (Fin.ext h)
        omega
      simp [prepareCoordinate, prepareInitialCoordinates, hj, hlt, prev]
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp [prepareCoordinate, prepareInitialCoordinates, prev]
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · have hlast : (Fin.last k).castLE hk = i := rfl
        change Fin.append y.2 (fun l =>
          if O.valuation (y.1 (l.castLE hk)) < O.valuation b then rv O 2 else rv O 1)
          (Fin.natAdd r (Fin.last k)) = _
        rw [Fin.append_right]
        simp only [Function.comp_apply, prepareCoordinate, Fin.natAdd_last, Fin.snoc_last,
          hlast, hi]
      · change Fin.append y.2 (fun l =>
          if O.valuation (y.1 (l.castLE hk)) < O.valuation b then rv O 2 else rv O 1)
          (Fin.natAdd r j.castSucc) = _
        rw [Fin.append_right]
        simp only [Function.comp_apply, prepareCoordinate, Fin.natAdd_castSucc, Fin.snoc_castSucc,
          prev, prepareInitialCoordinates, Fin.append_right, Fin.castLE_castSucc]

private theorem boundedPreparation_chain {S : SortedSubstructure M₀} [CharZero K]
    {F : OrderedFieldTerms L} (hF : InterpretsOrderedFieldTerms (A := K) F)
    {n r : ℕ} {A : Set Pt[n + 1, r]} {b : K} (hb : b ∈ S.carrier .vf) (hb₀ : b ≠ 0)
    (hA : IntegrationTCVF.Section4.IsProperInvariant O A)
    (hinv : ∀ t, IntegrationTCVF.Section4.IsInvariant O (fun _ : Fin (n + 1) => O.valuation b)
      (IntegrationTCVF.Section4.vfFiber A t))
    (hAdef : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ A)) :
    IntegrationTCVF.Section4.IsRelativelyProperSpecialCovariantChain (S := S) A
      (IntegrationTCVF.Section4.boundedPreparation O b) := by
  have hrun (k : ℕ) (hk : k ≤ n + 1) :
      let f := prepareInitialCoordinates (S := S) (r := r) b k hk
      IntegrationTCVF.Section4.IsRelativelyProperSpecialCovariantChain (S := S) A f ∧
      IntegrationTCVF.Section4.IsProperInvariant O (f '' A) ∧
      ∀ t, IntegrationTCVF.Section4.IsInvariant O (fun _ : Fin (n + 1) => O.valuation b)
        (IntegrationTCVF.Section4.vfFiber (f '' A) t) := by
    dsimp only
    induction k with
    | zero =>
      have he : prepareInitialCoordinates (S := S) (r := r) b 0 hk = id := by
        funext y
        refine Prod.ext (funext fun j => by simp [prepareInitialCoordinates]) (funext fun j => ?_)
        have htag : (fun l : Fin 0 =>
            if O.valuation (y.1 (l.castLE hk)) < O.valuation b then rv O 2 else rv O 1) =
            Fin.elim0 := funext fun l => l.elim0
        simp only [prepareInitialCoordinates, htag, Fin.append_elim0]
        rfl
      rw [he, Set.image_id]
      exact ⟨.nil A, hA, hinv⟩
    | succ k ih =>
      obtain ⟨hc, hB, hinvB⟩ := ih (Nat.le_of_succ_le hk)
      have hBdef := IntegrationTCVF.Section4.mixedPred_image
        (IntegrationTCVF.Section4.IsRelativelyProperSpecialCovariantChain.mixedPred_graph hc hAdef)
      let i : Fin (n + 1) := ⟨k, hk⟩
      let f := prepareInitialCoordinates (S := S) (r := r) b k (Nat.le_of_succ_le hk)
      let g := prepareCoordinate (S := S) (r := r + k) b i
      have hImage : (g ∘ f) '' A = g '' (f '' A) := (Set.image_image g f A).symm
      rw [prepareInitialCoordinates_succ]
      refine ⟨.comp hc (.step i (prepareCoordinate_relativelySpecial hb hb₀ i hB hinvB)
        (prepareCoordinate_graph hF hb i hBdef)), ?_, ?_⟩
      · change IntegrationTCVF.Section4.IsProperInvariant O ((g ∘ f) '' A)
        rw [hImage]
        exact prepareCoordinate_properInvariant (S := S) hb₀ i hB hinvB
      · intro t
        change IntegrationTCVF.Section4.IsInvariant O (fun _ : Fin (n + 1) => O.valuation b)
          (IntegrationTCVF.Section4.vfFiber ((g ∘ f) '' A) t)
        rw [hImage]
        exact prepareCoordinate_invariant (S := S) hb₀ i hinvB t
  have hlast : prepareInitialCoordinates (S := S) (r := r) b (n + 1) le_rfl =
      IntegrationTCVF.Section4.boundedPreparation O b := by
    funext y
    refine Prod.ext (funext fun j => ?_) ?_
    · have hj : j.val ≤ n := Nat.le_of_lt_succ j.isLt
      simp [prepareInitialCoordinates, IntegrationTCVF.Section4.boundedPreparation, hj]
    · simp [prepareInitialCoordinates, IntegrationTCVF.Section4.boundedPreparation]
  simpa only [hlast] using (hrun (n + 1) le_rfl).1

section Decomposition

variable {F : OrderedFieldTerms L} (hF : InterpretsOrderedFieldTerms (A := K) F)
include hF

private theorem special_chain {S : SortedSubstructure M₀}
    {n r r' : ℕ} {A : Set Pt[n + 1, r]} {f : Pt[n + 1, r] → Pt[n + 1, r']}
    (hf : IsSpecialCovariant S .proper A f)
    (hA : MixedPred (J := L) S (fun v t => (v, t) ∈ A)) :
    IsRelativelyProperSpecialCovariantChain (S := S) A f := by
  obtain ⟨l, hl⟩ := hf
  induction hl with
  | id A _ => exact .nil A
  | regularize _ hDom => exact regularize_chain hDom hA
  | centripetal _ T hT hd hDom =>
    exact .step T.coord (centripetal_relativelyProper hT hd hA)
      (IntegrationTCVF.Section4.IsSpecialCovariant.mixedPred_graph hF
        (IntegrationTCVF.Section4.IsSpecialCovariant.centripetal _ T hT hd hDom) hA)
  | comp _ _ ihf ihg =>
    have hc := ihf hA
    exact .comp hc (ihg (IntegrationTCVF.Section4.mixedPred_image
      (IntegrationTCVF.Section4.IsRelativelyProperSpecialCovariantChain.mixedPred_graph hc hA)))
  | congr _ he ih => exact .congr (ih hA) he

/-- The observation after Definition 4.21: a proper special covariant bijection on a definable
set is a finite composite of relatively proper special covariant bijections on the successive
images. The composite includes the preparation of Remark 4.9 on the whole source. -/
theorem IsProperSpecialCovariant.exists_relativelyProperSpecialCovariantChain
    {S : SortedSubstructure M₀}
    {n r r' : ℕ} {A : Set Pt[n + 1, r]} {f : Pt[n + 1, r] → Pt[n + 1, r']}
    (hf : IsProperSpecialCovariant S A f)
    (hA : MixedPred (J := L) S (fun v t => (v, t) ∈ A)) :
    IsRelativelyProperSpecialCovariantChain (S := S) A f := by
  cases hf with
  | special h => exact special_chain hF h hA
  | prepared b hb hb₀ hprop hinv h =>
    have hc := boundedPreparation_chain hF hb hb₀ hprop hinv hA
    exact .comp hc (special_chain hF h (IntegrationTCVF.Section4.mixedPred_image
      (IntegrationTCVF.Section4.IsRelativelyProperSpecialCovariantChain.mixedPred_graph hc hA)))

/-- The observation after Definition 4.21: a pseudo special covariant bijection on a definable
set is a finite composite of relatively pseudo special covariant bijections on the successive
images. -/
theorem IsSpecialCovariant.exists_relativelyPseudoSpecialCovariantChain
    {S : SortedSubstructure M₀}
    {n r r' : ℕ} {A : Set Pt[n + 1, r]} {f : Pt[n + 1, r] → Pt[n + 1, r']}
    (hf : IsSpecialCovariant S .pseudo A f)
    (hA : MixedPred (J := L) S (fun v t => (v, t) ∈ A)) :
    IsRelativelyPseudoSpecialCovariantChain (S := S) A f := by
  obtain ⟨ℓ, hℓ⟩ := hf
  induction hℓ with
  | id A _ => exact .nil A
  | regularize _ _ => exact IntegrationTCVF.Section4.regularize_pseudoChain hA
  | centripetal _ T hT hd hDom =>
    exact .step T.coord (IntegrationTCVF.Section4.centripetal_relativelySpecial hT hd hA)
      (IntegrationTCVF.Section4.IsSpecialCovariant.mixedPred_graph hF
        (IntegrationTCVF.Section4.IsSpecialCovariant.centripetal _ T hT hd hDom) hA)
  | comp hf _ ihf ihg =>
    exact .comp (ihf hA) (ihg (IntegrationTCVF.Section4.mixedPred_image
      (IntegrationTCVF.Section4.IsSpecialCovariant.mixedPred_graph hF ⟨_, hf⟩ hA)))
  | congr _ he ih => exact .congr (ih hA) he

end Decomposition

section PseudoPreparation

local notation "Point[" n ", " r "]" => (Fin n → K) × (Fin r → RV0 O)
local notation:max "projectTags[" p "]" => Prod.map id (· ∘ p)

private theorem pseudo_zero_mem {S : SortedSubstructure M₀}
    (F₀ : FieldTerms (convexLanguage L)) (m : L.Term Empty)
    (hm : m.realize (Empty.elim : Empty → K) = -1)
    (hF₀ : letI := convexStructure O L; InterpretsFieldTerms (K := K) F₀) :
    (0 : K) ∈ S.carrier .vf := by
  let V : TCsort → Type u := fun _ => PEmpty
  let a : ∀ s, V s → CanonicalSort O s := fun _ => PEmpty.elim
  let z : SortedTerm L E V .vf := liftValuedTerm Empty.elim F₀.zero
  have hz : z.realize M₀ a = 0 := by
    let := convexStructure O L
    let := convexStructure_expansion O (L := L)
    unfold z
    rw [realize_liftValuedTerm M₀ (recoveredRing M₀ m),
      recoveredValuedStructure_canonical_eq O hO.out P m hm]
    convert hF₀.zero using 2
  have hmem {s : TCsort} (t : SortedTerm L E V s) : t.realize M₀ a ∈ S.carrier s := by
    induction t with
    | var i => exact i.elim
    | app g _ ih => exact S.closed g _ ih
  exact hz ▸ hmem z

private theorem pseudoFocus_definable {S : SortedSubstructure M₀}
    (F₀ : FieldTerms (convexLanguage L)) (m : L.Term Empty)
    (hm : m.realize (Empty.elim : Empty → K) = -1)
    (hF₀ : letI := convexStructure O L; InterpretsFieldTerms (K := K) F₀)
    (hz : (0 : K) ∈ S.carrier .vf) {k r : ℕ} {I : Type} [Finite I]
    {A : Set (PreparationPoint O (Fin k) I)} {C : CoordinatePreparation O (Fin k) I}
    (graph : TranslationGraph (S := S) A C) (pick : Option I → Fin r) :
    MixedPred (O := O) (J := L) (P := P) S (I := Fin k ⊕ Unit) (R := Fin r)
      (fun v t => v (.inr ()) =
        focusValue A C (Function.update (v ∘ Sum.inl) C.coord 0) (t ∘ pick)) := by
  classical
  -- The zero coordinate removes the moved coordinate from the focus, including its fallback.
  let V := VRVars ((Fin k ⊕ Unit) ⊕ Unit) (Fin r)
  let ρ : ∀ s, SumVariables (MixedVariables k Empty) (MixedVariables 1 (Option I)) s → V s
    | .vf => Sum.elim
        (fun i => if i = C.coord then .inr () else .inl (.inl i)) (fun _ => .inl (.inr ()))
    | .rv => Sum.elim Empty.elim pick
  let Q (v : (Fin k ⊕ Unit) ⊕ Unit → K) (t : Fin r → RV0 O) : Prop :=
    let x : Fin k → K := fun i => v (if i = C.coord then .inr () else .inl (.inl i))
    let b := t ∘ pick
    (∃ a c, FocusWitness A C x b a c ∧ v (.inl (.inr ())) = a .vf C.coord - c .vf C.coord) ∨
      ((¬ ∃ a c, FocusWitness A C x b a c) ∧ v (.inl (.inr ())) = x C.coord)
  have hg : MixedPred (O := O) (J := L) (P := P) S Q :=
    (focusGraph_definable F₀ m hm hF₀ graph).pullback_relabel ρ
  have h0 : MixedPred (O := O) (J := L) (P := P) S
      (I := (Fin k ⊕ Unit) ⊕ Unit) (R := Fin r) (fun v _ => v (.inr ()) = 0) :=
    SortedDefinableOver.coordinate_eq_parameter (M := M₀) (A := S.carrier)
      (Var := V) .vf (.inr ()) ⟨0, hz⟩
  refine (h0.and hg).exists_vf.congr fun v t => ?_
  let x := Function.update (v ∘ Sum.inl) C.coord 0
  let b := t ∘ pick
  have hcoord (i : Fin k) : Sum.elim v (fun _ : Unit => (0 : K))
      (if i = C.coord then .inr () else .inl (.inl i)) = x i := by
    by_cases hi : i = C.coord
    · subst i
      simp [x]
    · change _ = Function.update (v ∘ Sum.inl) C.coord 0 i
      rw [ite_eq_right hi, Sum.elim_inl, Function.update_of_ne hi]
      rfl
  let W (y : Unit → K) : Prop :=
    let w (i : Fin k) :=
      Sum.elim v y (if i = C.coord then .inr () else .inl (.inl i))
    (∃ a c, FocusWitness A C w b a c ∧ v (.inr ()) = a .vf C.coord - c .vf C.coord) ∨
      ((¬ ∃ a c, FocusWitness A C w b a c) ∧ v (.inr ()) = w C.coord)
  change (∃ y : Unit → K, y () = 0 ∧ W y) ↔ _
  have hW : (∃ y : Unit → K, y () = 0 ∧ W y) ↔ W (fun _ => 0) := by
    refine ⟨?_, fun h => ⟨fun _ => 0, rfl, h⟩⟩
    rintro ⟨y, hy, h⟩
    have he : y = fun _ => 0 := funext fun j => by cases j; exact hy
    exact he ▸ h
  rw [hW]
  simp only [W, hcoord]
  change (_ ∨ _) ↔ v (.inr ()) = focusValue A C x b
  have hx0 : x C.coord = 0 := Function.update_self ..
  by_cases hw : ∃ a c, FocusWitness A C x b a c
  · rw [focusValue, ite_eq_left hw]
    obtain ⟨a, c, hac⟩ := hw
    refine ⟨?_, fun h => Or.inl ⟨a, c, hac, h.trans hac.offset.symm⟩⟩
    rintro (⟨a', c', h', he'⟩ | ⟨hn, _⟩)
    · exact he'.trans h'.offset
    · exact (hn ⟨a, c, hac⟩).elim
  · rw [focusValue, ite_eq_right hw, hx0]
    exact ⟨fun h => h.elim (fun ⟨a,c,h,_⟩ => (hw ⟨a,c,h⟩).elim) And.right,
      fun h => Or.inr ⟨hw, h⟩⟩

private theorem pseudoTranslation {S : SortedSubstructure M₀}
    (F₀ : FieldTerms (convexLanguage L)) (m : L.Term Empty)
    (hm : m.realize (Empty.elim : Empty → K) = -1)
    (hF₀ : letI := convexStructure O L; InterpretsFieldTerms (K := K) F₀)
    (hz : (0 : K) ∈ S.carrier .vf) {n r : ℕ} {I : Type} [Finite I]
    {A : Set (PreparationPoint O (Fin (n + 1)) I)} {C : CoordinatePreparation O (Fin (n + 1)) I}
    (valid : C.ValidOn O A) (graph : TranslationGraph (S := S) A C)
    (pick : I → Fin r) {B : Set (Point[n + 1, r])}
    (hB : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v,t) ∈ B))
    (hmap : MapsTo (projectTags[pick]) B A) :
    ∃ (s : ℕ) (g : Point[n + 1, r] → Point[n + 1, s]) (pick' : Option I → Fin s),
      IsSpecialCovariant S .pseudo B g ∧
      EqOn (projectTags[pick'] ∘ g) (C.map ∘ projectTags[pick]) B := by
  classical
  let B' := regularize O '' B
  let lead := Fin.castAdd r C.coord
  let old (i : I) := Fin.natAdd (n + 1) (pick i)
  let tag (i : Option I) := i.elim lead old
  let label (p : (Fin (n + 1) → RV0 O) × (Fin ((n + 1) + r) → RV0 O)) :=
    Sum.elim p.1 (p.2 ∘ old)
  let f (x : Point[n + 1, (n + 1) + r]) :=
    focusValue A C (Function.update x.1 C.coord 0) (x.2 ∘ tag)
  let U : Centripetal O n ((n + 1) + r) :=
    ⟨C.coord, lead, {p ∈ polydiscRVMap O '' B' | C.LabelInLocus (label p)},
      f, fun _ => 0, fun _ => 0, 0, 0, 0⟩
  have hlead (x : Point[n + 1, r]) : (regularize O x).2 lead = rv O (x.1 C.coord) := by
    simp [lead, regularize]
  have hold (x : Point[n + 1, r]) (i : I) : (regularize O x).2 (old i) = x.2 (pick i) := by
    simp [old, regularize]
  have hlabel (x : Point[n + 1, r]) :
      label (polydiscRVMap O (regularize O x)) = packPullbackLabel (projectTags[pick] x) := by
    funext i
    cases i with
    | inl i => rfl
    | inr i => exact hold x i
  have hloc (x : Point[n + 1, r]) (hx : x ∈ B) :
      U.InLocus (regularize O x) ↔ C.LabelInLocus (packPullbackLabel (projectTags[pick] x)) := by
    rw [← hlabel]
    exact ⟨And.right, fun h => ⟨⟨_, ⟨x,hx,rfl⟩, rfl⟩,h⟩⟩
  have hf (x : Point[n + 1, r]) (hx : x ∈ B) :
      f (regularize O x) =
        C.translation.offset (C.splitSource (projectTags[pick] x)).1 (rv O (x.1 C.coord)) := by
    change focusValue A C (Function.update x.1 C.coord 0) ((regularize O x).2 ∘ tag) = _
    rw [show (regularize O x).2 ∘ tag =
      fun i => i.elim (rv O (x.1 C.coord)) (x.2 ∘ pick) from by
        funext i
        cases i with
        | none => exact hlead x
        | some i => exact hold x i]
    let y := (x.1, x.2 ∘ pick)
    obtain ⟨u, hu⟩ := mixedTuple_surjective (O := O) y
    obtain ⟨z, hz⟩ := mixedTuple_surjective (O := O) (C.map y)
    have hw : FocusWitness A C (Function.update x.1 C.coord 0)
        (fun i => i.elim (rv O (x.1 C.coord)) (x.2 ∘ pick)) u z := by
      refine ⟨⟨hu ▸ hmap hx, by rw [hu, hz]⟩, fun i => ?_, fun i => ?_, ?_⟩
      · have hu' := congrFun (congrArg Prod.fst hu) i.val
        exact hu'.trans (Function.update_of_ne i.property _ _).symm
      · exact congrFun (congrArg Prod.snd hu) i
      · exact (congrArg (rv O) (congrFun (congrArg Prod.fst hu) C.coord)).symm
    rw [focusValue, ite_eq_left ⟨u, z, hw⟩, CoordinatePreparation.splitSource_fst]
    congr 2
    funext i
    exact Function.update_of_ne i.property _ _
  have hvalid : U.Valid .pseudo B' := by
    refine ⟨?_, fun _ h => h.1, ?_, ?_, ?_, ?_, by simp [U], ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact hlead x
    · intro y a
      simp [U, f]
    · rintro _ ⟨x, hx, rfl⟩ h
      let q := projectTags[pick] x
      have hl := (hloc x hx).mp h
      calc
        rv O (f (regularize O x)) =
            rv O (C.translation.offset (C.splitSource q).1 (rv O (q.1 C.coord))) :=
          congrArg (rv O) (hf x hx)
        _ = rv O (C.translation.focus (C.splitSource q).1 (rv O (q.1 C.coord))) :=
          congrArg (rv O) (C.offset_of_mem _ _ ((C.inLocus_iff q).mpr hl))
        _ = rv O ((regularize O x).1 U.coord) :=
          (C.valid_at valid (subset_rvHull O A (hmap hx)) hl).2
    · intro p hp
      simpa [U] using IntegrationTCVF.Section4.isInvariant_infty (O := O)
        {a : Fin (n + 1) → K | (a,p.2) ∈ B' ∧ rv O ∘ a = p.1}
    · intro p hp
      simpa [U] using IntegrationTCVF.Section4.isCovariant_infty (O := O) (fun _ : Unit => 0)
        {a : Fin (n + 1) → K | (a,p.2) ∈ B' ∧ rv O ∘ a = p.1}
        (fun a (_ : Unit) => f (a,p.2))
    all_goals simp [U]
  have hB' : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v,t) ∈ B') :=
    IntegrationTCVF.Section4.mixedPred_image
      ((hB.comap Sum.inl Sum.inl).and IntegrationTCVF.Section4.mixedPred_regularize_graph)
  have hfocus := pseudoFocus_definable F₀ m hm hF₀ hz graph tag
  have hne (x : Point[n + 1, (n + 1) + r]) (hx : x ∈ B') :
      U.InLocus x ↔ f x ≠ 0 := by
    obtain ⟨y, hy, rfl⟩ := hx
    refine ⟨fun h he => ?_, fun h => ?_⟩
    · have hr := hvalid.focus_rv _ ⟨y,hy,rfl⟩ h
      have hn := (C.valid_at valid (subset_rvHull O A (hmap hy)) ((hloc y hy).mp h)).1
      have hr' := congrArg (rv O) he
      rw [map_zero] at hr'
      exact hn (hr.symm.trans hr')
    · apply (hloc y hy).mpr
      by_contra hn
      exact h ((hf y hy).trans (C.offset_of_not _ _ (mt (C.inLocus_iff _).mp hn)))
  have hzero : MixedPred (O := O) (J := L) (P := P) S (I := Fin (n + 1) ⊕ Unit)
      (R := Fin ((n + 1) + r)) (fun v _ => v (.inr ()) = 0) :=
    SortedDefinableOver.coordinate_eq_parameter (M := M₀) (A := S.carrier)
      (Var := VRVars (Fin (n + 1) ⊕ Unit) _) .vf (.inr ()) ⟨0, hz⟩
  have hmoved := ((hB'.comap Sum.inl id).and (hfocus.and hzero.not)).exists_vf.congr
    (Q' := fun v t => (v,t) ∈ B' ∧ f (v,t) ≠ 0) (fun v t => by
      change (∃ y : Unit → K, (v,t) ∈ B' ∧ y () = f (v,t) ∧ y () ≠ 0) ↔ _
      exact ⟨fun ⟨y,h,he,hn⟩ => ⟨h,he ▸ hn⟩,
        fun ⟨h,hn⟩ => ⟨fun _ => f (v,t),h,rfl,hn⟩⟩)
  have hlocdef : MixedPred (O := O) (J := L) (P := P) S
      (I := Empty) (R := Fin (n + 1) ⊕ Fin ((n + 1) + r))
      (fun _ t => (t ∘ Sum.inl, t ∘ Sum.inr) ∈ U.locus) := by
    refine (IntegrationTCVF.Section4.Centripetal.mixedPred_mem_polydiscImage
      (C := {x ∈ B' | f x ≠ 0}) hmoved).congr fun _ t => ?_
    refine ⟨fun ⟨x, ⟨hx, hn⟩, he⟩ => he ▸ (hne x hx).mpr hn, fun h => ?_⟩
    obtain ⟨x,hx,he⟩ := h.1
    have hxloc : U.InLocus x := by
      unfold Centripetal.InLocus
      rwa [he]
    exact ⟨x, ⟨hx, (hne x hx).mp hxloc⟩, he⟩
  have hrad := IntegrationTCVF.Section4.mixedPred_centerStep_radius hlocdef hz
  rw [map_zero] at hrad
  have hzr : (0 : RV0 O) ∈ S.carrier .rv := by
    rw [← map_zero (rv O), ← canonicalStructure_rvMap (L := L) O hO.out P]
    exact S.rvMap_mem hz
  have hdef : CentripetalDefinable S U := ⟨hlocdef, hfocus, hrad, hrad, hzr, hz⟩
  refine ⟨_, U.lift ∘ regularize O, fun i => (tag i).castSucc,
    IntegrationTCVF.Section4.IsSpecialCovariant.comp
      (IntegrationTCVF.Section4.IsSpecialCovariant.regularize B trivial)
      (IntegrationTCVF.Section4.IsSpecialCovariant.centripetal B' U hvalid hdef trivial), ?_⟩
  intro x hx
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · by_cases hi : i = C.coord
    · subst i
      change (U.lift (regularize O x)).1 C.coord = (C.map (projectTags[pick] x)).1 C.coord
      rw [C.map_coord]
      simp only [Centripetal.lift, U, Function.update_self, mul_one, sub_zero]
      split_ifs with hc hl
      · exact congrArg (x.1 C.coord - ·) (hf x hx)
      · exact congrArg (x.1 C.coord - ·) (hf x hx)
      · have hn := mt (C.inLocus_iff _).mp (mt (hloc x hx).mpr hl)
        exact (congrArg (x.1 C.coord - ·) (C.offset_of_not _ _ hn)).symm
    · change (U.lift (regularize O x)).1 i = (C.map (projectTags[pick] x)).1 i
      rw [C.untouched _ hi]
      exact Function.update_of_ne hi _ _
  · have hkeep (j : Fin ((n + 1) + r)) :
        (U.lift (regularize O x)).2 j.castSucc = (regularize O x).2 j := by
      simp only [Centripetal.lift, Fin.snoc_castSucc]
    cases i with
    | none => exact (hkeep lead).trans ((hlead x).trans (C.old_lead (projectTags[pick] x)).symm)
    | some i =>
      exact (hkeep (old i)).trans ((hold x i).trans (C.old_aux (projectTags[pick] x) i).symm)

private theorem pseudoRealizeChain {S : SortedSubstructure M₀}
    {F : OrderedFieldTerms L} (hField : InterpretsOrderedFieldTerms (A := K) F)
    (F₀ : FieldTerms (convexLanguage L)) (m : L.Term Empty)
    (hm : m.realize (Empty.elim : Empty → K) = -1)
    (hF₀ : letI := convexStructure O L; InterpretsFieldTerms (K := K) F₀)
    (hz : (0 : K) ∈ S.carrier .vf) {n l : ℕ} {I J : Type}
    {A : Set (PreparationPoint O (Fin (n + 1)) I)}
    {f : PreparationPoint O (Fin (n + 1)) I → PreparationPoint O (Fin (n + 1)) J}
    (h : DefinableSpecialChainOfLength O hO.out P S (n + 1) l A f) :
    ∀ {r : ℕ} {B : Set (Point[n + 1, r])} [Finite I] (pick : I → Fin r),
      MixedPred (O := O) (J := L) (P := P) S (fun v t => (v,t) ∈ B) →
      MapsTo (projectTags[pick]) B A →
      ∃ (s : ℕ) (g : Point[n + 1, r] → Point[n + 1, s]) (pick' : J → Fin s),
        IsSpecialCovariant S .pseudo B g ∧ EqOn (projectTags[pick'] ∘ g)
          (f ∘ projectTags[pick]) B ∧ Finite J := by
  induction h with
  | id _ =>
    intro r B hI pick hB hmap
    exact ⟨r, id, pick, IntegrationTCVF.Section4.IsSpecialCovariant.id B trivial,
      fun _ _ => rfl, hI⟩
  | translation A C valid graph =>
    intro r B hI pick hB hmap
    obtain ⟨s, g, p, hg, he⟩ := pseudoTranslation F₀ m hm hF₀ hz valid graph pick hB hmap
    exact ⟨s, g, p, hg, he, inferInstance⟩
  | regularization A source hJ recover =>
    -- The projection reads the chosen coordinates after keeping the full regularization.
    intro r B hI pick hB hmap
    let p := Sum.elim (Fin.castAdd r) (Fin.natAdd (n + 1) ∘ pick) ∘ source
    refine ⟨_, regularize O, p, IntegrationTCVF.Section4.IsSpecialCovariant.regularize B trivial,
      fun x hx => ?_, hJ⟩
    refine Prod.ext rfl (funext fun j => ?_)
    change Fin.append (rv O ∘ x.1) x.2 (p j) =
      Sum.elim (rv O ∘ x.1) (x.2 ∘ pick) (source j)
    cases hsrc : source j <;> simp [p, hsrc]
  | @append _ _ _ _ _ A₀ f₀ _ hf hg ihf ihg =>
    intro r B hI pick hB hmap
    obtain ⟨s, g, p, hg', heg, hJ⟩ := ihf pick hB hmap
    let := hJ
    have hB' := IntegrationTCVF.Section4.mixedPred_image
      (IntegrationTCVF.Section4.IsSpecialCovariant.mixedPred_graph hField hg' hB)
    have hmap' : MapsTo (projectTags[p]) (g '' B) (f₀ '' A₀) := by
      rintro _ ⟨x,hx,rfl⟩
      change (projectTags[p] ∘ g) x ∈ f₀ '' A₀
      rw [heg hx]
      exact mem_image_of_mem _ (hmap hx)
    obtain ⟨t, g', p', hg'', heg', hT⟩ := ihg p hB' hmap'
    exact ⟨t, g' ∘ g, p', IntegrationTCVF.Section4.IsSpecialCovariant.comp hg' hg'',
      fun x hx => (heg' (mem_image_of_mem g hx)).trans (congrArg _ (heg hx)), hT⟩
  | congr _ he ih =>
    intro r B hI pick hB hmap
    obtain ⟨s, g, p, hg, he', hJ⟩ := ih pick hB hmap
    exact ⟨s, g, p, hg, fun x hx => (he' hx).trans (he (hmap hx)), hJ⟩

/-- Lemma 4.18 in positive degree. One pseudo special covariant bijection on the
form-graph hull induces morphisms from the given definable pieces to measured RV lifts.
The induced field map is the field part of the common bijection and the induced RV map
factors through its final RV-polydisc label. -/
theorem MuVFObject.exists_pseudo_lift_pieces_hull {S : SortedSubstructure M₀}
    {F : OrderedFieldTerms L} (hF : InterpretsOrderedFieldTerms (A := K) F) (Idim : MuVFInputs S)
    (Pin : PreparationInputs (L := L) (P := P) S) {n : ℕ} (𝒜 : MuVFObject M₀ S (n + 1))
    {ι : Type} [Finite ι]
    (D : ι → Set (SortedAssignment (CanonicalSort O)
      (MixedVariables (n + 1) (Fin 𝒜.rvArity))))
    (hD : ∀ i, SortedDefinableOver M₀ S.carrier (D i)) (hDA : ∀ i, D i ⊆ 𝒜.carrier) :
    let H := rvHull O
      (fromSorted (IntegrationTCVF.Section4.MuVFObject.formGraphObject 𝒜).carrier)
    ∃ (r : ℕ) (T : Point[n + 1, 𝒜.rvArity + 1] → Point[n + 1, r]),
      IsSpecialCovariant S .pseudo H T ∧ IsUnimodularOn S H T ∧
      ∀ i, ∃ (U : MuRVObject M₀ S (n + 1))
        (Φ : (IntegrationTCVF.Section4.MuVFObject.restrict 𝒜 (D i) (hD i) (hDA i)).Hom
          (IntegrationTCVF.Section4.MuRVObject.lift U))
        (g : (Fin (n + 1) → RV0 O) × (Fin r → RV0 O) → (Fin U.arity → RV0 O)),
        ∀ x (hx : x ∈ Φ.toEssential.domain),
          (Φ.toEssential.equiv ⟨x, hx⟩).val .vf =
            (T (formGraph (IntegrationTCVF.Section4.MuVFObject.formExt 𝒜) (x .vf, x .rv))).1 ∧
          (Φ.toEssential.equiv ⟨x, hx⟩).val .rv =
            g (preparationLabel
              (T (formGraph (IntegrationTCVF.Section4.MuVFObject.formExt 𝒜)
                (x .vf, x .rv)))) := by
  classical
  let G := IntegrationTCVF.Section4.MuVFObject.formGraphObject 𝒜
  let H := rvHull O (fromSorted G.carrier)
  obtain ⟨τ, hτ, f, _, ⟨len, hsteps⟩, _, hpieces⟩ :=
    IntegrationTCVF.Section4.MuVFObject.exists_lift_pieces_hull hF Idim Pin 𝒜 D hD hDA
  have hG' : MixedPred (O := O) (J := L) (P := P) S
      (fun v t => (v,t) ∈ fromSorted G.carrier) :=
    IntegrationTCVF.Section4.mixedPred_of_sorted
      IntegrationTCVF.Section4.mem_fromSorted_iff G.definable
  have hH : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v,t) ∈ H) :=
    IntegrationTCVF.Section4.mixedPred_rvHull hG'
  obtain ⟨m, hm⟩ := Pin.minusOne
  obtain ⟨F₀, hF₀⟩ := Pin.fieldTerms
  have hz := pseudo_zero_mem F₀ m hm hF₀ (S := S)
  have hmaps : MapsTo (projectTags[id]) H H := fun _ hx => hx
  obtain ⟨r, T, p, hT, he, _⟩ := pseudoRealizeChain hF F₀ m hm hF₀ hz hsteps id hH hmaps
  refine ⟨r, T, hT,
    IntegrationTCVF.Section4.IsSpecialCovariant.isUnimodularOn hF
      Idim.toVFDimensionInputs Idim.reg hT hH, fun i => ?_⟩
  obtain ⟨U, Φ, g, hΦ⟩ := hpieces i
  refine ⟨U, Φ, fun y => g (y.1, y.2 ∘ p), fun x hx => ?_⟩
  let q := formGraph (IntegrationTCVF.Section4.MuVFObject.formExt 𝒜) (x .vf, x .rv)
  have hxD : x ∈ D i := Φ.toEssential.domain_subset hx
  have hq : q ∈ H := by
    apply subset_rvHull O (fromSorted G.carrier)
    exact ⟨(x .vf, x .rv), (IntegrationTCVF.Section4.mem_fromSorted_iff x).mp (hDA i hxD),
      rfl⟩
  have heq : projectTags[p] (T q) = f q := he hq
  have h₁ := congrArg Prod.fst heq
  have h₂ := congrArg preparationLabel heq
  exact ⟨(hΦ x hx).1.trans h₁.symm, (hΦ x hx).2.trans (congrArg g h₂.symm)⟩

/-- Lemma 4.18 in degree zero. The identity is the common map on the form-graph hull,
and the induced morphisms read their output labels from the unchanged form-graph labels. -/
theorem MuVFObject.exists_lift_pieces_hull_zero {S : SortedSubstructure M₀}
    {F : OrderedFieldTerms L} (hF : InterpretsOrderedFieldTerms (A := K) F) (Idim : MuVFInputs S)
    (Pin : PreparationInputs (L := L) (P := P) S) (𝒜 : MuVFObject M₀ S 0)
    {ι : Type} [Finite ι]
    (D : ι → Set (SortedAssignment (CanonicalSort O) (MixedVariables 0 (Fin 𝒜.rvArity))))
    (hD : ∀ i, SortedDefinableOver M₀ S.carrier (D i)) (hDA : ∀ i, D i ⊆ 𝒜.carrier) :
    let H := rvHull O
      (fromSorted (IntegrationTCVF.Section4.MuVFObject.formGraphObject 𝒜).carrier)
    let T : Pt[0, 𝒜.rvArity + 1] → Pt[0, 𝒜.rvArity + 1] := id
    SpecialChain O (Fin 0) H T ∧
    DefinableSpecialChainOfLength O hO.out P S 0 0 H T ∧
    PrepUnimodularOn (L := L) (P := P) S univ T ∧
    ∀ i, ∃ (U : MuRVObject M₀ S 0)
      (Φ : (IntegrationTCVF.Section3.MuVFObject.restrict 𝒜 (D i) (hD i) (hDA i)).Hom
        (IntegrationTCVF.Section4.MuRVObject.lift U))
      (g : (Fin 0 → RV0 O) × (Fin (𝒜.rvArity + 1) → RV0 O) → (Fin U.arity → RV0 O)),
      ∀ x (hx : x ∈ Φ.toEssential.domain),
        (Φ.toEssential.equiv ⟨x, hx⟩).val .vf =
          (T (formGraph (IntegrationTCVF.Section4.MuVFObject.formExt 𝒜) (x .vf, x .rv))).1 ∧
        (Φ.toEssential.equiv ⟨x, hx⟩).val .rv =
          g (preparationLabel
            (T (formGraph (IntegrationTCVF.Section4.MuVFObject.formExt 𝒜) (x .vf, x .rv)))) := by
  obtain ⟨τ, _, T, _, _, _, hpieces⟩ :=
    IntegrationTCVF.Section4.MuVFObject.exists_lift_pieces_hull hF Idim Pin 𝒜 D hD hDA
  refine ⟨.id _, .id _, IntegrationTCVF.Section4.prepUnimodularOn_id
    Idim.toVFDimensionInputs Idim.reg, fun i => ?_⟩
  obtain ⟨U, Φ, g, hΦ⟩ := hpieces i
  refine ⟨U, Φ, fun q => g (preparationLabel (T (Fin.elim0, q.2))), fun x hx => ?_⟩
  refine ⟨Subsingleton.elim _ _, ?_⟩
  let q := formGraph (IntegrationTCVF.Section4.MuVFObject.formExt 𝒜) (x .vf, x .rv)
  have hq : (Fin.elim0, q.2) = q := Prod.ext (Subsingleton.elim _ _) rfl
  exact (hΦ x hx).2.trans (congrArg (fun z => g (preparationLabel (T z))) hq.symm)

end PseudoPreparation

end IntegrationTCVF.Section4
