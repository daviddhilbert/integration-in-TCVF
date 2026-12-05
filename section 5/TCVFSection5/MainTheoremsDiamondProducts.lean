module

public import TCVFSection5.ContractionComparison
import Section5.DefinablePullbackLabels
import TCVFSection3.DegreeZeroCategories
import all TCVFSection4.FormGraph
import all TCVFSection4.DiamondCategories
import all TCVFSection4.DiamondComposition
import all TCVFSection4.GammaDiamond
import all TCVFSection4.DiamondPreparation
import all TCVFSection4.RelativelyUnaryChains
import all TCVFSection3.VFSemirings

/-!
# Products in the proper VF categories

Cartesian products define the graded presentations of the proper RV- and Γ-form
categories and preserve their diamond isomorphisms and scissors relations.
-/

public section
noncomputable section

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder Set

universe u

section Lifting

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

attribute [local instance] Preorder.topology

local notation "V◇" => muVFDiamondLevels O L P S
local notation "ΓV◇" => muGammaVFDiamondLevels O L P S
local notation "μRV" => muRV M₀ S
local notation "μRVdb" => muRVdb M₀ S

variable (S) in
/-- The graded proper RV-form presentation with Cartesian multiplication. -/
@[expose] def muVFDiamond : GradedScissors :=
  { V◇ with IsProduct := fun U V W => U.1.prod V.1 = W.1 }

variable (S) in
/-- The graded proper Γ-form presentation. Its levels and scissors relations are
Section 4's. Multiplication is induced by the product of the underlying VF objects. -/
@[expose] def muGammaVFDiamond : GradedScissors :=
  { ΓV◇ with IsProduct := fun U V W => U.1.prod V.1 = W.1 }

/-- Forget the RV-valued form of a proper VF object. -/
@[expose] def diamondToGammaObj {F : OrderedFieldTerms L}
    (cov : CovarianceInputs (L := L) O P F) {k : ℕ} (A : V◇.Obj k) : ΓV◇.Obj k :=
  ⟨MuVFObject.toGamma A.1, MuVFObject.IsProperInvariantObject.toGamma cov A.2⟩

/-! ### Products of proper objects and diamond steps -/

section DiamondProducts

variable {k l r s : ℕ} {F : OrderedFieldTerms L}

local notation "Pt[" k ", " r "]" => (Fin k → K) × (Fin r → RV0 O)

private def productLeft (x : Pt[k + l, r + s]) : Pt[k, r] :=
  (x.1 ∘ Fin.castAdd l, x.2 ∘ Fin.castAdd s)

private def productRight (x : Pt[k + l, r + s]) : Pt[l, s] :=
  (x.1 ∘ Fin.natAdd k, x.2 ∘ Fin.natAdd r)

private def productJoin (x : Pt[k, r]) (y : Pt[l, s]) : Pt[k + l, r + s] :=
  (combine x.1 y.1, combine x.2 y.2)

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
@[simp] private theorem productLeft_join (x : Pt[k, r]) (y : Pt[l, s]) :
    productLeft (productJoin x y) = x :=
  Prod.ext (combine_comp_castAdd _ _) (combine_comp_castAdd _ _)

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
@[simp] private theorem productRight_join (x : Pt[k, r]) (y : Pt[l, s]) :
    productRight (productJoin x y) = y :=
  Prod.ext (combine_comp_natAdd _ _) (combine_comp_natAdd _ _)

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem productJoin_eta (x : Pt[k + l, r + s]) :
    productJoin (productLeft x) (productRight x) = x :=
  Prod.ext (combine_eta _) (combine_eta _)

private def pointProduct (A : Set Pt[k, r]) (B : Set Pt[l, s]) : Set Pt[k + l, r + s] :=
  {x | productLeft x ∈ A ∧ productRight x ∈ B}

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem productLeft_mixedPoint (x : Pt[k + l, r + s]) :
    mixedPoint (productLeft x).1 (productLeft x).2 = mixedLeft (mixedPoint x.1 x.2) := by
  funext σ i
  cases σ <;> rfl

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem productRight_mixedPoint (x : Pt[k + l, r + s]) :
    mixedPoint (productRight x).1 (productRight x).2 = mixedRight (mixedPoint x.1 x.2) := by
  funext σ i
  cases σ <;> rfl

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem fromSorted_mixedProd (A : MixedSet O k r) (B : MixedSet O l s) :
    fromSorted (mixedProd A B) = pointProduct (fromSorted A) (fromSorted B) := by
  ext x
  change _ ∧ _ ↔ mixedPoint (productLeft x).1 (productLeft x).2 ∈ A ∧
    mixedPoint (productRight x).1 (productRight x).2 ∈ B
  rw [productLeft_mixedPoint, productRight_mixedPoint]

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem pointProduct_bounded {A : Set Pt[k, r]} {B : Set Pt[l, s]}
    (hA : IsBoundedVF O (Prod.fst '' A)) (hB : IsBoundedVF O (Prod.fst '' B)) :
    IsBoundedVF O (Prod.fst '' pointProduct A B) := by
  obtain ⟨α, hα, ha⟩ := (isBoundedVF_iff _).mp hA
  obtain ⟨β, _, hb⟩ := (isBoundedVF_iff _).mp hB
  refine (isBoundedVF_iff _).mpr ⟨max α β, ((zero_lt_iff.mpr hα).trans_le
    (le_max_left _ _)).ne', ?_⟩
  rintro _ ⟨x, hx, rfl⟩ i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · exact (ha _ ⟨productLeft x, hx.1, rfl⟩ j).trans (le_max_left _ _)
  · exact (hb _ ⟨productRight x, hx.2, rfl⟩ j).trans (le_max_right _ _)

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem pointProduct_doublyBounded {A : Set Pt[k, r]} {B : Set Pt[l, s]}
    (hA : IsDoublyBoundedRV O (Prod.snd '' A)) (hB : IsDoublyBoundedRV O (Prod.snd '' B)) :
    IsDoublyBoundedRV O (Prod.snd '' pointProduct A B) := by
  obtain ⟨α, hα, ha⟩ := (isDoublyBoundedRV_iff _).mp hA
  obtain ⟨β, hβ, hb⟩ := (isDoublyBoundedRV_iff _).mp hB
  have hmin : 0 < min α β := lt_min (zero_lt_iff.mpr hα) (zero_lt_iff.mpr hβ)
  refine (isDoublyBoundedRV_iff _).mpr ⟨min α β, hmin.ne', ?_⟩
  rintro _ ⟨x, hx, rfl⟩ i
  have bound {d a : O.ValueGroup} (h : min α β ≤ d) (ha : d ≤ a ∧ a ≤ d⁻¹) :
      min α β ≤ a ∧ a ≤ (min α β)⁻¹ := ⟨h.trans ha.1, ha.2.trans (inv_anti₀ hmin h)⟩
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · exact bound (min_le_left _ _) (ha _ ⟨productLeft x, hx.1, rfl⟩ j)
  · exact bound (min_le_right _ _) (hb _ ⟨productRight x, hx.2, rfl⟩ j)

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem productLeft_in_polydisc {x : Pt[k + l, r + s]} {a : Fin (k + l) → K}
    {α β : O.ValueGroup} (ha : a ∈ IntegrationTCVF.Section2.openPolydisc O x.1 (min α β)) :
    a ∘ Fin.castAdd l ∈ IntegrationTCVF.Section2.openPolydisc O (productLeft x).1 α :=
  fun i => (ha (Fin.castAdd l i)).trans_le (min_le_left _ _)

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem productRight_in_polydisc {x : Pt[k + l, r + s]} {a : Fin (k + l) → K}
    {α β : O.ValueGroup} (ha : a ∈ IntegrationTCVF.Section2.openPolydisc O x.1 (min α β)) :
    a ∘ Fin.natAdd k ∈ IntegrationTCVF.Section2.openPolydisc O (productRight x).1 β :=
  fun i => (ha (Fin.natAdd k i)).trans_le (min_le_right _ _)

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem pointProduct_invariant {A : Set Pt[k, r]} {B : Set Pt[l, s]}
    (hA : IsProperInvariant O A) (hB : IsProperInvariant O B) :
    IsProperInvariant O (pointProduct A B) := by
  obtain ⟨α, hα, hAi⟩ := hA.radius
  obtain ⟨β, hβ, hBi⟩ := hB.radius
  refine ⟨pointProduct_bounded hA.bounded hB.bounded,
    pointProduct_doublyBounded hA.doublyBounded hB.doublyBounded,
    min α β, (lt_min (zero_lt_iff.mpr hα) (zero_lt_iff.mpr hβ)).ne', fun t =>
      (isInvariant_const_iff (lt_min (zero_lt_iff.mpr hα) (zero_lt_iff.mpr hβ)).ne').mpr ?_⟩
  intro a ha b hb
  exact ⟨(isInvariant_const_iff hα).mp (hAi _) _ ha.1 (productLeft_in_polydisc (x := (a,t)) hb),
    (isInvariant_const_iff hβ).mp (hBi _) _ ha.2 (productRight_in_polydisc (x := (a,t)) hb)⟩

private theorem rvForm_product {A : MuVFObject M₀ S k} {B : MuVFObject M₀ S l}
    {x : Pt[k + l, A.rvArity + B.rvArity]} (hx : x ∈ fromSorted (A.prod B).carrier) :
    MuVFObject.formExt (A.prod B) x =
      MuVFObject.formExt A (productLeft x) * MuVFObject.formExt B (productRight x) := by
  have h : x ∈ pointProduct (fromSorted A.carrier) (fromSorted B.carrier) :=
    fromSorted_mixedProd A.carrier B.carrier ▸ hx
  refine (MuVFObject.formExt_of_mem (A.prod B) (v := x.1) (t := x.2) hx).trans ?_
  exact congrArg₂ (· * ·)
    ((congrArg A.form (Subtype.ext (productLeft_mixedPoint x).symm)).trans
      (MuVFObject.formExt_of_mem A (v := (productLeft x).1) (t := (productLeft x).2) h.1).symm)
    ((congrArg B.form (Subtype.ext (productRight_mixedPoint x).symm)).trans
      (MuVFObject.formExt_of_mem B (v := (productRight x).1) (t := (productRight x).2) h.2).symm)

private theorem gammaForm_product {A : MuGammaVFObject M₀ S k} {B : MuGammaVFObject M₀ S l}
    {x : Pt[k + l, A.rvArity + B.rvArity]} (hx : x ∈ fromSorted (A.prod B).carrier) :
    MuGammaVFObject.formExt (A.prod B) x =
      MuGammaVFObject.formExt A (productLeft x) * MuGammaVFObject.formExt B (productRight x) := by
  have h : x ∈ pointProduct (fromSorted A.carrier) (fromSorted B.carrier) :=
    fromSorted_mixedProd A.carrier B.carrier ▸ hx
  have ext_of_mem {m : ℕ} (U : MuGammaVFObject M₀ S m) {p : Pt[m, U.rvArity]}
      (hp : p ∈ fromSorted U.carrier) :
      MuGammaVFObject.formExt U p = (U.form ⟨mixedPoint p.1 p.2, hp⟩ : WithZero _) :=
    dite_eq_left hp
  refine (ext_of_mem (A.prod B) (p := x) hx).trans ?_
  have hA := ext_of_mem A (p := productLeft x) h.1
  have hB := ext_of_mem B (p := productRight x) h.2
  refine (WithZero.coe_mul _ _).trans (congrArg₂ (· * ·) ?_ ?_)
  · exact (congrArg (fun y => (A.form y : WithZero (SignedValueGroup O)))
      (Subtype.ext (productLeft_mixedPoint x).symm)).trans hA.symm
  · exact (congrArg (fun y => (B.form y : WithZero (SignedValueGroup O)))
      (Subtype.ext (productRight_mixedPoint x).symm)).trans hB.symm

private theorem diamondForm_const (cov : CovarianceInputs (L := L) O P F)
    {A : MuVFObject M₀ S k} (hA : MuVFObject.IsProperInvariantObject A) :
    ∃ α : O.ValueGroup, α ≠ 0 ∧ ∀ x ∈ fromSorted A.carrier,
      ∀ a ∈ IntegrationTCVF.Section2.openPolydisc O x.1 α,
        MuVFObject.formExt A (a, x.2) = MuVFObject.formExt A x := by
  obtain ⟨α, hα, hαf⟩ := hA.2.exists_uniform cov
  refine ⟨α, hα, fun x hx a ha => ?_⟩
  let w := formValue (MuVFObject.formExt A)
  have hm : x.1 ∈ fiberDom (fromSorted A.carrier) w x.2 (w x).2 := ⟨hx, rfl⟩
  obtain ⟨_, _, _, hinv, _⟩ := hαf x.2 (w x).2 ⟨x.1, hm⟩
  exact congrFun ((isInvariant_const_iff hα).mp hinv _ hm ha).2 0

private theorem properRVProduct (cov : CovarianceInputs (L := L) O P F)
    {A : MuVFObject M₀ S k} {B : MuVFObject M₀ S l}
    (hA : MuVFObject.IsProperInvariantObject A) (hB : MuVFObject.IsProperInvariantObject B) :
    MuVFObject.IsProperInvariantObject (A.prod B) := by
  refine isProperInvariantObject_of_const cov _
    ((fromSorted_mixedProd A.carrier B.carrier).symm ▸ pointProduct_invariant hA.1 hB.1) ?_
  obtain ⟨α, hα, ha⟩ := diamondForm_const cov hA
  obtain ⟨β, hβ, hb⟩ := diamondForm_const cov hB
  refine ⟨min α β, (lt_min (zero_lt_iff.mpr hα) (zero_lt_iff.mpr hβ)).ne', fun x hx a hd hay => ?_⟩
  rw [rvForm_product hay, rvForm_product hx]
  have h : x ∈ pointProduct (fromSorted A.carrier) (fromSorted B.carrier) :=
    fromSorted_mixedProd A.carrier B.carrier ▸ hx
  exact congrArg₂ (· * ·)
    (ha _ h.1 _ (productLeft_in_polydisc (x := x) hd))
    (hb _ h.2 _ (productRight_in_polydisc (x := x) hd))

private theorem properGammaProduct {A : MuGammaVFObject M₀ S k} {B : MuGammaVFObject M₀ S l}
    (hA : MuGammaVFObject.IsProperInvariantObject A)
    (hB : MuGammaVFObject.IsProperInvariantObject B) :
    MuGammaVFObject.IsProperInvariantObject (A.prod B) := by
  refine ⟨(fromSorted_mixedProd A.carrier B.carrier).symm ▸
    pointProduct_invariant hA.1 hB.1, ?_, ?_⟩
  · obtain ⟨α, hα, ha⟩ := hA.2.1
    obtain ⟨β, hβ, hb⟩ := hB.2.1
    refine ⟨min α β, (lt_min (zero_lt_iff.mpr hα) (zero_lt_iff.mpr hβ)).ne', fun x hx a hd hay => ?_⟩
    rw [gammaForm_product hay, gammaForm_product hx]
    have h₁ : x ∈ pointProduct (fromSorted A.carrier) (fromSorted B.carrier) :=
      fromSorted_mixedProd A.carrier B.carrier ▸ hx
    have h₂ : (a, x.2) ∈ pointProduct (fromSorted A.carrier) (fromSorted B.carrier) :=
      fromSorted_mixedProd A.carrier B.carrier ▸ hay
    exact congrArg₂ (· * ·) (ha _ h₁.1 _ (productLeft_in_polydisc (x := x) hd) h₂.1)
      (hb _ h₁.2 _ (productRight_in_polydisc (x := x) hd) h₂.2)
  · obtain ⟨α, ha⟩ := hA.2.2
    obtain ⟨β, hb⟩ := hB.2.2
    refine ⟨α + β, fun x => ?_⟩
    exact (abs_add_le _ _).trans (add_le_add (ha ⟨mixedLeft x.val, x.2.1⟩)
      (hb ⟨mixedRight x.val, x.2.2⟩))

section ProductMap

include O

variable {r' s' : ℕ}
  {A : Set ((Fin k → K) × (Fin r → RV0 O))} {B : Set ((Fin l → K) × (Fin s → RV0 O))}
  {A' : Set ((Fin k → K) × (Fin r' → RV0 O))} {B' : Set ((Fin l → K) × (Fin s' → RV0 O))}
  {f : ((Fin k → K) × (Fin r → RV0 O)) → (Fin k → K) × (Fin r' → RV0 O)}
  {g : ((Fin l → K) × (Fin s → RV0 O)) → (Fin l → K) × (Fin s' → RV0 O)}

private def pointProductMap (f : Pt[k, r] → Pt[k, r']) (g : Pt[l, s] → Pt[l, s'])
    (x : Pt[k + l, r + s]) : Pt[k + l, r' + s'] :=
  productJoin (f (productLeft x)) (g (productRight x))

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem pointProductMap_injOn (hf : InjOn f A) (hg : InjOn g B) :
    InjOn (pointProductMap f g) (pointProduct A B) := by
  intro x hx y hy he
  have hl : productLeft x = productLeft y :=
    hf hx.1 hy.1 (by
      have h := congrArg (fun z : Pt[k + l, r' + s'] =>
        (productLeft z : Pt[k, r'])) he
      simpa only [pointProductMap, productLeft_join] using h)
  have hr : productRight x = productRight y :=
    hg hx.2 hy.2 (by
      have h := congrArg (fun z : Pt[k + l, r' + s'] =>
        (productRight z : Pt[l, s'])) he
      simpa only [pointProductMap, productRight_join] using h)
  rw [← productJoin_eta x, ← productJoin_eta y, hl, hr]

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem pointProductMap_image (hf : f '' A = A') (hg : g '' B = B') :
    pointProductMap f g '' pointProduct A B = pointProduct A' B' := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨by simpa [pointProductMap] using hf.subset (mem_image_of_mem f hy.1),
      by simpa [pointProductMap] using hg.subset (mem_image_of_mem g hy.2)⟩
  · intro hx
    obtain ⟨a, ha, hea⟩ := hf.symm.subset hx.1
    obtain ⟨b, hb, heb⟩ := hg.symm.subset hx.2
    exact ⟨productJoin a b, ⟨by simpa, by simpa⟩, by
      simp [pointProductMap, hea, heb, productJoin_eta]⟩

private theorem pointProductMap_graph
    (hf : MixedPred (O := O) (J := L) (P := P) S (GraphOn A f))
    (hg : MixedPred (O := O) (J := L) (P := P) S (GraphOn B g)) :
    MixedPred (O := O) (J := L) (P := P) S (GraphOn (pointProduct A B) (pointProductMap f g)) := by
  refine ((hf.comap (Sum.map (Fin.castAdd l) (Fin.castAdd l))
    (Sum.map (Fin.castAdd s) (Fin.castAdd s'))).and
    (hg.comap (Sum.map (Fin.natAdd k) (Fin.natAdd k))
      (Sum.map (Fin.natAdd r) (Fin.natAdd r')))).congr fun v t => ?_
  let x : Pt[k + l, r + s] := (v ∘ Sum.inl, t ∘ Sum.inl)
  let y : Pt[k + l, r' + s'] := (v ∘ Sum.inr, t ∘ Sum.inr)
  change (productLeft x ∈ A ∧ f (productLeft x) = productLeft y) ∧
    (productRight x ∈ B ∧ g (productRight x) = productRight y) ↔
      x ∈ pointProduct A B ∧ pointProductMap f g x = y
  constructor
  · rintro ⟨⟨ha, hfa⟩, ⟨hb, hgb⟩⟩
    exact ⟨⟨ha, hb⟩, by rw [pointProductMap, hfa, hgb, productJoin_eta]⟩
  · rintro ⟨h, he⟩
    rw [← he]
    exact ⟨⟨h.1, by simp [pointProductMap]⟩, ⟨h.2, by simp [pointProductMap]⟩⟩

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem pointProductMap_fiberDom (t : Fin (r + s) → RV0 O) (u : Fin (r' + s') → RV0 O) :
    fiberDom (pointProduct A B) (pointProductMap f g) t u =
      (fun a => a ∘ Fin.castAdd l) ⁻¹' fiberDom A f (t ∘ Fin.castAdd s) (u ∘ Fin.castAdd s') ∩
      (fun a => a ∘ Fin.natAdd k) ⁻¹' fiberDom B g (t ∘ Fin.natAdd r) (u ∘ Fin.natAdd r') := by
  ext a
  let p := f (productLeft (a, t))
  let q := g (productRight (a, t))
  change ((a, t) ∈ pointProduct A B ∧ combine p.2 q.2 = u) ↔
    (productLeft (a, t) ∈ A ∧ p.2 = u ∘ Fin.castAdd s') ∧
    (productRight (a, t) ∈ B ∧ q.2 = u ∘ Fin.natAdd r')
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨⟨h.1, (combine_comp_castAdd _ _).symm⟩, ⟨h.2, (combine_comp_natAdd _ _).symm⟩⟩
  · rintro ⟨⟨ha, hp⟩, ⟨hb, hq⟩⟩
    exact ⟨⟨ha, hb⟩, by rw [hp, hq, combine_eta]⟩

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem pointProductMap_fiberRan (t : Fin (r + s) → RV0 O) (u : Fin (r' + s') → RV0 O) :
    fiberRan (pointProduct A B) (pointProductMap f g) t u =
      (fun a => a ∘ Fin.castAdd l) ⁻¹' fiberRan A f (t ∘ Fin.castAdd s) (u ∘ Fin.castAdd s') ∩
      (fun a => a ∘ Fin.natAdd k) ⁻¹' fiberRan B g (t ∘ Fin.natAdd r) (u ∘ Fin.natAdd r') := by
  ext b
  unfold fiberRan
  rw [pointProductMap_fiberDom]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a ∘ Fin.castAdd l, ha.1, (combine_comp_castAdd _ _).symm⟩,
      ⟨a ∘ Fin.natAdd k, ha.2, (combine_comp_natAdd _ _).symm⟩⟩
  · rintro ⟨⟨a₁, ha₁, h₁⟩, ⟨a₂, ha₂, h₂⟩⟩
    refine ⟨combine a₁ a₂, ⟨?_, ?_⟩, ?_⟩
    · simpa only [mem_preimage, combine_comp_castAdd] using ha₁
    · simpa only [mem_preimage, combine_comp_natAdd] using ha₂
    · change combine (fiberMap f (t ∘ Fin.castAdd s) (combine a₁ a₂ ∘ Fin.castAdd l))
        (fiberMap g (t ∘ Fin.natAdd r) (combine a₁ a₂ ∘ Fin.natAdd k)) = b
      rw [combine_comp_castAdd, combine_comp_natAdd, h₁, h₂, combine_eta]

omit [IsStrictOrderedRing K] hO in
private theorem pointProductMap_cont
    (hf : ∀ (t : Fin r → RV0 O) (u : Fin r' → RV0 O),
      ContinuousOn (fiberMap f t) (fiberDom A f t u))
    (hg : ∀ (t : Fin s → RV0 O) (u : Fin s' → RV0 O),
      ContinuousOn (fiberMap g t) (fiberDom B g t u))
    (t : Fin (r + s) → RV0 O) (u : Fin (r' + s') → RV0 O) :
    ContinuousOn (fiberMap (pointProductMap f g) t) (fiberDom (pointProduct A B)
      (pointProductMap f g) t u) := by
  rw [pointProductMap_fiberDom]
  apply continuousOn_pi.mpr
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine ((continuous_apply j).continuousOn.comp
      ((hf (t ∘ Fin.castAdd s) (u ∘ Fin.castAdd s')).comp
        (continuous_pi fun j => continuous_apply (Fin.castAdd l j)).continuousOn
        (fun _ h => h.1)) (mapsTo_univ _ _)).congr (fun _ _ => ?_)
    exact combine_castAdd _ _ _
  · refine ((continuous_apply j).continuousOn.comp
      ((hg (t ∘ Fin.natAdd r) (u ∘ Fin.natAdd r')).comp
        (continuous_pi fun j => continuous_apply (Fin.natAdd k j)).continuousOn
        (fun _ h => h.2)) (mapsTo_univ _ _)).congr (fun _ _ => ?_)
    exact combine_natAdd _ _ _

private theorem covariant_endpoints (cov : CovarianceInputs (L := L) O P F)
    (hf : IsProperCovariant (L := L) O P A f) :
    IsProperInvariant O A ∧ IsProperInvariant O (f '' A) := by
  obtain ⟨γ, hγ, hu⟩ := hf.exists_uniform cov
  refine ⟨⟨hf.bounded_dom, hf.doublyBounded_dom, γ, hγ, fun t => ?_⟩,
    ⟨hf.bounded_ran, hf.doublyBounded_ran, γ, hγ, fun t => ?_⟩⟩
  · refine (isInvariant_const_iff hγ).mpr fun a ha b hb => ?_
    let u := (f (a, t)).2
    have h : a ∈ fiberDom A f t u := ⟨ha, rfl⟩
    obtain ⟨_, _, _, hD, _⟩ := hu t u ⟨a, h⟩
    have h' : b ∈ fiberDom A f t u := (isInvariant_const_iff hγ).mp hD a h hb
    exact h'.1
  · refine (isInvariant_const_iff hγ).mpr fun a ha b hb => ?_
    obtain ⟨x, hx, h⟩ := ha
    have h₀ : x.1 ∈ fiberDom A f x.2 t :=
      ⟨by simpa only [Prod.eta] using hx, congrArg Prod.snd h⟩
    have ha' : a ∈ fiberRan A f x.2 t := ⟨x.1, h₀, congrArg Prod.fst h⟩
    obtain ⟨_, _, _, _, hR⟩ := hu x.2 t ⟨x.1, h₀⟩
    obtain ⟨y, hy, he⟩ := (isInvariant_const_iff hγ).mp hR a ha' hb
    exact ⟨(y, x.2), hy.1, Prod.ext he hy.2⟩

private theorem pointProductMap_covariant (cov : CovarianceInputs (L := L) O P F)
    (hf : IsProperCovariant (L := L) O P A f) (hg : IsProperCovariant (L := L) O P B g)
    (hgraph : MixedPred (O := O) (J := L) (P := P) S
      (GraphOn (pointProduct A B) (pointProductMap f g)))
    (hcont : ∀ t u, ContinuousOn (fiberMap (pointProductMap f g) t)
      (fiberDom (pointProduct A B) (pointProductMap f g) t u)) :
    IsProperCovariant (L := L) O P (pointProduct A B) (pointProductMap f g) := by
  have hC := pointProduct_invariant (covariant_endpoints cov hf).1 (covariant_endpoints cov hg).1
  have hI := pointProduct_invariant (covariant_endpoints cov hf).2 (covariant_endpoints cov hg).2
  have himage := pointProductMap_image (f := f) (g := g) (A := A) (B := B) rfl rfl
  obtain ⟨m, hm, _, hmdef⟩ := gammaDiamond_total_map cov.section2.terms hgraph
  apply diamond_covariant_of_eqOn hm
  refine isProperCovariant_of_continuous cov (MixedPred.toTop (mixedPred_graph_domain hgraph))
    hmdef hC hI (hm.image_eq.trans himage) ?_ ?_ ?_
  · intro t u
    obtain ⟨hd, he, _⟩ := diamond_fiber_eqOn hm t u
    exact hd ▸ (hcont t u).congr he
  · intro t u
    rw [(diamond_fiber_eqOn hm t u).1, pointProductMap_fiberDom]
    exact ((diamond_fibers_clopen cov hf _ _).1.isOpen.preimage
      (continuous_pi fun j => continuous_apply (Fin.castAdd l j))).inter
      ((diamond_fibers_clopen cov hg _ _).1.isOpen.preimage
        (continuous_pi fun j => continuous_apply (Fin.natAdd k j)))
  · intro t u
    rw [(diamond_fiber_eqOn hm t u).2.2, pointProductMap_fiberRan]
    exact ((diamond_fibers_clopen cov hf _ _).2.preimage
      (continuous_pi fun j => continuous_apply (Fin.castAdd l j))).inter
      ((diamond_fibers_clopen cov hg _ _).2.preimage
        (continuous_pi fun j => continuous_apply (Fin.natAdd k j)))

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem pointProductMap_unaryLeft (hf : IsUnaryStepOn A f) (hg : FieldFixedOn B g) :
    IsUnaryStepOn (pointProduct A B) (pointProductMap f g) := by
  rcases hf with ⟨i, hi⟩ | hf
  · refine Or.inl ⟨Fin.castAdd l i, fun x hx j hj => ?_⟩
    revert hj
    refine Fin.addCases (fun j hj => ?_) (fun j _ => ?_) j
    · change combine (f (productLeft x)).1 (g (productRight x)).1 (Fin.castAdd l j) = _
      rw [combine_castAdd]
      exact hi _ hx.1 j (fun he => hj (congrArg (Fin.castAdd l) he))
    · change combine (f (productLeft x)).1 (g (productRight x)).1 (Fin.natAdd k j) = _
      rw [combine_natAdd, hg _ hx.2]
      rfl
  · refine Or.inr fun x hx => ?_
    change combine (f (productLeft x)).1 (g (productRight x)).1 = x.1
    rw [hf _ hx.1, hg _ hx.2]
    exact combine_eta _

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem pointProductMap_unaryRight (hf : FieldFixedOn A f) (hg : IsUnaryStepOn B g) :
    IsUnaryStepOn (pointProduct A B) (pointProductMap f g) := by
  rcases hg with ⟨i, hi⟩ | hg
  · refine Or.inl ⟨Fin.natAdd k i, fun x hx j hj => ?_⟩
    revert hj
    refine Fin.addCases (fun j _ => ?_) (fun j hj => ?_) j
    · change combine (f (productLeft x)).1 (g (productRight x)).1 (Fin.castAdd l j) = _
      rw [combine_castAdd, hf _ hx.1]
      rfl
    · change combine (f (productLeft x)).1 (g (productRight x)).1 (Fin.natAdd k j) = _
      rw [combine_natAdd]
      exact hi _ hx.2 j (fun he => hj (congrArg (Fin.natAdd k) he))
  · exact pointProductMap_unaryLeft (Or.inr hf) hg

end ProductMap

private theorem pointProductMap_jacobian (I : MuVFInputs S) {W : Type*} [CommGroupWithZero W]
    (χ : K → W) (hχ : ∀ a b, χ (a * b) = χ a * χ b)
    {r' s' : ℕ}
    {A : MixedSet O k r} {B : MixedSet O l s} {A' : MixedSet O k r'} {B' : MixedSet O l s'}
    (hA : SortedDefinableOver M₀ S.carrier A) (hB : SortedDefinableOver M₀ S.carrier B)
    (hA' : SortedDefinableOver M₀ S.carrier A') (hB' : SortedDefinableOver M₀ S.carrier B')
    {f : Pt[k, r] → Pt[k, r']} {g : Pt[l, s] → Pt[l, s']}
    (hfi : InjOn f (fromSorted A)) (hgi : InjOn g (fromSorted B))
    (hfA : f '' fromSorted A = fromSorted A') (hgB : g '' fromSorted B = fromSorted B')
    (hf : MixedPred (O := O) (J := L) (P := P) S (GraphOn (fromSorted A) f))
    (hg : MixedPred (O := O) (J := L) (P := P) S (GraphOn (fromSorted B) g))
    {ω : Pt[k, r] → W} {σ : Pt[k, r'] → W} {τ : Pt[l, s] → W} {η : Pt[l, s'] → W}
    {ωτ : Pt[k + l, r + s] → W} {ση : Pt[k + l, r' + s'] → W}
    (hωτ : ∀ x ∈ fromSorted (mixedProd A B), ωτ x = ω (productLeft x) * τ (productRight x))
    (hση : ∀ x ∈ fromSorted (mixedProd A' B'), ση x = σ (productLeft x) * η (productRight x))
    (hfj : DiamondJacobianOn (S := S) (A := A) (f := f) χ ω σ)
    (hgj : DiamondJacobianOn (S := S) (A := B) (f := g) χ τ η) :
    DiamondJacobianOn (S := S) (A := mixedProd A B) (f := pointProductMap f g) χ ωτ ση := by
  obtain ⟨N, hN, hNk, hl⟩ := diamond_regular_jacobian I χ hA hA' hfi hfA hf hfj
  obtain ⟨M, hM, hMl, hr⟩ := diamond_regular_jacobian I χ hB hB' hgi hgB hg hgj
  have h₁ := mixedProd_definable hN hB
  have h₂ := mixedProd_definable hA hM
  refine ⟨mixedProd N B ∪ mixedProd A M, h₁.union h₂,
    I.union h₁ h₂ (vfDimLT_mixedProd_left B hNk) (vfDimLT_mixedProd_right A hMl),
    fun x hx hsmall J hJ => ?_⟩
  obtain ⟨Jf, _, hDf, hfω⟩ := hl ⟨mixedLeft x, hx.1⟩
    (fun hn => hsmall (Or.inl ⟨hn, hx.2⟩))
  obtain ⟨Jg, _, hDg, hgτ⟩ := hr ⟨mixedRight x, hx.2⟩
    (fun hm => hsmall (Or.inr ⟨hx.1, hm⟩))
  let p : Pt[k + l, r + s] := (x .vf, x .rv)
  have hp : p ∈ fromSorted (mixedProd A B) := (mem_fromSorted_iff x).mp hx
  have hy : pointProductMap f g p ∈ fromSorted (mixedProd A' B') := by
    rw [fromSorted_mixedProd] at hp ⊢
    exact (pointProductMap_image hfA hgB).subset (mem_image_of_mem _ hp)
  have hJ' := hasVFJacobianAt_combine hDf hDg
  rw [combine_mixedLeft_mixedRight_vf] at hJ'
  have he : J = Jf * Jg := hasVFJacobianAt_unique hJ hJ'
  rw [hωτ _ hp, hση _ hy, he, hχ]
  simp only [pointProductMap, productLeft_join, productRight_join]
  change ω ((mixedLeft x) .vf, (mixedLeft x) .rv) *
    τ ((mixedRight x) .vf, (mixedRight x) .rv) = _
  rw [hfω, hgτ, mul_mul_mul_comm]
  rfl

private def rvDiamondProduct (cov : CovarianceInputs (L := L) O P F)
    (A : (muVFDiamond S).Obj k) (B : (muVFDiamond S).Obj l) :
    (muVFDiamond S).Obj (k + l) :=
  ⟨A.1.prod B.1, properRVProduct cov A.2 B.2⟩

private def gammaDiamondProduct (A : (muGammaVFDiamond S).Obj k) (B : (muGammaVFDiamond S).Obj l) :
    (muGammaVFDiamond S).Obj (k + l) :=
  ⟨A.1.prod B.1, properGammaProduct A.2 B.2⟩

/-- The product of two diamond steps is a diamond step whenever the product map is unary.
For compatibility with the scissors relations, this applies with the other factor fixed. -/
private def rvDiamondProductStep (cov : CovarianceInputs (L := L) O P F) (I : MuVFInputs S)
    {A A' : MuVFObject M₀ S k} {B B' : MuVFObject M₀ S l}
    (f : DiamondStep A A') (g : DiamondStep B B')
    (hu : IsUnaryStepOn (pointProduct (fromSorted A.carrier) (fromSorted B.carrier))
      (pointProductMap f.map g.map)) : DiamondStep (A.prod B) (A'.prod B') := by
  have hA := fromSorted_mixedProd A.carrier B.carrier
  have hB := fromSorted_mixedProd A'.carrier B'.carrier
  have hg := pointProductMap_graph f.graph g.graph
  have hc := pointProductMap_cont f.cont g.cont
  refine ⟨pointProductMap f.map g.map, hA.symm ▸ hu,
    hA.symm ▸ pointProductMap_injOn f.injOn g.injOn,
    hA.symm ▸ hB.symm ▸ pointProductMap_image f.image g.image,
    hA.symm ▸ hg, hA.symm ▸ hc, hA.symm ▸ pointProductMap_covariant cov f.covariant g.covariant hg hc,
    pointProductMap_jacobian I (rv O) (rv O).map_mul A.definable B.definable A'.definable B'.definable
      f.injOn g.injOn f.image g.image f.graph g.graph (fun _ => rvForm_product) (fun _ => rvForm_product)
      f.jacobian g.jacobian⟩

private def gammaDiamondProductStep (cov : CovarianceInputs (L := L) O P F) (I : MuVFInputs S)
    {A A' : MuGammaVFObject M₀ S k} {B B' : MuGammaVFObject M₀ S l}
    (f : GammaDiamondStep A A') (g : GammaDiamondStep B B')
    (hu : IsUnaryStepOn (pointProduct (fromSorted A.carrier) (fromSorted B.carrier))
      (pointProductMap f.map g.map)) : GammaDiamondStep (A.prod B) (A'.prod B') := by
  have hA := fromSorted_mixedProd A.carrier B.carrier
  have hB := fromSorted_mixedProd A'.carrier B'.carrier
  have hg := pointProductMap_graph f.graph g.graph
  have hc := pointProductMap_cont f.cont g.cont
  refine ⟨pointProductMap f.map g.map, hA.symm ▸ hu,
    hA.symm ▸ pointProductMap_injOn f.injOn g.injOn,
    hA.symm ▸ hB.symm ▸ pointProductMap_image f.image g.image,
    hA.symm ▸ hg, hA.symm ▸ hc, hA.symm ▸ pointProductMap_covariant cov f.covariant g.covariant hg hc,
    pointProductMap_jacobian I (signedValuation O hO.out) (signedValuation O hO.out).map_mul
      A.definable B.definable A'.definable B'.definable f.injOn g.injOn f.image g.image f.graph g.graph
      (fun _ => gammaForm_product) (fun _ => gammaForm_product) f.jacobian g.jacobian⟩

section TagProjection

variable {A : MixedSet O k r} {B : MixedSet O k s} (e : Fin s → Fin r)

private def retainTags (x : Pt[k, r]) : Pt[k, s] := (x.1, x.2 ∘ e)

private theorem retainTags_definable :
    MixedPred (O := O) (J := L) (P := P) S (GraphOn univ (retainTags (k := k) e)) := by
  have h₁ := MixedPred.iInter (fun i : Fin k =>
    MixedPred.eq_vf (S := S) (R := Fin r ⊕ Fin s) (Sum.inl i) (Sum.inr i))
  have h₂ := MixedPred.iInter (fun i : Fin s =>
    MixedPred.eq_rv (S := S) (I := Fin k ⊕ Fin k) (Sum.inl (e i)) (Sum.inr i))
  exact (h₁.and h₂).congr fun _ _ => by
    simp [GraphOn, retainTags, Prod.ext_iff, funext_iff, Function.comp_def]

private theorem retainTags_covariant (cov : CovarianceInputs (L := L) O P F)
    (hA : SortedDefinableOver M₀ S.carrier A)
    (hAi : IsProperInvariant O (fromSorted A)) (hBi : IsProperInvariant O (fromSorted B))
    (hi : InjOn (retainTags e) (fromSorted A))
    (himg : retainTags e '' fromSorted A = fromSorted B) :
    IsProperCovariant (L := L) O P (fromSorted A) (retainTags e) := by
  let : OrderTopology K := ⟨rfl⟩
  obtain ⟨c, hc₀, hc₁⟩ := cov.section2.nontrivial
  obtain ⟨γ, hγ, hInv⟩ := hAi.radius
  have ho u v : IsOpen (fiberDom (fromSorted A) (retainTags e) u v) := by
    by_cases he : u ∘ e = v
    · have hd : fiberDom (fromSorted A) (retainTags e) u v = vfFiber (fromSorted A) u :=
        Set.ext fun _ => and_iff_left he
      rw [hd]
      exact (hInv u).isOpen hO.out hc₀ hc₁ hγ
    · have hd : fiberDom (fromSorted A) (retainTags e) u v = ∅ :=
        eq_empty_of_forall_notMem fun _ ha => he ha.2
      rw [hd]
      exact isOpen_empty
  have hr u v : fiberRan (fromSorted A) (retainTags e) u v =
      fiberDom (fromSorted A) (retainTags e) u v := image_id _
  have hmap : MapDefinable (L := L) (P := P) (retainTags (k := k) e) :=
    (MixedPred.toTop (retainTags_definable (S := S) (k := k) e)).congr fun _ _ => by
      simp only [GraphOn, mem_univ, true_and]
  exact isProperCovariant_of_bijective cov (MixedPred.toTop (MixedPred.of_set hA)) hmap
    hAi hBi himg hi (fun _ _ => continuous_id.continuousOn) ho
    (fun u v => hr u v ▸ ho u v)

private theorem retainTags_graph (hA : SortedDefinableOver M₀ S.carrier A) :
    MixedPred (O := O) (J := L) (P := P) S (GraphOn (fromSorted A) (retainTags e)) :=
  (((MixedPred.of_set hA).comap Sum.inl Sum.inl).and
    (retainTags_definable (S := S) e)).congr fun _ _ => by
    simp only [GraphOn, mem_univ, true_and]
    rfl

private theorem retainTags_jacobian {W : Type*} [CommGroupWithZero W]
    (χ : K → W) (hχ : χ 1 = 1) (ω : Pt[k, r] → W) (σ : Pt[k, s] → W)
    (hform : ∀ x ∈ fromSorted A, ω x = σ (retainTags e x)) :
    DiamondJacobianOn (S := S) (A := A) (f := retainTags e) χ ω σ := by
  refine ⟨∅, sortedDefinableOver_empty, vfDimLT_empty k, fun x hx _ J hJ => ?_⟩
  rw [jacobian_eq_one_of_eqOn_id (U := univ) isOpen_univ (mem_univ (x .vf))
    (fun _ _ => rfl) hJ, hχ, mul_one]
  exact hform _ ((mem_fromSorted_iff x).mp hx)

private def retainTagsDiamondStep (cov : CovarianceInputs (L := L) O P F)
    {U V : MuVFObject M₀ S k} (e : Fin V.rvArity → Fin U.rvArity)
    (hU : IsProperInvariant O (fromSorted U.carrier))
    (hV : IsProperInvariant O (fromSorted V.carrier))
    (hi : InjOn (retainTags e) (fromSorted U.carrier))
    (himg : retainTags e '' fromSorted U.carrier = fromSorted V.carrier)
    (hform : ∀ x ∈ fromSorted U.carrier, MuVFObject.formExt U x =
      MuVFObject.formExt V (retainTags e x)) : DiamondStep U V :=
  ⟨retainTags e, Or.inr fun _ _ => rfl, hi, himg, retainTags_graph e U.definable,
    fun _ _ => continuous_id.continuousOn, retainTags_covariant e cov U.definable hU hV hi himg,
    retainTags_jacobian e (rv O) (map_one (rv O)) _ _ hform⟩

private def retainTagsGammaDiamondStep (cov : CovarianceInputs (L := L) O P F)
    {U V : MuGammaVFObject M₀ S k} (e : Fin V.rvArity → Fin U.rvArity)
    (hU : IsProperInvariant O (fromSorted U.carrier))
    (hV : IsProperInvariant O (fromSorted V.carrier))
    (hi : InjOn (retainTags e) (fromSorted U.carrier))
    (himg : retainTags e '' fromSorted U.carrier = fromSorted V.carrier)
    (hform : ∀ x ∈ fromSorted U.carrier, MuGammaVFObject.formExt U x =
      MuGammaVFObject.formExt V (retainTags e x)) : GammaDiamondStep U V :=
  ⟨retainTags e, Or.inr fun _ _ => rfl, hi, himg, retainTags_graph e U.definable,
    fun _ _ => continuous_id.continuousOn, retainTags_covariant e cov U.definable hU hV hi himg,
    retainTags_jacobian e (signedValuation O hO.out) (map_one (signedValuation O hO.out)) _ _ hform⟩

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem retainTags_bijOn_of_reindex (e : Fin s ≃ Fin r)
    (hmem : ∀ x, x ∈ A ↔ reindexPoint 1 e x ∈ B) :
    BijOn (retainTags e) (fromSorted A) (fromSorted B) := by
  have h (x : Pt[k, r]) : x ∈ fromSorted A ↔ retainTags e x ∈ fromSorted B := by
    have he : reindexPoint 1 e (mixedPoint x.1 x.2) =
        mixedPoint (retainTags e x).1 (retainTags e x).2 := by
      funext t i
      cases t <;> rfl
    exact (hmem _).trans (he ▸ Iff.rfl)
  refine ⟨fun x hx => (h x).mp hx, fun x _ y _ he => ?_, fun y hy => ?_⟩
  · refine Prod.ext (show (retainTags e x).1 = (retainTags e y).1 from congrArg Prod.fst he)
      (funext fun i => ?_)
    simpa [retainTags] using congrFun (congrArg Prod.snd he) (e.symm i)
  · have he : retainTags e (retainTags e.symm y) = y := by
      refine Prod.ext rfl (funext fun i => ?_)
      simp [retainTags]
    exact ⟨retainTags e.symm y, (h _).mpr (he.symm ▸ hy), he⟩

end TagProjection

private def gammaDiamondRefl (cov : CovarianceInputs (L := L) O P F)
    (U : MuGammaVFObject M₀ S k) (hU : MuGammaVFObject.IsProperInvariantObject U) :
    GammaDiamondStep U U :=
  retainTagsGammaDiamondStep cov id hU.1 hU.1 (injOn_id _) (image_id _) (fun _ _ => rfl)

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem relabelCast_forms {m r : ℕ} {W : Type*} (D : MixedSet O m r) (ω : D → W) :
    let transform (x : SortedAssignment (CanonicalSort O) (MixedVariables m (Fin r))) :=
      fun t => x t ∘ relabelVars (finCongr (rfl : m = m)) t
    ∃ _ : D = {x | transform x ∈ D},
      HEq ω (fun x : {x | transform x ∈ D} => ω ⟨transform x.val, x.property⟩) := by
  intro transform
  have he (x) : transform x = x := by
    funext t i
    cases t <;> rfl
  have hc : D = {x | transform x ∈ D} := by
    ext x
    change _ ↔ transform x ∈ D
    rw [he]
  refine ⟨hc, Function.hfunext (congrArg (fun D : Set _ => ↥D) hc) fun x y hxy => ?_⟩
  have hval := (Subtype.heq_iff_coe_eq (fun z => Iff.of_eq (congrArg (z ∈ ·) hc))).mp hxy
  exact heq_of_eq (congrArg ω (Subtype.ext (hval.trans (he y.val).symm)))

private theorem diamondCast_relabel {m n : ℕ} (h : m = n) (A : (muVFDiamond S).Obj m) :
    (GradedScissors.objCast (C := muVFDiamond S) h A).1 = A.1.relabel (finCongr h) := by
  subst n
  change A.1 = A.1.relabel _
  obtain ⟨hc, hω⟩ := relabelCast_forms A.1.carrier A.1.form
  exact (MuVFObject.mk.injEq ..).mpr ⟨rfl, heq_of_eq hc, hω⟩

private theorem gammaDiamondCast_relabel {m n : ℕ} (h : m = n)
    (A : (muGammaVFDiamond S).Obj m) :
    (GradedScissors.objCast (C := muGammaVFDiamond S) h A).1 = A.1.relabel (finCongr h) := by
  subst n
  change A.1 = A.1.relabel _
  obtain ⟨hc, hω⟩ := relabelCast_forms A.1.carrier A.1.form
  exact (MuGammaVFObject.mk.injEq ..).mpr ⟨rfl, heq_of_eq hc, hω⟩

private theorem rvDiamondReindex (cov : CovarianceInputs (L := L) O P F)
    (U V : (muVFDiamond S).Obj k) (e : Fin V.1.rvArity ≃ Fin U.1.rvArity)
    (hmem : ∀ x, x ∈ U.1.carrier ↔ reindexPoint 1 e x ∈ V.1.carrier)
    (hform : ∀ x : U.1.carrier, U.1.form x = V.1.form ⟨reindexPoint 1 e x.val,
      (hmem _).mp x.2⟩) : (muVFDiamond S).lpcls U = (muVFDiamond S).lpcls V := by
  have hb := retainTags_bijOn_of_reindex e hmem
  apply GradedScissors.lpcls_eq_of_iso (C := muVFDiamond S)
  refine ⟨retainTagsDiamondStep cov e U.2.1 V.2.1 hb.injOn hb.image_eq fun x hx => ?_⟩
  have h₁ : mixedPoint x.1 x.2 ∈ U.1.carrier := hx
  have h₂ : mixedPoint (retainTags e x).1 (retainTags e x).2 ∈ V.1.carrier := hb.mapsTo hx
  exact (MuVFObject.formExt_of_mem _ h₁).trans ((hform ⟨_, h₁⟩).trans
    ((congrArg V.1.form (Subtype.ext (by funext t i; cases t <;> rfl))).trans
      (MuVFObject.formExt_of_mem _ h₂).symm))

private theorem gammaDiamondReindex (cov : CovarianceInputs (L := L) O P F)
    (U V : (muGammaVFDiamond S).Obj k) (e : Fin V.1.rvArity ≃ Fin U.1.rvArity)
    (hmem : ∀ x, x ∈ U.1.carrier ↔ reindexPoint 1 e x ∈ V.1.carrier)
    (hform : ∀ x : U.1.carrier, U.1.form x = V.1.form ⟨reindexPoint 1 e x.val,
      (hmem _).mp x.2⟩) : (muGammaVFDiamond S).lpcls U = (muGammaVFDiamond S).lpcls V := by
  have hb := retainTags_bijOn_of_reindex e hmem
  apply GradedScissors.lpcls_eq_of_iso (C := muGammaVFDiamond S)
  refine ⟨retainTagsGammaDiamondStep cov e U.2.1 V.2.1 hb.injOn hb.image_eq fun x hx => ?_⟩
  have h₁ : mixedPoint x.1 x.2 ∈ U.1.carrier := hx
  have h₂ : mixedPoint (retainTags e x).1 (retainTags e x).2 ∈ V.1.carrier := hb.mapsTo hx
  exact (gammaFormExt_eq _ _ h₁).trans
    ((congrArg (fun w : SignedValueGroup O => (w : WithZero (SignedValueGroup O)))
      ((hform ⟨_, h₁⟩).trans
      (congrArg V.1.form (Subtype.ext (by funext t i; cases t <;> rfl))))).trans
      (gammaFormExt_eq _ _ h₂).symm)

private theorem rvDiamondAssoc (cov : CovarianceInputs (L := L) O P F) {m : ℕ}
    (U : MuVFObject M₀ S k) (V : MuVFObject M₀ S l) (W : MuVFObject M₀ S m)
    (hL : MuVFObject.IsProperInvariantObject ((U.prod V).prod W))
    (hR : MuVFObject.IsProperInvariantObject (U.prod (V.prod W))) :
    (muVFDiamond S).lpcls
      (GradedScissors.objCast (C := muVFDiamond S) (Nat.add_assoc k l m) ⟨_, hL⟩) =
    (muVFDiamond S).lpcls ⟨_, hR⟩ := by
  let L := GradedScissors.objCast (C := muVFDiamond S) (Nat.add_assoc k l m) ⟨_, hL⟩
  have hL' := diamondCast_relabel (Nat.add_assoc k l m) (⟨_, hL⟩ : (muVFDiamond S).Obj _)
  let L' : (muVFDiamond S).Obj (k + (l + m)) := ⟨_, hL' ▸ L.2⟩
  change (muVFDiamond S).lpcls L = _
  rw [show L = L' from Subtype.ext hL']
  refine rvDiamondReindex cov L' ⟨_, hR⟩ (finCongr (Nat.add_assoc _ _ _).symm) (fun x => ?_)
    (fun x => ?_)
  · obtain ⟨h₁, h₂, h₃⟩ := assoc_coords (O := O) x
    exact ⟨fun ⟨⟨hU, hV⟩, hW⟩ => ⟨h₁ ▸ hU, h₂ ▸ hV, h₃ ▸ hW⟩,
      fun ⟨hU, hV, hW⟩ => ⟨⟨h₁.symm ▸ hU, h₂.symm ▸ hV⟩, h₃.symm ▸ hW⟩⟩
  · obtain ⟨h₁, h₂, h₃⟩ := assoc_coords (O := O) x.val
    exact (congrArg₂ (· * ·)
      (congrArg₂ (· * ·) (congrArg U.form (Subtype.ext h₁)) (congrArg V.form (Subtype.ext h₂)))
      (congrArg W.form (Subtype.ext h₃))).trans (mul_assoc (G := RV0 O) _ _ _)

private theorem gammaDiamondAssoc (cov : CovarianceInputs (L := L) O P F) {m : ℕ}
    (U : MuGammaVFObject M₀ S k) (V : MuGammaVFObject M₀ S l) (W : MuGammaVFObject M₀ S m)
    (hL : MuGammaVFObject.IsProperInvariantObject ((U.prod V).prod W))
    (hR : MuGammaVFObject.IsProperInvariantObject (U.prod (V.prod W))) :
    (muGammaVFDiamond S).lpcls
      (GradedScissors.objCast (C := muGammaVFDiamond S) (Nat.add_assoc k l m) ⟨_, hL⟩) =
    (muGammaVFDiamond S).lpcls ⟨_, hR⟩ := by
  let L := GradedScissors.objCast (C := muGammaVFDiamond S) (Nat.add_assoc k l m) ⟨_, hL⟩
  have hL' := gammaDiamondCast_relabel (Nat.add_assoc k l m)
    (⟨_, hL⟩ : (muGammaVFDiamond S).Obj _)
  let L' : (muGammaVFDiamond S).Obj (k + (l + m)) := ⟨_, hL' ▸ L.2⟩
  change (muGammaVFDiamond S).lpcls L = _
  rw [show L = L' from Subtype.ext hL']
  refine gammaDiamondReindex cov L' ⟨_, hR⟩ (finCongr (Nat.add_assoc _ _ _).symm) (fun x => ?_)
    (fun x => ?_)
  · obtain ⟨h₁, h₂, h₃⟩ := assoc_coords (O := O) x
    exact ⟨fun ⟨⟨hU, hV⟩, hW⟩ => ⟨h₁ ▸ hU, h₂ ▸ hV, h₃ ▸ hW⟩,
      fun ⟨hU, hV, hW⟩ => ⟨⟨h₁.symm ▸ hU, h₂.symm ▸ hV⟩, h₃.symm ▸ hW⟩⟩
  · obtain ⟨h₁, h₂, h₃⟩ := assoc_coords (O := O) x.val
    exact (congrArg₂ (· * ·)
      (congrArg₂ (· * ·) (congrArg U.form (Subtype.ext h₁)) (congrArg V.form (Subtype.ext h₂)))
      (congrArg W.form (Subtype.ext h₃))).trans (mul_assoc _ _ _)

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem zeroDegreeInvariant (D : Set Pt[0, 0]) : IsProperInvariant O D := by
  refine ⟨(isBoundedVF_iff _).mpr ⟨1, one_ne_zero, fun _ _ j => j.elim0⟩,
    (isDoublyBoundedRV_iff _).mpr ⟨1, one_ne_zero, fun _ _ j => j.elim0⟩, 1, one_ne_zero, ?_⟩
  exact fun t => (isInvariant_const_iff one_ne_zero).mpr fun a ha b _ =>
    (Subsingleton.elim a b) ▸ ha

private theorem properRVOnePoint (cov : CovarianceInputs (L := L) O P F) :
    MuVFObject.IsProperInvariantObject (onePointVF (S := S)) :=
  isProperInvariantObject_of_const cov _ (zeroDegreeInvariant _)
    ⟨1, one_ne_zero, fun x _ b _ _ => congrArg (fun v => MuVFObject.formExt onePointVF (v, x.2))
      (Subsingleton.elim b x.1)⟩

private theorem properGammaOnePoint :
    MuGammaVFObject.IsProperInvariantObject (onePointGammaVF (S := S)) :=
  ⟨zeroDegreeInvariant _, ⟨1, one_ne_zero, fun x _ b _ _ =>
      congrArg (fun v => MuGammaVFObject.formExt onePointGammaVF (v, x.2))
        (Subsingleton.elim b x.1)⟩,
    ⟨0, fun x => by change |Additive.ofMul (signedLabel O hO.out 1).2| ≤ 0
                    rw [signedLabel_one]
                    exact abs_zero.le⟩⟩

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem singletonTagProjection_bijOn {D : MixedSet O 0 r} {x} (hx : D = {x}) :
    BijOn (retainTags (k := 0) Fin.elim0) (fromSorted D)
      (univ : Set Pt[0, 0]) := by
  refine ⟨mapsTo_univ _ _, fun p hp q hq _ => ?_, fun p _ => ?_⟩
  · have hp' : mixedPoint p.1 p.2 = x := mem_singleton_iff.mp (hx ▸ hp)
    have hq' : mixedPoint q.1 q.2 = x := mem_singleton_iff.mp (hx ▸ hq)
    exact Prod.ext (Subsingleton.elim _ _) (congrArg (fun a => a .rv) (hp'.trans hq'.symm))
  · exact ⟨(x .vf, x .rv), (mem_fromSorted_iff x).mp (hx ▸ mem_singleton x),
      Subsingleton.elim _ _⟩

private theorem rvUnitToOnePoint (cov : CovarianceInputs (L := L) O P F)
    (E : (muVFDiamond S).Obj 0) (hE : (muVFDiamond S).IsUnit E) :
    Nonempty (DiamondStep E.1 onePointVF) := by
  obtain ⟨x, hx, hw⟩ := hE
  have hj := singletonTagProjection_bijOn hx
  refine ⟨retainTagsDiamondStep cov Fin.elim0 E.2.1 (properRVOnePoint cov).1 hj.injOn
    hj.image_eq fun p hp => ?_⟩
  have hq : retainTags Fin.elim0 p ∈ fromSorted (onePointVF (S := S)).carrier := hj.mapsTo hp
  have hf : MuVFObject.formExt onePointVF (retainTags Fin.elim0 p) = 1 :=
    MuVFObject.formExt_of_mem (onePointVF (S := S)) hq
  exact ((MuVFObject.formExt_of_mem _ hp).trans (hw _)).trans hf.symm

private theorem gammaUnitToOnePoint (cov : CovarianceInputs (L := L) O P F)
    (E : (muGammaVFDiamond S).Obj 0) (hE : (muGammaVFDiamond S).IsUnit E) :
    Nonempty (GammaDiamondStep E.1 onePointGammaVF) := by
  obtain ⟨x, hx, hw⟩ := hE
  have hj := singletonTagProjection_bijOn hx
  refine ⟨retainTagsGammaDiamondStep cov Fin.elim0 E.2.1 properGammaOnePoint.1 hj.injOn
    hj.image_eq fun p hp => ?_⟩
  let q := retainTags Fin.elim0 p
  have hq : q ∈ fromSorted (onePointGammaVF (S := S)).carrier := hj.mapsTo hp
  have hf : MuGammaVFObject.formExt onePointGammaVF q = (signedLabel O hO.out 1 : WithZero _) :=
    gammaFormExt_eq (onePointGammaVF (S := S)) (mixedPoint q.1 q.2) hq
  exact (gammaFormExt_eq _ _ hp).trans ((congrArg
    (fun w : SignedValueGroup O => (w : WithZero (SignedValueGroup O)))
    ((hw _).trans signedLabel_one.symm)).trans hf.symm)

private theorem rvDiamondUnitLeft (cov : CovarianceInputs (L := L) O P F)
    (V : (muVFDiamond S).Obj l)
    (h : MuVFObject.IsProperInvariantObject (onePointVF.prod V.1)) :
    (muVFDiamond S).lpcls
      (GradedScissors.objCast (C := muVFDiamond S) (Nat.zero_add l) ⟨_, h⟩) =
    (muVFDiamond S).lpcls V := by
  let L := GradedScissors.objCast (C := muVFDiamond S) (Nat.zero_add l) ⟨_, h⟩
  have hL := diamondCast_relabel (Nat.zero_add l) (⟨_, h⟩ : (muVFDiamond S).Obj _)
  let L' : (muVFDiamond S).Obj l := ⟨_, hL ▸ L.2⟩
  change (muVFDiamond S).lpcls L = _
  rw [show L = L' from Subtype.ext hL]
  let τ : Fin V.1.rvArity ≃ Fin (0 + V.1.rvArity) := finCongr (Nat.zero_add _).symm
  have he (x : SortedAssignment (CanonicalSort O) (MixedVariables l (Fin (0 + V.1.rvArity)))) :
      mixedRight (fun s => x s ∘ relabelVars (finCongr (Nat.zero_add l)) s) =
        reindexPoint 1 τ x := by
    funext s i
    cases s <;> simp only [mixedRight, rightVars, reindexPoint, reindexVars, relabelVars,
      Function.comp_apply] <;> congr 1 <;> ext <;> simp [τ]
  refine rvDiamondReindex cov L' V τ (fun x => ?_) (fun x => ?_)
  · exact ⟨fun hx => he x ▸ hx.2, fun hx => ⟨mem_univ _, (he x).symm ▸ hx⟩⟩
  · exact (one_mul (M := RV0 O) _).trans (congrArg V.1.form (Subtype.ext (he x.val)))

private theorem gammaDiamondUnitLeft (cov : CovarianceInputs (L := L) O P F)
    (V : (muGammaVFDiamond S).Obj l)
    (h : MuGammaVFObject.IsProperInvariantObject (onePointGammaVF.prod V.1)) :
    (muGammaVFDiamond S).lpcls
      (GradedScissors.objCast (C := muGammaVFDiamond S) (Nat.zero_add l) ⟨_, h⟩) =
    (muGammaVFDiamond S).lpcls V := by
  let L := GradedScissors.objCast (C := muGammaVFDiamond S) (Nat.zero_add l) ⟨_, h⟩
  have hL := gammaDiamondCast_relabel (Nat.zero_add l) (⟨_, h⟩ : (muGammaVFDiamond S).Obj _)
  let L' : (muGammaVFDiamond S).Obj l := ⟨_, hL ▸ L.2⟩
  change (muGammaVFDiamond S).lpcls L = _
  rw [show L = L' from Subtype.ext hL]
  let τ : Fin V.1.rvArity ≃ Fin (0 + V.1.rvArity) := finCongr (Nat.zero_add _).symm
  have he (x : SortedAssignment (CanonicalSort O) (MixedVariables l (Fin (0 + V.1.rvArity)))) :
      mixedRight (fun s => x s ∘ relabelVars (finCongr (Nat.zero_add l)) s) =
        reindexPoint 1 τ x := by
    funext s i
    cases s <;> simp only [mixedRight, rightVars, reindexPoint, reindexVars, relabelVars,
      Function.comp_apply] <;> congr 1 <;> ext <;> simp [τ]
  refine gammaDiamondReindex cov L' V τ (fun x => ?_) (fun x => ?_)
  · exact ⟨fun hx => he x ▸ hx.2, fun hx => ⟨mem_univ _, (he x).symm ▸ hx⟩⟩
  · change signedLabel O hO.out 1 * _ = _
    rw [signedLabel_one, one_mul]
    exact congrArg V.1.form (Subtype.ext (he x.val))

private theorem rvDiamondUnitRight (cov : CovarianceInputs (L := L) O P F)
    (U : (muVFDiamond S).Obj k)
    (h : MuVFObject.IsProperInvariantObject (U.1.prod onePointVF)) :
    (muVFDiamond S).lpcls
      (GradedScissors.objCast (C := muVFDiamond S) (Nat.add_zero k) ⟨_, h⟩) =
    (muVFDiamond S).lpcls U := by
  let L := GradedScissors.objCast (C := muVFDiamond S) (Nat.add_zero k) ⟨_, h⟩
  have hL := diamondCast_relabel (Nat.add_zero k) (⟨_, h⟩ : (muVFDiamond S).Obj _)
  let L' : (muVFDiamond S).Obj k := ⟨_, hL ▸ L.2⟩
  change (muVFDiamond S).lpcls L = _
  rw [show L = L' from Subtype.ext hL]
  let τ : Fin U.1.rvArity ≃ Fin (U.1.rvArity + 0) := finCongr (Nat.add_zero _).symm
  have he (x : SortedAssignment (CanonicalSort O) (MixedVariables k (Fin (U.1.rvArity + 0)))) :
      mixedLeft (fun s => x s ∘ relabelVars (finCongr (Nat.add_zero k)) s) =
        reindexPoint 1 τ x := by
    funext s i
    cases s <;> rfl
  refine rvDiamondReindex cov L' U τ (fun x => ?_) (fun x => ?_)
  · exact ⟨fun hx => he x ▸ hx.1, fun hx => ⟨(he x).symm ▸ hx, mem_univ _⟩⟩
  · exact (mul_one (M := RV0 O) _).trans (congrArg U.1.form (Subtype.ext (he x.val)))

private theorem gammaDiamondUnitRight (cov : CovarianceInputs (L := L) O P F)
    (U : (muGammaVFDiamond S).Obj k)
    (h : MuGammaVFObject.IsProperInvariantObject (U.1.prod onePointGammaVF)) :
    (muGammaVFDiamond S).lpcls
      (GradedScissors.objCast (C := muGammaVFDiamond S) (Nat.add_zero k) ⟨_, h⟩) =
    (muGammaVFDiamond S).lpcls U := by
  let L := GradedScissors.objCast (C := muGammaVFDiamond S) (Nat.add_zero k) ⟨_, h⟩
  have hL := gammaDiamondCast_relabel (Nat.add_zero k) (⟨_, h⟩ : (muGammaVFDiamond S).Obj _)
  let L' : (muGammaVFDiamond S).Obj k := ⟨_, hL ▸ L.2⟩
  change (muGammaVFDiamond S).lpcls L = _
  rw [show L = L' from Subtype.ext hL]
  let τ : Fin U.1.rvArity ≃ Fin (U.1.rvArity + 0) := finCongr (Nat.add_zero _).symm
  have he (x : SortedAssignment (CanonicalSort O) (MixedVariables k (Fin (U.1.rvArity + 0)))) :
      mixedLeft (fun s => x s ∘ relabelVars (finCongr (Nat.add_zero k)) s) =
        reindexPoint 1 τ x := by
    funext s i
    cases s <;> rfl
  refine gammaDiamondReindex cov L' U τ (fun x => ?_) (fun x => ?_)
  · exact ⟨fun hx => he x ▸ hx.1, fun hx => ⟨(he x).symm ▸ hx, mem_univ _⟩⟩
  · change _ * signedLabel O hO.out 1 = _
    rw [signedLabel_one, mul_one]
    exact congrArg U.1.form (Subtype.ext (he x.val))

end DiamondProducts

private theorem rvDiamond_isCut_prod_left {F : OrderedFieldTerms L}
    (cov : CovarianceInputs (L := L) O P F) (I : MuVFInputs S)
    {k l : ℕ} {U U₁ U₂ : V◇.Obj k} (V : V◇.Obj l) (h : V◇.IsCut U U₁ U₂) :
    V◇.IsCut (rvDiamondProduct cov U V) (rvDiamondProduct cov U₁ V) (rvDiamondProduct cov U₂ V) := by
  obtain ⟨D₁, D₂, h₁, h₂, h₁U, h₂U, hd, hc, ⟨f₁⟩, ⟨f₂⟩⟩ := h
  have hcut := mixedProd_cut_left V.1.carrier hd hc
  let g := DiamondStep.refl V.1 V.2
  exact ⟨mixedProd D₁ V.1.carrier, mixedProd D₂ V.1.carrier,
    mixedProd_definable h₁ V.1.definable, mixedProd_definable h₂ V.1.definable,
    fun _ hw => ⟨h₁U hw.1, hw.2⟩, fun _ hw => ⟨h₂U hw.1, hw.2⟩, hcut.1, hcut.2,
    ⟨rvDiamondProductStep cov I f₁ g (pointProductMap_unaryLeft f₁.unary fun _ _ => rfl)⟩,
    ⟨rvDiamondProductStep cov I f₂ g (pointProductMap_unaryLeft f₂.unary fun _ _ => rfl)⟩⟩

private theorem rvDiamond_isCut_prod_right {F : OrderedFieldTerms L}
    (cov : CovarianceInputs (L := L) O P F) (I : MuVFInputs S)
    {k l : ℕ} (U : V◇.Obj k) {V V₁ V₂ : V◇.Obj l} (h : V◇.IsCut V V₁ V₂) :
    V◇.IsCut (rvDiamondProduct cov U V) (rvDiamondProduct cov U V₁) (rvDiamondProduct cov U V₂) := by
  obtain ⟨D₁, D₂, h₁, h₂, h₁V, h₂V, hd, hc, ⟨g₁⟩, ⟨g₂⟩⟩ := h
  have hcut := mixedProd_cut_right U.1.carrier hd hc
  let f := DiamondStep.refl U.1 U.2
  exact ⟨mixedProd U.1.carrier D₁, mixedProd U.1.carrier D₂,
    mixedProd_definable U.1.definable h₁, mixedProd_definable U.1.definable h₂,
    fun _ hw => ⟨hw.1, h₁V hw.2⟩, fun _ hw => ⟨hw.1, h₂V hw.2⟩, hcut.1, hcut.2,
    ⟨rvDiamondProductStep cov I f g₁ (pointProductMap_unaryRight (fun _ _ => rfl) g₁.unary)⟩,
    ⟨rvDiamondProductStep cov I f g₂ (pointProductMap_unaryRight (fun _ _ => rfl) g₂.unary)⟩⟩

private theorem gammaDiamond_isCut_prod_left {F : OrderedFieldTerms L}
    (cov : CovarianceInputs (L := L) O P F) (I : MuVFInputs S)
    {k l : ℕ} {U U₁ U₂ : ΓV◇.Obj k} (V : ΓV◇.Obj l) (h : ΓV◇.IsCut U U₁ U₂) :
    ΓV◇.IsCut (gammaDiamondProduct U V) (gammaDiamondProduct U₁ V) (gammaDiamondProduct U₂ V) := by
  obtain ⟨D₁, D₂, h₁, h₂, h₁U, h₂U, hd, hc, ⟨f₁⟩, ⟨f₂⟩⟩ := h
  have hcut := mixedProd_cut_left V.1.carrier hd hc
  let g := gammaDiamondRefl cov V.1 V.2
  exact ⟨mixedProd D₁ V.1.carrier, mixedProd D₂ V.1.carrier,
    mixedProd_definable h₁ V.1.definable, mixedProd_definable h₂ V.1.definable,
    fun _ hw => ⟨h₁U hw.1, hw.2⟩, fun _ hw => ⟨h₂U hw.1, hw.2⟩, hcut.1, hcut.2,
    ⟨gammaDiamondProductStep cov I f₁ g (pointProductMap_unaryLeft f₁.unary fun _ _ => rfl)⟩,
    ⟨gammaDiamondProductStep cov I f₂ g (pointProductMap_unaryLeft f₂.unary fun _ _ => rfl)⟩⟩

private theorem gammaDiamond_isCut_prod_right {F : OrderedFieldTerms L}
    (cov : CovarianceInputs (L := L) O P F) (I : MuVFInputs S)
    {k l : ℕ} (U : ΓV◇.Obj k) {V V₁ V₂ : ΓV◇.Obj l} (h : ΓV◇.IsCut V V₁ V₂) :
    ΓV◇.IsCut (gammaDiamondProduct U V) (gammaDiamondProduct U V₁) (gammaDiamondProduct U V₂) := by
  obtain ⟨D₁, D₂, h₁, h₂, h₁V, h₂V, hd, hc, ⟨g₁⟩, ⟨g₂⟩⟩ := h
  have hcut := mixedProd_cut_right U.1.carrier hd hc
  let f := gammaDiamondRefl cov U.1 U.2
  exact ⟨mixedProd U.1.carrier D₁, mixedProd U.1.carrier D₂,
    mixedProd_definable U.1.definable h₁, mixedProd_definable U.1.definable h₂,
    fun _ hw => ⟨hw.1, h₁V hw.2⟩, fun _ hw => ⟨hw.1, h₂V hw.2⟩, hcut.1, hcut.2,
    ⟨gammaDiamondProductStep cov I f g₁ (pointProductMap_unaryRight (fun _ _ => rfl) g₁.unary)⟩,
    ⟨gammaDiamondProductStep cov I f g₂ (pointProductMap_unaryRight (fun _ _ => rfl) g₂.unary)⟩⟩

/-- Cartesian products in the proper RV-form presentation. -/
def muVFDiamondPlusProducts {F : OrderedFieldTerms L}
    (cov : CovarianceInputs (L := L) O P F) (I : MuVFInputs S) :
    (muVFDiamond S).PlusProducts where
  prod := rvDiamondProduct cov
  isProduct _ _ := rfl
  unit := ⟨onePointVF, properRVOnePoint cov⟩
  isUnit := onePointVF_isUnit
  iso_left V := fun ⟨f⟩ => by
    let g := DiamondStep.refl V.1 V.2
    exact GradedScissors.lpcls_eq_of_iso (C := muVFDiamond S)
      ⟨rvDiamondProductStep cov I f g (pointProductMap_unaryLeft f.unary fun _ _ => rfl)⟩
  iso_right {_ _} U {_ _} := fun ⟨g⟩ => by
    let f := DiamondStep.refl U.1 U.2
    exact GradedScissors.lpcls_eq_of_iso (C := muVFDiamond S)
      ⟨rvDiamondProductStep cov I f g (pointProductMap_unaryRight (fun _ _ => rfl) g.unary)⟩
  cut_left V h := GradedScissors.lpcls_eq_add (C := muVFDiamond S) (rvDiamond_isCut_prod_left cov I V h)
  cut_right {_ _} U {_ _ _} h :=
    GradedScissors.lpcls_eq_add (C := muVFDiamond S) (rvDiamond_isCut_prod_right cov I U h)
  empty_left V h := GradedScissors.lpcls_eq_zero (C := muVFDiamond S)
    (MuVFObject.prod_carrier_eq_empty_left V.1 h)
  empty_right {_ _} U {_} h := GradedScissors.lpcls_eq_zero (C := muVFDiamond S)
    (MuVFObject.prod_carrier_eq_empty_right U.1 h)
  unit_left {l E} V h := by
    let Q : (muVFDiamond S).Obj 0 := ⟨onePointVF, properRVOnePoint cov⟩
    obtain ⟨f⟩ := rvUnitToOnePoint cov E h
    let g := DiamondStep.refl V.1 V.2
    have hi : (muVFDiamond S).Iso (rvDiamondProduct cov E V) (rvDiamondProduct cov Q V) :=
      ⟨rvDiamondProductStep cov I f g (pointProductMap_unaryLeft f.unary fun _ _ => rfl)⟩
    exact (GradedScissors.lpcls_eq_of_iso (C := muVFDiamond S)
      (GradedScissors.iso_objCast (Nat.zero_add l) hi)).trans (rvDiamondUnitLeft cov V _)
  unit_right U := rvDiamondUnitRight cov U _
  assoc {k l m U V W} X h := by
    have he : W = rvDiamondProduct cov U V := Subtype.ext h.symm
    rw [he]
    exact rvDiamondAssoc cov U.1 V.1 X.1 _ _

/-- Cartesian products in the proper signed value-group presentation. -/
def muGammaVFDiamondPlusProducts {F : OrderedFieldTerms L}
    (cov : CovarianceInputs (L := L) O P F) (I : MuVFInputs S) :
    (muGammaVFDiamond S).PlusProducts where
  prod := gammaDiamondProduct
  isProduct _ _ := rfl
  unit := ⟨onePointGammaVF, properGammaOnePoint⟩
  isUnit := onePointGammaVF_isUnit
  iso_left V := fun ⟨f⟩ => by
    let g := gammaDiamondRefl cov V.1 V.2
    exact GradedScissors.lpcls_eq_of_iso (C := muGammaVFDiamond S)
      ⟨gammaDiamondProductStep cov I f g (pointProductMap_unaryLeft f.unary fun _ _ => rfl)⟩
  iso_right {_ _} U {_ _} := fun ⟨g⟩ => by
    let f := gammaDiamondRefl cov U.1 U.2
    exact GradedScissors.lpcls_eq_of_iso (C := muGammaVFDiamond S)
      ⟨gammaDiamondProductStep cov I f g (pointProductMap_unaryRight (fun _ _ => rfl) g.unary)⟩
  cut_left V h :=
    GradedScissors.lpcls_eq_add (C := muGammaVFDiamond S) (gammaDiamond_isCut_prod_left cov I V h)
  cut_right {_ _} U {_ _ _} h :=
    GradedScissors.lpcls_eq_add (C := muGammaVFDiamond S) (gammaDiamond_isCut_prod_right cov I U h)
  empty_left V h := GradedScissors.lpcls_eq_zero (C := muGammaVFDiamond S)
    (MuGammaVFObject.prod_carrier_eq_empty_left V.1 h)
  empty_right {_ _} U {_} h := GradedScissors.lpcls_eq_zero (C := muGammaVFDiamond S)
    (MuGammaVFObject.prod_carrier_eq_empty_right U.1 h)
  unit_left {l E} V h := by
    let Q : (muGammaVFDiamond S).Obj 0 := ⟨onePointGammaVF, properGammaOnePoint⟩
    obtain ⟨f⟩ := gammaUnitToOnePoint cov E h
    let g := gammaDiamondRefl cov V.1 V.2
    have hi : (muGammaVFDiamond S).Iso (gammaDiamondProduct E V) (gammaDiamondProduct Q V) :=
      ⟨gammaDiamondProductStep cov I f g (pointProductMap_unaryLeft f.unary fun _ _ => rfl)⟩
    exact (GradedScissors.lpcls_eq_of_iso (C := muGammaVFDiamond S)
      (GradedScissors.iso_objCast (Nat.zero_add l) hi)).trans (gammaDiamondUnitLeft cov V _)
  unit_right U := gammaDiamondUnitRight cov U _
  assoc {k l m U V W} X h := by
    have he : W = gammaDiamondProduct U V := Subtype.ext h.symm
    rw [he]
    exact gammaDiamondAssoc cov U.1 V.1 X.1 _ _

end Lifting

end IntegrationTCVF.Section5
