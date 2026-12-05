module

public import TCVFSection5.Lemma522Positioning
public import TCVFSection5.RVMorphismAlgebra
public import TCVFSection4.LiftJacobian
public import Section5.ScaledPairLabels
public import TCVFSection3.ResidueCurves
public import TCVFSection2.AdjustC1
import Mathlib.Order.Interval.Set.Infinite
import all Section3.AffineSlopes
import all TCVFSection4.IsoLift
import all TCVFSection4.NormalizedJacobianChain
import all TCVFSection4.LabelReduction
import all TCVFSection5.Lemma522Measured

/-!
# Exterior foci and measured classes

The exterior label correspondence and its Jacobian, finite label partitions,
and the assembly of terminal comparisons in the doubly bounded category.
-/

public section

noncomputable section

/-! ## Exterior centers and their label correspondence -/

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Fam" => RetainedFieldFamily M₀ S
local notation "Pt" => fun (n : ℕ) (I : Type) => PreparationPoint O (Fin n) I
attribute [local instance] Preorder.topology
open scoped IntegrationTCVF.Section3

variable {m n k : ℕ} {kind : SpecialKind}

namespace ContractionPair

/-- The translated labels of an exterior-focus disc have the required weights and
are the input and output classes of its affine positioning map. -/
theorem balanced_exterior_prepared_label_data
    {A : ContractionPair S 2 m 0} {G : TwoCellFamily A.nonproductFamily}
    {B : TwoCellCenterData G} {q : A.graphFamily.tags → RV0 O}
    (hq : q ∈ BalancedTagGeometry.exteriorTags B) (H : A.BalancedTagGeometry B q)
    {u v : Fin 2 → RV0 O} (hu : u 1 = G.paradigm q) (hv : v 0 = B.opposite q)
    {x : K} (hx : (x,q) ∈ A.nonproductFamily.factorProjection 0)
    (hl : rv O (x - B.centerD q) = u 0) (hy : rv O (G.position x q - B.centerE q) = v 1) :
    v 0 = oppositeParadigm O (u 1) H.slope ∧
    openDisc O H.source H.radius = {x | rv O (x - B.centerD q) = u 0} ∧
    (∀ x, rv O (x - B.centerD q) = u 0 → rv O (G.position x q - B.centerE q) = v 1) ∧
    unsignedValue O (v 0) * unsignedValue O (v 1) = unsignedValue O (u 0) * unsignedValue O (u 1) := by
  have hnp : q ∉ A.graphFamily.productFibers := hq.1
  have hD : (B.centerD q,q) ∉ A.nonproductFamily.factorProjection 0 := hq.2
  have hE : (B.centerE q,q) ∉ A.nonproductFamily.factorProjection 1 :=
    fun hc => hD ((BalancedTagGeometry.centers_inside_iff (B := B) hnp).mpr hc)
  have hp : v 0 = oppositeParadigm O (u 1) H.slope := by
    rw [hu, hv, H.opposite_eq]
  have hxs : x ∈ openDisc O H.source H.radius := H.sourceDisc ▸ hx
  have hs : openDisc O H.source H.radius = {y | rv O (y - B.centerD q) = u 0} :=
    (H.exterior_source hD hx).trans (congrArg (fun r => {y | rv O (y - B.centerD q) = r}) hl)
  have hys := B.maps q (A.nonproduct_not_product _ hnp) x hx
  have ht : openDisc O H.target H.targetRadius = {y | rv O (y - B.centerE q) = v 1} :=
    (H.exterior_target hE hys).trans (congrArg (fun r => {y | rv O (y - B.centerE q) = r}) hy)
  refine ⟨hp, hs, fun a ha => ?_, ?_⟩
  · have ha' : a ∈ openDisc O H.source H.radius := (Set.ext_iff.mp hs a).mpr ha
    have hm : G.position a q ∈ openDisc O H.target H.targetRadius :=
      H.imageDisc ▸ mem_image_of_mem _ ha'
    exact (Set.ext_iff.mp ht _).mp hm
  · rw [hp, ← hy, ← hl]
    exact balanced_exterior_label_weight (u 1) H.radius_ne hxs (H.sourceDisc ▸ hD)
      (fun hz => hE ((H.targetDisc _).mpr hz))
      (fun y hz => (Set.ext_iff.mp hs y).mpr (hz.trans hl))
      (fun y hz => (Set.ext_iff.mp ht y).mpr (hz.trans hy))
      H.imageDisc H.affine

namespace PositionedTerminals

variable {A : ContractionPair S 2 m 0} {G : TwoCellFamily A.nonproductFamily}
  {B : TwoCellCenterData G} (T : A.PositionedTerminals (kind := kind) B)

theorem exterior_label_data
    {s : (A.measured T.first).carrier} {t : (A.measured T.second).carrier}
    (h : T.matchLabels s.val t.val) (hq : T.src.old s.val ∈ BalancedTagGeometry.exteriorTags B)
    (H : A.BalancedTagGeometry B (T.src.old s.val)) :
    let q := T.src.old s.val
    let u := T.src.labels s.val
    let v := T.dst.labels t.val
    v 0 = oppositeParadigm O (u 1) H.slope ∧
    openDisc O H.source H.radius = {x | rv O (x - B.centerD q) = u 0} ∧
    (∀ x, rv O (x - B.centerD q) = u 0 → rv O (G.position x q - B.centerE q) = v 1) ∧
    unsignedValue O (v 0) * unsignedValue O (v 1) = unsignedValue O (u 0) * unsignedValue O (u 1) := by
  have hnp : T.src.old s.val ∉ A.graphFamily.productFibers := hq.1
  obtain ⟨hold, hmatch⟩ := h
  obtain ⟨x, hx, hy, hl⟩ := hmatch.elim (fun hp => (hnp hp.1).elim) And.right
  have hu := ((T.mem_src_nonproduct hnp).mp ((T.src.mem_measured _).mp s.property).1).2
  have hv := ((T.mem_dst_nonproduct (hold ▸ hnp)).mp ((T.dst.mem_measured _).mp t.property).1).2
  rw [← hold] at hv
  exact balanced_exterior_prepared_label_data hq H hu hv hx hl hy

/-- The old tags of a source piece carrying a given pair of selected labels. -/
@[expose] def exteriorCandidates (D : Set (Fin T.first.arity → RV0 O)) (u : Fin 2 → RV0 O) :
    Set (A.graphFamily.tags → RV0 O) :=
  T.src.old '' {s ∈ D | T.src.labels s = u}

end PositionedTerminals

/-- The old tags of a definable source piece carrying the specified labels. -/
@[expose] def exteriorCandidatesOfIndices
    {A : ContractionPair S 2 m 0} (D : Set (Fin n → RV0 O))
    (ix : Fin 2 → Fin n) (old : A.graphFamily.tags → Fin n) (u : Fin 2 → RV0 O) :
    Set (A.graphFamily.tags → RV0 O) :=
  (fun s => s ∘ old) '' {s ∈ D | s ∘ ix = u}

/-- The candidate values of the exterior lift are definable when the labels and old tags
are read from fixed coordinates. -/
theorem exteriorCandidateValuesOfIndices_definable
    {A : ContractionPair S 2 m 0} {G : TwoCellFamily A.nonproductFamily}
    (B : TwoCellCenterData G) {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := K) F)
    (D : Set (Fin n → RV0 O)) (hD : isRVSet M₀ S D)
    (ix : Fin 2 → Fin n) (old : A.graphFamily.tags → Fin n) :
    MixedPred S (I := Fin 2 ⊕ Unit) (R := Empty) (fun v _ =>
      v (.inr ()) ∈ (fun q => G.position (v (.inl 0) + B.centerD q) q - B.centerE q) ''
        exteriorCandidatesOfIndices D ix old ![rv O (v (.inl 0)), rv O (v (.inl 1))]) := by
  let I := Fin 2 ⊕ Unit
  let W := I ⊕ Fin 4
  let R := Empty ⊕ Fin n
  let ix' (i : Fin 2) : R := .inr (ix i)
  let old' : A.graphFamily.tags → R := Sum.inr ∘ old
  let v (i : W) : SortedTerm L E (WithBase S.carrier (VRVars W R)) .vf := .var (.inr i)
  have mem := mixedPred_of_isRVSet (I := W) hD (Sum.inr : Fin n → R)
  have labels := MixedPred.iInter fun i : Fin 2 => mixedPred_rv_eq (S := S) (.inl (.inl i) : W) (ix' i)
  let center (i : Fin 4) (s : TCsort) :
      SumVariables (RVVariables A.graphFamily.tags) (MixedVariables 1 Empty) s → VRVars W R s :=
    match s with
    | .vf => Sum.elim PEmpty.elim (fun _ => .inr i)
    | .rv => Sum.elim old' Empty.elim
  let pos (s : TCsort) :
      SumVariables (MixedVariables 1 A.graphFamily.tags) (MixedVariables 1 Empty) s → VRVars W R s :=
    match s with
    | .vf => Sum.elim (fun _ => .inr 2) (fun _ => .inr 3)
    | .rv => Sum.elim old' Empty.elim
  have cd : MixedPred S (fun (a : W → K) (t : R → RV0 O) => B.centerD (t ∘ old') = a (.inr 0)) :=
    B.centerDDef.pullback_relabel (center 0)
  have ce : MixedPred S (fun (a : W → K) (t : R → RV0 O) => B.centerE (t ∘ old') = a (.inr 1)) :=
    B.centerEDef.pullback_relabel (center 1)
  have cp : MixedPred S (fun (a : W → K) (t : R → RV0 O) => G.position (a (.inr 2)) (t ∘ old') = a (.inr 3)) :=
    G.positionDef.pullback_relabel pos
  have add : MixedPred S (fun (a : W → K) (_ : R → RV0 O) =>
      a (.inr 2) = a (.inl (.inl 0)) + a (.inr 0)) := by
    refine (mixedPred_vfTerms_eq (S := S) hF (v (.inr 2))
      (vfAddTerm F (v (.inl (.inl 0))) (v (.inr 0)))).congr fun _ _ => ?_
    rw [realize_vfAddTerm O hO.out P hF]
    rfl
  have sub : MixedPred S (fun (a : W → K) (_ : R → RV0 O) =>
      a (.inl (.inr ())) = a (.inr 3) - a (.inr 1)) := by
    refine (mixedPred_vfTerms_eq (S := S) hF (v (.inl (.inr ())))
      (vfSubTerm F (v (.inr 3)) (v (.inr 1)))).congr fun _ _ => ?_
    rw [realize_vfSubTerm O hO.out P hF]
    rfl
  refine (mem.and (labels.and (cd.and (ce.and (add.and (cp.and sub)))))).exists_mixed.congr ?_
  intro a t
  have hvec (s : Fin n → RV0 O) :
      (∀ i, s (ix i) = rv O (a (.inl i))) ↔
        (s ∘ ix) = ![rv O (a (.inl 0)), rv O (a (.inl 1))] := by
    constructor
    · intro h
      funext i
      refine Fin.cases (h 0) (fun j => ?_) i
      rw [Fin.eq_zero j]
      exact h 1
    · intro h i
      change (s ∘ ix) i = _
      rw [h]
      refine Fin.cases rfl (fun j => ?_) i
      rw [Fin.eq_zero j]
      rfl
  simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_def, old', ix', exteriorCandidatesOfIndices]
  constructor
  · rintro ⟨z, s, hs, hl, hd, he, ha, hp, hr⟩
    change s ∈ D at hs
    let q := s ∘ old
    have eq : G.position (a (.inl 0) + B.centerD q) q - B.centerE q = a (.inr ()) := by
      change B.centerD q = z 0 at hd
      change B.centerE q = z 1 at he
      change G.position (z 2) q = z 3 at hp
      rw [hd, he, ← ha, hp]
      exact hr.symm
    exact ⟨q, ⟨s, ⟨hs, (hvec s).mp hl⟩, rfl⟩, eq⟩
  · rintro ⟨q, ⟨s, ⟨hs, hl⟩, rfl⟩, he⟩
    let q := s ∘ old
    let x := a (.inl 0) + B.centerD q
    let z : Fin 4 → K := ![B.centerD q, B.centerE q, x, G.position x q]
    exact ⟨z, s, hs, (hvec s).mpr hl, rfl, rfl, rfl, rfl, he.symm⟩

namespace PositionedTerminals

variable {A : ContractionPair S 2 m 0} {G : TwoCellFamily A.nonproductFamily}
  {B : TwoCellCenterData G} (T : A.PositionedTerminals (kind := kind) B)

theorem exteriorCandidateValues_definable {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := K) F)
    (D : Set (Fin T.first.arity → RV0 O)) (hD : isRVSet M₀ S D) :
    MixedPred S (I := Fin 2 ⊕ Unit) (R := Empty) (fun v _ =>
      v (.inr ()) ∈ (fun q => G.position (v (.inl 0) + B.centerD q) q - B.centerE q) ''
        T.exteriorCandidates D ![rv O (v (.inl 0)), rv O (v (.inl 1))]) :=
  exteriorCandidateValuesOfIndices_definable B hF D hD (T.src.index.symm ∘ Sum.inl)
    (T.src.index.symm ∘ Sum.inr)

end PositionedTerminals

theorem exists_small_base_point {F : OrderedFieldTerms L}
    (Icov : CovarianceInputs (L := L) O P F) (pts : BaseVFPoints S) :
    ∃ ε ∈ S.carrier .vf, ε ≠ 0 ∧ O.valuation ε < 1 := by
  let W := Fin 1 ⊕ Unit
  have one : MixedPred S (fun (a : W → K) (_ : Empty → RV0 O) => a (.inr ()) = 1) := by
    refine (mixedPred_vfTerms_eq (S := S) (I := W) (R := Empty) Icov.section2.terms
      (.var (.inr (.inr ()))) (vfOneTerm F)).congr fun _ _ => ?_
    rw [realize_vfOneTerm O hO.out P Icov.section2.terms]
    rfl
  have hlt : MixedPred S (fun (a : W → K) (_ : Empty → RV0 O) =>
      O.valuation (a (.inl 0)) < O.valuation (a (.inr ()))) := by
    let := convexStructure O L
    have hle : (∅ : Set K).Definable (convexLanguage L)
        {x : Fin 2 → K | O.valuation (x 1) ≤ O.valuation (x 0)} := by
      refine Set.empty_definable_iff.mpr
        ⟨valuationLEFormula (fieldTermsToConvex F.toFieldTerms) (Language.Term.var 1) (Language.Term.var 0), ?_⟩
      ext x
      simp only [mem_ofPred_eq]
      rw [realize_valuationLEFormula O (interpretsFieldTerms_toConvex Icov.section2.terms.toInterpretsFieldTerms O)]
      rfl
    exact (mixedPredS_of_convex (S := S) Icov.section2.terms (empty_subset _) hle.compl
      (![.inl 0, .inr ()] : Fin 2 → W)).congr fun a _ => by
      change (¬ O.valuation (a (.inr ())) ≤ O.valuation (a (.inl 0))) ↔ _
      exact not_le
  have small : MixedPred S (fun (a : Fin 1 → K) (_ : Empty → RV0 O) => O.valuation (a 0) < 1) := by
    refine (one.and hlt).exists_vf.congr fun a _ => ?_
    exact ⟨fun ⟨y, hy, h⟩ => by simpa only [Sum.elim_inl, Sum.elim_inr, hy, map_one] using h,
      fun h => ⟨fun _ => 1, rfl, by simpa only [Sum.elim_inl, Sum.elim_inr, map_one] using h⟩⟩
  exact exists_base_point_ne_zero pts Icov.section2.terms small Icov.section2.nontrivial

end ContractionPair
end IntegrationTCVF.Section5

/-! ## Jacobian of the exterior correspondence

A definable VF lift contracts to the exterior label correspondence. The field Jacobian
has leading term one, so Lemma 4.20 gives RV Jacobian one off a small definable set.
-/

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder Set Filter Topology
open scoped IntegrationTCVF.Section3

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]
attribute [local instance] Preorder.topology
local instance instOrderTopologyLemma522 : OrderTopology K := ⟨rfl⟩

/-- The minimum of a family of RV-affine functions with the same slope is RV-affine:
its increments lie between the increments of minimizers at the two arguments. -/
theorem rvAffineOn_of_isLeast {J : Type*} {A : Set K} (Q : Set J)
    (f : K → J → K) (g : K → K) (μ : RV O)
    (hmin : ∀ x ∈ A, IsLeast (f x '' Q) (g x))
    (haff : ∀ q ∈ Q, RVAffineOn O A (fun x => f x q) μ) : RVAffineOn O A g μ := by
  intro x hx y hy
  obtain ⟨i, hi, hix⟩ := (hmin x hx).1
  obtain ⟨j, hj, hjy⟩ := (hmin y hy).1
  have hl : f x i - f y i ≤ g x - g y := by
    rw [hix]
    exact sub_le_sub_left ((hmin y hy).2 (mem_image_of_mem _ hi)) _
  have hr : g x - g y ≤ f x j - f y j := by
    rw [hjy]
    exact sub_le_sub_right ((hmin x hx).2 (mem_image_of_mem _ hj)) _
  exact (rv_fiber_ordConnected O hO.out _).out (haff i hi x hx y hy) (haff j hj x hx y hy) ⟨hl, hr⟩

/-- The positioning lift chooses the least available translated field value. Its candidate
set is fixed by both input labels, and the fallback is used when it is empty. -/
@[expose] noncomputable def exteriorPositioningMinimum {J : Type*}
    (Q : (Fin 2 → RV0 O) → Set J) (c d : J → K) (position : K → J → K) (x y : K) : K := by
  classical
  exact if h : ∃ v, IsLeast ((fun q => position (x + c q) q - d q) '' Q ![rv O x, rv O y]) v
    then h.choose else 0

omit [IsStrictOrderedRing K] hO in
/-- The least positioning value is attained in the finite set of translated values. -/
theorem exteriorPositioningMinimum_isLeast {J : Type*} (Q : (Fin 2 → RV0 O) → Set J)
    (c d : J → K) (position : K → J → K) (hc : (range c).Finite) (hd : (range d).Finite)
    (hposition : ∀ x, (range (position x)).Finite) {x y : K}
    (hQ : (Q ![rv O x, rv O y]).Nonempty) :
    IsLeast ((fun q => position (x + c q) q - d q) '' Q ![rv O x, rv O y])
      (exteriorPositioningMinimum Q c d position x y) := by
  classical
  let F (a : K) := (fun p : K × K => p.1 - p.2) '' (range (position (x + a)) ×ˢ range d)
  have hfinite : (⋃ a ∈ range c, F a).Finite := hc.biUnion fun a _ => ((hposition (x + a)).prod hd).image _
  have hsub : ((fun q => position (x + c q) q - d q) '' Q ![rv O x, rv O y]) ⊆ ⋃ a ∈ range c, F a := by
    rintro _ ⟨q, -, rfl⟩
    exact mem_iUnion₂.mpr ⟨c q, mem_range_self q, (position (x + c q) q, d q),
      ⟨mem_range_self _, mem_range_self _⟩, rfl⟩
  have h := (hfinite.subset hsub).isCompact.exists_isLeast (hQ.image _)
  rw [exteriorPositioningMinimum, dite_eq_left h]
  exact h.choose_spec

omit [IsStrictOrderedRing K] hO in
/-- The chosen positioning value depends on the second argument only through its leading term. -/
theorem exteriorPositioningMinimum_eq_of_rv_eq {J : Type*} (Q : (Fin 2 → RV0 O) → Set J)
    (c d : J → K) (position : K → J → K) (x : K) {y z : K} (h : rv O y = rv O z) :
    exteriorPositioningMinimum Q c d position x y = exteriorPositioningMinimum Q c d position x z := by
  classical
  let F (u : RV0 O) := if h : ∃ v, IsLeast ((fun q => position (x + c q) q - d q) '' Q ![rv O x, u]) v
    then h.choose else 0
  exact congrArg F h

/-- Common affine positioning maps on a fixed exterior pair of labels induce an affine lift
on the field fiber of the first label. -/
theorem exteriorPositioningMinimum_rvAffineOn {J : Type*} (Q : (Fin 2 → RV0 O) → Set J)
    (c d : J → K) (position : K → J → K) (hc : (range c).Finite) (hd : (range d).Finite)
    (hposition : ∀ x, (range (position x)).Finite) {a b : K}
    (hQ : (Q ![rv O a, rv O b]).Nonempty) {μ : RV O}
    (hμ : ∀ q ∈ Q ![rv O a, rv O b],
      RVAffineOn O {x | rv O (x - c q) = rv O a} (fun x => position x q) μ) :
    RVAffineOn O (rv O ⁻¹' {rv O a}) (fun x => exteriorPositioningMinimum Q c d position x b) μ := by
  refine rvAffineOn_of_isLeast (Q ![rv O a, rv O b]) (fun x q => position (x + c q) q - d q) _ μ ?_ ?_
  · intro x (hx : rv O x = rv O a)
    have hQ' : (Q ![rv O x, rv O b]).Nonempty := by rw [hx]; exact hQ
    simpa only [hx] using exteriorPositioningMinimum_isLeast Q c d position hc hd hposition hQ'
  · intro q hq x (hx : rv O x = rv O a) y (hy : rv O y = rv O a)
    have h := hμ q hq (x + c q) (by rwa [mem_ofPred_eq, add_sub_cancel_right])
      (y + c q) (by rwa [mem_ofPred_eq, add_sub_cancel_right])
    simpa only [add_sub_add_right_eq_sub, sub_sub_sub_cancel_right] using h

private theorem isClopen_rv_fiber {ε : K} (hε : ε ≠ 0) (hsmall : O.valuation ε < 1)
    {u : RV0 O} (hu : u ≠ 0) : IsClopen (rv O ⁻¹' {u}) := by
  obtain ⟨z, rfl⟩ := rv_surjective O u
  have hz := (rv_eq_zero_iff O).not.mp hu
  have he : (rv O ⁻¹' {rv O z}) = openDisc O z (O.valuation z) := by
    ext x
    exact rv_eq_rv_iff_valuation O hz
  rw [he]
  exact ⟨isClosed_openDisc hO.out hε hsmall _ ((map_ne_zero O.valuation).mpr hz),
    isOpen_openDisc hO.out hε hsmall _ ((map_ne_zero O.valuation).mpr hz)⟩

/-- An existing order derivative of an RV-affine map on an open set has the RV-affine slope. -/
theorem rv_derivative_of_rvAffineOn {ε : K} (hε : ε ≠ 0) (hsmall : O.valuation ε < 1)
    {A : Set K} (hA : IsOpen A) {x d : K} (hx : x ∈ A) {f : K → K} {μ : RV O}
    (haff : RVAffineOn O A f μ) (hder : HasOrderDerivativeAt f x d) : rv O d = (μ : RV0 O) := by
  have hder' := hasOrderDerivAt_iff_hasOrderDerivativeAt.mpr hder
  have hshift : Tendsto (fun h : K => x + h) (𝓝[≠] 0) (𝓝 x) := by
    have h : Tendsto (fun h : K => x + h) (𝓝 0) (𝓝 (x + 0)) :=
      (continuous_const.add continuous_id).tendsto 0
    rw [add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine (isClopen_rv_fiber hε hsmall WithZero.coe_ne_zero).1.mem_of_tendsto hder' ?_
  filter_upwards [hshift.eventually (hA.mem_nhds hx), self_mem_nhdsWithin (s := {0}ᶜ)] with h hhA hh
  have hd : h ≠ 0 := hh
  have hr := haff (x + h) hhA x hx
  rw [add_sub_cancel_left] at hr
  change rv O ((f (x + h) - f x) / h) = (μ : RV0 O)
  rw [map_div₀, hr]
  exact (div_eq_iff (G₀ := RV0 O) ((rv_eq_zero_iff O).not.mpr hd)).mpr rfl

/-- A field secant with the slope of the exterior positioning map on its source RV fiber. -/
@[expose] def exteriorPositioningSecant (g : K → K → K) (ε x y : K) : K :=
  (g (x + ε * x) y - g x y) / (ε * x)

/-- A field lift of the balanced RV labels using the positioning map and its secant. -/
@[expose] def exteriorPositioningLift (g : K → K → K) (ε : K) (a : Fin 2 → K) : Fin 2 → K :=
  ![-a 1 / exteriorPositioningSecant g ε (a 0) (a 1), g (a 0) (a 1)]

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
private theorem rv_exteriorPositioningSecant {ε : K} (hε : ε ≠ 0) (hsmall : O.valuation ε < 1)
    {x y : K} (hx : x ≠ 0) {g : K → K → K} {μ : RV O}
    (haff : RVAffineOn O (rv O ⁻¹' {rv O x}) (fun z => g z y) μ) :
    rv O (exteriorPositioningSecant g ε x y) = (μ : RV0 O) := by
  have hx' : x + ε * x ∈ rv O ⁻¹' {rv O x} := by
    change rv O (x + ε * x) = rv O x
    rw [rv_eq_rv_iff_valuation O hx, add_sub_cancel_left, map_mul]
    simpa only [one_mul] using mul_lt_mul_of_pos_right hsmall
      (pos_iff_ne_zero.mpr ((map_ne_zero O.valuation).mpr hx))
  have h := haff _ hx' x rfl
  rw [add_sub_cancel_left] at h
  rw [exteriorPositioningSecant, map_div₀, h]
  exact (div_eq_iff (G₀ := RV0 O) ((rv_eq_zero_iff O).not.mpr (mul_ne_zero hε hx))).mpr rfl

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- The field lift contracts to the second positioning label and the opposite paradigm. -/
theorem rv_exteriorPositioningLift {ε : K} (hε : ε ≠ 0) (hsmall : O.valuation ε < 1)
    {a : Fin 2 → K} (ha : a 0 ≠ 0) {g : K → K → K} {μ : RV O}
    (haff : RVAffineOn O (rv O ⁻¹' {rv O (a 0)}) (fun z => g z (a 1)) μ) :
    rv O ∘ exteriorPositioningLift g ε a = ![oppositeParadigm O (rv O (a 1)) μ, rv O (g (a 0) (a 1))] := by
  funext i
  fin_cases i
  · change rv O (-a 1 / exteriorPositioningSecant g ε (a 0) (a 1)) = oppositeParadigm O (rv O (a 1)) μ
    rw [map_div₀, ← neg_one_mul (a 1), map_mul, rv_exteriorPositioningSecant hε hsmall ha haff]
    simp only [oppositeParadigm, div_eq_mul_inv (G := RV0 O), mul_assoc (G := RV0 O)]
  · rfl

/-- Every existing VF Jacobian of the balanced lift has leading term one. Along the second
input fiber the positioning map and its secant are constant. Along the first input fiber
the derivative of the positioning map has the leading term of its secant. -/
theorem rv_vfJacobian_exteriorPositioningLift {ε : K} (hε : ε ≠ 0) (hsmall : O.valuation ε < 1)
    {a : Fin 2 → K} (ha : ∀ i, a i ≠ 0) {g : K → K → K} {μ : RV O}
    (haff : RVAffineOn O (rv O ⁻¹' {rv O (a 0)}) (fun z => g z (a 1)) μ)
    (hconst : ∀ y, rv O y = rv O (a 1) → ∀ x, g x y = g x (a 1))
    {J : K} (hJ : HasVFJacobianAt (exteriorPositioningLift g ε) a J) : rv O J = 1 := by
  obtain ⟨D, hD, rfl⟩ := hJ
  let d := exteriorPositioningSecant g ε (a 0) (a 1)
  have hd : rv O d = (μ : RV0 O) := rv_exteriorPositioningSecant hε hsmall (ha 0) haff
  have hd₀ := (rv_eq_zero_iff O).not.mp (hd.trans_ne WithZero.coe_ne_zero)
  have h0 : ∀ᶠ y in 𝓝 (a 1), rv O y = rv O (a 1) :=
    (isClopen_rv_fiber hε hsmall ((rv_eq_zero_iff O).not.mpr (ha 1))).2.mem_nhds rfl
  have hg0 (i : Fin 2) : (fun y => exteriorPositioningLift g ε (Function.update a 1 y) i) =ᶠ[𝓝 (a 1)]
      fun y => (![(-d⁻¹) * y, g (a 0) (a 1)] : Fin 2 → K) i := by
    filter_upwards [h0] with y hy
    have he := hconst y hy
    fin_cases i <;> simp [exteriorPositioningLift, exteriorPositioningSecant, d, he, div_eq_mul_inv, mul_comm]
  have h01 : D 0 1 = -d⁻¹ := by
    apply (hD 0 1).unique (hasOrderDerivativeAt_congr_nhds ?_ (hg0 0).symm)
    simpa only [mul_one, Matrix.cons_val_zero] using
      hasOrderDerivativeAt_const_mul (-d⁻¹) (hasOrderDerivativeAt_id (a 1))
  have h11 : D 1 1 = 0 := (hD 1 1).unique <| hasOrderDerivativeAt_congr_nhds
    (hasOrderDerivativeAt_const (g (a 0) (a 1)) (a 1)) (hg0 1).symm
  have h10 : rv O (D 1 0) = (μ : RV0 O) := by
    apply rv_derivative_of_rvAffineOn hε hsmall
      (isClopen_rv_fiber hε hsmall ((rv_eq_zero_iff O).not.mpr (ha 0))).2 rfl haff
    simpa [exteriorPositioningLift] using hD 1 0
  rw [Matrix.det_fin_two, h01, h11, mul_zero, zero_sub, neg_mul, neg_neg, map_mul, map_inv₀, hd, h10,
    inv_mul_cancel₀ (G₀ := RV0 O) WithZero.coe_ne_zero]

section GenericJacobian

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

/-- Choosing the least candidate, with zero as the fallback, has a definable graph. -/
theorem mixedPred_exteriorPositioningMinimum {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := K) F) {J : Type*}
    (Q : (Fin 2 → RV0 O) → Set J) (c d : J → K) (position : K → J → K)
    (hCandidates : MixedPred (O := O) (J := L) (P := P) S (I := Fin 2 ⊕ Unit) (R := Empty)
      (fun v _ => v (.inr ()) ∈ (fun q => position (v (.inl 0) + c q) q - d q) ''
        Q ![rv O (v (.inl 0)), rv O (v (.inl 1))])) :
    MixedPred (O := O) (J := L) (P := P) S (I := Fin 2 ⊕ Unit) (R := Empty)
      (fun v _ => v (.inr ()) = exteriorPositioningMinimum Q c d position (v (.inl 0)) (v (.inl 1))) := by
  classical
  let D (x y : K) := (fun q => position (x + c q) q - d q) '' Q ![rv O x, rv O y]
  let I := Fin 2 ⊕ Unit
  let z : I := .inr ()
  let r : I ⊕ Unit := .inr ()
  let hC := hCandidates.comap (Sum.elim (Sum.inl ∘ Sum.inl) (fun _ => r)) (id : Empty → Empty)
  have hbound := (hC.imp (MixedPred.lt_vf (S := S) hF r (.inl z)).not).forall_vf (Y := Unit)
  have hleast : MixedPred (O := O) (J := L) (P := P) S (I := I) (R := Empty)
      (fun v _ => IsLeast (D (v (.inl 0)) (v (.inl 1))) (v z)) := by
    refine (hCandidates.and hbound).congr fun v _ => ?_
    exact ⟨fun ⟨hz, hb⟩ => ⟨hz, fun t ht => le_of_not_gt (hb (fun _ => t) ht)⟩,
      fun ⟨hz, hb⟩ => ⟨hz, fun t ht => not_lt_of_ge (hb ht)⟩⟩
  have hnone := (hleast.exists_vf (Y := Unit)).not.comap (Sum.inl : Fin 2 → I) (id : Empty → Empty)
  refine (hleast.or (hnone.and (MixedPred.eq_zero hF z))).congr fun v _ => ?_
  change (IsLeast (D _ _) (v z) ∨ ((¬ ∃ a : Unit → K, IsLeast (D _ _) (a ())) ∧ v z = 0)) ↔ _
  by_cases h : ∃ a, IsLeast (D (v (.inl 0)) (v (.inl 1))) a
  · have h' : ∃ a : Unit → K, IsLeast (D (v (.inl 0)) (v (.inl 1))) (a ()) := ⟨fun _ => h.choose, h.choose_spec⟩
    rw [exteriorPositioningMinimum, dite_eq_left h]
    exact ⟨fun e => e.elim (fun hz => hz.unique h.choose_spec) (fun hn => (hn.1 h').elim),
      fun e => Or.inl (e.symm ▸ h.choose_spec)⟩
  · rw [exteriorPositioningMinimum, dite_eq_right h]
    exact ⟨fun e => e.elim (fun hz => (h ⟨_, hz⟩).elim) And.right,
      fun e => Or.inr ⟨fun ⟨a, ha⟩ => h ⟨a (), ha⟩, e⟩⟩

/-- A named small field parameter and the graph of the positioning map define the lift graph. -/
theorem mixedPred_exteriorPositioningLift {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := K) F) (g : K → K → K) (ε : S.carrier .vf)
    (hg : MixedPred (O := O) (J := L) (P := P) S (I := Fin 2 ⊕ Unit) (R := Empty)
      (fun v _ => v (.inr ()) = g (v (.inl 0)) (v (.inl 1)))) :
    MixedPred (O := O) (J := L) (P := P) S (I := Fin 2 ⊕ Fin 2) (R := Empty)
      (fun v _ => v ∘ Sum.inr = exteriorPositioningLift g ε.val (v ∘ Sum.inl)) := by
  let I := Fin 2 ⊕ Fin 2
  let B := I ⊕ Fin 2
  let a (i : Fin 2) : B := .inl (.inl i)
  let b (i : Fin 2) : B := .inl (.inr i)
  let q (i : Fin 2) : B := .inr i
  let T := fun s => (S.carrier s : Type u) ⊕ VRVars B Empty s
  let t (i : B) : SortedTerm L E T .vf := .var (.inr i)
  let step := vfMulTerm F (.var (.inl ε)) (t (a 0))
  let delta := vfSubTerm F (t (q 1)) (t (b 1))
  let neg := vfSubTerm F (vfZeroTerm F) (t (a 1))
  have hstep := mixedPred_vfTerms_eq (S := S) hF (t (q 0)) (vfAddTerm F (t (a 0)) step)
  have hd0 := mixedPred_vfTerms_eq (S := S) hF delta (vfZeroTerm F)
  have hprod := mixedPred_vfTerms_eq (S := S) hF (vfMulTerm F (t (b 0)) delta) (vfMulTerm F neg step)
  let hf := hg.comap (Sum.elim a (fun _ => b 1)) (id : Empty → Empty)
  let hs := hg.comap (Sum.elim ![q 0, a 1] (fun _ => q 1)) (id : Empty → Empty)
  have h := (hf.and (hs.and (hstep.and ((hd0.and (MixedPred.eq_zero hF (b 0))).or
    (hd0.not.and hprod))))).exists_vf (Y := Fin 2)
  refine h.congr fun v r => ?_
  simp only [t, step, delta, neg, realize_vfMulTerm O hO.out P hF, realize_vfAddTerm O hO.out P hF,
    realize_vfSubTerm O hO.out P hF, realize_vfZeroTerm O hO.out P hF, vrPoint, SortedTerm.realize,
    a, b, q, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    zero_sub]
  let x := v (.inl 0)
  let y := v (.inl 1)
  let z := v (.inr 0)
  let w := v (.inr 1)
  let D := g (x + ε.val * x) y - g x y
  have hquot : ∀ p δ : K, ((δ = 0 ∧ p = 0) ∨ (δ ≠ 0 ∧ p * δ = (-y) * (ε.val * x))) ↔
      p = -y / (δ / (ε.val * x)) := by
    intro p δ
    rw [div_div_eq_mul_div]
    by_cases hδ : δ = 0
    · simp [hδ]
    · simp [hδ, eq_div_iff hδ]
  constructor
  · rintro ⟨aux, hw, hv, hx, h0⟩
    have hz : z = -y / (D / (ε.val * x)) := by
      apply (hquot z D).mp
      rwa [hw, hv, hx] at h0
    funext i
    fin_cases i
    · exact hz
    · exact hw
  · intro hv
    have hz := congrFun hv 0
    have hw := congrFun hv 1
    refine ⟨![x + ε.val * x, g (x + ε.val * x) y], hw, rfl, rfl, ?_⟩
    have h0 := (hquot z D).mpr hz
    change w = g x y at hw
    change (g (x + ε.val * x) y - w = 0 ∧ z = 0) ∨
      (g (x + ε.val * x) y - w ≠ 0 ∧ z * (g (x + ε.val * x) y - w) = -y * (ε.val * x))
    rw [hw]
    exact h0

private theorem isRVSet_exteriorJacobian {A : Set (Fin 2 → RV0 O)}
    {Φ : (Fin 2 → RV0 O) → Fin 2 → RV0 O}
    (hΦ : isRVSet M₀ S {w : Fin 2 ⊕ Fin 2 → RV0 O |
      w ∘ Sum.inl ∈ A ∧ w ∘ Sum.inr = Φ (w ∘ Sum.inl)})
    (I : RVAlgebraInputs S) :
    let C := range fun x : A => (x.val, Φ x.val)
    isRVSet M₀ S {w : Fin 2 ⊕ Fin 1 → RV0 O | w ∘ Sum.inl ∈ A ∧ w (.inr 0) ≠ 0 ∧
      ∃ d, NormalizedRVDet C (w ∘ Sum.inl) (Φ (w ∘ Sum.inl)) d ∧
        w (.inr 0) * (w (.inl 0) * w (.inl 1)) = (Φ (w ∘ Sum.inl) 0 * Φ (w ∘ Sum.inl) 1) * d} := by
  dsimp only
  let X := Fin 2 ⊕ Fin 1
  let Y := Fin 2 ⊕ Fin 4
  let u (i : Fin 2) : X ⊕ Y := .inl (.inl i)
  let v (i : Fin 2) : X ⊕ Y := .inr (.inl i)
  let r : X ⊕ Y := .inl (.inr 0)
  let p (i : Fin 4) : X ⊕ Y := .inr (.inr i)
  have hC : isRVSet M₀ S {w : Fin 2 ⊕ Fin 2 → RV0 O |
      (w ∘ Sum.inl, w ∘ Sum.inr) ∈ range fun x : A => (x.val, Φ x.val)} := by
    refine isRVSet_pred_congr hΦ fun w => ?_
    exact ⟨fun ⟨h, e⟩ => ⟨⟨_, h⟩, Prod.ext rfl e.symm⟩,
      fun ⟨x, e⟩ => ⟨(show x.val = w ∘ Sum.inl from congrArg Prod.fst e) ▸ x.property,
        (congrArg Prod.snd e).symm.trans (congrArg Φ (congrArg Prod.fst e))⟩⟩
  have hnorm := isRVSet_normalizedRVDet hC I.interpret
  have h := isRVSet_project (I := X) (J := Y) <|
    isRVSet_inter (isRVSet_precomp (Sum.elim u v) hΦ) <|
    isRVSet_inter (isRVSet_precomp (Sum.elim (Sum.elim u v) (fun _ => p 0)) hnorm) <|
    isRVSet_inter (isRVSet_compl (isRVSet_eq_param r 0 (zero_mem_base (S := S)))) <|
    isRVSet_inter (isRVSet_mul (u 0) (u 1) (p 1)) <|
    isRVSet_inter (isRVSet_mul (v 0) (v 1) (p 2)) <|
    isRVSet_inter (isRVSet_mul r (p 1) (p 3)) (isRVSet_mul (p 2) (p 0) (p 3))
  refine isRVSet_pred_congr h fun w => ?_
  constructor
  · rintro ⟨z, ⟨hw, hp⟩, hD, hn, he1, he2, he3, he4⟩
    change z ∘ Sum.inl = Φ (w ∘ Sum.inl) at hp
    refine ⟨hw, hn, z (.inr 0), ?_, ?_⟩
    · change NormalizedRVDet _ (w ∘ Sum.inl) (z ∘ Sum.inl) (z (.inr 0)) at hD
      rwa [hp] at hD
    · change z (.inr 3) = w (.inr 0) * z (.inr 1) at he3
      change z (.inr 3) = z (.inr 2) * z (.inr 0) at he4
      change z (.inr 1) = w (.inl 0) * w (.inl 1) at he1
      change z (.inr 2) = z (.inl 0) * z (.inl 1) at he2
      rw [← congrFun hp 0, ← congrFun hp 1]
      exact (congrArg ((w (.inr 0)) * ·) he1.symm).trans (he3.symm.trans (he4.trans
        (congrArg (· * z (.inr 0)) he2)))
  · rintro ⟨hw, hn, d, hD, he⟩
    exact ⟨Sum.elim (Φ (w ∘ Sum.inl)) ![d, w (.inl 0) * w (.inl 1),
      Φ (w ∘ Sum.inl) 0 * Φ (w ∘ Sum.inl) 1, w (.inr 0) * (w (.inl 0) * w (.inl 1))],
      ⟨hw, rfl⟩, hD, hn, rfl, rfl, rfl, he⟩

/-- Once the exterior label correspondence is given as a graph with a definable positioning
lift, Lemma 4.20 transfers the field Jacobian identity to the RV graph off a small set. -/
theorem exteriorPositioningJacobian_generic (I : RVAlgebraInputs S)
    {U : Set (Fin 2 → RV0 O)} (hU : isRVSet M₀ S U) (hUnz : ∀ u ∈ U, ∀ i, u i ≠ 0)
    (Φ : (Fin 2 → RV0 O) → Fin 2 → RV0 O)
    (hΦ : isRVSet M₀ S {w : Fin 2 ⊕ Fin 2 → RV0 O |
      w ∘ Sum.inl ∈ U ∧ w ∘ Sum.inr = Φ (w ∘ Sum.inl)})
    (hΦnz : ∀ u ∈ U, ∀ i, Φ u i ≠ 0)
    (R : (Fin 2 → RV0 O) → RV0 O → Prop)
    (hR : isRVSet M₀ S {w : Fin 2 ⊕ Fin 1 → RV0 O | w ∘ Sum.inl ∈ U ∧ R (w ∘ Sum.inl) (w (.inr 0))})
    (hR0 : ∀ u ∈ U, ¬ R u 0)
    {B : Set (Fin 2 → RV0 O)} (hB : isRVSet M₀ S B) (hBdim : RVDimLT O B 2)
    (hRJ : ∀ u ∈ U, u ∉ B → ∃ J : Residue O,
      HasNormalizedJacobian O (range fun x : U => (x.val, Φ x.val)) u (Φ u) J ∧
        ∀ t, R u t ↔ t = rvJacobian O u (Φ u) J)
    (g : K → K → K) {ε : K} (hε : ε ≠ 0) (hsmall : O.valuation ε < 1)
    (hFs : MixedPred (O := O) (J := L) (P := P) S (I := Fin 2 ⊕ Fin 2) (R := Empty)
      (fun v _ => v ∘ Sum.inr = exteriorPositioningLift g ε (v ∘ Sum.inl)))
    (slope : (Fin 2 → RV0 O) → RV O)
    (hopp : ∀ u ∈ U, Φ u 0 = oppositeParadigm O (u 1) (slope u))
    (hpos : ∀ a : Fin 2 → K, rv O ∘ a ∈ U → rv O (g (a 0) (a 1)) = Φ (rv O ∘ a) 1)
    (haff : ∀ a : Fin 2 → K, rv O ∘ a ∈ U →
      RVAffineOn O (rv O ⁻¹' {rv O (a 0)}) (fun z => g z (a 1)) (slope (rv O ∘ a)))
    (hconst : ∀ a : Fin 2 → K, rv O ∘ a ∈ U → ∀ y, rv O y = rv O (a 1) → ∀ x, g x y = g x (a 1)) :
    ∃ B' : Set (Fin 2 → RV0 O), isRVSet M₀ S B' ∧ RVDimLT O B' 2 ∧
      ∀ u ∈ U, u ∉ B' → ∃ J : Residue O,
        HasNormalizedJacobian O (range fun x : U => (x.val, Φ x.val)) u (Φ u) J ∧
          rvJacobian O u (Φ u) J = 1 := by
  have regular : ∀ u ∈ U, u ∉ B → ∃ J : Residue O,
      HasNormalizedJacobian O (range fun x : U => (x.val, Φ x.val)) u (Φ u) J ∧
        R u (rvJacobian O u (Φ u) J) := by
    intro u hu hb
    obtain ⟨J, hJ, h⟩ := hRJ u hu hb
    exact ⟨J, hJ, (h _).mpr rfl⟩
  have lift : ∀ a : Fin 2 → K, rv O ∘ a ∈ U → rv O ∘ exteriorPositioningLift g ε a = Φ (rv O ∘ a) := by
    intro a ha
    rw [rv_exteriorPositioningLift hε hsmall ((rv_eq_zero_iff O).not.mp (hUnz _ ha 0)) (haff a ha)]
    funext i
    fin_cases i
    · exact (hopp _ ha).symm
    · exact hpos _ ha
  obtain ⟨hbad, hdim, hVF⟩ := lemma_4_20 I.laws I.tsmooth I.section_ I.separate I.rdi I.interpret
    hU hUnz Φ hΦ hΦnz R hR hR0 hB hBdim regular (exteriorPositioningLift g ε) hFs lift
  refine ⟨B ∪ jacobianBadSet U R (exteriorPositioningLift g ε), hB.union hbad,
    rvDimLT_union I.laws hB hbad hBdim hdim, fun u hu hbu => ?_⟩
  obtain ⟨J, hJ, he⟩ := hRJ u hu (fun h => hbu (Or.inl h))
  choose a ha using fun i => rv_surjective O (u i)
  have ha' : rv O ∘ a = u := funext ha
  have hau : rv O ∘ a ∈ U := ha'.symm ▸ hu
  obtain ⟨J', hJ', hR'⟩ := hVF a hau (fun h => hbu (Or.inr (ha' ▸ h)))
  have hval := rv_vfJacobian_exteriorPositioningLift hε hsmall
    (fun i => (rv_eq_zero_iff O).not.mp (ha i ▸ hUnz u hu i)) (haff a hau) (hconst a hau) hJ'
  rw [ha', hval] at hR'
  exact ⟨J, hJ, ((he 1).mp hR').symm⟩

/-- The exterior comparison is measured on a piece with injective source labels once the
positioning lift is definable. The small exceptional set is transported back to the source tags. -/
theorem measured_iso_of_exteriorPositioningLift (I : RVAlgebraInputs S)
    (U V : MuRVObject M₀ S 2) (e : U.carrier ≃ V.carrier)
    (he : SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) fun x => (e x).val))
    (hinj : Function.Injective U.label)
    (hform : ∀ x, U.form x = V.form (e x))
    (hval : ∀ x, (∏ i, unsignedValue O (V.label (e x) i)) = ∏ i, unsignedValue O (U.label x i))
    (g : K → K → K) {ε : K} (hε : ε ≠ 0) (hsmall : O.valuation ε < 1)
    (hFs : MixedPred (O := O) (J := L) (P := P) S (I := Fin 2 ⊕ Fin 2) (R := Empty)
      (fun v _ => v ∘ Sum.inr = exteriorPositioningLift g ε (v ∘ Sum.inl)))
    (μ : U.carrier → RV O)
    (hopp : ∀ x, V.label (e x) 0 = oppositeParadigm O (U.label x 1) (μ x))
    (hpos : ∀ (a : Fin 2 → K) x, rv O ∘ a = U.label x → rv O (g (a 0) (a 1)) = V.label (e x) 1)
    (haff : ∀ (a : Fin 2 → K) x, rv O ∘ a = U.label x →
      RVAffineOn O (rv O ⁻¹' {rv O (a 0)}) (fun z => g z (a 1)) (μ x))
    (hconst : ∀ (a : Fin 2 → K) x, rv O ∘ a = U.label x →
      ∀ y, rv O y = rv O (a 1) → ∀ x, g x y = g x (a 1)) : U.Isomorphic V := by
  classical
  let A := range U.label
  have hA : isRVSet M₀ S A := definable_range_of_rvGraph U.label U.toRVObject.graph
  have hAnz : ∀ u ∈ A, ∀ i, u i ≠ 0 := by rintro _ ⟨x, rfl⟩ i; exact U.nonzero x i
  let W := setRVObject A hA hAnz
  let l : U.carrier ≃ W.carrier := Equiv.ofInjective U.label hinj
  have hl : SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) fun x => (l x).val) :=
    U.toRVObject.graph
  let Φ (u : Fin 2 → RV0 O) : Fin 2 → RV0 O :=
    if hu : u ∈ A then V.label (e (l.symm ⟨u, hu⟩)) else 0
  let slope (u : Fin 2 → RV0 O) : RV O := if hu : u ∈ A then μ (l.symm ⟨u, hu⟩) else 1
  have hΦx (x : U.carrier) : Φ (U.label x) = V.label (e x) := by
    dsimp only [Φ]
    rw [dite_eq_left (mem_range_self x)]
    exact congrArg (V.label ∘ e) (l.symm_apply_apply x)
  have hslope (x : U.carrier) : slope (U.label x) = μ x := by
    dsimp only [slope]
    rw [dite_eq_left (mem_range_self x)]
    exact congrArg μ (l.symm_apply_apply x)
  let C := rvCorrespondence U.toRVObject V.toRVObject e
  have hC : range (fun x : A => (x.val, Φ x.val)) = C := by
    ext p
    constructor
    · rintro ⟨⟨_, x, rfl⟩, rfl⟩
      exact ⟨x, Prod.ext rfl (hΦx x).symm⟩
    · rintro ⟨x, rfl⟩
      exact ⟨l x, Prod.ext rfl (hΦx x)⟩
  have hΦ : isRVSet M₀ S {w : Fin 2 ⊕ Fin 2 → RV0 O |
      w ∘ Sum.inl ∈ A ∧ w ∘ Sum.inr = Φ (w ∘ Sum.inl)} := by
    refine isRVSet_pred_congr (isRVSet_rvCorrespondence U.toRVObject V.toRVObject e he) fun w => ?_
    change (w ∘ Sum.inl, w ∘ Sum.inr) ∈ C ↔ _
    rw [← hC]
    exact ⟨fun ⟨x, ex⟩ => ⟨(show x.val = w ∘ Sum.inl from congrArg Prod.fst ex) ▸ x.property,
      (congrArg Prod.snd ex).symm.trans (congrArg Φ (congrArg Prod.fst ex))⟩,
      fun ⟨hw, ex⟩ => ⟨⟨_, hw⟩, Prod.ext rfl ex.symm⟩⟩
  have hΦnz : ∀ u ∈ A, ∀ i, Φ u i ≠ 0 := by
    rintro _ ⟨x, rfl⟩ i
    rw [hΦx]
    exact V.nonzero (e x) i
  let R (u : Fin 2 → RV0 O) (r : RV0 O) := r ≠ 0 ∧ ∃ d, NormalizedRVDet C u (Φ u) d ∧
    r * (u 0 * u 1) = (Φ u 0 * Φ u 1) * d
  have hR : isRVSet M₀ S {w : Fin 2 ⊕ Fin 1 → RV0 O | w ∘ Sum.inl ∈ A ∧ R (w ∘ Sum.inl) (w (.inr 0))} := by
    simpa only [R, Function.comp_apply, hC] using isRVSet_exteriorJacobian hΦ I
  obtain ⟨N₁, hN₁, hd₁, hchain⟩ := exists_small_normalizedJacobianChain I I.interpret
    (U := U.toRVObject) (V := V.toRVObject) (W := U.toRVObject) e e.symm he (definable_rvGraph_inverse e he)
  obtain ⟨N₂, hN₂, hd₂, hlocal⟩ := rvCorrespondence_isLocalBijectionAt I.laws I.sat I.tsmooth I.section_
    I.separate U.toRVObject V.toRVObject e he
  let N₃ := labelBoundary U.toRVObject
  have hN₃ := isRVSet_labelBoundary U.toRVObject
  have hd₃ := rvDimLT_labelBoundary I.laws I.sat U.toRVObject
  let N := N₁ ∪ (N₂ ∪ N₃)
  have hN₂₃ : isRVSet M₀ S (N₂ ∪ N₃) := hN₂.union hN₃
  have hN : isRVSet M₀ S N := hN₁.union hN₂₃
  have hNd : RVDimLT O N 2 := rvDimLT_union I.laws hN₁ hN₂₃ hd₁ (rvDimLT_union I.laws hN₂ hN₃ hd₂ hd₃)
  let B := ObjectLift.tagImage (U := U.toRVObject) (V := W) l N
  obtain ⟨hB, hBd⟩ := smallRVPreimage I.laws (U := W) (V := U.toRVObject)
    l.symm (definable_rvGraph_inverse l hl) hN hNd
  have hRJ : ∀ u ∈ A, u ∉ B → ∃ J : Residue O,
      HasNormalizedJacobian O (range fun x : A => (x.val, Φ x.val)) u (Φ u) J ∧
        ∀ t, R u t ↔ t = rvJacobian O u (Φ u) J := by
    rintro _ ⟨x, rfl⟩ hx
    have hxN : x.val ∉ N := fun hm => hx ⟨x, hm, rfl⟩
    obtain ⟨J, J', hJ⟩ := hchain x (fun hm => hxN (Or.inl hm))
    obtain ⟨E, F, f, -, hE, hF, huE, hvF, hmap, -, -, hc, -, hf⟩ :=
      hlocal x (fun hm => hxN (Or.inr (Or.inl hm)))
    rw [hC, hΦx]
    refine ⟨J, (hJ J).1.mpr rfl, ?_⟩
    have hId : HasNormalizedJacobian O (rvCorrespondence U.toRVObject U.toRVObject (e.symm ∘ e))
        (U.label x) (U.label (e.symm (e x))) 1 := by
      have hlabel (z : U.carrier) : U.label (e.symm (e z)) = U.label z ∘ (1 : Equiv.Perm (Fin 2)) := by
        rw [e.symm_apply_apply]
        rfl
      have hint := label_mem_interior U.toRVObject x (fun hm => hxN (Or.inr (Or.inr hm)))
      have hsign : ((Equiv.Perm.sign (1 : Equiv.Perm (Fin 2)) : ℤ) : Residue O) = 1 := by simp
      simpa only [hsign, rvCorrespondence, Function.comp_apply] using
        hasNormalizedJacobian_perm U.label (fun z => U.label (e.symm (e z))) 1 hlabel x (U.nonzero x) hint
    have hJnz : J ≠ 0 := by
      intro h
      have := (hJ 1).2.2.mp hId
      rw [h, mul_zero] at this
      exact one_ne_zero this
    have hd (t : RV0 O) : NormalizedRVDet C (U.label x) (V.label (e x)) t ↔ t = residueRV O J := by
      have hmem : (U.label x, V.label (e x)) ∈ C := ⟨x, rfl⟩
      rw [normalizedRVDet_iff_of_local (U.nonzero x) (V.nonzero (e x)) hmem
        ⟨E, F, hE, hF, huE, hvF, hmap, hf⟩ (hc.continuousAt (hE.mem_nhds huE))]
      exact ⟨fun ⟨j, e, hj⟩ => e.trans (congrArg (residueRV O) ((hJ j).1.mp hj)),
        fun e => ⟨J, e, (hJ J).1.mpr rfl⟩⟩
    have hp : U.label x 0 * U.label x 1 ≠ 0 := mul_ne_zero (U.nonzero x 0) (U.nonzero x 1)
    have hcalc : rvJacobian O (U.label x) (V.label (e x)) J =
        ((V.label (e x) 0 * V.label (e x) 1) * residueRV O J) / (U.label x 0 * U.label x 1) := by
      rw [rvJacobian, Fin.prod_univ_two, Fin.prod_univ_two, div_eq_mul_inv (G := RV0 O)]
      simp only [mul_assoc (G := RV0 O), mul_left_comm (G := RV0 O), mul_comm (G := RV0 O)]
    have hn : rvJacobian O (U.label x) (V.label (e x)) J ≠ 0 := by
      rw [hcalc]
      exact div_ne_zero (G₀ := RV0 O) (mul_ne_zero (mul_ne_zero (V.nonzero (e x) 0) (V.nonzero (e x) 1))
        (fun h => hJnz ((residueRV_injective O) (h.trans (residueRV_zero O).symm)))) hp
    intro t
    simp only [R, hΦx, hd, exists_eq_left]
    rw [hcalc]
    have eq := div_eq_iff (G₀ := RV0 O) (a := (V.label (e x) 0 * V.label (e x) 1) * residueRV O J)
      (c := t) hp
    exact ⟨fun h => (eq.mpr h.2.symm).symm, fun h =>
      ⟨(h.trans hcalc.symm).symm ▸ hn, (eq.mp h.symm).symm⟩⟩
  obtain ⟨B', hB', hdB', hgen⟩ := exteriorPositioningJacobian_generic I hA hAnz Φ hΦ hΦnz R hR
    (fun _ _ h => h.1 rfl) hB hBd hRJ g hε hsmall hFs slope
    (by rintro _ ⟨x, rfl⟩; rw [hΦx, hslope]; exact hopp x)
    (by rintro a ⟨x, hx⟩; rw [← hx, hΦx]; exact hpos a x hx.symm)
    (by rintro a ⟨x, hx⟩; rw [← hx, hslope]; exact haff a x hx.symm)
    (by rintro a ⟨x, hx⟩; exact hconst a x hx.symm)
  let bad := {z | ∃ h : z ∈ U.carrier, U.label ⟨z, h⟩ ∈ B'}
  refine ⟨⟨e, he, ⟨bad, isRVSet_label_preimage U.toRVObject hB',
    rvDimLT_label_preimage_small I.laws I.sat U.toRVObject hB' hdB', ?_⟩, ?_⟩⟩
  · intro x hx
    change U.carrier at x
    change ∃ J, HasNormalizedJacobian O C (U.label x) (V.label (e x)) J ∧
      U.form x = V.form (e x) * rvJacobian O (U.label x) (V.label (e x)) J
    obtain ⟨J, hJ, hval⟩ := hgen (U.label x) (mem_range_self x) (fun h => hx ⟨x.property, h⟩)
    rw [hC, hΦx] at hJ
    rw [hΦx] at hval
    exact ⟨J, hJ, by rw [hval, mul_one (V.form (e x)), hform]⟩
  · intro x
    change U.carrier at x
    change unsignedValue O (U.form x) = unsignedValue O (V.form (e x)) *
      absGammaJacobian O (U.label x) (V.label (e x))
    have hne : (∏ i, unsignedValue O (U.label x i)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => unsignedValue_ne_zero O (U.nonzero x i)
    rw [absGammaJacobian, hval, inv_mul_cancel₀ hne, mul_one, hform]

/-- The exterior comparison on a piece with injective source labels, using the least
positioning value as its definable field lift. -/
theorem measured_iso_of_exteriorPositioningMinimum (I : RVAlgebraInputs S)
    (U V : MuRVObject M₀ S 2) (e : U.carrier ≃ V.carrier)
    (he : SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) fun x => (e x).val))
    (hinj : Function.Injective U.label)
    (hform : ∀ x, U.form x = V.form (e x))
    (hval : ∀ x, (∏ i, unsignedValue O (V.label (e x) i)) = ∏ i, unsignedValue O (U.label x i))
    {J : Type*} (Q : (Fin 2 → RV0 O) → Set J) (c d : J → K) (position : K → J → K)
    (hc : (range c).Finite) (hd : (range d).Finite) (hposition : ∀ x, (range (position x)).Finite)
    (hQ : ∀ x : U.carrier, (Q (U.label x)).Nonempty)
    (hCandidates : MixedPred (O := O) (J := L) (P := P) S (I := Fin 2 ⊕ Unit) (R := Empty)
      (fun v _ => v (.inr ()) ∈ (fun q => position (v (.inl 0) + c q) q - d q) ''
        Q ![rv O (v (.inl 0)), rv O (v (.inl 1))]))
    (ε : S.carrier .vf) (hε : ε.val ≠ 0) (hsmall : O.valuation ε.val < 1)
    (μ : U.carrier → RV O)
    (hopp : ∀ x, V.label (e x) 0 = oppositeParadigm O (U.label x 1) (μ x))
    (hpos : ∀ x q, q ∈ Q (U.label x) → ∀ z, rv O (z - c q) = U.label x 0 →
      rv O (position z q - d q) = V.label (e x) 1)
    (haff : ∀ x q, q ∈ Q (U.label x) →
      RVAffineOn O {z | rv O (z - c q) = U.label x 0} (fun z => position z q) (μ x)) :
    U.Isomorphic V := by
  let g := exteriorPositioningMinimum Q c d position
  have hFs := mixedPred_exteriorPositioningLift I.interpret g ε
    (mixedPred_exteriorPositioningMinimum I.interpret Q c d position hCandidates)
  refine measured_iso_of_exteriorPositioningLift I U V e he hinj hform hval g hε hsmall hFs μ hopp ?_ ?_ ?_
  · intro a x hx
    have hlabel : (![rv O (a 0), rv O (a 1)] : Fin 2 → RV0 O) = U.label x := by
      funext i
      fin_cases i
      · exact congrFun hx 0
      · exact congrFun hx 1
    obtain ⟨q, hq, he⟩ := (exteriorPositioningMinimum_isLeast Q c d position hc hd hposition
      (hlabel.symm ▸ hQ x)).1
    have hq' : q ∈ Q (U.label x) := hlabel ▸ hq
    change rv O (exteriorPositioningMinimum Q c d position (a 0) (a 1)) = _
    rw [← he]
    apply hpos x q hq'
    rw [add_sub_cancel_right]
    exact congrFun hx 0
  · intro a x hx
    have hlabel : (![rv O (a 0), rv O (a 1)] : Fin 2 → RV0 O) = U.label x := by
      funext i
      fin_cases i
      · exact congrFun hx 0
      · exact congrFun hx 1
    refine exteriorPositioningMinimum_rvAffineOn Q c d position hc hd hposition (hlabel.symm ▸ hQ x) ?_
    intro q hq
    rw [hlabel] at hq
    rw [show rv O (a 0) = U.label x 0 from congrFun hx 0]
    exact haff x q hq
  · intro a x _ y hy z
    exact exteriorPositioningMinimum_eq_of_rv_eq Q c d position z hy

end GenericJacobian

end IntegrationTCVF.Section5

/-! ## Transfer of finite injective-label partitions -/

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {O : ValuationSubring K} [hO : Fact (IsOrderConvex O)]
  {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)} {k : ℕ}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

/-- An injective-label restriction and its image under a definable equivalence. -/
structure MatchedRVLabelPiece (U V : MuRVObject M₀ S k) (e : U.carrier ≃ V.carrier)
    (he : SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) fun x => (e x).val)) where
  carrier : Set (Fin U.arity → RV0 O)
  definable : isRVSet M₀ S carrier
  subset : carrier ⊆ U.carrier
  injective : Set.InjOn U.label {x : U.carrier | x.val ∈ carrier}

namespace MatchedRVLabelPiece

variable {U V : MuRVObject (canonicalStructure (L := L) O hO.out P) S k}
  {e : U.carrier ≃ V.carrier}
  {he : SortedDefinableOver (canonicalStructure (L := L) O hO.out P) S.carrier
    (rvGraph (X := CanonicalSort O) fun x => (e x).val)}
  (p : MatchedRVLabelPiece U V e he)

@[expose] def source : MuRVObject M₀ S k := U.restrict p.carrier p.definable p.subset

@[expose] def sourcePoint (x : p.source.carrier) : U.carrier :=
  ⟨x.val,p.subset x.property⟩

@[expose] def map (x : p.carrier) : Fin V.arity → RV0 O := (e (p.sourcePoint x)).val

theorem map_definable :
    SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) p.map) :=
  rvGraph_restrict p.subset (fun x => (e x).val) he p.definable

theorem map_injective : Function.Injective p.map :=
  fun _ _ h => Subtype.ext (congrArg (fun z : U.carrier => z.val) (e.injective (Subtype.ext h)))

@[expose] def target : MuRVObject M₀ S k :=
  V.restrict (range p.map) (definable_range_of_rvGraph
      (M := M₀) (A := S.carrier) (X := CanonicalSort O) p.map p.map_definable)
    (by rintro _ ⟨x,rfl⟩; exact (e (p.sourcePoint x)).property)

@[expose] def targetPoint (y : p.target.carrier) : V.carrier := by
  refine ⟨y.val,?_⟩
  obtain ⟨x,hx⟩ := y.property
  exact hx ▸ (e (p.sourcePoint x)).property

@[expose] def equiv : p.source.carrier ≃ p.target.carrier :=
  Equiv.ofInjective p.map p.map_injective

theorem equiv_definable :
    SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) fun x => (p.equiv x).val) :=
  p.map_definable

theorem equiv_val (x : p.source.carrier) : (p.equiv x).val = (e (p.sourcePoint x)).val :=
  rfl

theorem label_injective : Function.Injective p.source.label :=
  restrict_label_injective U.toRVObject (hsub := p.subset) p.injective

theorem source_label (x : p.source.carrier) : p.source.label x = U.label (p.sourcePoint x) := rfl

theorem target_label (y : p.target.carrier) : p.target.label y = V.label (p.targetPoint y) :=
  congrArg V.label (Subtype.ext rfl)

theorem source_form (x : p.source.carrier) : p.source.form x = U.form (p.sourcePoint x) := rfl

theorem target_form (y : p.target.carrier) : p.target.form y = V.form (p.targetPoint y) :=
  congrArg V.form (Subtype.ext rfl)

end MatchedRVLabelPiece

/-- Equality of the matched pieces with injective source labels implies equality of the two classes. -/
theorem lpcls_eq_of_injective_label_pieces (I : RVAlgebraInputs S)
    (U V : MuRVObject M₀ S k) (e : U.carrier ≃ V.carrier)
    (he : SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) fun x => (e x).val))
    (compare : ∀ p : MatchedRVLabelPiece U V e he,
      (muRV M₀ S).lpcls p.source = (muRV M₀ S).lpcls p.target) :
    (muRV M₀ S).lpcls U = (muRV M₀ S).lpcls V := by
  obtain ⟨n,Q,hQ,disj,cover,inj⟩ := exists_label_partition I.sat U.toRVObject
  let p (i : Fin n) : MatchedRVLabelPiece U V e he :=
    ⟨Q i,hQ i,cover ▸ subset_iUnion Q i,inj i⟩
  let R (i : Fin n) := (p i).target.carrier
  have hR (i : Fin n) : isRVSet M₀ S (R i) := (p i).target.definable
  have scov : ⋃ i, R i = V.carrier := by
    refine Subset.antisymm (iUnion_subset (fun i y hy => ((p i).targetPoint ⟨y,hy⟩).property)) ?_
    intro y hy
    let x := e.symm ⟨y,hy⟩
    have hx : x.val ∈ ⋃ i, Q i := cover.symm ▸ x.property
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    refine mem_iUnion.mpr ⟨i,⟨⟨x.val,hi⟩,?_⟩⟩
    exact congrArg Subtype.val (e.apply_symm_apply ⟨y,hy⟩)
  have sdisj : Pairwise fun i j => Disjoint (R i) (R j) := by
    intro i j hij
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x,rfl⟩ ⟨y,hy⟩
    have hxy : y.val = x.val := congrArg Subtype.val (e.injective (Subtype.ext hy))
    exact Set.disjoint_left.mp (disj hij) x.property (hxy ▸ y.property)
  rw [lpcls_rv_partition I U Q hQ disj cover,lpcls_rv_partition I V R hR sdisj scov]
  exact Finset.sum_congr rfl fun i _ => compare (p i)

end IntegrationTCVF.Section5

/-! ## Measured comparisons on exterior pieces -/

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Fam" => RetainedFieldFamily M₀ S
local notation "Pt" => fun (n : ℕ) (I : Type) => PreparationPoint O (Fin n) I
attribute [local instance] Preorder.topology
open scoped IntegrationTCVF.Section3

variable {m n k : ℕ} {kind : SpecialKind}

namespace ContractionPair

/-- A definable matching on exterior-focus tags has equal measured classes if the selected
labels are those of the two affine projection discs. The source labels and old tags may
occupy any fixed coordinates of its presentation. -/
theorem exterior_classes_of_coordinate_matching
    {A : ContractionPair S 2 m 0} {G : TwoCellFamily A.nonproductFamily} {B : TwoCellCenterData G}
    (I : RVAlgebraInputs S) (head : HeadPreparationHypotheses (L := L) O hO.out P S)
    (ε : S.carrier .vf) (hε : ε.val ≠ 0) (small : O.valuation ε.val < 1)
    (U V : MuRVObject M₀ S 2) (e : U.carrier ≃ V.carrier)
    (he : SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) fun x => (e x).val))
    (ix : Fin 2 → Fin U.arity) (old : A.graphFamily.tags → Fin U.arity)
    (hlabel : ∀ x, U.label x = x.val ∘ ix)
    (hform : ∀ x, U.form x = V.form (e x))
    (hq : ∀ x : U.carrier, x.val ∘ old ∈ BalancedTagGeometry.exteriorTags B)
    (hpar : ∀ x, U.label x 1 = G.paradigm (x.val ∘ old))
    (hopp : ∀ x, V.label (e x) 0 = B.opposite (x.val ∘ old))
    (hpoint : ∀ x : U.carrier, let q := x.val ∘ old
      ∃ y, (y,q) ∈ A.nonproductFamily.factorProjection 0 ∧
        rv O (y - B.centerD q) = U.label x 0 ∧ rv O (G.position y q - B.centerE q) = V.label (e x) 1) :
    (muRV M₀ S).lpcls U = (muRV M₀ S).lpcls V := by
  let : Finite A.nonproductFamily.tags := A.nonproductFamily.finiteTags
  have hc : (range B.centerD).Finite :=
    finite_tagged_center_range O hO.out P S head hε small (n := 0) (fun _ => B.centerD)
      (tag_function_mixed_graph B.centerD id B.centerDDef) Fin.elim0
  have hd : (range B.centerE).Finite :=
    finite_tagged_center_range O hO.out P S head hε small (n := 0) (fun _ => B.centerE)
      (tag_function_mixed_graph B.centerE id B.centerEDef) Fin.elim0
  have hposition (x : K) : (range (G.position x)).Finite :=
    finite_tagged_center_range O hO.out P S head hε small (fun a => G.position (a 0))
      G.positionDef (fun _ => x)
  refine lpcls_eq_of_injective_label_pieces I U V e he fun p =>
    GradedScissors.lpcls_eq_of_iso (C := muRV M₀ S) ?_
  let q (x : p.source.carrier) := x.val ∘ old
  let H (x : p.source.carrier) : A.BalancedTagGeometry B (q x) :=
    Classical.choice (exists_balancedTagGeometry B (hq (p.sourcePoint x)).1)
  have lU (x : p.source.carrier) : p.source.label x = x.val ∘ ix :=
    (p.source_label x).trans (hlabel (p.sourcePoint x))
  have ep (x : p.source.carrier) : p.targetPoint (p.equiv x) = e (p.sourcePoint x) :=
    Subtype.ext (p.equiv_val x)
  have lV (x : p.source.carrier) :
      p.target.label (p.equiv x) = V.label (e (p.sourcePoint x)) :=
    (p.target_label (p.equiv x)).trans (congrArg V.label (ep x))
  have hform' (x : p.source.carrier) : p.source.form x = p.target.form (p.equiv x) := by
    rw [p.source_form, p.target_form, ep]
    exact hform (p.sourcePoint x)
  have data (x : p.source.carrier) :
      p.target.label (p.equiv x) 0 = oppositeParadigm O (p.source.label x 1) (H x).slope ∧
      openDisc O (H x).source (H x).radius = {z | rv O (z - B.centerD (q x)) = p.source.label x 0} ∧
      (∀ z, rv O (z - B.centerD (q x)) = p.source.label x 0 →
        rv O (G.position z (q x) - B.centerE (q x)) = p.target.label (p.equiv x) 1) ∧
      unsignedValue O (p.target.label (p.equiv x) 0) * unsignedValue O (p.target.label (p.equiv x) 1) =
        unsignedValue O (p.source.label x 0) * unsignedValue O (p.source.label x 1) := by
    rw [p.source_label, lV]
    obtain ⟨y, hy, h₀, h₁⟩ := hpoint (p.sourcePoint x)
    exact balanced_exterior_prepared_label_data (hq (p.sourcePoint x)) (H x)
      (hpar (p.sourcePoint x)) (hopp (p.sourcePoint x)) hy h₀ h₁
  let D := exteriorCandidatesOfIndices p.carrier ix old
  have same (x : p.source.carrier) (r : A.graphFamily.tags → RV0 O)
      (hr : r ∈ D (p.source.label x)) : r = q x := by
    obtain ⟨s, ⟨hs, hl⟩, rfl⟩ := hr
    let z : p.source.carrier := ⟨s, hs⟩
    exact congrArg q (p.label_injective ((lU z).trans hl))
  refine measured_iso_of_exteriorPositioningMinimum I p.source p.target p.equiv p.equiv_definable
    p.label_injective hform' ?_ D B.centerD B.centerE G.position
    hc hd hposition ?_ (exteriorCandidateValuesOfIndices_definable B I.interpret p.carrier p.definable ix old)
    ε hε small (fun x => (H x).slope) (fun x => (data x).1) ?_ ?_
  · intro x
    rw [Fin.prod_univ_two, Fin.prod_univ_two]
    exact (data x).2.2.2
  · intro x
    exact ⟨q x, x.val, ⟨x.property, (lU x).symm⟩, rfl⟩
  · intro x r hr z hz
    rw [same x r hr] at hz ⊢
    exact (data x).2.2.1 z hz
  · intro x r hr
    rw [same x r hr, ← (data x).2.1]
    exact (H x).affine

namespace PositionedTerminals

variable {A : ContractionPair S 2 m 0} {G : TwoCellFamily A.nonproductFamily}
  {B : TwoCellCenterData G} (T : A.PositionedTerminals (kind := kind) B)

theorem exterior_piece_classes_of_read_forms
    (I : RVAlgebraInputs S) (head : HeadPreparationHypotheses (L := L) O hO.out P S)
    {w : (A.graphFamily.tags → RV0 O) → RV0 O} (hform : T.ReadsForms w)
    (ε : S.carrier .vf) (hε : ε.val ≠ 0) (small : O.valuation ε.val < 1) :
    (muRV M₀ S).lpcls (T.src.tagPiece (BalancedTagGeometry.exteriorTags B)
      (BalancedTagGeometry.exteriorTags_definable B)) =
    (muRV M₀ S).lpcls (T.dst.tagPiece (BalancedTagGeometry.exteriorTags B)
      (BalancedTagGeometry.exteriorTags_definable B)) := by
  let Q := BalancedTagGeometry.exteriorTags B
  let hQ := BalancedTagGeometry.exteriorTags_definable B
  let U := T.src.tagPiece Q hQ
  let V := T.dst.tagPiece Q hQ
  obtain ⟨e, he, hm⟩ := T.exists_piece_matching head Q hQ
  refine exterior_classes_of_coordinate_matching I head ε hε small U V e he
    (T.src.index.symm ∘ Sum.inl) (T.src.index.symm ∘ Sum.inr) (fun x => T.src.piece_label x)
    (fun x => T.piece_forms_eq hform x (e x) (hm x).1)
    (fun x => x.property.2) ?_ ?_ ?_
  · intro x
    rw [T.src.piece_label]
    exact ((T.mem_src_nonproduct x.property.2.1).mp x.property.1.1).2
  · intro x
    have hold := (hm x).1
    have hq : T.dst.old (e x).val ∉ A.graphFamily.productFibers := hold ▸ x.property.2.1
    rw [T.dst.piece_label]
    exact (((T.mem_dst_nonproduct hq).mp (e x).property.1.1).2).trans (congrArg B.opposite hold.symm)
  · intro x
    obtain ⟨y, hy, h₁, h₀⟩ := (hm x).2.elim (fun hp => (x.property.2.1 hp.1).elim) And.right
    rw [T.src.piece_label, T.dst.piece_label]
    exact ⟨y, hy, h₀, h₁⟩

theorem exterior_piece_classes
    (I : RVAlgebraInputs S) (head : HeadPreparationHypotheses (L := L) O hO.out P S)
    {w : RV0 O} (hw : ∀ p ∈ A.carrier, A.form p = w)
    (ε : S.carrier .vf) (hε : ε.val ≠ 0) (small : O.valuation ε.val < 1) :
    (muRV M₀ S).lpcls (T.src.tagPiece (BalancedTagGeometry.exteriorTags B)
      (BalancedTagGeometry.exteriorTags_definable B)) =
    (muRV M₀ S).lpcls (T.dst.tagPiece (BalancedTagGeometry.exteriorTags B)
      (BalancedTagGeometry.exteriorTags_definable B)) :=
  T.exterior_piece_classes_of_read_forms I head (T.readsForms_of_const hw) ε hε small

end PositionedTerminals
end ContractionPair
end IntegrationTCVF.Section5

/-! ## Doubly bounded comparisons of measured pieces -/

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
open scoped IntegrationTCVF.Section3

variable {k m : ℕ}

namespace MatchedRVLabelPiece

variable {U V : (muRVdb (canonicalStructure (L := L) O hO.out P) S).Obj k} {e : U.1.carrier ≃ V.1.carrier}
  {he : SortedDefinableOver (canonicalStructure (L := L) O hO.out P) S.carrier (rvGraph (X := CanonicalSort O) fun x => (e x).val)}
  (p : MatchedRVLabelPiece U.1 V.1 e he)

/-- The source label piece inherits the bound of its ambient object. -/
@[expose] def sourceDb : (muRVdb M₀ S).Obj k :=
  ⟨p.source, MuRVObject.restrict_isDoublyBounded U.2 p.carrier p.definable p.subset⟩

/-- The image label piece inherits the bound of the target object. -/
@[expose] def targetDb : (muRVdb M₀ S).Obj k :=
  ⟨p.target, MuRVObject.restrict_isDoublyBounded V.2 _ _ _⟩

end MatchedRVLabelPiece

/-- Equality on the same finite matched label pieces compares the doubly bounded classes. -/
theorem lpcls_rvdb_eq_of_injective_label_pieces (I : RVAlgebraInputs S)
    (U V : (muRVdb M₀ S).Obj k) (e : U.1.carrier ≃ V.1.carrier)
    (he : SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) fun x => (e x).val))
    (compare : ∀ p : MatchedRVLabelPiece U.1 V.1 e he,
      (muRVdb M₀ S).lpcls (p.sourceDb (U := U) (V := V)) =
        (muRVdb M₀ S).lpcls (p.targetDb (U := U) (V := V))) :
    (muRVdb M₀ S).lpcls U = (muRVdb M₀ S).lpcls V := by
  apply (muRVdb_lpcls_eq_iff I).mpr
  apply (muRV_lpcls_eq_iff I).mp
  refine lpcls_eq_of_injective_label_pieces I U.1 V.1 e he fun p => ?_
  exact (muRV_lpcls_eq_iff I).mpr ((muRVdb_lpcls_eq_iff I).mp (compare p))

/-- A capped piece with finitely many values in one coordinate is small.
A definable matching on it is measured when it preserves the total weights. -/
theorem measured_iso_of_finite_coordinate
    (I : RVAlgebraInputs S) (U V : MuRVObject M₀ S 2) (e : U.carrier ≃ V.carrier)
    (he : SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) fun x => (e x).val))
    (i : Fin 2) (finite : (range fun x => U.label x i).Finite)
    (hform : ∀ x, U.form x = V.form (e x))
    (hweight : ∀ x, (∏ j, unsignedValue O (V.label (e x) j)) = ∏ j, unsignedValue O (U.label x j)) :
    U.Isomorphic V := by
  let := rvLinearOrder O hO.out
  let := rv_denselyOrdered (O := O) hO.out
  have hinterior : interior (range U.label) = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun u hu => ?_
    obtain ⟨a, b, hab, hbox⟩ := (IntegrationTCVF.Section3.mem_interior_iff_box _ _).mp hu
    have hsub : Set.Ioo (a i) (b i) ⊆ range (fun x => U.label x i) := by
      intro z hz
      have h := hbox (Function.update u i z) fun j => by
        rcases eq_or_ne j i with rfl | hj
        · rw [Function.update_self]
          exact hz
        · rw [Function.update_of_ne hj]
          exact hab j
      obtain ⟨x, hx⟩ := h
      exact ⟨x, (congrFun hx i).trans (Function.update_self _ _ _)⟩
    exact (Set.Ioo_infinite ((hab i).1.trans (hab i).2)).not_finite (finite.subset hsub)
  have hdim : RVDimLT O U.carrier 2 := by
    apply RVDimLT.mono O (rvDimLT_labelBoundary I.laws I.sat U.toRVObject)
    intro x hx
    change ∃ h : x ∈ U.carrier, U.label ⟨x,h⟩ ∈ range U.label \ interior (range U.label)
    rw [hinterior, Set.sdiff_empty]
    exact ⟨hx, mem_range_self _⟩
  refine ⟨⟨e, he, ⟨U.carrier, U.definable, hdim, fun x hx => (hx x.property).elim⟩, fun x => ?_⟩⟩
  change unsignedValue O (U.form x) = unsignedValue O (V.form (e x)) *
    absGammaJacobian O (U.label x) (V.label (e x))
  have hn : (∏ j, unsignedValue O (U.label x j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => unsignedValue_ne_zero O (U.nonzero x j)
  rw [hform x, absGammaJacobian, hweight x, inv_mul_cancel₀ hn, mul_one]

namespace ContractionPair

/-- The measured degree-two part of a proper terminal object is doubly bounded. -/
theorem proper_terminal_measured_bound (A : ContractionPair S 2 m 0) {σ : Equiv.Perm (Fin 2)}
    (C : StandardContraction .proper A.graphFamily σ) : (A.measured C).IsDoublyBounded :=
  proper_measured_bounded A C

section TagPieces

variable {A : ContractionPair S 2 m 0} {σ τ : Equiv.Perm (Fin 2)}
  {kind : SpecialKind} (C : StandardContraction kind A.graphFamily σ)
  (D : StandardContraction kind A.graphFamily τ)

/-- Cut the measured terminal object by its old tags at fixed terminal coordinates. -/
@[expose] def terminalTagPiece (old : A.graphFamily.tags → Fin C.arity)
    (Q : Set (A.graphFamily.tags → RV0 O)) (hQ : isRVSet M₀ S Q) : MuRVObject M₀ S 2 :=
  (A.measured C).restrict {t ∈ (A.measured C).carrier | t ∘ old ∈ Q}
    ((A.measured C).definable.inter (isRVSet_precomp old hQ)) inter_subset_left

/-- A point of a tag cut, regarded as a point of the full measured terminal object. -/
@[expose] def terminalTagPiecePoint {old : A.graphFamily.tags → Fin C.arity}
    {Q : Set (A.graphFamily.tags → RV0 O)} {hQ : isRVSet M₀ S Q}
    (x : (terminalTagPiece C old Q hQ).carrier) : (A.measured C).carrier :=
  ⟨x.val, x.property.1⟩

theorem terminalTagPiece_label {old : A.graphFamily.tags → Fin C.arity}
    {Q : Set (A.graphFamily.tags → RV0 O)} {hQ : isRVSet M₀ S Q}
    (x : (terminalTagPiece C old Q hQ).carrier) :
    (terminalTagPiece C old Q hQ).label x = x.val ∘ C.labelIndex :=
  measured_label_eq A C (terminalTagPiecePoint C x)

theorem terminalTagPiece_form {old : A.graphFamily.tags → Fin C.arity}
    {Q : Set (A.graphFamily.tags → RV0 O)} {hQ : isRVSet M₀ S Q}
    (x : (terminalTagPiece C old Q hQ).carrier) {w : RV0 O} (hw : ∀ p ∈ A.carrier, A.form p = w) :
    (terminalTagPiece C old Q hQ).form x = w :=
  measured_form_of_const A hw C (terminalTagPiecePoint C x)

/-- A terminal equivalence preserving the old tags restricts to each tag cut. -/
theorem terminalTagPiece_equiv
    (oldC : A.graphFamily.tags → Fin C.arity) (oldD : A.graphFamily.tags → Fin D.arity)
    (e : (A.measured C).carrier ≃ (A.measured D).carrier)
    (he : SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) fun x => (e x).val))
    (hold : ∀ x, x.val ∘ oldC = (e x).val ∘ oldD)
    (Q : Set (A.graphFamily.tags → RV0 O)) (hQ : isRVSet M₀ S Q) :
    ∃ f : (terminalTagPiece C oldC Q hQ).carrier ≃ (terminalTagPiece D oldD Q hQ).carrier,
      SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) fun x => (f x).val) ∧
      ∀ x, (f x).val = (e (terminalTagPiecePoint C x)).val := by
  let U := terminalTagPiece C oldC Q hQ
  let V := terminalTagPiece D oldD Q hQ
  let f : U.carrier ≃ V.carrier := {
    toFun x := ⟨(e (terminalTagPiecePoint C x)).val, (e (terminalTagPiecePoint C x)).property,
      hold (terminalTagPiecePoint C x) ▸ x.property.2⟩
    invFun y := ⟨(e.symm (terminalTagPiecePoint D y)).val, (e.symm (terminalTagPiecePoint D y)).property, by
      have h := hold (e.symm (terminalTagPiecePoint D y))
      rw [e.apply_symm_apply] at h
      exact h.symm ▸ y.property.2⟩
    left_inv x := Subtype.ext (congrArg (fun t : (A.measured C).carrier => t.val)
      (e.symm_apply_apply (terminalTagPiecePoint C x)))
    right_inv y := Subtype.ext (congrArg (fun t : (A.measured D).carrier => t.val)
      (e.apply_symm_apply (terminalTagPiecePoint D y))) }
  exact ⟨f, rvGraph_restrict inter_subset_left (fun x => (e x).val) he U.definable, fun _ => rfl⟩

private theorem terminalTagPiece_partition (I : RVAlgebraInputs S)
    (old : A.graphFamily.tags → Fin C.arity) {r : ℕ}
    (Q : Fin r → Set (A.graphFamily.tags → RV0 O)) (hQ : ∀ i, isRVSet M₀ S (Q i))
    (hd : Pairwise fun i j => Disjoint (Q i) (Q j)) (hc : ∀ q, ∃ i, q ∈ Q i) :
    (muRV M₀ S).lpcls (A.measured C) = ∑ i, (muRV M₀ S).lpcls (terminalTagPiece C old (Q i) (hQ i)) := by
  let U := A.measured C
  let R (i : Fin r) : Set (Fin U.arity → RV0 O) := {t ∈ U.carrier | t ∘ old ∈ Q i}
  have hR (i : Fin r) : isRVSet M₀ S (R i) := (terminalTagPiece C old (Q i) (hQ i)).definable
  have disj : Pairwise fun i j => Disjoint (R i) (R j) :=
    fun _ _ hij => Set.disjoint_left.mpr fun _ h h' => Set.disjoint_left.mp (hd hij) h.2 h'.2
  have cover : (⋃ i, R i) = U.carrier := by
    ext t
    rw [mem_iUnion]
    exact ⟨fun ⟨_, h⟩ => h.1, fun h => (hc (t ∘ old)).imp (fun _ hq => ⟨h, hq⟩)⟩
  exact lpcls_rv_partition I U R hR disj cover

end TagPieces

/-- Comparison on the three geometric tag cuts assembles the proper order equality. -/
theorem proper_orders_of_tag_piece_classes (I : RVAlgebraInputs S)
    {A : ContractionPair S 2 m 0} {G : TwoCellFamily A.nonproductFamily}
    (C : StandardContraction .proper A.graphFamily order21)
    (D : StandardContraction .proper A.graphFamily order12)
    (oldC : A.graphFamily.tags → Fin C.arity) (oldD : A.graphFamily.tags → Fin D.arity)
    (B : TwoCellCenterData G)
    (product : (muRV M₀ S).lpcls (terminalTagPiece C oldC A.graphFamily.productFibers
        A.graphFamily.productFibers_definable) =
      (muRV M₀ S).lpcls (terminalTagPiece D oldD A.graphFamily.productFibers A.graphFamily.productFibers_definable))
    (inside : (muRV M₀ S).lpcls (terminalTagPiece C oldC (BalancedTagGeometry.insideTags B)
        (BalancedTagGeometry.insideTags_definable B)) =
      (muRV M₀ S).lpcls (terminalTagPiece D oldD (BalancedTagGeometry.insideTags B)
        (BalancedTagGeometry.insideTags_definable B)))
    (exterior : (muRV M₀ S).lpcls (terminalTagPiece C oldC (BalancedTagGeometry.exteriorTags B)
        (BalancedTagGeometry.exteriorTags_definable B)) =
      (muRV M₀ S).lpcls (terminalTagPiece D oldD (BalancedTagGeometry.exteriorTags B)
        (BalancedTagGeometry.exteriorTags_definable B))) : A.HasEqualMeasuredOrdersDb := by
  let Q : Fin 3 → Set (A.graphFamily.tags → RV0 O) :=
    ![A.graphFamily.productFibers, BalancedTagGeometry.insideTags B, BalancedTagGeometry.exteriorTags B]
  have hQ (i : Fin 3) : isRVSet M₀ S (Q i) := by
    fin_cases i
    · exact A.graphFamily.productFibers_definable
    · exact BalancedTagGeometry.insideTags_definable B
    · exact BalancedTagGeometry.exteriorTags_definable B
  have hd : Pairwise fun i j => Disjoint (Q i) (Q j) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun q hi hj => ?_
    fin_cases i <;> fin_cases j
    · exact hij rfl
    · exact hj.1 hi
    · exact hj.1 hi
    · exact hi.1 hj
    · exact hij rfl
    · exact hj.2 hi.2
    · exact hi.1 hj
    · exact hi.2 hj.2
    · exact hij rfl
  have hc (q) : ∃ i, q ∈ Q i := by
    by_cases hp : q ∈ A.graphFamily.productFibers
    · exact ⟨0, hp⟩
    by_cases hi : (B.centerD q,q) ∈ A.nonproductFamily.factorProjection 0
    · exact ⟨1, hp, hi⟩
    · exact ⟨2, hp, hi⟩
  refine ⟨D, C, proper_terminal_measured_bound A D, proper_terminal_measured_bound A C,
    (muRVdb_lpcls_eq_iff I).mpr ((muRV_lpcls_eq_iff I).mp ?_)⟩
  symm
  rw [terminalTagPiece_partition C I oldC Q hQ hd hc, terminalTagPiece_partition D I oldD Q hQ hd hc]
  refine Finset.sum_congr rfl fun i _ => ?_
  fin_cases i
  · exact product
  · exact inside
  · exact exterior

namespace TwoCellTerminal

variable {A : ContractionPair S 2 m 0} {σ : Equiv.Perm (Fin 2)}
  {C : StandardContraction .proper A.graphFamily σ} (T : A.TwoCellTerminal C)

/-- A tag restriction of a proper terminal object with its inherited bound. -/
@[expose] def tagPieceDb (Q : Set (A.graphFamily.tags → RV0 O)) (hQ : isRVSet M₀ S Q) :
    (muRVdb M₀ S).Obj 2 :=
  ⟨T.tagPiece Q hQ, MuRVObject.restrict_isDoublyBounded (proper_terminal_measured_bound A C) _ _ _⟩

/-- A finite partition by old tags cuts the class of a proper terminal object. -/
theorem piece_class_partitionDb (I : RVAlgebraInputs S) {r : ℕ}
    (Q : Fin r → Set (A.graphFamily.tags → RV0 O)) (hQ : ∀ i, isRVSet M₀ S (Q i))
    (hd : Pairwise fun i j => Disjoint (Q i) (Q j)) (hc : ∀ q, ∃ i, q ∈ Q i) :
    (muRVdb M₀ S).lpcls ⟨A.measured C, proper_terminal_measured_bound A C⟩ =
      ∑ i, (muRVdb M₀ S).lpcls (T.tagPieceDb (Q i) (hQ i)) := by
  let U : (muRVdb M₀ S).Obj 2 := ⟨A.measured C, proper_terminal_measured_bound A C⟩
  let D (i : Fin r) : Set (Fin U.1.arity → RV0 O) := U.1.carrier ∩ T.old ⁻¹' Q i
  have defD (i : Fin r) : isRVSet M₀ S (D i) := (T.tagPiece (Q i) (hQ i)).definable
  have disj : Pairwise fun i j => Disjoint (D i) (D j) :=
    fun _ _ hij => Set.disjoint_left.mpr fun _ h h' => Set.disjoint_left.mp (hd hij) h.2 h'.2
  have cover : (⋃ i, D i) = U.1.carrier := by
    ext t
    rw [mem_iUnion]
    exact ⟨fun ⟨_, h⟩ => h.1, fun h => (hc (T.old t)).imp (fun _ hq => ⟨h, hq⟩)⟩
  exact lpcls_rvdb_partition I U D defD disj cover

end TwoCellTerminal

namespace PositionedTerminals

variable {A : ContractionPair S 2 m 0} {G : TwoCellFamily A.nonproductFamily}
  {B : TwoCellCenterData G} (T : A.PositionedTerminals (kind := .proper) B)

/-- The exterior-focus comparison also holds with the bounds of the proper terminal objects. -/
theorem exterior_piece_classesDb (I : RVAlgebraInputs S)
    (head : HeadPreparationHypotheses (L := L) O hO.out P S)
    {w : RV0 O} (hw : ∀ p ∈ A.carrier, A.form p = w)
    (ε : S.carrier .vf) (hε : ε.val ≠ 0) (small : O.valuation ε.val < 1) :
    (muRVdb M₀ S).lpcls (T.src.tagPieceDb (BalancedTagGeometry.exteriorTags B)
      (BalancedTagGeometry.exteriorTags_definable B)) =
    (muRVdb M₀ S).lpcls (T.dst.tagPieceDb (BalancedTagGeometry.exteriorTags B)
      (BalancedTagGeometry.exteriorTags_definable B)) :=
  (muRVdb_lpcls_eq_iff I).mpr ((muRV_lpcls_eq_iff I).mp (T.exterior_piece_classes I head hw ε hε small))

include T in
/-- Proper positioned terminal runs compare after partitioning by the fiber shape and focus. -/
theorem proper_order_classes_of_pieces (I : RVAlgebraInputs S)
    (head : HeadPreparationHypotheses (L := L) O hO.out P S)
    {w : RV0 O} (hw : ∀ p ∈ A.carrier, A.form p = w)
    (ε : S.carrier .vf) (hε : ε.val ≠ 0) (small : O.valuation ε.val < 1) :
    A.HasEqualMeasuredOrdersDb := by
  exact proper_orders_of_tag_piece_classes I T.first T.second
    (T.src.index.symm ∘ Sum.inr) (T.dst.index.symm ∘ Sum.inr) B
    ((muRV_lpcls_eq_iff I).mpr (T.product_piece_iso I head hw))
    ((muRV_lpcls_eq_iff I).mpr (T.inside_piece_iso I head hw hε small
      (BalancedTagGeometry.insideTags B) (BalancedTagGeometry.insideTags_definable B) (fun _ h => h)))
    (T.exterior_piece_classes I head hw ε hε small)

end PositionedTerminals

end ContractionPair

end IntegrationTCVF.Section5
