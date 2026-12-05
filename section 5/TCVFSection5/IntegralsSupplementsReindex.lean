module

public import TCVFSection5.Integrals
public import TCVFSection5.IntegralsGamma
public import TCVFSection5.DefFnRight
public import TCVFSection5.DefinableFunctions
import TCVFSection4.CovariantRestriction
import all TCVFSection4.DiamondComposition

/-! Geometric reindexing between proper invariant sets. -/

public section
noncomputable section

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)} {n : ℕ}

local instance instGeometricReindexTopology : TopologicalSpace K := Preorder.topology K

local notation "Point[" r "]" => (Fin n → K) × (Fin r → RV0 O)

/-- A relatively unary definable bijection with continuous field fibers and proper covariance. -/
structure GeometricDiamondStep (S : SortedSubstructure (canonicalStructure (L := L) O hO.out P))
    {r s : ℕ} (U : Set Point[r]) (V : Set Point[s]) (f : Point[r] → Point[s]) : Prop where
  unary : IsUnaryStepOn (O := O) U f
  injOn : InjOn f U
  image : f '' U = V
  graph : MixedPred S (GraphOn U f)
  cont : ∀ t t', ContinuousOn (fiberMap f t) (fiberDom U f t t')
  covariant : IsProperCovariant (L := L) O P U f

/-- Composites of geometric diamond steps between proper invariant sets. -/
inductive GeometricDiamondChain
    (S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)) :
    {r s : ℕ} → Set Point[r] → Set Point[s] → (Point[r] → Point[s]) → Prop
  | refl {r : ℕ} {U : Set Point[r]} (hU : IsProperInvariant O U)
      (hdef : MixedPred S (fun v t => (v, t) ∈ U)) :
      GeometricDiamondChain S U U id
  | cons {r s t : ℕ} {U : Set Point[r]} {V : Set Point[s]} {W : Set Point[t]}
      {f : Point[r] → Point[s]} {g : Point[s] → Point[t]}
      (hU : IsProperInvariant O U) (step : GeometricDiamondStep S U V f)
      (tail : GeometricDiamondChain S V W g) : GeometricDiamondChain S U W (g ∘ f)

/-- A pure field reindexing induced by a chain of geometric diamond steps. -/
@[expose] def IsGeometricDiamondReindex {A B : Set (Fin n → K)} (φ : DefFnBijection S B A) : Prop :=
  ∃ f : Point[0] → Point[0], GeometricDiamondChain S {p | p.1 ∈ B} {p | p.1 ∈ A} f ∧
    ∀ b ∈ B, (f (b, Fin.elim0)).1 = φ.map b

private theorem GeometricDiamondChain.geometry {F : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P F) {r s : ℕ} {U : Set Point[r]} {V : Set Point[s]}
    {f : Point[r] → Point[s]} (chain : GeometricDiamondChain S U V f) :
    IsProperInvariant O U ∧ IsProperInvariant O V ∧ BijOn f U V ∧
      MixedPred S (GraphOn U f) ∧
      (∀ t u, ContinuousOn (fiberMap f t) (fiberDom U f t u)) ∧
      IsProperCovariant (L := L) O P U f := by
  induction chain with
  | @refl r U hU hdef =>
      have heq : MixedPred S (I := Fin n ⊕ Fin n) (R := Fin r ⊕ Fin r)
          (fun v t => (v ∘ Sum.inl, t ∘ Sum.inl) = (v ∘ Sum.inr, t ∘ Sum.inr)) :=
        ((MixedPred.iInter fun i => MixedPred.eq_vf (Sum.inl i) (Sum.inr i)).and
          (MixedPred.iInter fun j => MixedPred.eq_rv (Sum.inl j) (Sum.inr j))).congr fun _ _ => by
            simp only [Prod.ext_iff, funext_iff, Function.comp_apply]
      refine ⟨hU, hU, bijOn_id U, (hdef.comap Sum.inl Sum.inl).and heq,
        fun _ _ => continuous_id.continuousOn, ?_⟩
      obtain ⟨γ, hγ, hr⟩ := hU.radius
      have hid : MapDefinable (L := L) (P := P) (id : Point[r] → Point[r]) :=
        MixedPred.toTop heq
      have hγdef := valueGraphDefinable_const (MixedPred.toTop hdef) hid γ
      refine ⟨hU.bounded, by simpa only [image_id] using hU.bounded, hU.doublyBounded,
        by simpa only [image_id] using hU.doublyBounded,
        fun _ => γ, fun _ => γ, hγdef, hγdef, ?_⟩
      rintro u ⟨_, _, hs⟩
      change leftPart u = rightPart u at hs
      have hdom : fiberDom U id (leftPart u) (rightPart u) = vfFiber U (leftPart u) := by
        ext b
        simp [fiberDom, vfFiber, hs]
      have hran : fiberRan U id (leftPart u) (rightPart u) = vfFiber U (leftPart u) := by
        change id '' fiberDom U id (leftPart u) (rightPart u) = _
        rw [image_id, hdom]
      rw [hdom, hran]
      exact ⟨hγ, hγ, fun _ _ _ _ hab => hab, hr _, hr _⟩
  | cons hU step _ ih =>
      obtain ⟨_, hW, hg, hgraph, hcont, hcov⟩ := ih
      obtain ⟨hinj, himage, hcomp⟩ := IntegrationTCVF.Section4.diamond_graph_comp
        step.injOn hg.injOn step.image hg.image_eq step.graph hgraph
      exact ⟨hU, hW, himage ▸ hinj.bijOn_image, hcomp,
        IntegrationTCVF.Section4.diamond_fibers_comp I
          (mixedPred_graph_domain step.graph) hU hW step.image himage hgraph hcomp
          hg.injOn hinj step.cont hcont step.covariant hcov⟩

private theorem unitWeight_proper {F : OrderedFieldTerms L} (I : CovarianceInputs (L := L) O P F)
    {A B : Set (Fin n → K)} (φ : DefFnBijection S B A)
    (hA : IsProperInvariant O ({p | p.1 ∈ A} : Set Point[0])) :
    MuVFObject.IsProperInvariantObject φ.targetWeight.object := by
  refine isProperInvariantObject_of_const I φ.targetWeight.object hA ⟨1, one_ne_zero, ?_⟩
  intro p hp b _ hb
  exact (MuVFObject.formExt_of_mem φ.targetWeight.object hb).trans
    (MuVFObject.formExt_of_mem φ.targetWeight.object hp).symm

/-- A geometric diamond reindexing and its inverse are continuous on their proper invariant sets. -/
theorem IsGeometricDiamondReindex.geometry {F : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P F) {A B : Set (Fin n → K)}
    {φ : DefFnBijection S B A} (h : IsGeometricDiamondReindex φ) :
    MuVFObject.IsProperInvariantObject φ.inverse.targetWeight.object ∧
      MuVFObject.IsProperInvariantObject φ.targetWeight.object ∧
      ContinuousOn φ.map B ∧ ContinuousOn φ.inverse.map A := by
  obtain ⟨f, chain, hf⟩ := h
  obtain ⟨hB, hA, _, hgraph, hcont, hcov⟩ := chain.geometry I
  let t : Fin 0 → RV0 O := Fin.elim0
  let U : Set Point[0] := {p | p.1 ∈ B}
  have hd : fiberDom U f t t = B :=
    Set.ext fun _ => ⟨fun ha => ha.1, fun ha => ⟨ha, Subsingleton.elim _ _⟩⟩
  have he : EqOn (fiberMap f t) φ.map B := hf
  have hcf : ContinuousOn (fiberMap f t) B := hd ▸ hcont t t
  refine ⟨unitWeight_proper I φ.inverse hB, unitWeight_proper I φ hA, hcf.congr he.symm, ?_⟩
  have hr : fiberRan U f t t = A := by
    rw [fiberRan, hd, he.image_eq, φ.bijOn.image_eq]
  have hbounded : IsBoundedVF O (fiberDom U f t t) := by
    obtain ⟨γ, hγ, hbd⟩ := (isBoundedVF_iff _).mp hB.bounded
    exact (isBoundedVF_iff _).mpr ⟨γ, hγ, fun a ha i => hbd a ⟨(a, t), ha.1, rfl⟩ i⟩
  have hinj : InjOn (fiberMap f t) (fiberDom U f t t) := by
    rw [hd]
    exact φ.bijOn.injOn.congr he.symm
  obtain ⟨e, heMap⟩ := exists_fiberMap_homeomorph I (MixedPred.toTop hgraph) t t
    (hcont t t) hinj (IntegrationTCVF.Section4.diamond_fibers_clopen I hcov t t).1.isClosed hbounded
  have hinverse : ContinuousOn φ.inverse.map (fiberRan U f t t) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    refine (continuous_subtype_val.comp e.symm.continuous).congr fun a => ?_
    have ha : a.val ∈ A := hr.subset a.property
    have hb : (e.symm a).val ∈ B := hd.subset (e.symm a).property
    have hmap : φ.map (e.symm a).val = a.val :=
      (he hb).symm.trans ((heMap _).symm.trans (congrArg Subtype.val (e.apply_symm_apply a)))
    exact φ.bijOn.injOn hb (φ.inverse.bijOn.mapsTo ha) (hmap.trans (φ.inverse_right ha).symm)
  exact (congrArg (ContinuousOn φ.inverse.map) hr).mp hinverse

end IntegrationTCVF.Section5
