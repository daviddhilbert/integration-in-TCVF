module

public import TCVFSection5.Corollary517
public import TCVFSection4.DiamondMorphisms
import all TCVFSection4.DiamondCategories
import all TCVFSection4.DiamondComposition

/-!
# Corollary 5.17 for relatively unary diamond morphisms
-/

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
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local instance corollary517DiamondTopology : TopologicalSpace K := Preorder.topology K

/-- The conditions on a diamond step that are preserved by composition. -/
private structure DiamondStepConditions {k : ℕ} (A B : MuVFObject M₀ S k)
    (f : (Fin k → K) × (Fin A.rvArity → RV0 O) → (Fin k → K) × (Fin B.rvArity → RV0 O)) : Prop where
  injOn : InjOn f (fromSorted A.carrier)
  image : f '' fromSorted A.carrier = fromSorted B.carrier
  graph : MixedPred S (GraphOn (fromSorted A.carrier) f)
  cont : ∀ s t, ContinuousOn (fiberMap f s) (fiberDom (fromSorted A.carrier) f s t)
  covariant : IsProperCovariant (L := L) O P (fromSorted A.carrier) f
  jacobian : DiamondJacobianOn (S := S) (A := A.carrier) (f := f) (rv O)
    (MuVFObject.formExt A) (MuVFObject.formExt B)

private theorem diamondChain_stepConditions {F : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P F) (Idim : MuVFInputs S)
    {k : ℕ} {A B : MuVFObject M₀ S k} {f} (p : DiamondChain A B f) :
    MuVFObject.IsProperInvariantObject B ∧ DiamondStepConditions A B f := by
  induction p with
  | refl A hA =>
    let s := DiamondStep.refl A hA
    have hs : s.map = id := rfl
    exact ⟨hA, hs ▸ ⟨s.injOn, s.image, s.graph, s.cont, s.covariant, s.jacobian⟩⟩
  | @cons A B C g hA s _ ih =>
    obtain ⟨hC, h⟩ := ih
    obtain ⟨hi, himg, hgraph⟩ := IntegrationTCVF.Section4.diamond_graph_comp
      s.injOn h.injOn s.image h.image s.graph h.graph
    obtain ⟨hc, hcov⟩ := IntegrationTCVF.Section4.diamond_fibers_comp I (MixedPred.of_set A.definable)
      hA.1 hC.1 s.image himg h.graph hgraph h.injOn hi s.cont h.cont s.covariant h.covariant
    exact ⟨hC, hi, himg, hgraph, hc, hcov,
      IntegrationTCVF.Section4.diamond_jacobian_comp Idim (rv O) (rv O).map_mul
        A.definable B.definable C.definable s.injOn h.injOn hi s.image h.image himg
        s.graph h.graph hgraph s.jacobian h.jacobian⟩

/-- A diamond morphism with a relatively unary composite map is a single step with that map. -/
theorem diamondHom_exists_step_of_unary {F : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P F) (Idim : MuVFInputs S)
    {k : ℕ} {A B : MuVFObject M₀ S k} (f : DiamondHom A B)
    (unary : IsUnaryStepOn (O := O) (fromSorted A.carrier) f.map) :
    ∃ s : DiamondStep A B, s.map = f.map := by
  have h := (diamondChain_stepConditions I Idim f.chain).2
  exact ⟨⟨f.map, unary, h.injOn, h.image, h.graph, h.cont, h.covariant, h.jacobian⟩, rfl⟩

namespace ContractionPair

/-- Corollary 5.17 for a diamond morphism whose composite is relatively unary in coordinate `i`. -/
theorem corollary_5_17_db_hom {n m l : ℕ} (I : ContractionComparisonInputs S)
    (Ia : ∀ {r : ℕ} (a : Fin r → K), ContractionComparisonInputs (baseAt S a))
    (A : ContractionPair S (n + 1) m 0) (B : ContractionPair S (n + 1) l 0)
    (hA : IsProperInvariantPair (L := L) (P := P) A.carrier A.form)
    (hB : IsProperInvariantPair (L := L) (P := P) B.carrier B.form)
    (i : Fin (n + 1)) (f : DiamondHom A.sharp B.sharp)
    (unary : RelativelyUnaryOn i (fromSorted A.sharp.carrier) f.map)
    (σ : Equiv.Perm (Fin (n + 1))) (first : σ 0 = i)
    (C : StandardContraction .proper A.graphFamily σ)
    (D : StandardContraction .proper B.graphFamily σ) :
    IspDb (A.measuredDb C) (B.measuredDb D) := by
  obtain ⟨s, hs⟩ := diamondHom_exists_step_of_unary I.covariance I.vf f (Or.inl ⟨i, unary⟩)
  exact A.corollary_5_17_db I Ia B hA hB i s (hs ▸ unary) σ first C D

end ContractionPair

end IntegrationTCVF.Section5
