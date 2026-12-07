module

public import TCVFSection4.LiftFactorization
import TCVFSection4.LiftRegularLocus

/-!
# Lemma 4.24 · Pointwise relatively unary paths

A path records the composite of differentiable relatively unary bijections of measured field
objects. Each step satisfies the volume-form identity at every point of its source.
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
local notation "Point[" k ", " r "]" => (Fin k → K) × (Fin r → RV0 O)

attribute [local instance] Preorder.topology

/-- A step in Lemma 4.24 is a definable relatively unary bijection with strict field partials
and the volume-form identity at every source point. -/
structure PointwiseUnaryStep {S : SortedSubstructure M₀} {k : ℕ} (A B : MuVFObject M₀ S k) where
  /-- The underlying map of field coordinates and RV tags. -/
  map : Point[k, A.rvArity] → Point[k, B.rvArity]
  /-- At most one field coordinate changes. -/
  unary : IsUnaryStepOn (O := O) (fromSorted A.carrier) map
  /-- The map is injective on the source carrier. -/
  injOn : InjOn map (fromSorted A.carrier)
  /-- The image of the source carrier is the target carrier. -/
  image : map '' fromSorted A.carrier = fromSorted B.carrier
  /-- The graph on the source carrier is definable over `S`. -/
  graph : MixedPred (O := O) (J := L) (P := P) S (GraphOn (fromSorted A.carrier) map)
  /-- The field map at each source tag has strict partials at every point in that fiber. -/
  differentiable : ∀ x ∈ fromSorted A.carrier, ∃ D : Matrix (Fin k) (Fin k) K,
    HasStrictPartialsAt (fiberMap map x.2) x.1 D
  /-- The Jacobian relates the two volume forms at every source point. -/
  jacobian : ∀ x ∈ fromSorted A.carrier, ∀ J : K,
    HasVFJacobianAt (fiberMap map x.2) x.1 J →
    MuVFObject.formExt A x = MuVFObject.formExt B (map x) * rv O J

/-- In Lemma 4.24 a definable form-preserving recoding of tags is a relatively unary step. -/
@[expose]
def PointwiseUnaryStep.ofTagRecoding {S : SortedSubstructure M₀} {k : ℕ}
    {A B : MuVFObject M₀ S k} (ψ : (Fin A.rvArity → RV0 O) → Fin B.rvArity → RV0 O)
    (hgraph : MixedPred (O := O) (J := L) (P := P) S
      (GraphOn (fromSorted A.carrier) fun x => (x.1, ψ x.2)))
    (hinj : InjOn (fun x => (x.1, ψ x.2)) (fromSorted A.carrier))
    (himage : (fun x => (x.1, ψ x.2)) '' fromSorted A.carrier = fromSorted B.carrier)
    (hform : ∀ x ∈ fromSorted A.carrier,
      MuVFObject.formExt A x = MuVFObject.formExt B (x.1, ψ x.2)) : PointwiseUnaryStep A B where
  map x := (x.1, ψ x.2)
  unary := Or.inr fun _ _ => rfl
  injOn := hinj
  image := himage
  graph := hgraph
  differentiable x _ := ⟨1, IntegrationTCVF.Section4.hasStrictPartialsAt_id x.1⟩
  jacobian x hx J hJ := by
    have he : J = 1 := IntegrationTCVF.Section4.jacobian_eq_one_of_eqOn_id
      isOpen_univ (mem_univ _) (fun _ _ => rfl) hJ
    rw [he, map_one, mul_one (M := RV0 O)]
    exact hform x hx

/-- Each relatively unary step in Lemma 4.24 defines a morphism of `μVF[k]`. -/
def PointwiseUnaryStep.toHom {S : SortedSubstructure M₀} (I : MuVFInputs S) {k : ℕ}
    {A B : MuVFObject M₀ S k} (s : PointwiseUnaryStep A B) : A.Hom B := by
  let e := IntegrationTCVF.Section4.EssentialBijection.ofInjOn
    IntegrationTCVF.Section4.mem_fromSorted_iff IntegrationTCVF.Section4.mem_fromSorted_iff
    A.definable B.definable s.injOn s.image s.graph
  have hJ : DiamondJacobianOn (S := S) (A := A.carrier) (f := s.map) (rv O)
      (MuVFObject.formExt A) (MuVFObject.formExt B) :=
    ⟨∅, IntegrationTCVF.Section4.sortedDefinableOver_empty, vfDimLT_empty k,
      fun x hx _ J h => s.jacobian _ ((IntegrationTCVF.Section4.mem_fromSorted_iff x).mp hx) J h⟩
  refine ⟨e, ?_⟩
  obtain ⟨N, hN, hNk, h⟩ :=
    (IntegrationTCVF.Section4.diamond_jacobian_iff_preserves I (rv O)
      A.definable B.definable s.injOn s.image s.graph
      (MuVFObject.formExt A) (MuVFObject.formExt B)).mp hJ
  refine ⟨N, hN, hNk, fun x hx => ?_⟩
  obtain ⟨J, hJ, he⟩ := h x hx
  refine ⟨J, hJ, ?_⟩
  rw [← IntegrationTCVF.Section4.MuVFObject.formExt_eq A _ (e.domain_subset x.property),
    ← IntegrationTCVF.Section4.MuVFObject.formExt_eq B _
      (e.range_subset (e.equiv x).property)]
  exact he

/-- The composite map of a sequence of differentiable relatively unary steps in Lemma 4.24. -/
inductive PointwiseUnaryPath {S : SortedSubstructure M₀} {k : ℕ} :
    (A B : MuVFObject M₀ S k) → (Point[k, A.rvArity] → Point[k, B.rvArity]) → Prop
  /-- The empty path has the identity map on its carrier. -/
  | refl (A : MuVFObject M₀ S k) : PointwiseUnaryPath A A id
  /-- Prepending a step composes its map with the rest of the path. -/
  | cons {A B C : MuVFObject M₀ S k} {g : Point[k, B.rvArity] → Point[k, C.rvArity]}
      (s : PointwiseUnaryStep A B) (p : PointwiseUnaryPath B C g) :
      PointwiseUnaryPath A C (g ∘ s.map)

/-- In Lemma 4.24 a single relatively unary step gives a path with the same map. -/
theorem PointwiseUnaryStep.path {S : SortedSubstructure M₀} {k : ℕ}
    {A B : MuVFObject M₀ S k} (s : PointwiseUnaryStep A B) :
    PointwiseUnaryPath A B s.map :=
  .cons s (.refl B)

/-- The path in Lemma 4.24 is bijective on the entire carriers. -/
theorem PointwiseUnaryPath.bijOn {S : SortedSubstructure M₀} {k : ℕ}
    {A B : MuVFObject M₀ S k} {g : Point[k, A.rvArity] → Point[k, B.rvArity]}
    (p : PointwiseUnaryPath A B g) : BijOn g (fromSorted A.carrier) (fromSorted B.carrier) := by
  induction p with
  | refl => exact bijOn_id _
  | cons s _ ih => exact ih.comp (s.image ▸ s.injOn.bijOn_image)

/-- In Lemma 4.24 concatenating paths composes their maps. -/
theorem PointwiseUnaryPath.comp {S : SortedSubstructure M₀} {k : ℕ}
    {A B C : MuVFObject M₀ S k} {f : Point[k, A.rvArity] → Point[k, B.rvArity]}
    {g : Point[k, B.rvArity] → Point[k, C.rvArity]}
    (p : PointwiseUnaryPath A B f) (q : PointwiseUnaryPath B C g) :
    PointwiseUnaryPath A C (g ∘ f) := by
  induction p with
  | refl => exact q
  | cons s _ ih => exact .cons s (ih q)

/-- The map of a path in Lemma 4.24 has a definable graph on the whole source. -/
theorem PointwiseUnaryPath.graph {S : SortedSubstructure M₀} {k : ℕ}
    {A B : MuVFObject M₀ S k} {g : Point[k, A.rvArity] → Point[k, B.rvArity]}
    (p : PointwiseUnaryPath A B g) :
    MixedPred (O := O) (J := L) (P := P) S (GraphOn (fromSorted A.carrier) g) := by
  induction p with
  | refl A =>
    have hA := IntegrationTCVF.Section4.mixedPred_of_sorted
      IntegrationTCVF.Section4.mem_fromSorted_iff A.definable
    have hEq : MixedPred (O := O) (J := L) (P := P) S
        (I := Fin k ⊕ Fin k) (R := Fin A.rvArity ⊕ Fin A.rvArity)
        (fun v t => (v ∘ Sum.inl, t ∘ Sum.inl) = (v ∘ Sum.inr, t ∘ Sum.inr)) :=
      ((MixedPred.iInter fun i => MixedPred.eq_vf (Sum.inl i) (Sum.inr i)).and
        (MixedPred.iInter fun j => MixedPred.eq_rv (Sum.inl j) (Sum.inr j))).congr fun _ _ => by
          simp only [Prod.ext_iff, funext_iff, Function.comp_apply]
    exact (hA.comap Sum.inl Sum.inl).and hEq
  | cons s _ ih =>
    exact IntegrationTCVF.Section4.mixedPred_graph_comp s.graph (s.image.symm ▸ ih)

end IntegrationTCVF.Section4
