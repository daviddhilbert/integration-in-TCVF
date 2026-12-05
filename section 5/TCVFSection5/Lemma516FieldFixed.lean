module

public import TCVFSection5.Lemma515
import all TCVFSection4.FormGraph

/-! Field-fixed comparisons for the proper unary case. -/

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
local notation "Point[" n ", " r "]" => (Fin n → K) × (Fin r → RV0 O)
local notation "⊤ₛ" => topSubstructure (L := L) (O := O) (hO := hO.out) (power := P)
attribute [local instance] Preorder.topology

/-- A field-fixed bijection with invariant tag fibers and equal forms defines a diamond step. -/
def fieldFixedDiamondStep {n : ℕ} {A B : MuVFObject M₀ S n}
    (hA : IsProperInvariant O (fromSorted A.carrier))
    (hB : IsProperInvariant O (fromSorted B.carrier))
    (g : Point[n, A.rvArity] → Fin B.rvArity → RV0 O)
    (hgraph : MixedPred S (GraphOn (fromSorted A.carrier) fun x => (x.1, g x)))
    (hbij : BijOn (fun x => (x.1, g x)) (fromSorted A.carrier) (fromSorted B.carrier))
    (hform : ∀ x ∈ fromSorted A.carrier,
      MuVFObject.formExt A x = MuVFObject.formExt B (x.1, g x))
    {γ : O.ValueGroup} (hγ : γ ≠ 0)
    (hinv : ∀ s t, IsInvariant O (fun _ => γ)
      (fiberDom (fromSorted A.carrier) (fun x => (x.1, g x)) s t)) : DiamondStep A B := by
  classical
  let D := fromSorted A.carrier
  let f (x : Point[n, A.rvArity]) :=
    (x.1, if x ∈ D then g x else (0 : Fin B.rvArity → RV0 O))
  have heq : EqOn f (fun x => (x.1, g x)) D := fun x hx => by simp [f, hx]
  have hfgraph : MixedPred S (GraphOn D f) :=
    hgraph.congr fun _ _ => and_congr_right fun hx => by rw [heq hx]
  have hD := mixedPred_of_sorted mem_fromSorted_iff A.definable
  have hfdef : MapDefinable (L := L) (P := P) f := by
    have hv := MixedPred.iInter fun i : Fin n =>
      MixedPred.eq_vf (S := ⊤ₛ) (R := Fin A.rvArity ⊕ Fin B.rvArity) (Sum.inl i) (Sum.inr i)
    have hr := MixedPred.iInter fun j : Fin B.rvArity =>
      mixedPred_rv_eq_param (S := ⊤ₛ) (I := Fin n ⊕ Fin n) (R := Fin A.rvArity ⊕ Fin B.rvArity)
        (.inr j) 0 (by simp [topSubstructure])
    refine ((MixedPred.toTop hfgraph).or (((MixedPred.toTop hD).comap Sum.inl Sum.inl).not.and
      (hv.and hr))).congr fun v t => ?_
    change (GraphOn D f v t ∨ ((v ∘ Sum.inl, t ∘ Sum.inl) ∉ D ∧
      (∀ i : Fin n, v (.inl i) = v (.inr i)) ∧ (∀ j : Fin B.rvArity, t (.inr j) = 0))) ↔ _
    by_cases hx : (v ∘ Sum.inl, t ∘ Sum.inl) ∈ D <;>
      simp [GraphOn, hx, f, Prod.mk.injEq, funext_iff, eq_comm]
  have hb := hbij.congr heq.symm
  have himg := hb.image_eq
  refine ⟨f, Or.inr (fun _ _ => rfl), hb.injOn, himg, hfgraph,
    (fun _ _ => continuous_id.continuousOn), ?_, ∅, sortedDefinableOver_empty,
    vfDimLT_empty n, ?_⟩
  · have hγdef := valueGraphDefinable_const (MixedPred.toTop hD) hfdef γ
    refine ⟨hA.bounded, himg ▸ hB.bounded, hA.doublyBounded, himg ▸ hB.doublyBounded,
      fun _ => γ, fun _ => γ, hγdef, hγdef, fun u _ => ?_⟩
    have hu : IsInvariant O (fun _ => γ) (fiberDom D f (leftPart u) (rightPart u)) :=
      (diamond_fiber_eqOn heq (leftPart u) (rightPart u)).1 ▸ hinv _ _
    have hr : fiberRan D f (leftPart u) (rightPart u) = fiberDom D f (leftPart u) (rightPart u) :=
      image_id _
    rw [hr]
    exact ⟨hγ, hγ, fun _ _ _ _ h => h, hu, hu⟩
  · intro x hx _ J hJ
    have hx' := (mem_fromSorted_iff x).mp hx
    have hJ₁ := jacobian_eq_one_of_eqOn_id isOpen_univ (mem_univ (x .vf)) (fun _ _ => rfl) hJ
    rw [hJ₁, map_one, mul_one (M := RV0 O), heq hx']
    exact hform _ hx'

namespace ContractionPair

variable {m l : ℕ} (A : ContractionPair S 1 m 0) (B : ContractionPair S 1 l 0)

/-- A field-fixed matched family with proper tag fibers can be compared by Lemma 5.15. -/
theorem compareUnaryProper_of_fieldFixed (I : ContractionComparisonInputs S)
    (hA : IsProperInvariantPair (L := L) (P := P) A.carrier A.form)
    (hB : IsProperInvariantPair (L := L) (P := P) B.carrier B.form)
    {σ : Equiv.Perm (Fin 1)}
    (C : StandardContraction .proper A.graphFamily σ)
    (D : StandardContraction .proper B.graphFamily σ)
    (g : Point[1, m + 1] → Fin (l + 1) → RV0 O)
    (hgraph : MixedPred S (GraphOn (fromSorted A.sharp.carrier) fun x => (x.1, g x)))
    (hbij : BijOn (fun x => (x.1, g x)) (fromSorted A.sharp.carrier) (fromSorted B.sharp.carrier))
    (hform : ∀ x ∈ fromSorted A.sharp.carrier,
      MuVFObject.formExt A.sharp x = MuVFObject.formExt B.sharp (x.1, g x))
    {γ : O.ValueGroup} (hγ : γ ≠ 0)
    (hinv : ∀ s t, IsInvariant O (fun _ => γ)
      (fiberDom (fromSorted A.sharp.carrier) (fun x => (x.1, g x)) s t)) :
    IspDb (A.measuredDb C) (B.measuredDb D) := by
  have hAs := A.sharp_isProperInvariantObject I.covariance (C.properDomain rfl)
  have hBs := B.sharp_isProperInvariantObject I.covariance (D.properDomain rfl)
  let f := fieldFixedDiamondStep hAs.1 hBs.1 g hgraph hbij hform hγ hinv
  exact A.lemma_5_15_db I B hA hB hAs hBs
    (GradedScissors.lpcls_eq_of_iso (C := muVFDiamondLevels O L P S)
      (U := ⟨A.sharp, hAs⟩) (V := ⟨B.sharp, hBs⟩) ⟨f⟩) C D

end ContractionPair

end IntegrationTCVF.Section5
