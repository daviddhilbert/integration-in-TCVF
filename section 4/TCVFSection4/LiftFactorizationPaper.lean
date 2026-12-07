module

public import TCVFSection4.LiftFactorizationPaperRecursion
import TCVFSection4.LiftFactorizationPaperIdentity
import TCVFSection4.LiftFactorizationPaperProjected
import TCVFSection4.LiftFactorizationPaperTransport
import TCVFSection4.LiftRegularLocus
import TCVFSection4.LiftSemigroup

/-!
# Lemma 4.24 · Pointwise lifts of measured RV morphisms

A measured RV morphism lifts to a definable bijection of the whole carriers. On each
piece of a finite definable partition the lift is a composite of differentiable relatively
unary bijections, with the source and target volume forms given by the lifted objects.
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

attribute [local instance] Preorder.topology

local notation "μL" => IntegrationTCVF.Section4.MuRVObject.lift
local notation "Point[" k ", " r "]" => (Fin k → K) × (Fin r → RV0 O)
local notation "SortedPoint[" k ", " r "]" =>
  SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r))

private theorem pointwisePath_of_endpoint_eq {S : SortedSubstructure M₀} {k : ℕ}
    {A A' B B' : MuVFObject M₀ S k} (hA : A = A') (hB : B = B')
    {g : Point[k, A'.rvArity] → Point[k, B'.rvArity]} (p : PointwiseUnaryPath A' B' g) :
    PointwiseUnaryPath A B (fun x =>
      let y := g (x.1, fun j => x.2 (Fin.cast (congrArg MuVFObject.rvArity hA).symm j))
      (y.1, fun j => y.2 (Fin.cast (congrArg MuVFObject.rvArity hB) j))) := by
  subst A' B'
  exact p

/-- **Lemma 4.24, ordinary clause.** Every measured RV morphism has a definable lift
on the whole carrier. On each part of a finite definable partition the lift equals a
composite of differentiable relatively unary bijections, with the lifted forms restricted
to the source part and its image. -/
theorem MuRVObject.lemma_4_24_pointwise {S : SortedSubstructure M₀} (Idim : MuVFInputs S)
    (Pin : PreparationInputs (L := L) (P := P) S) (Lin : LiftInputs S)
    (laws : OrdinaryRVProjectionLaws M₀)
    (tsmooth : TorsorGenericSmoothness O M₀) (T : RVValueSection O)
    (separate : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)), isRVSet M₀ S D →
      SeparatedSets (fun _ => True) (fun _ => True)
        {w : (I → O.ValueGroupˣ) × (I → Residue O) | (fun i => T.join (w.1 i) (w.2 i)) ∈ D})
    (rdi : ResidueDifferentialInputs (L := L) O P)
    {F : OrderedFieldTerms L} (hF : InterpretsOrderedFieldTerms (A := K) F) {k : ℕ}
    {U V : MuRVObject M₀ S k} (Φ : U.Hom V) :
    ∃ G : Point[k, U.arity] → Point[k, V.arity],
      BijOn G (fromSorted (μL U).carrier) (fromSorted (μL V).carrier) ∧
      (∀ x ∈ (μL U).carrier, ∃ hu : x .rv ∈ U.carrier,
        (G (x .vf, x .rv)).2 = (Φ.toEquiv ⟨x .rv, hu⟩).val) ∧
      DefinableRelation M₀ S.carrier
        (fun (x : SortedPoint[k, U.arity]) (y : SortedPoint[k, V.arity]) =>
          x ∈ (μL U).carrier ∧ G (x .vf, x .rv) = (y .vf, y .rv)) ∧
      ∃ (ι : Type) (_ : Finite ι) (D : ι → Set SortedPoint[k, U.arity])
        (hD : ∀ i, SortedDefinableOver M₀ S.carrier (D i))
        (hDU : ∀ i, D i ⊆ (μL U).carrier),
        Pairwise (Function.onFun Disjoint D) ∧ (⋃ i, D i) = (μL U).carrier ∧
        ∀ i, ∃ (E : Set SortedPoint[k, V.arity]) (hE : SortedDefinableOver M₀ S.carrier E)
          (hEV : E ⊆ (μL V).carrier) (g : Point[k, U.arity] → Point[k, V.arity]),
          PointwiseUnaryPath (Section4.MuVFObject.restrict (μL U) (D i) (hD i) (hDU i))
            (Section4.MuVFObject.restrict (μL V) E hE hEV) g ∧
          EqOn G g (fromSorted (D i)) ∧ G '' fromSorted (D i) = fromSorted E := by
  have paths : PointwiseLiftPartition U V (Section4.rvHomMap Φ) := by
    obtain ⟨c, hc0, hc⟩ := Section4.exists_small_of_vfRegularity Idim.reg
    have hregular : PointwiseRegularPieceProperty (S := S) (k := k) := by
      intro U V hU hV hUnz hVnz ω σ hωnz hσnz hω hσ Φ hΦb hΦ g hgb hgΦ hJ R hpath he
      obtain ⟨p, hp, htags⟩ := Section4.pointwiseLiftRegularPiece hF hc0 hc hU hV hUnz hVnz
        hωnz hσnz hω hσ hΦb hΦ hgb hgΦ hJ hpath he
      exact Section4.PointwiseLiftPartition.single hΦb hp htags
    have hpiece : PointwiseProjectedPathProperty (S := S) (k := k) :=
      Section4.exists_paper_projected_lift Idim Pin Lin laws tsmooth T separate rdi hF hregular
    exact Section4.pointwise_lift_paths_of_identity laws
      (Section4.MuVFInputs.rvCountableSaturation Idim) tsmooth T separate
      (Section4.pointwise_lift_paths_ofSet Idim Pin Lin laws tsmooth T separate rdi hF
        hpiece hregular) U V Φ
  classical
  let φ := IntegrationTCVF.Section4.rvHomMap Φ
  have hφ := IntegrationTCVF.Section4.rvHomMap_bijOn Φ
  obtain ⟨ι, hι, Q, hQ, hQU, hR, hRV, hQd, hQc, hpaths⟩ := paths
  choose g hp htag using hpaths
  let D := IntegrationTCVF.Section4.liftAbove U ∘ Q
  let E := Section4.liftAbove V ∘ fun i => φ '' Q i
  let B (i : ι) := μL (V.restrict (φ '' Q i) (hR i) (hRV i))
  have hD (i) := IntegrationTCVF.Section4.sortedDefinableOver_liftAbove U (hQ i)
  have hE (i : ι) := Section4.sortedDefinableOver_liftAbove V (hR i)
  have hEV (i : ι) : E i ⊆ (μL V).carrier := fun _ hx => hx.1
  have hDU (i : ι) : D i ⊆ (μL U).carrier := fun _ hx => hx.1
  have hDd : Pairwise (Function.onFun Disjoint D) :=
    fun _ _ hij => disjoint_left.mpr fun _ hx hy => disjoint_left.mp (hQd hij) hx.2 hy.2
  have hDc : ⋃ i, D i = (μL U).carrier := by
    refine Subset.antisymm (iUnion_subset hDU) fun x hx => ?_
    obtain ⟨hu, _⟩ := (IntegrationTCVF.Section4.MuRVObject.mem_lift_iff U x).mp hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hQc ▸ hu)
    exact mem_iUnion.mpr ⟨i, hx, hi⟩
  have hpiece (i) : D i = (μL (U.restrict (Q i) (hQ i) (hQU i))).carrier :=
    IntegrationTCVF.Section4.liftAbove_eq_restrictTags_carrier U.toRVObject (hQ i) (hQU i)
  have hb (i) : BijOn (g i) (fromSorted (D i)) (fromSorted (B i).carrier) := by
    rw [hpiece i]
    exact Section4.PointwiseUnaryPath.bijOn (hp i)
  have htag' (i) (x) (hx : x ∈ fromSorted (D i)) : (g i x).2 = φ x.2 :=
    htag i x (hpiece i ▸ hx)
  have existsPiece x (hx : x ∈ fromSorted (μL U).carrier) :
      ∃ i, x ∈ fromSorted (D i) := by
    have hx' : mixedPoint x.1 x.2 ∈ ⋃ i, D i := hDc.symm ▸ hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx'
    exact ⟨i, hi⟩
  let G (x : Point[k, U.arity]) : Point[k, V.arity] :=
    if hx : x ∈ fromSorted (μL U).carrier then
    g (existsPiece x hx).choose x else (0, 0)
  have hG (i) (x) (hx : x ∈ fromSorted (D i)) : G x = g i x := by
    have hxU : x ∈ fromSorted (μL U).carrier := hDU i hx
    rw [show G x = g (existsPiece x hxU).choose x from dite_eq_left hxU]
    have hi : (existsPiece x hxU).choose = i := by
      by_contra hne
      exact disjoint_left.mp (hDd hne) (existsPiece x hxU).choose_spec hx
    rw [hi]
  have hEt (i : ι) : E i = (B i).carrier :=
    Section4.liftAbove_eq_restrictTags_carrier V.toRVObject (hR i) (hRV i)
  have hbr (i) : fromSorted (B i).carrier ⊆ fromSorted (μL V).carrier :=
    fun _ hy => hEV i ((hEt i).symm ▸ hy)
  have hGraph : DefinableRelation M₀ S.carrier
      (fun (x : SortedPoint[k, U.arity]) (y : SortedPoint[k, V.arity]) =>
        x ∈ (μL U).carrier ∧ G (x .vf, x .rv) = (y .vf, y .rv)) := by
    let _ : Finite ι := hι
    let R (i : ι) (x : SortedPoint[k, U.arity]) (y : SortedPoint[k, V.arity]) :=
      x ∈ D i ∧ G (x .vf, x .rv) = (y .vf, y .rv)
    have hgraph (i : ι) : DefinableRelation M₀ S.carrier (R i) := by
      have hh := Section4.PointwiseUnaryPath.graph (hp i)
      rw [← hpiece i] at hh
      apply MixedPred.to_relation
      refine hh.congr fun v t => and_congr_right fun hx => ?_
      change g i (v ∘ Sum.inl, t ∘ Sum.inl) = (v ∘ Sum.inr, t ∘ Sum.inr) ↔
        G (v ∘ Sum.inl, t ∘ Sum.inl) = (v ∘ Sum.inr, t ∘ Sum.inr)
      exact ⟨fun he => (hG i _ hx).trans he, fun he => (hG i _ hx).symm.trans he⟩
    have hu : DefinableRelation M₀ S.carrier (fun x y => ∃ i, R i x y) := by
      unfold DefinableRelation at hgraph ⊢
      convert SortedDefinableOver.iUnion hgraph using 1
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    refine hu.congr fun x y => ?_
    rw [← hDc]
    exact ⟨fun ⟨i, hx, he⟩ => ⟨mem_iUnion.mpr ⟨i, hx⟩, he⟩, fun ⟨hx, he⟩ => by
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact ⟨i, hi, he⟩⟩
  refine ⟨G, ⟨?_, ?_, ?_⟩, ?_, hGraph, ι, hι, D, hD, hDU, hDd, hDc, ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := existsPiece x hx
    rw [hG i x hi]
    exact hbr i ((hb i).mapsTo hi)
  · intro x hx y hy hxy
    obtain ⟨i, hi⟩ := existsPiece x hx
    obtain ⟨j, hj⟩ := existsPiece y hy
    rw [hG i x hi, hG j y hj] at hxy
    have he := (htag' i x hi).symm.trans ((congrArg Prod.snd hxy).trans (htag' j y hj))
    have hTags := hφ.injOn (hQU i hi.2) (hQU j hj.2) he
    have hij : i = j := by
      by_contra hne
      exact disjoint_left.mp (hQd hne) hi.2 (hTags.symm ▸ hj.2)
    subst j
    exact (hb i).injOn hi hj hxy
  · intro y hy
    obtain ⟨hv, he⟩ := (IntegrationTCVF.Section4.MuRVObject.mem_lift_iff V _).mp hy
    obtain ⟨u, hu, huv⟩ := hφ.surjOn hv
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hQc ▸ hu)
    have ht : y.2 ∈ φ '' Q i := ⟨u, hi, huv⟩
    have hyB : y ∈ fromSorted (B i).carrier :=
      (IntegrationTCVF.Section4.MuRVObject.mem_lift_iff _ _).mpr ⟨ht, he⟩
    obtain ⟨x, hx, hxy⟩ := (hb i).surjOn hyB
    exact ⟨x, hDU i hx, (hG i x hx).trans hxy⟩
  · intro x hx
    obtain ⟨hu, _⟩ := (IntegrationTCVF.Section4.MuRVObject.mem_lift_iff U x).mp hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hQc ▸ hu)
    have hxi : (x .vf, x .rv) ∈ fromSorted (D i) :=
      (IntegrationTCVF.Section4.mem_fromSorted_iff x).mp ⟨hx, hi⟩
    refine ⟨hu, (congrArg Prod.snd (hG i _ hxi)).trans ?_⟩
    exact (htag' i _ hxi).trans (IntegrationTCVF.Section4.rvHomMap_of_mem Φ hu)
  · intro i
    refine ⟨E i, hE i, hEV i, g i, ?_, hG i, ?_⟩
    · have hA' := Section4.MuRVObject.restrict_lift_eq U (hQ i) (hQU i)
      have hB' := Section4.MuRVObject.restrict_lift_eq V (hR i) (hRV i)
      with_unfolding_all exact pointwisePath_of_endpoint_eq hA' hB' (hp i)
    · exact ((image_congr (hG i)).trans (hb i).image_eq).trans
        (congrArg fromSorted (hEt i)).symm

end IntegrationTCVF.Section4
