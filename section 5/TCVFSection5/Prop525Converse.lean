module

public import TCVFSection5.Prop525Ends
public import TCVFSection5.Prop525DiamondClasses
import all TCVFSection5.Lemma516FieldFixed
import all TCVFSection4.DiamondComposition

/-!
# Contraction invariance and the converses of Proposition 5.25

In positive degree, relatively unary morphisms preserve the class of an ordinary standard
contraction modulo blowups. For proper contractions, the corresponding comparison transports
diamond steps to the sharp objects and uses bounded blowups. The two converses use identity
contractions at the endpoints, and in degree zero use the identification with measured `RV` objects.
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

section Ordinary

attribute [local instance] Preorder.topology

variable {k : ℕ}

theorem fromSorted_sharp_eq_graphFamily525 {n m : ℕ} (A : ContractionPair S n m 0) :
    fromSorted A.sharp.carrier = A.graphFamily.carrier := by
  ext p
  change ((p.1 ∘ Fin.castAdd 0, p.2) ∈ A.graphFamily.carrier ∧
    rv O ∘ p.1 ∘ Fin.natAdd n = p.2 ∘ A.graphFamily.select) ↔ _
  have hv : p.1 ∘ Fin.castAdd 0 = p.1 := funext fun i => congrArg p.1 (Fin.ext rfl)
  rw [hv]
  exact ⟨And.left, fun hp => ⟨hp, Subsingleton.elim _ _⟩⟩

/-- The sharp object of the pair of `B` is isomorphic to `B` by forgetting the form tag. -/
theorem exists_sharpHom (I : MuVFInputs S) (B : MuVFObject M₀ S k) :
    ∃ F : (vfPair B).sharp.Hom B,
      ∀ x : F.toEssential.domain, (F.toEssential.equiv x).val .vf = x.val .vf := by
  let X := fromSorted (vfPair B).sharp.carrier
  have hX : X = formGraph (MuVFObject.formExt B) '' fromSorted B.carrier :=
    fromSorted_sharp_eq_graphFamily525 (vfPair B)
  have hinj : InjOn dropLast X := by
    rw [hX]
    rintro _ ⟨p, -, rfl⟩ _ ⟨q, -, rfl⟩ h
    simp only [dropLast_formGraph] at h
    rw [h]
  have himg : dropLast '' X = fromSorted B.carrier := by
    rw [hX, ← Set.image_comp]
    convert Set.image_id (fromSorted B.carrier) using 2
    exact dropLast_formGraph _ _
  have hXp : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ X) :=
    mixedPred_of_sorted mem_fromSorted_iff (vfPair B).sharp.definable
  have hgraph : MixedPred (O := O) (J := L) (P := P) S (GraphOn X dropLast) := by
    have hv := MixedPred.iInter fun i : Fin k =>
      MixedPred.eq_vf (S := S) (R := Fin (B.rvArity + 1) ⊕ Fin B.rvArity) (Sum.inl i) (Sum.inr i)
    have hr := MixedPred.iInter fun j : Fin B.rvArity =>
      MixedPred.eq_rv (S := S) (I := Fin k ⊕ Fin k) (Sum.inl (Fin.castSucc j)) (Sum.inr j)
    refine ((hXp.comap Sum.inl Sum.inl).and (hv.and hr)).congr fun v t => ?_
    change (v ∘ Sum.inl, t ∘ Sum.inl) ∈ X ∧ (∀ i : Fin k, v (.inl i) = v (.inr i)) ∧
        (∀ j : Fin B.rvArity, t (.inl (Fin.castSucc j)) = t (.inr j)) ↔
      (v ∘ Sum.inl, t ∘ Sum.inl) ∈ X ∧
        ((v ∘ Sum.inl, Fin.init (t ∘ Sum.inl)) = (v ∘ Sum.inr, t ∘ Sum.inr))
    constructor
    · rintro ⟨hx, hv, hr⟩
      exact ⟨hx, Prod.ext (funext hv) (funext hr)⟩
    · rintro ⟨hx, he⟩
      exact ⟨hx, fun i => congrFun (congrArg Prod.fst he) i,
        fun j => congrFun (congrArg Prod.snd he) j⟩
  let e := EssentialBijection.ofInjOn mem_fromSorted_iff mem_fromSorted_iff
    (vfPair B).sharp.definable B.definable hinj himg hgraph
  refine ⟨MuVFObject.Hom.of_fieldFixed I e (fun _ => rfl) (fun x => ?_), fun _ => rfl⟩
  have hx : (x.val .vf, x.val .rv) ∈ X :=
    (mem_fromSorted_iff x.val).mp (e.domain_subset x.property)
  rw [hX] at hx
  obtain ⟨q, hq, he⟩ := hx
  have h1 : q.1 = x.val .vf := congrArg Prod.fst he
  have h2 : Fin.snoc (α := fun _ => RV0 O) q.2 (MuVFObject.formExt B q) = x.val .rv :=
    congrArg Prod.snd he
  have hq2 : Fin.init (x.val .rv) = q.2 := by
    rw [← h2]
    exact Fin.init_snoc _ _
  change x.val .rv (Fin.last _) = B.form ⟨mixedPoint (x.val .vf) (Fin.init (x.val .rv)), _⟩
  have hlast : x.val .rv (Fin.last _) = MuVFObject.formExt B q := by
    rw [← h2]
    exact Fin.snoc_last _ _
  rw [hlast, show q = (q.1, q.2) from rfl, MuVFObject.formExt_of_mem B hq]
  congr 2
  rw [h1, hq2]

/-- `μI_sp` is an equivalence relation on representatives. -/
theorem isp_equivalence525 (I : RVAlgebraInputs S) (k : ℕ) :
    Equivalence (Isp (S := S) (k := k)) :=
  isp_equivalence I k

/-- All pseudo standard contractions of the pairs of `B` and `B'` have `μI_sp`-related top
components. -/
@[expose] def ContrIsp (B B' : MuVFObject M₀ S k) : Prop :=
  ∀ (σ σ' : Equiv.Perm (Fin k)) (C : StandardContraction .pseudo (vfPair B).graphFamily σ)
    (D : StandardContraction .pseudo (vfPair B').graphFamily σ'),
    Isp ((vfPair B).measured C) ((vfPair B').measured D)

variable (I : ContractionComparisonInputs S)
  (Ia : ∀ {r : ℕ} (a : Fin r → K), ContractionComparisonInputs (baseAt S a))
  (Imix : ∀ {r : ℕ} (a : Fin r → K), ChartsAtMixedBases (baseAt S a) 0)

include I in
theorem contrIsp_trans {B B' B'' : MuVFObject M₀ S k} (h : ContrIsp B B')
    (h' : ContrIsp B' B'') : ContrIsp B B'' := by
  intro σ σ'' C D
  obtain ⟨C'⟩ := (vfPair B').exists_pseudo I.head σ
  exact (isp_equivalence525 I.algebra _).trans (h σ σ C C') (h' σ σ'' C' D)

include I Ia Imix in
/-- A relatively unary morphism preserves the contraction class (Corollary 5.17 and the claim). -/
theorem contrIsp_of_unary {n : ℕ} {B B' : MuVFObject M₀ S (n + 1)} (F : B.Hom B')
    (hF : EssentialBijection.IsRelativelyUnary F.toEssential) : ContrIsp B B' := by
  obtain ⟨i, hi⟩ : ∃ i : Fin (n + 1), ∀ x : F.toEssential.domain, ∀ j, j ≠ i →
      (F.toEssential.equiv x).val .vf j = x.val .vf j := by
    rcases hF with ⟨i, hi⟩ | hfix
    · exact ⟨i, hi⟩
    · exact ⟨0, fun x j _ => congrFun (hfix x) j⟩
  obtain ⟨sB, hsB⟩ := exists_sharpHom I.vf B
  obtain ⟨sB', hsB'⟩ := exists_sharpHom I.vf B'
  let sym := MuVFObject.Hom.symm I.vf sB'
  let G : (vfPair B).sharp.Hom (vfPair B').sharp :=
    MuVFObject.Hom.comp I.vf sB (MuVFObject.Hom.comp I.vf F sym)
  have hsym : ∀ y : sym.toEssential.domain,
      (sym.toEssential.equiv y).val .vf = y.val .vf := by
    intro y
    have h := hsB' (sB'.toEssential.equiv.symm y)
    have h2 : sB'.toEssential.equiv (sB'.toEssential.equiv.symm y) = y :=
      Equiv.apply_symm_apply sB'.toEssential.equiv y
    rw [h2] at h
    exact h.symm
  have hG : IsRelativelyUnaryIn i G := by
    intro x j hj
    calc (G.toEssential.equiv x).val .vf j
        = (sym.toEssential.equiv ⟨(F.toEssential.equiv ⟨(sB.toEssential.equiv ⟨x.1, x.2.1⟩).1,
            x.2.2.1⟩).1, x.2.2.2⟩).val .vf j := rfl
      _ = (F.toEssential.equiv ⟨(sB.toEssential.equiv ⟨x.1, x.2.1⟩).1, x.2.2.1⟩).val .vf j := by
          rw [hsym]
      _ = (sB.toEssential.equiv ⟨x.1, x.2.1⟩).val .vf j := hi _ j hj
      _ = x.val .vf j := by rw [hsB]
  intro σ σ' C D
  let τ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 i
  obtain ⟨C₀⟩ := (vfPair B).exists_pseudo I.head τ
  obtain ⟨D₀⟩ := (vfPair B').exists_pseudo I.head τ
  have E := isp_equivalence525 I.algebra (n + 1 + 0)
  exact E.trans (ContractionPair.standardContractions_isp I Ia Imix (vfPair B) C C₀)
    (E.trans (ContractionPair.corollary_5_17 I Ia (vfPair B) (vfPair B') i G hG τ (Equiv.swap_apply_left 0 i)
      C₀ D₀) (ContractionPair.standardContractions_isp I Ia Imix (vfPair B') D₀ D))

include I Ia Imix in
/-- Along a chain of relatively unary morphisms (Lemma 4.22) the contraction class is preserved. -/
theorem contrIsp_of_chain {n : ℕ} {B B' : MuVFObject M₀ S (n + 1)} {F : B.Hom B'}
    (h : MuVFObject.UnaryChain I.vf B B' F) : ContrIsp B B' := by
  induction h with
  | step F hF => exact contrIsp_of_unary I Ia Imix F hF
  | comp _ _ ih ih' => exact contrIsp_trans I ih ih'
  | congr _ _ ih => exact ih

theorem zero_mem_vf525 (I : ContractionComparisonInputs S) : ∃ z : S.carrier .vf, z.val = 0 := by
  let B := subfieldOfFieldSubstructure I.algebra.terms I.covariance.section2.terms
    (vfReductOfSortedSubstructure O hO.out P S)
  exact ⟨⟨0, (mem_subfieldOfFieldSubstructure _ I.covariance.section2.terms _ _).mp (zero_mem B)⟩,
    rfl⟩

include I Ia Imix in
/-- **Proposition 5.25**, the converse in positive degree, for isomorphic lifts. -/
theorem isp_of_lift_isomorphic {n : ℕ} (U V : MuRVObject M₀ S (n + 1))
    (h : (MuRVObject.lift U).Isomorphic (MuRVObject.lift V)) : Isp U V := by
  obtain ⟨F⟩ := h
  have hc := contrIsp_of_chain I Ia Imix
    (lemma_4_22_muVF I.algebra.interpret I.vf I.preparation F)
  obtain ⟨zero, hz⟩ := zero_mem_vf525 I
  obtain ⟨CU, hU⟩ := exists_liftContraction_isomorphic I.head zero hz
    I.algebra.toRVRegularityInputs U
  obtain ⟨CV, hV⟩ := exists_liftContraction_isomorphic I.head zero hz
    I.algebra.toRVRegularityInputs V
  have E := isp_equivalence525 I.algebra (n + 1)
  have iU : Isp ((vfPair (MuRVObject.lift U)).measured CU) U := ⟨_, _, 0, 0, rfl, rfl, hU⟩
  have iV : Isp ((vfPair (MuRVObject.lift V)).measured CV) V := ⟨_, _, 0, 0, rfl, rfl, hV⟩
  exact E.trans (E.symm iU) (E.trans (hc _ _ CU CV) iV)

/-- In degree `0` the lift of `U` has the same points and form as `U`. -/
theorem lift_toRV0_isomorphic (U : MuRVObject M₀ S 0) : (MuRVObject.lift U).toRV0.Isomorphic U := by
  have hset : DegreeZero.rvPart (MuRVObject.lift U).carrier = U.carrier := by
    ext t
    exact (MuRVObject.mem_lift_iff U (DegreeZero.rvPoint t)).trans
      ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, Subsingleton.elim _ _⟩⟩
  refine (IntegrationTCVF.Section3.MuRVObject.isomorphic_zero_iff
    (U := (MuRVObject.lift U).toRV0) (V := U)).mpr ⟨Set.equivOfEq hset, ?_, fun x => ?_⟩
  · exact definable_identity_label M₀ S (DegreeZero.isRVSet_rvPart (MuRVObject.lift U).definable)
  · exact congrArg U.form (Subtype.ext (ObjectLift.tag_val U.toRVObject _))

/-- In degree `0`, isomorphic lifts come from isomorphic objects. -/
theorem isomorphic_of_lift_isomorphic_zero (I : RVAlgebraInputs S) (U V : MuRVObject M₀ S 0)
    (h : (MuRVObject.lift U).Isomorphic (MuRVObject.lift V)) : U.Isomorphic V :=
  MuRVObject.isomorphic_trans' I (MuRVObject.isomorphic_symm' I (lift_toRV0_isomorphic U))
    (MuRVObject.isomorphic_trans' I (MuVFObject.isomorphic_iff_toRV0.mp h) (lift_toRV0_isomorphic V))

include I Ia Imix in
/-- **Proposition 5.25**, the converse, for isomorphic lifts, in every degree. -/
theorem isp_of_lift_isomorphic' (U V : MuRVObject M₀ S k)
    (h : (MuRVObject.lift U).Isomorphic (MuRVObject.lift V)) : Isp U V := by
  cases k with
  | zero => exact ⟨U, V, 0, 0, rfl, rfl, isomorphic_of_lift_isomorphic_zero I.algebra U V h⟩
  | succ n => exact isp_of_lift_isomorphic I Ia Imix U V h

end Ordinary

section Proper

variable {k : ℕ}

theorem vfPair_isProperInvariantPair {B : MuVFObject M₀ S k}
    (hB : MuVFObject.IsProperInvariantObject B) :
    IsProperInvariantPair (L := L) (P := P) (vfPair B).carrier (vfPair B).form := hB

theorem vfPair_sharp_isProperInvariantObject (I : ContractionComparisonInputs S)
    {B : MuVFObject M₀ S k} (hB : MuVFObject.IsProperInvariantObject B) :
    MuVFObject.IsProperInvariantObject (vfPair B).sharp :=
  (vfPair B).sharp_isProperInvariantObject I.covariance
    ((vfPair_isProperInvariantPair hB).isProperInvariant_formGraph I.covariance)

private theorem exists_sharpDiamondStep (I : ContractionComparisonInputs S)
    {B : MuVFObject M₀ S k} (hB : MuVFObject.IsProperInvariantObject B) :
    ∃ f : DiamondStep (vfPair B).sharp B, FieldFixedOn (fromSorted (vfPair B).sharp.carrier) f.map := by
  let X := fromSorted (vfPair B).sharp.carrier
  have hX : X = formGraph (MuVFObject.formExt B) '' fromSorted B.carrier :=
    fromSorted_sharp_eq_graphFamily525 (vfPair B)
  have hXs : IsProperInvariant O X := (vfPair_sharp_isProperInvariantObject I hB).1
  have hXdef := mixedPred_of_sorted mem_fromSorted_iff (vfPair B).sharp.definable
  have hgraph : MixedPred S (GraphOn X dropLast) := by
    have hv := MixedPred.iInter fun i : Fin k =>
      MixedPred.eq_vf (S := S) (R := Fin (B.rvArity + 1) ⊕ Fin B.rvArity) (Sum.inl i) (Sum.inr i)
    have hr := MixedPred.iInter fun j : Fin B.rvArity =>
      MixedPred.eq_rv (S := S) (I := Fin k ⊕ Fin k) (Sum.inl (Fin.castSucc j)) (Sum.inr j)
    exact ((hXdef.comap Sum.inl Sum.inl).and (hv.and hr)).congr fun _ _ => by
      simp only [GraphOn, dropLast, Prod.mk.injEq, funext_iff, Function.comp_apply, Fin.init]
      rfl
  have hbij : BijOn dropLast X (fromSorted B.carrier) := by
    rw [hX]
    refine ⟨?_, ?_, fun x hx => ⟨formGraph (MuVFObject.formExt B) x, mem_image_of_mem _ hx,
      dropLast_formGraph _ _⟩⟩
    · rintro _ ⟨x, hx, rfl⟩
      rwa [dropLast_formGraph]
    · rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩ he
      simp only [dropLast_formGraph] at he
      rw [he]
  have hform : ∀ x ∈ X, MuVFObject.formExt (vfPair B).sharp x =
      MuVFObject.formExt B (dropLast x) := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := hX.subset hx
    have he := MuVFObject.formExt_of_mem (vfPair B).sharp hx
    change MuVFObject.formExt (vfPair B).sharp (formGraph (MuVFObject.formExt B) y) =
      (formGraph (MuVFObject.formExt B) y).2 (Fin.last _) at he
    rw [he, dropLast_formGraph]
    exact Fin.snoc_last (α := fun _ => RV0 O) _ _
  obtain ⟨γ, hγ, hinv⟩ := hXs.radius
  have hfib s t : IsInvariant O (fun _ : Fin k => γ) (fiberDom X dropLast s t) := by
    by_cases ht : Fin.init s = t
    · exact (isInvariant_const_iff hγ).mpr fun a ha b hb => ⟨
        (isInvariant_const_iff hγ).mp (hinv s) a ha.1 hb, ht⟩
    · exact (isInvariant_const_iff hγ).mpr fun _ ha => (ht ha.2).elim
  let f := fieldFixedDiamondStep hXs hB.1 (fun x => Fin.init x.2) hgraph hbij hform hγ hfib
  exact ⟨f, fun _ _ => rfl⟩

/-- Transporting a diamond step to the form graphs preserves its relatively unary coordinate. -/
theorem exists_sharpDiamondStep_relativelyUnary (I : ContractionComparisonInputs S)
    {A B : MuVFObject M₀ S k} (hA : MuVFObject.IsProperInvariantObject A)
    (hB : MuVFObject.IsProperInvariantObject B) (i : Fin k) (f : DiamondStep A B)
    (hf : RelativelyUnaryOn i (fromSorted A.carrier) f.map) :
    ∃ g : DiamondStep (vfPair A).sharp (vfPair B).sharp,
      RelativelyUnaryOn i (fromSorted (vfPair A).sharp.carrier) g.map := by
  have hAs := vfPair_sharp_isProperInvariantObject I hA
  have hBs := vfPair_sharp_isProperInvariantObject I hB
  obtain ⟨s, hs⟩ := exists_sharpDiamondStep I hA
  obtain ⟨t, ht⟩ := exists_sharpDiamondStep I hB
  obtain ⟨r, _, hr⟩ := DiamondStep.exists_symm I.covariance I.vf hBs hB t
  have hrfix : FieldFixedOn (fromSorted B.carrier) r.map := by
    intro y hy
    exact (ht _ (r.image.subset (mem_image_of_mem r.map hy))).symm.trans
      (congrArg Prod.fst (hr y hy))
  have h₁ : RelativelyUnaryOn i (fromSorted (vfPair A).sharp.carrier) (f.map ∘ s.map) := by
    intro x hx j hj
    exact (hf _ (s.image.subset (mem_image_of_mem s.map hx)) j hj).trans (congrFun (hs x hx) j)
  let g := DiamondStep.compOfUnary I.covariance I.vf hAs hB s f (Or.inl ⟨i, h₁⟩)
  have h₂ : RelativelyUnaryOn i (fromSorted (vfPair A).sharp.carrier) (r.map ∘ g.map) := by
    intro x hx j hj
    exact (congrFun (hrfix _ (g.image.subset (mem_image_of_mem g.map hx))) j).trans
      (h₁ x hx j hj)
  exact ⟨DiamondStep.compOfUnary I.covariance I.vf hAs hBs g r (Or.inl ⟨i, h₂⟩), h₂⟩

section ContractionInvariance

local instance properContractionClassTopology : TopologicalSpace K := Preorder.topology K

/-- Proper standard contractions of the pairs of `A` and `B` have related measured endpoints. -/
@[expose] def ContrIspDb {k : ℕ} (A B : MuVFObject M₀ S k) : Prop :=
  ∀ (σ τ : Equiv.Perm (Fin k)) (C : StandardContraction .proper (vfPair A).graphFamily σ)
    (D : StandardContraction .proper (vfPair B).graphFamily τ),
    IspDb ((vfPair A).measuredDb C) ((vfPair B).measuredDb D)

variable (I : ContractionComparisonInputs S)
  (Ia : ∀ {r : ℕ} (a : Fin r → K), ContractionComparisonInputs (baseAt S a))

include I in
private theorem contrIspDb_trans {k : ℕ} {A B C : MuVFObject M₀ S k}
    (hB : MuVFObject.IsProperInvariantObject B) (hAB : ContrIspDb A B) (hBC : ContrIspDb B C) :
    ContrIspDb A C := by
  intro σ τ F H
  obtain ⟨G⟩ := (vfPair B).lemma_5_14 I.covariance I.preparation I.points
    (vfPair_isProperInvariantPair hB) σ
  exact (lemma524IspDb_equivalence I.algebra _).trans (hAB σ σ F G) (hBC σ τ G H)

include I Ia in
private theorem contrIspDb_of_step {n : ℕ} {A B : MuVFObject M₀ S (n + 1)}
    (hA : MuVFObject.IsProperInvariantObject A) (hB : MuVFObject.IsProperInvariantObject B)
    (f : DiamondStep A B) : ContrIspDb A B := by
  obtain ⟨i, hi⟩ : ∃ i : Fin (n + 1), RelativelyUnaryOn i (fromSorted A.carrier) f.map := by
    rcases f.unary with h | h
    · exact h
    · exact ⟨0, fun x hx j _ => congrFun (h x hx) j⟩
  obtain ⟨g, hg⟩ := exists_sharpDiamondStep_relativelyUnary I hA hB i f hi
  have hA' := vfPair_isProperInvariantPair hA
  have hB' := vfPair_isProperInvariantPair hB
  intro σ τ C D
  let ρ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 i
  obtain ⟨C₀⟩ := (vfPair A).lemma_5_14 I.covariance I.preparation I.points hA' ρ
  obtain ⟨D₀⟩ := (vfPair B).lemma_5_14 I.covariance I.preparation I.points hB' ρ
  have E := lemma524IspDb_equivalence I.algebra (n + 1 + 0)
  exact E.trans (ContractionPair.standardContractions_ispDb I Ia (vfPair A) hA' C C₀)
    (E.trans (ContractionPair.corollary_5_17_db I Ia (vfPair A) (vfPair B) hA' hB' i g hg ρ
      (Equiv.swap_apply_left 0 i) C₀ D₀)
      (ContractionPair.standardContractions_ispDb I Ia (vfPair B) hB' D₀ D))

include I Ia in
/-- The proper contraction class in positive degree is invariant under diamond morphisms. -/
theorem contrIspDb_of_diamondHom {n : ℕ} {A B : MuVFObject M₀ S (n + 1)}
    (f : DiamondHom A B) : ContrIspDb A B := by
  rcases f with ⟨_, chain⟩
  induction chain with
  | refl A hA =>
    intro σ τ C D
    exact ContractionPair.standardContractions_ispDb I Ia (vfPair A)
      (vfPair_isProperInvariantPair hA) C D
  | @cons A B C g hA s tail ih =>
    have hB := (DiamondHom.mk g tail).source_isProperInvariantObject
    exact contrIspDb_trans I hB (contrIspDb_of_step I Ia hA hB s) ih

end ContractionInvariance

local notation "μRVdb" => muRVdb M₀ S
local notation "V◇" => muVFDiamondLevels O L P S

variable (I : ContractionComparisonInputs S)
  (Ia : ∀ {r : ℕ} (a : Fin r → K), ContractionComparisonInputs (baseAt S a))

include I Ia in
private theorem ispDb_of_boundedLift_diamondHom {k : ℕ} (U V : (μRVdb).Obj k)
    (hU : IsDoublyBoundedRV O U.1.carrier) (hV : IsDoublyBoundedRV O V.1.carrier)
    (f : DiamondHom (MuRVObject.lift U.1) (MuRVObject.lift V.1)) : IspDb U V := by
  cases k with
  | zero =>
    obtain ⟨F, _⟩ := f.exists_hom I.vf
    exact ⟨U, V, 0, 0, rfl, rfl, isomorphic_of_lift_isomorphic_zero I.algebra U.1 V.1 ⟨F⟩⟩
  | succ n =>
    have h := contrIspDb_of_diamondHom I Ia f
    obtain ⟨C, hC⟩ := exists_liftContractionDb_isomorphic I U hU
    obtain ⟨D, hD⟩ := exists_liftContractionDb_isomorphic I V hV
    have iU : IspDb ((vfPair (MuRVObject.lift U.1)).measuredDb C) U := ⟨_, _, 0, 0, rfl, rfl, hC⟩
    have iV : IspDb ((vfPair (MuRVObject.lift V.1)).measuredDb D) V := ⟨_, _, 0, 0, rfl, rfl, hD⟩
    have E := lemma524IspDb_equivalence I.algebra (n + 1)
    exact E.trans (E.symm iU) (E.trans (h _ _ C D) iV)

include Ia in
/-- Equal diamond lift classes imply the existence of isomorphic bounded blowups. -/
theorem ispDb_of_diamondLiftClass_eq {k : ℕ} (U V : (μRVdb).Obj k)
    (h : diamondLiftClass I.algebra I.covariance U = diamondLiftClass I.algebra I.covariance V) :
    IspDb U V := by
  let R (W : (μRVdb).Obj k) :=
    exists_diamond_recoding I.algebra.interpret I.algebra.laws I.algebra.sat W.1 W.2
  let W' (W : (μRVdb).Obj k) : (μRVdb).Obj k := ⟨(R W).choose, (R W).choose_spec.choose_spec.1⟩
  have hc (W : (μRVdb).Obj k) : IsDoublyBoundedRV O (W' W).1.carrier :=
    (R W).choose_spec.choose_spec.2.1
  let Z (W : (μRVdb).Obj k) : V◇.Obj k :=
    ⟨MuRVObject.lift (W' W).1,
      MuRVObject.isProperInvariantObject_lift I.covariance (W' W).1 (W' W).2 (hc W)⟩
  have hlift : V◇.lpcls (Z U) = V◇.lpcls (Z V) := h
  obtain ⟨f⟩ := (muVFDiamondLevels_lpcls_eq_iff_hom I.covariance I.vf (A := Z U) (B := Z V)).mp hlift
  have hr (W : (μRVdb).Obj k) : IspDb W (W' W) :=
    ⟨W, W' W, 0, 0, rfl, rfl, (R W).choose_spec.choose_spec.2.2.2.2.2⟩
  have E := lemma524IspDb_equivalence I.algebra k
  exact E.trans (hr U) (E.trans (ispDb_of_boundedLift_diamondHom I Ia (W' U) (W' V)
    (hc U) (hc V) f) (E.symm (hr V)))

end Proper

end IntegrationTCVF.Section5
