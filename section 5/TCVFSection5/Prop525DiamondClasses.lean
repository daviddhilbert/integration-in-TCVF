module

public import TCVFSection4.DiamondMorphisms
public import TCVFSection5.Realization
import all TCVFSection5.Lemma515Diamond
import all TCVFSection5.Lemma515DiamondStructure
import all TCVFSection5.Lemma515Realization
import all TCVFSection4.DiamondCategories
import all TCVFSection4.RelativelyUnaryChains
import all TCVFSection4.FormGraph
import all TCVFSection4.GammaDiamond

/-!
# Diamond morphisms from equal classes

Tagged sums and restrictions of relatively unary diamond steps realize the sum and cut
relations. Equality of proper measured `VF` classes is therefore equivalent to the existence
of a diamond morphism in the same degree.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section5
  IntegrationTCVF.Section2 IntegrationTCVF.Section3 IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local instance prop525DbClassesTopology : TopologicalSpace K := Preorder.topology K

local notation "Obj" => MuVFObject M₀ S
local notation "V◇" => muVFDiamondLevels O L P S
local notation "Point[" k ", " r "]" =>
  SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r))

local notation "Pair[" k ", " r "]" => (Fin k → K) × (Fin r → RV0 O)

variable {k : ℕ} {F : OrderedFieldTerms L}

/-- Glue diamond steps on matching partitions when all steps fix the field coordinates
outside a common coordinate, or when they all fix every field coordinate. -/
private theorem diamondTag_glue_of_common_coordinate (I : CovarianceInputs (L := L) O P F) (Idim : MuVFInputs S)
    {X Y : Obj k} (hX : MuVFObject.IsProperInvariantObject X)
    (hY : MuVFObject.IsProperInvariantObject Y) {ι : Type} [Finite ι]
    {A B : ι → Obj k} (T : ∀ i, DiamondTag (A i) X) (U : ∀ i, DiamondTag (B i) Y)
    (hTc : (⋃ i, (T i).map '' fromSorted (A i).carrier) = fromSorted X.carrier)
    (hUc : (⋃ i, (U i).map '' fromSorted (B i).carrier) = fromSorted Y.carrier)
    (hTd : Pairwise fun i j => Disjoint ((T i).map '' fromSorted (A i).carrier)
      ((T j).map '' fromSorted (A j).carrier))
    (hUd : Pairwise fun i j => Disjoint ((U i).map '' fromSorted (B i).carrier)
      ((U j).map '' fromSorted (B j).carrier))
    (f : ∀ i, DiamondStep (A i) (B i))
    (hunary : (∃ j, ∀ i, RelativelyUnaryOn (O := O) j (fromSorted (A i).carrier) (f i).map) ∨
      (∀ i, FieldFixedOn (O := O) (fromSorted (A i).carrier) (f i).map)) :
    Nonempty (DiamondStep X Y) := by
  classical
  let R (x : Pair[k, X.rvArity]) (y : Pair[k, Y.rvArity]) :=
    ∃ i, ∃ a ∈ fromSorted (A i).carrier, (T i).map a = x ∧ (U i).map ((f i).map a) = y
  have hsrc : ∀ i, ∀ a ∈ fromSorted (A i).carrier, (T i).map a ∈ fromSorted X.carrier :=
    fun i a ha => hTc ▸ mem_iUnion.mpr ⟨i, mem_image_of_mem _ ha⟩
  have htgt : ∀ i, ∀ b ∈ fromSorted (B i).carrier, (U i).map b ∈ fromSorted Y.carrier :=
    fun i b hb => hUc ▸ mem_iUnion.mpr ⟨i, mem_image_of_mem _ hb⟩
  have hfun {x y z} (hy : R x y) (hz : R x z) : y = z := by
    obtain ⟨i, a, ha, rfl, rfl⟩ := hy
    obtain ⟨j, b, hb, he, rfl⟩ := hz
    have hij : i = j := by
      by_contra h
      exact disjoint_left.mp (hTd h) (mem_image_of_mem _ ha) (he ▸ mem_image_of_mem _ hb)
    subst j
    rw [(T i).map_injective he]
  let g (x : Pair[k, X.rvArity]) : Pair[k, Y.rvArity] :=
    if h : ∃ y, R x y then h.choose else (0,0)
  have hg {x y} (h : R x y) : g x = y := by
    have h' : ∃ y, R x y := ⟨y, h⟩
    exact (dite_eq_left h').trans (hfun h'.choose_spec h)
  have hbranch (i) (a) (ha : a ∈ fromSorted (A i).carrier) :
      g ((T i).map a) = (U i).map ((f i).map a) := hg ⟨i, a, ha, rfl, rfl⟩
  have hgraph : MixedPred (O := O) (J := L) (P := P) S (GraphOn (fromSorted X.carrier) g) := by
    have hR : DefinableRelation M₀ S.carrier (fun (x : Point[k, X.rvArity]) (y : Point[k, Y.rvArity]) =>
        R (mixedTuple x) (mixedTuple y)) := by
      unfold DefinableRelation
      convert (SortedDefinableOver.iUnion fun i => diamondTag_graphical (T i) (U i) (f i)) using 1
      ext w
      simp only [mem_iUnion, mem_ofPred_eq, R]
    refine (diamond_pred_of_relation (A := X) (B := Y) hR).congr fun v t => ?_
    constructor
    · rintro ⟨i, a, ha, he, hr⟩
      exact ⟨he ▸ hsrc i a ha, hg ⟨i, a, ha, he, hr⟩⟩
    · rintro ⟨ha, he⟩
      obtain ⟨i, a, hA, hTa⟩ := mem_iUnion.mp (hTc.symm ▸ ha)
      exact ⟨i, a, hA, hTa, (hbranch i a hA).symm.trans ((congrArg g hTa).trans he)⟩
  obtain ⟨G, hG, hGgraph, hGmap⟩ := gammaDiamond_total_map I.section2.terms hgraph
  have hmap (i) (p) (hp : p ∈ fromSorted (A i).carrier) :
      G ((T i).map p) = (U i).map ((f i).map p) :=
    (hG (hsrc i p hp)).trans (hbranch i p hp)
  have himage : G '' fromSorted X.carrier = fromSorted Y.carrier := by
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.mp (hTc.symm ▸ ha)
      rw [hmap i p hp]
      exact htgt i _ ((f i).image.subset (mem_image_of_mem _ hp))
    · intro hx
      obtain ⟨i, b, hb, rfl⟩ := mem_iUnion.mp (hUc.symm ▸ hx)
      obtain ⟨a, ha, rfl⟩ := (f i).image.superset hb
      exact ⟨_, hsrc i a ha, hmap i a ha⟩
  have hinj : InjOn G (fromSorted X.carrier) := by
    intro x hx y hy he
    obtain ⟨i, a, ha, rfl⟩ := mem_iUnion.mp (hTc.symm ▸ hx)
    obtain ⟨j, b, hb, rfl⟩ := mem_iUnion.mp (hTc.symm ▸ hy)
    rw [hmap i a ha, hmap j b hb] at he
    have haB : (f i).map a ∈ fromSorted (B i).carrier := (f i).image.subset (mem_image_of_mem _ ha)
    have hbB : (f j).map b ∈ fromSorted (B j).carrier := (f j).image.subset (mem_image_of_mem _ hb)
    have hij : i = j := by
      by_contra h
      exact disjoint_left.mp (hUd h) (mem_image_of_mem _ haB) (he.symm ▸ mem_image_of_mem _ hbB)
    subst j
    exact congrArg (T i).map ((f i).injOn ha hb ((U i).map_injective he))
  have hopen (i) (s t) := diamond_fibers_clopen I (f i).covariant s t
  have hD {i} {s : Fin (A i).rvArity → RV0 O} {t : Fin (B i).rvArity → RV0 O} :
      fiberDom (fromSorted (A i).carrier) (f i).map s t ⊆
        fiberDom (fromSorted X.carrier) G ((T i).label s) ((U i).label t) := by
    rintro b ⟨hb, hbt⟩
    exact ⟨hsrc i (b,s) hb, (congrArg Prod.snd (hmap i (b,s) hb)).trans (congrArg (U i).label hbt)⟩
  have hfield {i} {s : Fin (A i).rvArity → RV0 O} {t : Fin (B i).rvArity → RV0 O} :
      EqOn (fiberMap G ((T i).label s)) (fiberMap (f i).map s)
        (fiberDom (fromSorted (A i).carrier) (f i).map s t) := fun b hb =>
    congrArg Prod.fst (hmap i (b,s) hb.1)
  have hRange {i} {s : Fin (A i).rvArity → RV0 O} {t : Fin (B i).rvArity → RV0 O} :
      fiberRan (fromSorted (A i).carrier) (f i).map s t ⊆
        fiberRan (fromSorted X.carrier) G ((T i).label s) ((U i).label t) := by
    rintro b ⟨a, ha, rfl⟩
    exact ⟨a, hD ha, hfield ha⟩
  have hfiber {s t a} (ha : a ∈ fiberDom (fromSorted X.carrier) G s t) :
      ∃ (i : ι) (u : Fin (A i).rvArity → RV0 O) (v : Fin (B i).rvArity → RV0 O),
        (T i).label u = s ∧ (U i).label v = t ∧
          a ∈ fiberDom (fromSorted (A i).carrier) (f i).map u v := by
    obtain ⟨i, ⟨b,u⟩, hb, he⟩ := mem_iUnion.mp (hTc.symm ▸ ha.1)
    have hba : b = a := congrArg Prod.fst he
    subst b
    refine ⟨i, u, ((f i).map (a,u)).2, congrArg Prod.snd he, ?_, hb, rfl⟩
    have h := congrArg Prod.snd (hmap i (a,u) hb)
    rw [he] at h
    exact h.symm.trans ha.2
  have hdom s t : IsOpen (fiberDom (fromSorted X.carrier) G s t) := by
    rw [isOpen_iff_mem_nhds]
    intro a ha
    obtain ⟨i, u, v, rfl, rfl, h⟩ := hfiber ha
    exact Filter.mem_of_superset ((hopen i u v).1.isOpen.mem_nhds h) hD
  have hran s t : IsOpen (fiberRan (fromSorted X.carrier) G s t) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨i, u, v, rfl, rfl, h⟩ := hfiber ha
    exact Filter.mem_of_superset ((hopen i u v).2.isOpen.mem_nhds
      ⟨a, h, (hfield h).symm⟩) hRange
  have hcont s t : ContinuousOn (fiberMap G s) (fiberDom (fromSorted X.carrier) G s t) := by
    intro a ha
    obtain ⟨i, u, v, rfl, rfl, h⟩ := hfiber ha
    exact (((f i).cont u v).congr hfield a h).mono_of_mem_nhdsWithin
      (nhdsWithin_le_nhds ((hopen i u v).1.isOpen.mem_nhds h))
  have hG_unary : IsUnaryStepOn (O := O) (fromSorted X.carrier) G := by
    rcases hunary with ⟨j, hj⟩ | hfixed
    · refine Or.inl ⟨j, fun x hx l hl => ?_⟩
      obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.mp (hTc.symm ▸ hx)
      rw [hmap i p hp]
      exact hj i p hp l hl
    · refine Or.inr fun x hx => ?_
      obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.mp (hTc.symm ▸ hx)
      rw [hmap i p hp]
      exact hfixed i p hp
  refine ⟨⟨G, hG_unary, hinj, himage, hGgraph, hcont,
    isProperCovariant_of_bijective I (MixedPred.toTop (mixedPred_of_sorted mem_fromSorted_iff X.definable))
      hGmap hX.1 hY.1 himage hinj hcont hdom hran, ?_⟩⟩
  choose N hN hsmall hJ using fun i => (f i).jacobian
  have hNG i := ((T i).graph.image (hN i) : SortedDefinableOver M₀ S.carrier ((T i).sortedMap '' N i))
  refine ⟨⋃ i, (T i).sortedMap '' N i, SortedDefinableOver.iUnion hNG,
    vfDimLT_iUnion Idim.toVFDimensionInputs hNG (fun i =>
      vfDimLT_definableImage Idim.toVFDimensionInputs (T i).sortedMap_injective (T i).graph (hN i)
        (hsmall i)), ?_⟩
  intro x hx hN' J hJ'
  obtain ⟨i, ⟨a,s⟩, ha, he⟩ := mem_iUnion.mp (hTc.symm ▸ ((mem_fromSorted_iff x).mp hx))
  have hsx : (T i).label s = x .rv := congrArg Prod.snd he
  have hax : a = x .vf := congrArg Prod.fst he
  have hJx : HasVFJacobianAt (fiberMap G ((T i).label s)) a J := by
    rw [hsx, hax]
    exact hJ'
  let t := ((f i).map (a,s)).2
  have haD : a ∈ fiberDom (fromSorted (A i).carrier) (f i).map s t := ⟨ha, rfl⟩
  have hJF := diamond_hasVFJacobian_congr (hopen i s t).1.isOpen haD hfield hJx
  have hxi : mixedPoint a s ∉ N i := by
    intro hi
    apply hN'
    apply mem_iUnion.mpr
    refine ⟨i, mixedPoint a s, hi, ?_⟩
    exact (congrArg (fun p => mixedPoint p.1 p.2) he).trans (mixedPoint_eta x)
  have hval := hJ i (mixedPoint a s) ha hxi J hJF
  have hB : (f i).map (a,s) ∈ fromSorted (B i).carrier :=
    (f i).image.subset (mem_image_of_mem _ ha)
  rw [← he, hmap i _ ha, ← (T i).form (a,s) ha, ← (U i).form _ hB]
  exact hval

private def diamondHomOfStep {A B : Obj k}
    (hA : MuVFObject.IsProperInvariantObject A) (hB : MuVFObject.IsProperInvariantObject B)
    (f : DiamondStep A B) : DiamondHom A B :=
  ⟨f.map, .cons hA f (.refl B hB)⟩

private theorem diamondHom_of_nonempty_step {A B : Obj k}
    (hA : MuVFObject.IsProperInvariantObject A) (hB : MuVFObject.IsProperInvariantObject B) :
    Nonempty (DiamondStep A B) → Nonempty (DiamondHom A B) :=
  Nonempty.map (diamondHomOfStep hA hB)

private theorem diamondHom_map_steps {A B : Obj k} (T : Obj k → Obj k)
    (hT : ∀ {X}, MuVFObject.IsProperInvariantObject X → MuVFObject.IsProperInvariantObject (T X))
    (step : ∀ {X Y}, MuVFObject.IsProperInvariantObject X → MuVFObject.IsProperInvariantObject Y →
      DiamondStep X Y → Nonempty (DiamondStep (T X) (T Y)))
    (f : DiamondHom A B) : Nonempty (DiamondHom (T A) (T B)) := by
  obtain ⟨_, p⟩ := f
  induction p with
  | refl X hX => exact ⟨DiamondHom.id _ (hT hX)⟩
  | cons hX s p ih =>
    have hY := (DiamondHom.mk _ p).source_isProperInvariantObject
    obtain ⟨s'⟩ := step hX hY s
    obtain ⟨g⟩ := ih
    exact ⟨(diamondHomOfStep (hT hX) (hT hY) s').comp g⟩

private theorem dbPair_step_left (I : CovarianceInputs (L := L) O P F) (Idim : MuVFInputs S)
    {A B C : Obj k} (hA : MuVFObject.IsProperInvariantObject A)
    (hB : MuVFObject.IsProperInvariantObject B) (hC : MuVFObject.IsProperInvariantObject C)
    (f : DiamondStep A B) : Nonempty (DiamondStep (dbPair I A C) (dbPair I B C)) := by
  refine diamondTag_glue_of_common_coordinate I Idim (dbPair_proper I hA hC)
    (dbPair_proper I hB hC) (dbPairTag I A C) (dbPairTag I B C)
    (dbPairTag_cover I A C) (dbPairTag_cover I B C) (dbPairTag_disjoint I A C)
    (dbPairTag_disjoint I B C) (fun i => i.rec (DiamondStep.refl C hC) f) ?_
  rcases f.unary with ⟨j, hj⟩ | hfixed
  · exact Or.inl ⟨j, fun i => i.rec (fun _ _ _ _ => rfl) hj⟩
  · exact Or.inr fun i => i.rec (fun _ _ => rfl) hfixed

private theorem dbPair_step_right (I : CovarianceInputs (L := L) O P F) (Idim : MuVFInputs S)
    {A B C : Obj k} (hA : MuVFObject.IsProperInvariantObject A)
    (hB : MuVFObject.IsProperInvariantObject B) (hC : MuVFObject.IsProperInvariantObject C)
    (f : DiamondStep B C) : Nonempty (DiamondStep (dbPair I A B) (dbPair I A C)) := by
  refine diamondTag_glue_of_common_coordinate I Idim (dbPair_proper I hA hB)
    (dbPair_proper I hA hC) (dbPairTag I A B) (dbPairTag I A C)
    (dbPairTag_cover I A B) (dbPairTag_cover I A C) (dbPairTag_disjoint I A B)
    (dbPairTag_disjoint I A C) (fun i => i.rec f (DiamondStep.refl A hA)) ?_
  rcases f.unary with ⟨j, hj⟩ | hfixed
  · exact Or.inl ⟨j, fun i => i.rec hj (fun _ _ _ _ => rfl)⟩
  · exact Or.inr fun i => i.rec hfixed (fun _ _ => rfl)

private theorem dbPair_hom (I : CovarianceInputs (L := L) O P F) (Idim : MuVFInputs S)
    {A B C D : Obj k} (f : DiamondHom A B) (g : DiamondHom C D)
    (hB : MuVFObject.IsProperInvariantObject B) :
    Nonempty (DiamondHom (dbPair I A C) (dbPair I B D)) := by
  have hC := g.source_isProperInvariantObject
  obtain ⟨left⟩ := diamondHom_map_steps (fun X => dbPair I X C) (fun h => dbPair_proper I h hC)
    (fun hX hY s => dbPair_step_left I Idim hX hY hC s) f
  obtain ⟨right⟩ := diamondHom_map_steps (dbPair I B) (fun h => dbPair_proper I hB h)
    (dbPair_step_right I Idim hB) g
  exact ⟨left.comp right⟩

private theorem proper_restriction_of_diamond_step (I : CovarianceInputs (L := L) O P F)
    {A B : Obj k} (hA : MuVFObject.IsProperInvariantObject A) {D : Set Point[k, A.rvArity]}
    (hD : SortedDefinableOver M₀ S.carrier D) (hDA : D ⊆ A.carrier)
    (f : DiamondStep (IntegrationTCVF.Section3.MuVFObject.restrict A D hD hDA) B) :
    MuVFObject.IsProperInvariantObject (IntegrationTCVF.Section3.MuVFObject.restrict A D hD hDA) := by
  let R := IntegrationTCVF.Section3.MuVFObject.restrict A D hD hDA
  obtain ⟨δ, hδ, hδf⟩ := f.covariant.exists_uniform I
  obtain ⟨γ, hγ, hγf⟩ := form_uniform I hA
  refine isProperInvariantObject_of_const I R
    ⟨f.covariant.bounded_dom, f.covariant.doublyBounded_dom, δ, hδ, fun s =>
      (isInvariant_const_iff hδ).mpr ?_⟩ ⟨γ, hγ, fun p hp b hb hbR => ?_⟩
  · intro a ha b hb
    have hd : a ∈ fiberDom (fromSorted R.carrier) f.map s (f.map (a, s)).2 := ⟨ha, rfl⟩
    obtain ⟨_, _, _, hdom, _⟩ := hδf s _ ⟨a, hd⟩
    exact ((isInvariant_const_iff hδ).mp hdom a hd hb).1
  · have he {p} (hp : p ∈ fromSorted R.carrier) :
        MuVFObject.formExt R p = MuVFObject.formExt A p :=
      (dbRestrictionTag hD hDA).form p hp
    rw [he hbR, he hp]
    exact (hγf _ (hDA hp) b hb).2

private theorem dbPair_cut_hom (I : CovarianceInputs (L := L) O P F) (Idim : MuVFInputs S)
    {A B C : V◇.Obj k} (h : V◇.IsCut A B C) :
    Nonempty (DiamondHom A.1 (dbPair I B.1 C.1)) := by
  obtain ⟨X, Y, hX, hY, hXA, hYA, hd, hc, ⟨f⟩, ⟨g⟩⟩ := h
  let R := IntegrationTCVF.Section3.MuVFObject.restrict A.1 X hX hXA
  let Q := IntegrationTCVF.Section3.MuVFObject.restrict A.1 Y hY hYA
  have hR := proper_restriction_of_diamond_step I A.2 hX hXA f
  have hQ := proper_restriction_of_diamond_step I A.2 hY hYA g
  let T (i : Bool) : DiamondTag (cond i R Q) A.1 :=
    i.rec (dbRestrictionTag hY hYA) (dbRestrictionTag hX hXA)
  have himage (i : Bool) : (T i).map '' fromSorted (cond i R Q).carrier =
      cond i (fromSorted X) (fromSorted Y) := by
    cases i
    · exact image_id (fromSorted Y)
    · exact image_id (fromSorted X)
  have hTc : (⋃ i, (T i).map '' fromSorted (cond i R Q).carrier) = fromSorted A.1.carrier := by
    simp_rw [himage]
    rw [← Set.union_eq_iUnion]
    ext a
    change mixedPoint a.1 a.2 ∈ X ∪ Y ↔ mixedPoint a.1 a.2 ∈ A.1.carrier
    rw [hc]
  have hTd : Pairwise fun i j => Disjoint ((T i).map '' fromSorted (cond i R Q).carrier)
      ((T j).map '' fromSorted (cond j R Q).carrier) := by
    have hd' : Disjoint (fromSorted X) (fromSorted Y) :=
      disjoint_left.mpr fun _ ha hb => disjoint_left.mp hd ha hb
    simp_rw [himage]
    intro i j hij
    cases i <;> cases j
    · exact (hij rfl).elim
    · exact hd'.symm
    · exact hd'
    · exact (hij rfl).elim
  obtain ⟨recoding⟩ := diamondTag_glue_of_common_coordinate I Idim A.2 (dbPair_proper I hR hQ)
    T (dbPairTag I R Q) hTc (dbPairTag_cover I R Q) hTd (dbPairTag_disjoint I R Q)
    (fun i => i.rec (DiamondStep.refl Q hQ) (DiamondStep.refl R hR))
    (Or.inr (fun i => i.rec (fun _ _ => rfl) (fun _ _ => rfl)))
  obtain ⟨tail⟩ := dbPair_hom I Idim (diamondHomOfStep hR B.2 f) (diamondHomOfStep hQ C.2 g) B.2
  exact ⟨(diamondHomOfStep A.2 (dbPair_proper I hR hQ) recoding).comp tail⟩

private def diamondChainLevels (S : SortedSubstructure M₀) : GradedScissors :=
  { muVFDiamondLevels O L P S with Iso := fun X Y => Nonempty (DiamondHom X.1 Y.1) }

/-- Equal classes in the proper measured VF presentation are related by a chain of diamond
steps. -/
theorem muVFDiamondLevels_lpcls_eq_iff_hom (I : CovarianceInputs (L := L) O P F)
    (Idim : MuVFInputs S) {A B : V◇.Obj k} :
    V◇.lpcls A = V◇.lpcls B ↔ Nonempty (DiamondHom A.1 B.1) := by
  let C := diamondChainLevels S
  let sum (X Y : C.Obj k) : C.Obj k :=
    ⟨dbPair I X.1 Y.1, dbPair_proper I X.2 Y.2⟩
  let data : SumData C k :=
    { sum := sum
      empty := dbEmptyVF I k
      iso_refl := fun X => ⟨DiamondHom.id X.1 X.2⟩
      iso_symm := fun {_ Y} ⟨f⟩ => ⟨f.symm I Idim Y.2⟩
      iso_trans := fun ⟨f⟩ ⟨g⟩ => ⟨f.comp g⟩
      iso_sum := fun {_ X' _ _} ⟨f⟩ ⟨g⟩ => dbPair_hom I Idim f g X'.2
      sum_comm := fun X Y =>
        diamondHom_of_nonempty_step (sum X Y).2 (sum Y X).2 (dbPair_comm I X.2 Y.2)
      sum_assoc := fun X Y Z => diamondHom_of_nonempty_step (sum (sum X Y) Z).2
        (sum X (sum Y Z)).2 (dbPair_assoc I X.2 Y.2 Z.2)
      sum_empty := fun X => diamondHom_of_nonempty_step (sum X (dbEmptyVF I k)).2 X.2
        (dbPair_empty I X.2)
      iso_empty := fun {X} h => diamondHom_of_nonempty_step X.2 (dbEmptyVF I k).2 (dbIso_empty I h)
      iso_cut := fun h => dbPair_cut_hom I Idim h }
  have hiso (X Y : V◇.Obj k) (h : V◇.Iso X Y) : C.Iso X Y :=
    diamondHom_of_nonempty_step X.2 Y.2 h
  let toChains := V◇.levelPlusMap C id hiso (fun _ _ _ h => h) (fun _ h => h)
  have hmap (X : V◇.Obj k) : toChains (V◇.lpcls X) = C.lpcls X :=
    GradedScissors.levelPlusMap_lpcls (C := V◇) C id hiso (fun _ _ _ h => h) (fun _ h => h) X
  refine ⟨fun h => (lpcls_eq_iff data (U := A) (V := B)).mp ?_, fun ⟨f⟩ => f.lpcls_eq A.2 B.2⟩
  exact (hmap A).symm.trans ((congrArg toChains h).trans (hmap B))

end IntegrationTCVF.Section5
