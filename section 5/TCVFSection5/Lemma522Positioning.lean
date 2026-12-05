module

public import TCVFSection5.TwoCellComparison
public import Section5.TaggedTwoCellCenters
public import Section5.GeneratedParameterSchemes
public import Section5.TagRestrictedContractions
public import Section5.TwoCellAnnotation
public import TCVFSection5.Lemma522Terminals
public import TCVFSection5.RVMorphismAlgebra
import all Section3.AffineSlopes

/-!
# Positioning of the nonproduct fibers

Uniform positioning in both contraction orders, the geometry of balanced tags,
and the measured comparison for interior foci.
-/

public section

noncomputable section

/-! ## Uniform nonproduct positioning -/

namespace IntegrationTCVF.Section5.ContractionPair

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {O : ValuationSubring K} [hO : Fact (IsOrderConvex O)]
  {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)} {m : ℕ}

local notation "Mcan" => canonicalStructure (L := L) O hO.out P
local notation "CSort" => CanonicalSort O
local notation "Fam" => RetainedFieldFamily Mcan S
local notation "Pred" => MixedPred S

variable (A : ContractionPair S 2 m 0)
variable {w : (Fin m → RV0 O) → RV0 O} (tagForm : ∀ p ∈ A.carrier, A.form p = w p.2)
variable (cell : IsTwoCellFamily S A.planeFamily)

include tagForm in
private theorem pairFiber_iff_init {q : A.graphFamily.tags → RV0 O} {x y : K} :
    (x,y) ∈ A.graphFamily.pairFiber q ↔
      ((x,y), Fin.init q) ∈ A.planeFamily ∧ q (Fin.last m) = w (Fin.init q) := by
  change Fin (m + 1) → RV0 O at q
  change (Fin.cases x (fun _ => y),q) ∈ A.graphFamily.carrier ↔ _
  have eq : (Fin.cases x (fun _ => y) : Fin 2 → K) = ![x,y] := by
    funext i
    fin_cases i <;> rfl
  rw [eq]
  constructor
  · rintro ⟨⟨a,t⟩,hp,he⟩
    have ha : a = ![x,y] := congrArg Prod.fst he
    have ht : Fin.snoc t (A.form (a,t)) = q := congrArg Prod.snd he
    rw [tagForm _ hp] at ht
    rw [← ht, Fin.init_snoc, Fin.snoc_last]
    change (![x,y],t) ∈ A.carrier ∧ _
    exact ⟨ha ▸ hp,rfl⟩
  · rintro ⟨hp,hq⟩
    refine ⟨(![x,y],Fin.init q),hp,Prod.ext rfl ?_⟩
    change Fin.snoc (Fin.init q) (A.form (![x,y],Fin.init q)) = q
    rw [tagForm _ hp,← hq,Fin.snoc_init_self]

include tagForm cell in
private theorem fiberwise_cell {q : A.graphFamily.tags → RV0 O}
    (hne : (A.graphFamily.pairFiber q).Nonempty) :
    IsTwoCell (S.adjoinRV (range (Fin.init q))) (A.graphFamily.pairFiber q) := by
  obtain ⟨⟨x,y⟩,hp⟩ := hne
  obtain ⟨hm,hw⟩ := (A.pairFiber_iff_init tagForm).mp hp
  have e : A.graphFamily.pairFiber q = {p | (p,Fin.init q) ∈ A.planeFamily} := by
    ext p
    exact (A.pairFiber_iff_init tagForm).trans (and_iff_left hw)
  rw [e]
  exact cell _ (mem_image_of_mem Prod.snd hm)

private theorem not_product_shapes {X : Fam 2 0} {q : X.tags → RV0 O}
    {f : K → K} {t : RV0 O} (h : GeneralizedEuler.Section5.IsTwoCell O (X.pairFiber q) f t)
    (hne : (X.pairFiber q).Nonempty) (hn : q ∉ X.productFibers) :
    (¬ (∀ a ∈ Prod.fst '' X.pairFiber q, ∀ b ∈ Prod.fst '' X.pairFiber q, f a = f b)) ∧
    (¬ (t ≠ 0 ∧ InjOn f (Prod.fst '' X.pairFiber q) ∧
      (∃ g, DiscToDiscOn O (Prod.fst '' X.pairFiber q) (f '' (Prod.fst '' X.pairFiber q)) f g) ∧
      ImageRadiusAtLeast O (f '' (Prod.fst '' X.pairFiber q)) t)) := by
  obtain ⟨p,hp⟩ := hne
  let D := Prod.fst '' X.pairFiber q
  have hD : p.1 ∈ D := mem_image_of_mem _ hp
  have hs : X.pairFiber q = positionedCell O D f t := by
    ext z
    constructor
    · intro hz
      have hz' : z.1 ∈ D := mem_image_of_mem _ hz
      exact ⟨hz', (Set.ext_iff.mp (h.positioned z.1 hz') z.2).mp hz⟩
    · rintro ⟨hz, ht⟩
      exact (Set.ext_iff.mp (h.positioned z.1 hz) z.2).mpr ht
  have prod {B : Set K} (he : positionedCell O D f t = D ×ˢ B) : False :=
    hn (X.productFiber_of_pairFiber_eq q D B (hs.trans he))
  have const (hc : ∀ x ∈ D, ∀ y ∈ D, f x = f y) : False :=
    prod (constant_positioned_cell_product O D f (f p.1) t fun x hx => hc x hx _ hD)
  refine ⟨const, fun ⟨_,_,_,hi⟩ => ?_⟩
  rcases hi with ⟨b,hb⟩ | ⟨b,s,hs',hb,hlarge⟩
  · exact const (fun x hx y hy =>
      (mem_singleton_iff.mp (hb ▸ mem_image_of_mem f hx)).trans
        (mem_singleton_iff.mp (hb ▸ mem_image_of_mem f hy)).symm)
  · exact prod (positionedCell_product_of_radius O hs' hD
      (fun x hx => hb ▸ mem_image_of_mem f hx) hlarge)

include tagForm cell in
/-- The two projection fibers are empty, singletons, or open discs. -/
theorem projection_shapes_of_tag_form (j : Fin 2) (q : A.graphFamily.tags → RV0 O) :
    (∀ x, (x,q) ∉ A.graphFamily.factorProjection j) ∨
    (∃ w, {x | (x,q) ∈ A.graphFamily.factorProjection j} = {w}) ∨
    ∃ c r, r ≠ 0 ∧ {x | (x,q) ∈ A.graphFamily.factorProjection j} = openDisc O c r := by
  let X := A.graphFamily
  change (∀ x, (x,q) ∉ X.factorProjection j) ∨ _
  by_cases hne : (X.pairFiber q).Nonempty
  · obtain ⟨f,t,h⟩ := A.fiberwise_cell tagForm cell hne
    fin_cases j
    · change _ ∨ (∃ _, X.firstDomain q = _) ∨ ∃ _ _, _ ∧ X.firstDomain q = _
      rw [X.firstDomain_eq_image]
      rcases h.oneCell with hp | ⟨c,r,s,hr,he,_⟩
      · exact Or.inr (Or.inl hp)
      · exact Or.inr (Or.inr ⟨c,r,hr,he⟩)
    · change _ ∨ (∃ _, {x | (x,q) ∈ X.factorProjection 1} = _) ∨ _
      by_cases hprod : q ∈ X.productFibers
      · obtain ⟨⟨x,y⟩,hxy⟩ := hne
        have hx := (X.pairFiber_iff_product hprod x y).mp hxy |>.1
        have hx' : x ∈ Prod.fst '' X.pairFiber q := ⟨(x,y),hxy,rfl⟩
        have e : {z | (z,q) ∈ X.factorProjection 1} = {z | rv O (z - f x) = t} := by
          ext z
          exact ((X.pairFiber_iff_product hprod x z).trans (and_iff_right hx)).symm.trans
            (Set.ext_iff.mp (h.positioned x hx') z)
        exact Or.inr (e ▸ rvFiber_shape O (f x) t)
      · have hg : GeneralizedEuler.Section5.IsTwoCell O (X.pairFiber q) f t :=
          ⟨h.polydisc,h.oneCell,h.positioned,h.kind.imp_right (Or.imp_right (·.geometry))⟩
        have hn := not_product_shapes hg hne hprod
        obtain ⟨_,b,_,s,_,_,_,_,_,hs,_,he,_,_,_⟩ := (hg.kind.resolve_left hn.1).resolve_left hn.2
        refine Or.inr (Or.inr ⟨b,s,hs,?_⟩)
        rw [← he]
        ext y
        exact (X.secondDomain_iff_pair q y).trans
          ⟨fun ⟨x,hxy⟩ => ⟨(x,y),hxy,rfl⟩,fun ⟨p,hp,hp'⟩ => ⟨p.1,hp' ▸ hp⟩⟩
  · left
    intro x hx
    fin_cases j
    · obtain ⟨y,hy⟩ := (X.firstDomain_iff_pair q x).mp hx
      exact hne ⟨(x,y),hy⟩
    · obtain ⟨y,hy⟩ := (X.secondDomain_iff_pair q x).mp hx
      exact hne ⟨(y,x),hy⟩

section Schemes


omit tagForm in
theorem projection_shapes {w : RV0 O} (constant : ∀ p ∈ A.carrier, A.form p = w)
    (cell : IsTwoCellFamily S A.planeFamily) (j : Fin 2) (q : A.graphFamily.tags → RV0 O) :
    (∀ x, (x,q) ∉ A.graphFamily.factorProjection j) ∨
    (∃ w, {x | (x,q) ∈ A.graphFamily.factorProjection j} = {w}) ∨
    ∃ c r, r ≠ 0 ∧ {x | (x,q) ∈ A.graphFamily.factorProjection j} = openDisc O c r :=
  A.projection_shapes_of_tag_form (w := fun _ => w) constant cell j q

private theorem exists_field {I R : Type}
    {B : (I ⊕ Unit → K) → (R → RV0 O) → Prop} (h : Pred B) :
    Pred (fun v q => ∃ y : K, B (Sum.elim v (fun _ => y)) q) :=
  h.exists_vf.congr fun _ _ =>
    ⟨fun ⟨y, hy⟩ => ⟨y (), by simpa only [show (fun _ : Unit => y ()) = y from funext fun _ => rfl] using hy⟩,
     fun ⟨y,hy⟩ => ⟨fun _ => y,hy⟩⟩

private theorem exists_rv {I R : Type}
    {B : (I → K) → (R ⊕ Unit → RV0 O) → Prop} (h : Pred B) :
    Pred (fun v q => ∃ y : RV0 O, B v (Sum.elim q (fun _ => y))) := by
  have h' := MixedPred.exists_mixed (Z := Unit) (h.comap (Sum.inl : I → I ⊕ Empty) id)
  refine h'.congr fun _ _ => ?_
  simp only [Function.comp_def, Sum.elim_inl, id_eq]
  exact ⟨fun ⟨_,y,hy⟩ => ⟨y (), by simpa only [show (fun _ : Unit => y ()) = y from funext fun _ => rfl] using hy⟩,
    fun ⟨y,hy⟩ => ⟨Empty.elim,fun _ => y,hy⟩⟩

private theorem iff_pred {I R : Type} {B C : (I → K) → (R → RV0 O) → Prop}
    (hB : Pred B) (hC : Pred C) : Pred (fun v q => B v q ↔ C v q) :=
  ((hB.imp hC).and (hC.imp hB)).congr fun _ _ => iff_def.symm

private theorem all_field_tuples {Y R : Type} [Finite Y]
    {B : (Y → K) → (R → RV0 O) → Prop} (h : Pred B) :
    Pred (fun (_ : PEmpty → K) q => ∀ v, B v q) :=
  ((h.comap (Sum.inr : Y → PEmpty ⊕ Y) id).forall_vf).congr fun _ _ => Iff.rfl

private def PositioningValid {X : RetainedFieldFamily Mcan S 2 0} (G : (Fin 2 → K) → (X.tags → RV0 O) → Prop) (q : X.tags → RV0 O) (t u : RV0 O) : Prop :=
  u ≠ 0 ∧
  (∀ x, (x,q) ∈ X.factorProjection 0 ↔ ∃ y, G ![x,y] q) ∧
  (∀ y, (y,q) ∈ X.factorProjection 1 ↔ ∃ x, G ![x,y] q) ∧
  (∀ x y x' y', G ![x,y] q → G ![x',y'] q →
    rv O (y - y') = u * rv O (x - x')) ∧
  ∀ x y z, G ![x,y] q → ((x,z) ∈ X.pairFiber q ↔ rv O (z - y) = t)

private theorem comp_pair {α β : Type*} (v : α → β) (i j : α) :
    v ∘ ![i,j] = ![v i,v j] := by
  funext k
  fin_cases k <;> rfl

private theorem positioningValid_definable {X : RetainedFieldFamily Mcan S 2 0}
    (head : HeadPreparationHypotheses (L := L) O hO.out P S)
    (G : (Fin 2 → K) → (X.tags → RV0 O) → Prop) (hG : Pred G) :
    Pred (fun (_ : PEmpty → K) (q : ((X.tags ⊕ Unit) ⊕ Unit) → RV0 O) => PositioningValid G (q ∘ Sum.inl ∘ Sum.inl) (q (.inl (.inr ()))) (q (.inr ()))) := by
  let R := (X.tags ⊕ Unit) ⊕ Unit
  let old : X.tags → R := Sum.inl ∘ Sum.inl
  let par : R := .inl (.inr ())
  let slope : R := .inr ()
  let T (I : Type) := WithBase S.carrier (VRVars I R)
  let vf {I : Type} (i : I) : SortedTerm L E (T I) .vf := .var (.inr i)
  let rvv {I : Type} (i : R) : SortedTerm L E (T I) .rv := .var (.inr i)
  let sub {I : Type} (i j : I) : SortedTerm L E (T I) .rv :=
    rvOfVF (subVF head.fieldTerms (vf i) (vf j))
  have realize_sub {I : Type} (i j : I) (a : SortedAssignment CSort (VRVars I R)) :
      (sub i j).realize Mcan (fun s => Sum.elim Subtype.val (a s)) =
        rv O (a .vf i - a .vf j) := by
    dsimp only [sub]
    rw [eval_rvOfVF O hO.out P, eval_subVF O hO.out P head.fieldTerms head.minusOne
      head.minusOne_realizes head.fieldTerms_realize]
    rfl
  have hn : Pred (fun (_ : PEmpty → K) (q : R → RV0 O) => q slope ≠ 0) := by
    refine ⟨.neg (.equal (rvv slope) rvZeroTerm),fun a => ?_⟩
    rw [SortedFormula.realize_neg]
    change (_ ≠ 0) ↔ ¬ a .rv slope = (rvZeroTerm : SortedTerm L E (T PEmpty) .rv).realize Mcan _
    rw [realize_rvZeroTerm O hO.out P]
  have hproj (j : Fin 2) : Pred (fun (v : Unit → K) (q : R → RV0 O) => (v (), q ∘ old) ∈ X.factorProjection j) :=
    ((show Pred (fun (a : Fin 1 → K) q => (a 0,q) ∈ X.factorProjection j) from
      X.factorProjection_mixed_definable j).comap (fun _ : Fin 1 => ()) old)
  have dom := exists_field (hG.comap (![Sum.inl (), Sum.inr ()] : Fin 2 → Unit ⊕ Unit) old)
  have cod := exists_field (hG.comap (![Sum.inr (), Sum.inl ()] : Fin 2 → Unit ⊕ Unit) old)
  have hd : Pred
      (fun (_ : PEmpty → K) (q : R → RV0 O) => ∀ x, (x,q ∘ old) ∈ X.factorProjection 0 ↔ ∃ y, G ![x,y] (q ∘ old)) :=
    (all_field_tuples (iff_pred (hproj 0) dom)).congr fun _ _ => by
      simp only [comp_pair,Sum.elim_inl,Sum.elim_inr]
      exact ⟨fun h x => h (fun _ => x),fun h x => h (x ())⟩
  have he : Pred
      (fun (_ : PEmpty → K) (q : R → RV0 O) => ∀ y, (y,q ∘ old) ∈ X.factorProjection 1 ↔ ∃ x, G ![x,y] (q ∘ old)) :=
    (all_field_tuples (iff_pred (hproj 1) cod)).congr fun _ _ => by
      simp only [comp_pair,Sum.elim_inl,Sum.elim_inr]
      exact ⟨fun h x => h (fun _ => x),fun h x => h (x ())⟩
  have affEq : Pred (fun (v : Fin 4 → K) (q : R → RV0 O) =>
      rv O (v 1 - v 3) = q slope * rv O (v 0 - v 2)) := by
    refine ⟨.equal (sub 1 3) (rvMulTerm (rvv slope) (sub 0 2)), fun a => ?_⟩
    change _ ↔ (sub 1 3).realize Mcan _ = (rvMulTerm (rvv slope) (sub 0 2)).realize Mcan _
    rw [realize_rvMulTerm O hO.out P,realize_sub,realize_sub]
    rfl
  have ha : Pred (fun (_ : PEmpty → K) (q : R → RV0 O) =>
      ∀ x y x' y', G ![x,y] (q ∘ old) → G ![x',y'] (q ∘ old) →
        rv O (y - y') = q slope * rv O (x - x')) :=
    (all_field_tuples ((hG.comap (![0,1] : Fin 2 → Fin 4) old).imp
      ((hG.comap (![2,3] : Fin 2 → Fin 4) old).imp affEq))).congr fun _ _ =>
        by
          simp only [comp_pair]
          exact ⟨fun h x y z w => h ![x,y,z,w],fun h v => h (v 0) (v 1) (v 2) (v 3)⟩
  have parEq : Pred (fun (v : Fin 3 → K) (q : R → RV0 O) => rv O (v 2 - v 1) = q par) := by
    refine ⟨.equal (sub 2 1) (rvv par),fun a => ?_⟩
    change _ ↔ (sub 2 1).realize Mcan _ = (rvv par).realize Mcan _
    rw [realize_sub]
    rfl
  have hx : Pred (fun v q => (v,q) ∈ X.carrier) := X.definable
  have hp : Pred (fun (_ : PEmpty → K) (q : R → RV0 O) => ∀ x y z, G ![x,y] (q ∘ old) →
      ((x,z) ∈ X.pairFiber (q ∘ old) ↔ rv O (z - y) = q par)) := by
    refine (all_field_tuples ((hG.comap (![0,1] : Fin 2 → Fin 3) old).imp
      (iff_pred (hx.comap (![0,2] : Fin 2 → Fin 3) old) parEq))).congr fun _ _ => ?_
    have e (x z : K) : (Fin.cases x (fun _ => z) : Fin 2 → K) = ![x,z] := by
      funext i
      fin_cases i <;> rfl
    simp only [RetainedFieldFamily.pairFiber,mem_ofPred_eq,e,comp_pair]
    exact ⟨fun h x y z => h ![x,y,z],fun h v => h (v 0) (v 1) (v 2)⟩
  exact hn.and (hd.and (he.and (ha.and hp)))

private theorem PositioningValid.unique {X : RetainedFieldFamily Mcan S 2 0} {G : (Fin 2 → K) → (X.tags → RV0 O) → Prop} {q : X.tags → RV0 O} {t u : RV0 O}
    (hv : PositioningValid G q t u) {x y z : K} (hy : G ![x,y] q) (hz : G ![x,z] q) :
    y = z := by
  have h := hv.2.2.2.1 x y x z hy hz
  rw [sub_self,map_zero,mul_zero (M₀ := RV0 O)] at h
  exact sub_eq_zero.mp ((rv_eq_zero_iff O).mp h)

private theorem PositioningValid.paradigm_unique {X : RetainedFieldFamily Mcan S 2 0} {G : (Fin 2 → K) → (X.tags → RV0 O) → Prop} {q : X.tags → RV0 O} {t t' u u' : RV0 O}
    (h : PositioningValid G q t u) (h' : PositioningValid G q t' u')
    (hne : (X.pairFiber q).Nonempty) : t = t' := by
  obtain ⟨⟨x,z⟩,hxz⟩ := hne
  have hx := (X.firstDomain_iff_pair q x).mpr ⟨z,hxz⟩
  obtain ⟨y,hy⟩ := (h.2.1 x).mp hx
  exact ((h.2.2.2.2 x y z hy).mp hxz).symm.trans ((h'.2.2.2.2 x y z hy).mp hxz)

private theorem nonempty_of_nonproduct (X : Fam 2 0) {q : X.tags → RV0 O} (hq : q ∉ X.productFibers) :
    (X.pairFiber q).Nonempty := by
  by_contra hn
  apply hq
  intro b hb _
  obtain ⟨y,hy⟩ := (X.firstDomain_iff_pair q (b 0)).mp hb
  exact (hn ⟨(b 0,y),hy⟩).elim

include tagForm cell in
private theorem pointwise_positioning (q : A.graphFamily.tags → RV0 O)
    (hq : q ∉ A.graphFamily.productFibers) :
    ∃ (G : (Fin 2 → K) → (A.graphFamily.tags → RV0 O) → Prop), Pred G ∧
      ∃ t u, PositioningValid G q t u := by
  let X := A.graphFamily
  obtain ⟨f,t,hf⟩ := A.fiberwise_cell tagForm cell (nonempty_of_nonproduct X hq)
  have hg : GeneralizedEuler.Section5.IsTwoCell O (X.pairFiber q) f t :=
    ⟨hf.polydisc,hf.oneCell,hf.positioned,hf.kind.imp_right (Or.imp_right (·.geometry))⟩
  have hn := not_product_shapes hg (nonempty_of_nonproduct X hq) hq
  have hbal : IsBalancedIn (S.adjoinRV (range (Fin.init q))) (X.pairFiber q) f :=
    (hf.kind.resolve_left hn.1).resolve_left hn.2
  let base := rvAssignment (X := CSort) q
  have hbase : ∀ s, (S.adjoinRV (range (Fin.init q))).carrier s ⊆
      ((Mcan).termGenerated (namedTuple S base)).carrier s := by
    intro s
    have e : (S.adjoinRV (range q)).carrier s =
        ((Mcan).termGenerated (namedTuple S base)).carrier s :=
      S.adjoinRV_range q s
    exact (S.adjoinRV_mono (range_comp_subset_range _ _) s).trans e.le
  let U := MixedVariables 1 Empty
  let R := RVVariables X.tags
  obtain ⟨H,hH,hrel⟩ := definable_relation_fiber_as_scheme base
    (fun a b : fieldAssignment 1 CSort => a .vf 0 ∈ Prod.fst '' X.pairFiber q ∧ f (a .vf 0) = b .vf 0)
    (SortedDefinableOver.mono hbal.graphDef hbase)
  let take : ∀ s, SumVariables (SumVariables R U) U s → VRVars (Fin 2) X.tags s
    | .vf => Sum.elim (Sum.elim PEmpty.elim (fun _ => 0)) (fun _ => 1)
    | .rv => Sum.elim (Sum.elim id Empty.elim) Empty.elim
  let G : (Fin 2 → K) → (X.tags → RV0 O) → Prop := fun a q =>
    (fun s => vrPoint a q s ∘ take s) ∈ H
  have dG : Pred G := by
    unfold MixedPred
    convert hH.pullback_relabel take using 2
    ext a
    have eta : vrPoint (a .vf) (a .rv) = a := by
      funext s j
      cases s <;> rfl
    change (fun s => vrPoint (a .vf) (a .rv) s ∘ take s) ∈ H ↔ _
    rw [eta]
  refine ⟨G,dG,?_⟩
  have hG (x y : K) :
      G ![x,y] q ↔ x ∈ Prod.fst '' X.pairFiber q ∧ f x = y := by
    have e : (fun s => vrPoint (![x,y] : Fin 2 → K) q s ∘ take s) =
        appendAssignments (appendAssignments base (fieldTupleAssignment (fun _ => x)))
          (fieldTupleAssignment (fun _ => y)) := by
      funext s a
      cases s
      · rcases a with (a | a) | a
        · exact a.elim
        · rfl
        · rfl
      · rcases a with (a | a) | a
        · rfl
        · exact a.elim
        · exact a.elim
    unfold G
    rw [e]
    exact hrel _ _
  obtain ⟨a,b,r,s,g,u,t₁,t₂,hr,hs,hD,hE,dtd,aff,hshape⟩ := hbal.geometry
  refine ⟨t₂,(u : RV0 O),WithZero.coe_ne_zero,?_,?_,?_,?_⟩
  · intro x
    change x ∈ X.firstDomain q ↔ _
    rw [X.firstDomain_eq_image]
    exact ⟨fun hx => ⟨f x,(hG _ _).mpr ⟨hx,rfl⟩⟩,fun ⟨y,hy⟩ => (hG _ _).mp hy |>.1⟩
  · intro y
    have e : (y,q) ∈ X.factorProjection 1 ↔ y ∈ Prod.snd '' X.pairFiber q :=
      (X.secondDomain_iff_pair q y).trans
        ⟨fun ⟨x,hxy⟩ => ⟨(x,y),hxy,rfl⟩,fun ⟨p,hp,he⟩ => ⟨p.1,he ▸ hp⟩⟩
    rw [e,hE,← dtd.1.image_eq,← hD]
    exact ⟨fun ⟨x,hx,hy⟩ => ⟨x,(hG _ _).mpr ⟨hx,hy⟩⟩,fun ⟨x,hx⟩ => ⟨x,(hG _ _).mp hx⟩⟩
  · intro x y x' y' hx hx'
    obtain ⟨hxd, rfl⟩ := (hG _ _).mp hx
    obtain ⟨hyd,rfl⟩ := (hG _ _).mp hx'
    exact aff _ (hD ▸ hxd) _ (hD ▸ hyd)
  · intro x y z hx
    obtain ⟨hxd,rfl⟩ := (hG _ _).mp hx
    exact Set.ext_iff.mp ((hshape x (hD ▸ hxd)).1) z

include tagForm cell in
/-- On the nonproduct tags the fiberwise positioning graphs and paradigms
can be chosen uniformly over the original base. -/
theorem exists_uniform_nonproduct_positioning_of_tag_form
    (charts : PositioningChartHypotheses S)
    (head : HeadPreparationHypotheses (L := L) O hO.out P S) (default : S.carrier .vf) :
    Nonempty (TwoCellFamily (A.graphFamily.restrictTags A.graphFamily.productFibersᶜ
      A.graphFamily.productFibers_definable.compl)) := by
  classical
  let X := A.graphFamily
  let B := X.restrictTags X.productFibersᶜ X.productFibers_definable.compl
  let I := X.tags
  let := X.finiteTags
  let Tags := SortedAssignment CSort (RVVariables I)
  let W := {G : (Fin 2 → K) → (I → RV0 O) → Prop // Pred G}
  let test (i : W) : Set Tags := {a | ∃ t u, PositioningValid i.val (a .rv) t u}
  have dt (i : W) : SortedDefinableOver Mcan S.carrier (test i) :=
    exists_rv (exists_rv (positioningValid_definable head i.val i.property))
  let bad : Set Tags := {a | a .rv ∉ X.productFibers}
  have cover : ∀ a ∈ bad, ∃ i, a ∈ test i := by
    intro a ha
    obtain ⟨G,dG,hG⟩ := A.pointwise_positioning tagForm cell (a .rv) ha
    exact ⟨⟨G,dG⟩,hG⟩
  obtain ⟨F,parts,hparts,hvalid,hdisj,hcover⟩ := finite_definable_partition_of_cover
    (charts.saturatedRV I X.finiteTags) bad X.productFibers_definable.compl test dt cover
  let marks (q : I → RV0 O) (i : F) : Prop := rvAssignment (X := CSort) q ∈ parts i
  have hmark (q : I → RV0 O) (i : F) (hi : marks q i) : q ∉ X.productFibers := by
    have h := mem_iUnion.mpr ⟨i,hi⟩
    rw [hcover] at h
    exact h
  have unique (q : I → RV0 O) (i j : F) (hi : marks q i) (hj : marks q j) : i = j := by
    by_contra hn
    exact Set.disjoint_left.mp (hdisj hn) hi hj
  have markDef (i : F) : isRVSet Mcan S {q | marks q i} := by
    unfold isRVSet
    convert hparts i using 2
    ext a
    change rvAssignment (a .rv) ∈ parts i ↔ a ∈ parts i
    rw [rvAssignment_eta]
  let G (v : Fin 2 → K) (q : I → RV0 O) := ∃ i : F, marks q i ∧ i.val.val v q
  let T (q : I → RV0 O) (t : RV0 O) := ∃ i : F, marks q i ∧ ∃ u, PositioningValid i.val.val q t u
  have dG : Pred G := by
    have piece (i : F) : Pred (fun (v : Fin 2 → K) q => marks q i ∧ i.val.val v q) :=
      (mixedPred_of_isRVSet (markDef i) id).and i.val.property
    simpa only [MixedPred,Set.iUnion_ofPred] using SortedDefinableOver.iUnion piece
  have dT : Pred (fun (_ : PEmpty → K) (q : I ⊕ Unit → RV0 O) => T (q ∘ Sum.inl) (q (.inr ()))) := by
    have piece (i : F) : Pred (fun (_ : PEmpty → K) (q : I ⊕ Unit → RV0 O) =>
        marks (q ∘ Sum.inl) i ∧ ∃ u, PositioningValid i.val.val (q ∘ Sum.inl) (q (.inr ())) u) :=
      (mixedPred_of_isRVSet (markDef i) Sum.inl).and (exists_rv (positioningValid_definable head
        i.val.val i.val.property))
    simpa only [MixedPred,Set.iUnion_ofPred] using SortedDefinableOver.iUnion piece
  have uG (x y z : K) (q : I → RV0 O) (hy : G ![x,y] q) (hz : G ![x,z] q) : y = z := by
    obtain ⟨i,hi,hy⟩ := hy
    obtain ⟨j,hj,hz⟩ := hz
    obtain rfl := unique q i j hi hj
    obtain ⟨t,u,hv⟩ := hvalid i hi
    exact hv.unique hy hz
  have uT (q : I → RV0 O) (t t' : RV0 O) (ht : T q t) (ht' : T q t') : t = t' := by
    obtain ⟨i,hi,u,hu⟩ := ht
    obtain ⟨j,hj,u',hu'⟩ := ht'
    obtain rfl := unique q i j hi hj
    exact hu.paradigm_unique hu' (nonempty_of_nonproduct X (hmark q i hi))
  let rg (a : SortedAssignment CSort (MixedVariables 1 I)) (b : fieldAssignment 1 CSort) :=
    G ![a .vf 0,b .vf 0] (a .rv)
  have drg : DefinableRelation Mcan S.carrier rg := by
    let take : ∀ s, VRVars (Fin 2) I s →
        SumVariables (MixedVariables 1 I) (MixedVariables 1 Empty) s
      | .vf => ![.inl 0,.inr 0]
      | .rv => Sum.inl
    unfold DefinableRelation
    convert dG.pullback_relabel take using 2
    ext a
    change G ![a .vf (.inl 0),a .vf (.inr 0)] (a .rv ∘ Sum.inl) ↔
      G (a .vf ∘ ![.inl 0,.inr 0]) (a .rv ∘ Sum.inl)
    rw [comp_pair]
  obtain ⟨v,evalV,defV⟩ := definable_partial_field_function rg drg
    (fun a b c hb hc => fieldAssignment_ext fun i => by
      rw [Fin.eq_zero i]
      exact uG _ _ _ _ hb hc) default
  let pos (x : K) (q : I → RV0 O) : K := v (mixedAssignment (fun _ => x) q)
  have hpos (x y : K) (q : I → RV0 O) (h : G ![x,y] q) : pos x q = y :=
    evalV _ (fieldTupleAssignment (fun _ => y)) h
  let par (q : I → RV0 O) : RV0 O := if h : ∃ t, T q t then h.choose else 0
  have hpar (q : I → RV0 O) (t : RV0 O) (ht : T q t) : par q = t := by
    have yes : ∃ t, T q t := ⟨t,ht⟩
    rw [show par q = yes.choose from dite_eq_left yes]
    exact uT q _ _ yes.choose_spec ht
  have dpar : Pred (fun (_ : PEmpty → K) (q : I ⊕ Unit → RV0 O) =>
      par (q ∘ Sum.inl) = q (.inr ())) := by
    have dz : Pred (fun (_ : PEmpty → K) (q : I ⊕ Unit → RV0 O) => q (.inr ()) = 0) := by
      let z : SortedTerm L E (WithBase S.carrier (VRVars PEmpty (I ⊕ Unit))) .rv :=
        .var (.inr (.inr ()))
      refine ⟨.equal z rvZeroTerm,fun a => ?_⟩
      change a .rv (.inr ()) = 0 ↔ a .rv (.inr ()) = (rvZeroTerm : SortedTerm L E
        (WithBase S.carrier (VRVars PEmpty (I ⊕ Unit))) .rv).realize Mcan _
      rw [realize_rvZeroTerm O hO.out P]
    refine (dT.or (((exists_rv dT).not.comap id Sum.inl).and dz)).congr fun _ q => ?_
    let a := q ∘ Sum.inl
    let t := q (.inr ())
    change (T a t ∨ (¬ ∃ s, T a s) ∧ t = 0) ↔ par a = t
    constructor
    · rintro (h | ⟨hn,ht⟩)
      · exact hpar _ _ h
      · exact (dite_eq_right hn).trans ht.symm
    · intro h
      by_cases yes : ∃ s, T a s
      · exact Or.inl ((show yes.choose = t from (dite_eq_left yes).symm.trans h) ▸ yes.choose_spec)
      · exact Or.inr ⟨yes,h.symm.trans (dite_eq_right yes)⟩
  refine ⟨⟨pos,par,defV.congr ?_,?_,?_⟩⟩
  · intro a b
    have eta : mixedAssignment (fun _ => a .vf 0) (a .rv) = a := by
      funext s i
      cases s
      · rw [Fin.eq_zero i]
        rfl
      · rfl
    simp only [pos,eta]
  · let take : ∀ s, VRVars PEmpty (I ⊕ Unit) s →
        SumVariables (RVVariables I) (RVVariables (Fin 1)) s
      | .vf => PEmpty.elim
      | .rv => Sum.map id (fun _ => 0)
    exact dpar.pullback_relabel take
  · intro q hq
    have hbad : q ∉ X.productFibers := by
      obtain ⟨p,hp⟩ := hq
      exact hp.2
    have he : B.pairFiber q = X.pairFiber q := by
      ext p
      exact and_iff_left hbad
    rw [he] at hq ⊢
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hcover.symm ▸
      (show rvAssignment (X := CSort) q ∈ bad from hbad))
    obtain ⟨t,u,hv⟩ := hvalid i hi
    have ht := hpar q t ⟨i,hi,u,hv⟩
    let D := X.firstDomain q
    have hD (x : K) (hx : x ∈ D) : i.val.val ![x,pos x q] q := by
      obtain ⟨y,hy⟩ := (hv.2.1 x).mp hx
      rwa [hpos x y q ⟨i,hi,hy⟩]
    have e : X.pairFiber q = positionedCell O D (fun x => pos x q) t := by
      ext p
      refine ⟨fun hp => ?_,fun ⟨hx,hy⟩ => (hv.2.2.2.2 _ _ _ (hD _ hx)).mpr hy⟩
      have hx : p.1 ∈ D := (X.firstDomain_iff_pair q p.1).mpr ⟨p.2,hp⟩
      exact ⟨hx,(hv.2.2.2.2 _ _ _ (hD _ hx)).mp hp⟩
    have image : (fun x => pos x q) '' D = {y | (y,q) ∈ X.factorProjection 1} := by
      ext y
      refine ⟨fun ⟨x,hx,he⟩ => ?_,fun hy => ?_⟩
      · exact (hv.2.2.1 y).mpr ⟨x,he ▸ hD x hx⟩
      · obtain ⟨x,hx⟩ := (hv.2.2.1 y).mp hy
        exact ⟨x,(hv.2.1 x).mpr ⟨y,hx⟩,hpos x y q ⟨i,hi,hx⟩⟩
    obtain ⟨f,t₀,hf⟩ := A.fiberwise_cell tagForm cell hq
    have hg : GeneralizedEuler.Section5.IsTwoCell O (X.pairFiber q) f t₀ :=
      ⟨hf.polydisc,hf.oneCell,hf.positioned,hf.kind.imp_right (Or.imp_right (·.geometry))⟩
    have hn := not_product_shapes hg hq hbad
    obtain ⟨a,b,r,s,_,_,_,_,hr,hs,hsrc,hdst,_,_,_⟩ := (hg.kind.resolve_left hn.1).resolve_left hn.2
    have dst : (fun x => pos x q) '' D = openDisc O b s := by
      rw [image,← hdst]
      ext y
      exact (X.secondDomain_iff_pair q y).trans
        ⟨fun ⟨x,hxy⟩ => ⟨(x,y),hxy,rfl⟩,fun ⟨p,hp,hp'⟩ => ⟨p.1,hp' ▸ hp⟩⟩
    obtain ⟨slope,hslope⟩ := WithZero.ne_zero_iff_exists.mp hv.1
    have haff : RVAffineOn O D (fun x => pos x q) slope := by
      intro x hx y hy
      rw [hslope]
      exact hv.2.2.2.1 _ _ _ _ (hD _ hx) (hD _ hy)
    rw [ht,e]
    refine (positionedCell_isTwoCell O (e ▸ hf.polydisc)
      (Or.inr ⟨a,r,hr,(X.firstDomain_eq_image q).trans hsrc,Or.inr ⟨b,s,slope,hs,dst,haff⟩⟩)).1

end Schemes

omit tagForm in
theorem exists_uniform_nonproduct_positioning {w : RV0 O}
    (constant : ∀ p ∈ A.carrier, A.form p = w) (cell : IsTwoCellFamily S A.planeFamily)
    (charts : PositioningChartHypotheses S)
    (head : HeadPreparationHypotheses (L := L) O hO.out P S) (default : S.carrier .vf) :
    Nonempty (TwoCellFamily (A.graphFamily.restrictTags A.graphFamily.productFibersᶜ
      A.graphFamily.productFibers_definable.compl)) :=
  A.exists_uniform_nonproduct_positioning_of_tag_form (w := fun _ => w) constant cell charts head default

end IntegrationTCVF.Section5.ContractionPair

/-! ## Balanced tag geometry -/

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

/-- Nominal centers and radii of a balanced fiber, together with its positioning slope. -/
structure BalancedTagGeometry (A : ContractionPair S 2 m 0) {G : TwoCellFamily A.nonproductFamily}
    (B : TwoCellCenterData G) (q : A.graphFamily.tags → RV0 O) where
  source : K
  target : K
  radius : O.ValueGroup
  targetRadius : O.ValueGroup
  slope : RV O
  radius_ne : radius ≠ 0
  targetRadius_ne : targetRadius ≠ 0
  sourceDisc : A.nonproductFamily.firstDomain q = openDisc O source radius
  imageDisc : (fun x => G.position x q) '' openDisc O source radius = openDisc O target targetRadius
  targetDisc : ∀ y, (y,q) ∈ A.nonproductFamily.factorProjection 1 ↔ y ∈ openDisc O target targetRadius
  affine : RVAffineOn O (openDisc O source radius) (fun x => G.position x q) slope
  opposite_eq : B.opposite q = oppositeParadigm O (G.paradigm q) slope

theorem exists_balancedTagGeometry {A : ContractionPair S 2 m 0} {G : TwoCellFamily A.nonproductFamily}
    (B : TwoCellCenterData G) {q : A.graphFamily.tags → RV0 O} (hq : q ∉ A.graphFamily.productFibers) :
    Nonempty (A.BalancedTagGeometry B q) := by
  have hn := A.nonproduct_not_product q hq
  obtain ⟨a,b,r,s,μ,hr,hs,src,img,dst,aff,_⟩ := G.nonproduct_chart q hn
  have ha : a ∈ A.nonproductFamily.firstDomain q := src ▸ mem_openDisc_center O hr a
  let y := G.position a q
  have hy := B.maps q hn a ha
  let z := B.inverse y q
  obtain ⟨hz, hzy⟩ := B.onto q hn y hy
  obtain ⟨w, hw⟩ := rv_surjective O (B.opposite q)
  let x := w + z
  have hxlead : rv O (x - z) = B.opposite q := by rw [show x - z = w from add_sub_cancel_right _ _, hw]
  have hxy := (B.reverse q hn x y).mpr ⟨hy, hxlead⟩
  rw [G.shapes q] at hxy
  change x ∈ A.nonproductFamily.firstDomain q ∧ rv O (y - G.position x q) = G.paradigm q at hxy
  have h := (affine_fiber_iff O aff (show z ∈ A.nonproductFamily.firstDomain q from hz)
    hxy.1 (G.paradigm q)).mp (hzy.symm ▸ hxy.2)
  exact ⟨⟨a,b,r,s,μ,hr,hs,src,src ▸ img,dst,src ▸ aff,hxlead.symm.trans h⟩⟩

namespace BalancedTagGeometry

variable {A : ContractionPair S 2 m 0} {G : TwoCellFamily A.nonproductFamily}
  {B : TwoCellCenterData G} {q : A.graphFamily.tags → RV0 O}

theorem centers_inside_iff (hq : q ∉ A.graphFamily.productFibers) :
    (B.centerD q,q) ∈ A.nonproductFamily.factorProjection 0 ↔
      (B.centerE q,q) ∈ A.nonproductFamily.factorProjection 1 := by
  have hn := A.nonproduct_not_product q hq
  constructor
  · intro h
    have he := (B.compatibleZero q hn _ h).mpr (by rw [sub_self, map_zero])
    have eq := sub_eq_zero.mp ((rv_eq_zero_iff O).mp he)
    exact eq ▸ B.maps q hn _ h
  · intro h
    obtain ⟨h', he⟩ := B.onto q hn _ h
    have hh := (B.compatibleZero q hn _ h').mp (by rw [he, sub_self, map_zero])
    exact (sub_eq_zero.mp ((rv_eq_zero_iff O).mp hh)) ▸ h'

theorem inside_position (hq : q ∉ A.graphFamily.productFibers)
    (hc : (B.centerD q,q) ∈ A.nonproductFamily.factorProjection 0) :
    G.position (B.centerD q) q = B.centerE q :=
  sub_eq_zero.mp ((rv_eq_zero_iff O).mp ((B.compatibleZero q (A.nonproduct_not_product q hq) _ hc).mpr
    (by rw [sub_self, map_zero])))

theorem inside_label (H : A.BalancedTagGeometry B q) (hq : q ∉ A.graphFamily.productFibers)
    (hc : (B.centerD q,q) ∈ A.nonproductFamily.factorProjection 0) {x : K}
    (hx : (x,q) ∈ A.nonproductFamily.factorProjection 0) :
    rv O (G.position x q - B.centerE q) = (H.slope : RV0 O) * rv O (x - B.centerD q) := by
  rw [← inside_position (B := B) hq hc]
  exact H.affine x (H.sourceDisc ▸ hx) _ (H.sourceDisc ▸ hc)

theorem exterior_source (H : A.BalancedTagGeometry B q)
    (hc : (B.centerD q,q) ∉ A.nonproductFamily.factorProjection 0) {x : K}
    (hx : (x,q) ∈ A.nonproductFamily.factorProjection 0) :
    openDisc O H.source H.radius = {y | rv O (y - B.centerD q) = rv O (x - B.centerD q)} := by
  have hc' : B.centerD q ∉ openDisc O H.source H.radius := H.sourceDisc ▸ hc
  ext y
  exact ⟨fun hy => rv_sub_eq_of_not_mem_openDisc O hc' hy (H.sourceDisc ▸ hx),
    fun hy => H.sourceDisc ▸ (B.centersD q y x hy).mpr hx⟩

theorem exterior_target (H : A.BalancedTagGeometry B q)
    (hc : (B.centerE q,q) ∉ A.nonproductFamily.factorProjection 1) {y : K}
    (hy : (y,q) ∈ A.nonproductFamily.factorProjection 1) :
    openDisc O H.target H.targetRadius = {z | rv O (z - B.centerE q) = rv O (y - B.centerE q)} := by
  have hc' := fun h => hc ((H.targetDisc _).mpr h)
  ext z
  exact ⟨fun hz => rv_sub_eq_of_not_mem_openDisc O hc' hz ((H.targetDisc _).mp hy),
    fun hz => (H.targetDisc _).mp ((B.centersE q z y hz).mpr hy)⟩

@[expose] def insideTags (B : TwoCellCenterData G) : Set (A.graphFamily.tags → RV0 O) :=
  {q | q ∉ A.graphFamily.productFibers ∧ (B.centerD q,q) ∈ A.nonproductFamily.factorProjection 0}

theorem insideTags_definable (B : TwoCellCenterData G) : isRVSet M₀ S (insideTags B) :=
  A.graphFamily.productFibers_definable.compl.inter
    (tag_center_mem_definable B.centerD B.centerDDef _
      (A.nonproductFamily.factorProjection_mixed_definable 0))

@[expose] def exteriorTags (B : TwoCellCenterData G) : Set (A.graphFamily.tags → RV0 O) :=
  {q | q ∉ A.graphFamily.productFibers ∧ (B.centerD q,q) ∉ A.nonproductFamily.factorProjection 0}

theorem exteriorTags_definable (B : TwoCellCenterData G) : isRVSet M₀ S (exteriorTags B) :=
  A.graphFamily.productFibers_definable.compl.inter
    (tag_center_mem_definable B.centerD B.centerDDef _
      (A.nonproductFamily.factorProjection_mixed_definable 0)).compl

end BalancedTagGeometry

theorem exists_cell_pseudo_terminals_of_tag_form
    (charts : PositioningChartHypotheses S) (head : HeadPreparationHypotheses (L := L) O hO.out P S)
    (A : ContractionPair S 2 m 0) {w : (Fin m → RV0 O) → RV0 O} (hw : ∀ p ∈ A.carrier, A.form p = w p.2)
    (cell : IsTwoCellFamily S A.planeFamily)
    {ε : K} (hε : ε ≠ 0) (small : O.valuation ε < 1) :
    ∃ (G : TwoCellFamily A.nonproductFamily) (B : TwoCellCenterData G),
      ∃ T : A.PositionedTerminals (kind := .pseudo) B, T.ReadsForms (fun q => q (Fin.last m)) := by
  let X := A.graphFamily
  let : Finite X.tags := X.finiteTags
  have hbase : head.minusOne.realize (Empty.elim : Empty → K) ∈
      vfReductOfSortedSubstructure O hO.out P S :=
    FirstOrder.Language.Term.realize_mem _ _ (fun i => i.elim)
  let default : S.carrier .vf := ⟨_, hbase⟩
  let sat := charts.saturatedCenters X.tags X.finiteTags
  obtain ⟨G⟩ := A.exists_uniform_nonproduct_positioning_of_tag_form hw cell charts head default
  obtain ⟨B⟩ := G.exists_centerData S head charts hε small default
  have hc (i : Fin 2) := tagged_definable_center O hO.out P S head sat charts.immediate hε small default
    (X.factorProjection i) (X.factorProjection_mixed_definable i) (A.projection_shapes_of_tag_form hw cell i)
  obtain ⟨d, hd, hcd⟩ := hc 0
  obtain ⟨e, he, hce⟩ := hc 1
  exact ⟨G, B, exists_positioned_pseudo_terminals_of_oldTags head A B hε small d e hd he
    (fun q _ => hcd q) (fun q _ => hce q)⟩

theorem exists_cell_pseudo_terminals
    (charts : PositioningChartHypotheses S) (head : HeadPreparationHypotheses (L := L) O hO.out P S)
    (A : ContractionPair S 2 m 0) {w : RV0 O} (hw : ∀ p ∈ A.carrier, A.form p = w)
    (cell : IsTwoCellFamily S A.planeFamily)
    {ε : K} (hε : ε ≠ 0) (small : O.valuation ε < 1) :
    ∃ (G : TwoCellFamily A.nonproductFamily) (B : TwoCellCenterData G),
      Nonempty (A.PositionedTerminals (kind := .pseudo) B) :=
  by
  obtain ⟨G, B, T, _⟩ :=
    exists_cell_pseudo_terminals_of_tag_form charts head A (w := fun _ => w) hw cell hε small
  exact ⟨G, B, ⟨T⟩⟩

end ContractionPair
end IntegrationTCVF.Section5

/-! ## Restrictions to definable pieces of the tag space -/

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

namespace TwoCellTerminal

variable {A : ContractionPair S 2 m 0} {σ : Equiv.Perm (Fin 2)}
  {C : StandardContraction kind A.graphFamily σ} (T : A.TwoCellTerminal C)

@[expose] def tagPiece (Q : Set (A.graphFamily.tags → RV0 O)) (hQ : isRVSet M₀ S Q) :
    MuRVObject M₀ S 2 :=
  (A.measured C).restrict ((A.measured C).carrier ∩ T.old ⁻¹' Q)
    ((A.measured C).definable.inter (isRVSet_precomp _ hQ)) inter_subset_left

@[expose] def piecePoint {Q : Set (A.graphFamily.tags → RV0 O)} {hQ : isRVSet M₀ S Q}
    (x : (T.tagPiece Q hQ).carrier) : (A.measured C).carrier := ⟨x.val, x.property.1⟩

theorem piece_label {Q : Set (A.graphFamily.tags → RV0 O)} {hQ : isRVSet M₀ S Q}
    (x : (T.tagPiece Q hQ).carrier) : (T.tagPiece Q hQ).label x = T.labels x.val :=
  (T.labels_eq_label (T.piecePoint x)).symm

theorem piece_form {Q : Set (A.graphFamily.tags → RV0 O)} {hQ : isRVSet M₀ S Q}
    (x : (T.tagPiece Q hQ).carrier) {w : RV0 O} (hw : ∀ p ∈ A.carrier, A.form p = w) :
    (T.tagPiece Q hQ).form x = w :=
  measured_form_of_const A hw C (T.piecePoint x)

theorem piece_class_partition (I : RVAlgebraInputs S) {r : ℕ}
    (Q : Fin r → Set (A.graphFamily.tags → RV0 O)) (hQ : ∀ i, isRVSet M₀ S (Q i))
    (hd : Pairwise fun i j => Disjoint (Q i) (Q j)) (hc : ∀ q, ∃ i, q ∈ Q i) :
    (muRV M₀ S).lpcls (A.measured C) = ∑ i, (muRV M₀ S).lpcls (T.tagPiece (Q i) (hQ i)) := by
  let U := A.measured C
  let D (i : Fin r) : Set (Fin U.arity → RV0 O) := U.carrier ∩ T.old ⁻¹' Q i
  have defD (i : Fin r) : isRVSet M₀ S (D i) := (T.tagPiece (Q i) (hQ i)).definable
  have disj : Pairwise fun i j => Disjoint (D i) (D j) :=
    fun _ _ hij => Set.disjoint_left.mpr fun _ h h' => Set.disjoint_left.mp (hd hij) h.2 h'.2
  have cover : (⋃ i, D i) = U.carrier := by
    ext t
    rw [mem_iUnion]
    exact ⟨fun ⟨_, h⟩ => h.1, fun h => (hc (T.old t)).imp (fun _ hq => ⟨h, hq⟩)⟩
  exact lpcls_rv_partition I U D defD disj cover

end TwoCellTerminal

namespace PositionedTerminals

variable {A : ContractionPair S 2 m 0} {G : TwoCellFamily A.nonproductFamily}
  {B : TwoCellCenterData G} (T : A.PositionedTerminals (kind := kind) B)

theorem exists_piece_matching
    (head : HeadPreparationHypotheses (L := L) O hO.out P S)
    (Q : Set (A.graphFamily.tags → RV0 O)) (hQ : isRVSet M₀ S Q) :
    ∃ e : (T.src.tagPiece Q hQ).carrier ≃ (T.dst.tagPiece Q hQ).carrier,
      SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) fun x => (e x).val) ∧
      ∀ s, T.matchLabels s.val (e s).val := by
  obtain ⟨e, he, hm⟩ := T.exists_definable_matching_equiv head
  let U := T.src.tagPiece Q hQ
  let V := T.dst.tagPiece Q hQ
  have same (x : (A.measured T.first).carrier) : T.src.old x.val = T.dst.old (e x).val := (hm x).1
  let f : U.carrier ≃ V.carrier := {
    toFun := fun x => ⟨(e (T.src.piecePoint x)).val, (e (T.src.piecePoint x)).property,
      show T.dst.old (e (T.src.piecePoint x)).val ∈ Q from
        same (T.src.piecePoint x) ▸ (show T.src.old x.val ∈ Q from x.property.2)⟩
    invFun := fun y => ⟨(e.symm (T.dst.piecePoint y)).val, (e.symm (T.dst.piecePoint y)).property, by
      have h := same (e.symm (T.dst.piecePoint y))
      rw [e.apply_symm_apply] at h
      change T.src.old (e.symm (T.dst.piecePoint y)).val ∈ Q
      exact h.symm ▸ (show T.dst.old y.val ∈ Q from y.property.2)⟩
    left_inv := fun x => Subtype.ext (congrArg (fun t : (A.measured T.first).carrier => t.val) (e.symm_apply_apply (T.src.piecePoint x)))
    right_inv := fun y => Subtype.ext (congrArg (fun t : (A.measured T.second).carrier => t.val) (e.apply_symm_apply (T.dst.piecePoint y))) }
  refine ⟨f, ?_, fun s => hm (T.src.piecePoint s)⟩
  let f₁ : Fin U.arity → Fin U.arity ⊕ Fin V.arity := Sum.inl
  have dom := isRVSet_precomp f₁ U.definable
  have hgraph : isRVSet M₀ S {w : Fin U.arity ⊕ Fin V.arity → RV0 O |
      ∃ x : (A.measured T.first).carrier, x.val = w ∘ Sum.inl ∧ (e x).val = w ∘ Sum.inr} := he
  change isRVSet M₀ S {w : Fin U.arity ⊕ Fin V.arity → RV0 O |
    ∃ x : U.carrier, x.val = w ∘ Sum.inl ∧ (f x).val = w ∘ Sum.inr}
  convert isRVSet_inter hgraph dom using 1
  ext1 w
  constructor
  · rintro ⟨x, hx, hy⟩
    refine ⟨⟨T.src.piecePoint x, hx, hy⟩, ?_⟩
    change w ∘ Sum.inl ∈ U.carrier
    exact hx ▸ x.property
  · rintro ⟨⟨x, hx, hy⟩, h⟩
    have hx' : x.val ∈ U.carrier := hx.symm ▸ (show w ∘ Sum.inl ∈ U.carrier from h)
    exact ⟨⟨x.val, hx'⟩, hx, hy⟩

theorem piece_forms_eq {w : (A.graphFamily.tags → RV0 O) → RV0 O}
    (hform : T.ReadsForms w) {Q : Set (A.graphFamily.tags → RV0 O)} {hQ : isRVSet M₀ S Q}
    (x : (T.src.tagPiece Q hQ).carrier) (y : (T.dst.tagPiece Q hQ).carrier)
    (hold : T.src.old x.val = T.dst.old y.val) :
    (T.src.tagPiece Q hQ).form x = (T.dst.tagPiece Q hQ).form y :=
  (hform.1 (T.src.piecePoint x)).trans ((congrArg w hold).trans (hform.2 (T.dst.piecePoint y)).symm)

theorem product_piece_iso_of_read_forms
    (I : RVAlgebraInputs S) (head : HeadPreparationHypotheses (L := L) O hO.out P S)
    {w : (A.graphFamily.tags → RV0 O) → RV0 O} (hform : T.ReadsForms w) :
    (T.src.tagPiece A.graphFamily.productFibers A.graphFamily.productFibers_definable).Isomorphic
      (T.dst.tagPiece A.graphFamily.productFibers A.graphFamily.productFibers_definable) := by
  let Q := A.graphFamily.productFibers
  let hQ := A.graphFamily.productFibers_definable
  obtain ⟨e, hdef, he⟩ := T.exists_piece_matching head Q hQ
  refine measured_iso_of_preserved_labels I _ _ e hdef ?_ (fun x =>
    T.piece_forms_eq hform x (e x) (he x).1)
  intro x
  rw [T.src.piece_label, T.dst.piece_label]
  exact ((he x).2.elim And.right (fun h => (h.1 x.property.2).elim)).symm

theorem product_piece_iso
    (I : RVAlgebraInputs S) (head : HeadPreparationHypotheses (L := L) O hO.out P S)
    {w : RV0 O} (hw : ∀ p ∈ A.carrier, A.form p = w) :
    (T.src.tagPiece A.graphFamily.productFibers A.graphFamily.productFibers_definable).Isomorphic
      (T.dst.tagPiece A.graphFamily.productFibers A.graphFamily.productFibers_definable) :=
  T.product_piece_iso_of_read_forms I head (T.readsForms_of_const hw)

theorem pseudo_order_classes_of_pieces_of_read_forms
    (T : A.PositionedTerminals (kind := .pseudo) B)
    (I : RVAlgebraInputs S) (head : HeadPreparationHypotheses (L := L) O hO.out P S)
    {w : (A.graphFamily.tags → RV0 O) → RV0 O} (hform : T.ReadsForms w)
    (inside : (T.src.tagPiece (BalancedTagGeometry.insideTags B)
      (BalancedTagGeometry.insideTags_definable B)).Isomorphic
      (T.dst.tagPiece (BalancedTagGeometry.insideTags B) (BalancedTagGeometry.insideTags_definable B)))
    (exterior : (muRV M₀ S).lpcls (T.src.tagPiece (BalancedTagGeometry.exteriorTags B)
      (BalancedTagGeometry.exteriorTags_definable B)) =
      (muRV M₀ S).lpcls (T.dst.tagPiece (BalancedTagGeometry.exteriorTags B)
        (BalancedTagGeometry.exteriorTags_definable B))) :
    A.HasEqualMeasuredOrders := by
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
  refine ⟨T.second, T.first, ?_⟩
  symm
  rw [T.src.piece_class_partition I Q hQ hd hc, T.dst.piece_class_partition I Q hQ hd hc]
  refine Finset.sum_congr rfl fun i _ => ?_
  fin_cases i
  · exact GradedScissors.lpcls_eq_of_iso (C := muRV M₀ S) (T.product_piece_iso_of_read_forms I head hform)
  · exact GradedScissors.lpcls_eq_of_iso (C := muRV M₀ S) inside
  · exact exterior

theorem pseudo_order_classes_of_pieces
    (T : A.PositionedTerminals (kind := .pseudo) B)
    (I : RVAlgebraInputs S) (head : HeadPreparationHypotheses (L := L) O hO.out P S)
    {w : RV0 O} (hw : ∀ p ∈ A.carrier, A.form p = w)
    (inside : (T.src.tagPiece (BalancedTagGeometry.insideTags B)
      (BalancedTagGeometry.insideTags_definable B)).Isomorphic
      (T.dst.tagPiece (BalancedTagGeometry.insideTags B) (BalancedTagGeometry.insideTags_definable B)))
    (exterior : (muRV M₀ S).lpcls (T.src.tagPiece (BalancedTagGeometry.exteriorTags B)
      (BalancedTagGeometry.exteriorTags_definable B)) =
      (muRV M₀ S).lpcls (T.dst.tagPiece (BalancedTagGeometry.exteriorTags B)
        (BalancedTagGeometry.exteriorTags_definable B))) :
    A.HasEqualMeasuredOrders :=
  T.pseudo_order_classes_of_pieces_of_read_forms I head (T.readsForms_of_const hw) inside exterior

end PositionedTerminals
end ContractionPair
end IntegrationTCVF.Section5

/-! ## Measured comparison for interior foci -/

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {O : ValuationSubring K} [hO : Fact (IsOrderConvex O)]
  {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}
  {m : ℕ} {kind : SpecialKind}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

namespace ContractionPair.PositionedTerminals

variable {A : ContractionPair S 2 m 0} {G : TwoCellFamily A.nonproductFamily}
  {B : TwoCellCenterData G} (T : A.PositionedTerminals (kind := kind) B)

/-- Compatible inside foci give a measured isomorphism of the restricted terminal objects. -/
theorem inside_piece_iso_of_read_forms (I : RVAlgebraInputs S)
    (head : HeadPreparationHypotheses (L := L) O hO.out P S)
    {w : (A.graphFamily.tags → RV0 O) → RV0 O} (hform : T.ReadsForms w)
    {ε : K} (hε : ε ≠ 0) (small : O.valuation ε < 1)
    (Q : Set (A.graphFamily.tags → RV0 O)) (hQ : isRVSet M₀ S Q)
    (hinside : ∀ q ∈ Q, q ∉ A.graphFamily.productFibers ∧
      (B.centerD q,q) ∈ A.nonproductFamily.factorProjection 0) :
    (T.src.tagPiece Q hQ).Isomorphic (T.dst.tagPiece Q hQ) := by
  classical
  let U := T.src.tagPiece Q hQ
  let V := T.dst.tagPiece Q hQ
  obtain ⟨e,he,hm⟩ := T.exists_piece_matching head Q hQ
  let tag (s : U.carrier) : Q := ⟨T.src.old s.val,s.property.2⟩
  let H (q : Q) : A.BalancedTagGeometry B q.val :=
    Classical.choice (exists_balancedTagGeometry B (hinside _ q.property).1)
  let slope (s : U.carrier) : RV O := (H (tag s)).slope
  have hs (s : U.carrier) :
      ∃ x, (x,(tag s).val) ∈ A.nonproductFamily.factorProjection 0 ∧
        rv O (G.position x (tag s).val - B.centerE (tag s).val) = V.label (e s) 1 ∧
        rv O (x - B.centerD (tag s).val) = U.label s 0 := by
    have hq := (hinside _ (tag s).property).1
    rcases (hm s).2 with hprod | ⟨_,x,hx,h₁,h₀⟩
    · exact (hq hprod.1).elim
    · refine ⟨x,hx,?_,?_⟩
      · rw [T.dst.piece_label]
        exact h₁
      · rw [T.src.piece_label]
        exact h₀
  apply measured_iso_of_finite_positioning_slopes I U V e he
    (fun s => T.piece_forms_eq hform s (e s) (hm s).1) slope
  · intro s
    let q := tag s
    have hq := (hinside _ q.property).1
    have eold : T.dst.old (e s).val = q.val := (hm s).1.symm
    have upar := ((T.mem_src_nonproduct hq).mp s.property.1.1).2
    have hq' : T.dst.old (e s).val ∉ A.graphFamily.productFibers := by
      rwa [eold]
    have vpar := ((T.mem_dst_nonproduct hq').mp (e s).property.1.1).2
    rw [T.dst.piece_label,T.src.piece_label,upar,vpar,eold]
    exact (H q).opposite_eq
  · intro s
    let q := tag s
    obtain ⟨x,hx,he₁,he₀⟩ := hs s
    rw [← he₁,← he₀]
    exact (H q).inside_label (hinside _ q.property).1 (hinside _ q.property).2 hx
  · intro γ
    let X : Set U.carrier := {s | unsignedValue O (U.label s 0) = γ}
    change (slope '' X).Finite
    by_cases hn : X.Nonempty
    · obtain ⟨s₀,hs₀⟩ := hn
      let : Finite A.nonproductFamily.tags := A.nonproductFamily.finiteTags
      have hcent : (range B.centerD).Finite :=
        finite_tagged_center_range O hO.out P S head hε small
          (fun (_ : Fin 0 → K) q => B.centerD q)
          (tag_function_mixed_graph B.centerD id B.centerDDef) Fin.elim0
      have hpos (x : K) : (range (G.position x)).Finite :=
        finite_tagged_center_range O hO.out P S head hε small
          (fun (b : Fin 1 → K) q => G.position (b 0) q) G.positionDef (fun _ => x)
      let center (q : Q) := B.centerD q.val
      let radius (q : Q) := (H q).radius
      let pos (x : K) (q : Q) := G.position x q.val
      let slopes (q : Q) := (H q).slope
      have hc : (range center).Finite := hcent.subset (by
        rintro _ ⟨q,rfl⟩
        exact mem_range_self q.val)
      have hp (x : K) : (range (pos x)).Finite := (hpos x).subset (by
        rintro _ ⟨q,rfl⟩
        exact mem_range_self q.val)
      have disc (q : Q) : openDisc O (center q) (radius q) = openDisc O (H q).source (H q).radius :=
        openDisc_change_center O ((H q).sourceDisc ▸ (hinside _ q.property).2)
      have ha (q : Q) : RVAffineOn O (openDisc O (center q) (radius q)) (fun x => pos x q) (slopes q) :=
        (disc q).symm ▸ (H q).affine
      refine (finite_balanced_slopes_above_value center radius pos slopes hc hp ha (U.nonzero s₀ 0)).subset ?_
      rintro _ ⟨s,hs',rfl⟩
      let q := tag s
      obtain ⟨x,hx,_,he₀⟩ := hs s
      have hx' : x ∈ openDisc O (center q) (radius q) :=
        (disc q).symm ▸ ((H q).sourceDisc ▸ hx)
      have hs₀' : unsignedValue O (U.label s₀ 0) = γ := hs₀
      have hs'' : unsignedValue O (U.label s 0) = γ := hs'
      have eq := hs₀'.trans hs''.symm
      refine ⟨q,?_ ,rfl⟩
      rw [eq,← he₀,unsignedValue_rv]
      exact hx'
    · rw [Set.not_nonempty_iff_eq_empty.mp hn,image_empty]
      exact finite_empty

theorem inside_piece_iso (I : RVAlgebraInputs S)
    (head : HeadPreparationHypotheses (L := L) O hO.out P S)
    {w : RV0 O} (hw : ∀ p ∈ A.carrier, A.form p = w)
    {ε : K} (hε : ε ≠ 0) (small : O.valuation ε < 1)
    (Q : Set (A.graphFamily.tags → RV0 O)) (hQ : isRVSet M₀ S Q)
    (hinside : ∀ q ∈ Q, q ∉ A.graphFamily.productFibers ∧
      (B.centerD q,q) ∈ A.nonproductFamily.factorProjection 0) :
    (T.src.tagPiece Q hQ).Isomorphic (T.dst.tagPiece Q hQ) :=
  T.inside_piece_iso_of_read_forms I head (T.readsForms_of_const hw) hε small Q hQ hinside

end ContractionPair.PositionedTerminals

end IntegrationTCVF.Section5
