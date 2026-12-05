module

public import TCVFSection5.Lemma522Preparations
public import TCVFSection5.Lemma522Positioning
public import TCVFSection5.Lemma522ProperHeads
import all Section3.AffineSlopes
import all TCVFSection4.IsoLift
import all TCVFSection4.SimultaneousSpecial

/-!
# Apertures for balanced proper fibers

Matching caps and shells, bounding the second-head apertures,
and reading their leads and cap markers on the balanced projections.
-/

public section

noncomputable section

/-! ## Named apertures matching the caps -/

namespace IntegrationTCVF.Section5.ContractionPair

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)} {m : ℕ}
  {A : ContractionPair S 2 m 0} {G : TwoCellFamily A.nonproductFamily} (B : TwoCellCenterData G)

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "I" => A.graphFamily.tags
local notation "Z" => CanonicalSort O

/-- The target aperture whose displacement is the positioning image of the source displacement. -/
@[expose] def matchedApertureE (ε : K) (q : I → RV0 O) : K :=
  (G.position (B.centerD q + ε * B.centerD q) q - G.position (B.centerD q) q) / B.centerE q

/-- On an inside-focus tag the apertures are nonzero and send the cap displacements to one
another by the slope. The sampled field points also bound both caps by their disc radii. -/
theorem matchedApertureE_spec {ε : K} (hε : ε ≠ 0) {q : I → RV0 O}
    (hq : q ∈ BalancedTagGeometry.insideTags B) (H : A.BalancedTagGeometry B q)
    (hc : B.centerD q ≠ 0) (hd : B.centerE q ≠ 0)
    (hsample : (B.centerD q + ε * B.centerD q,q) ∈ A.nonproductFamily.factorProjection 0) :
    matchedApertureE B ε q ≠ 0 ∧
    rv O (B.centerE q * matchedApertureE B ε q) = (H.slope : RV0 O) * rv O (B.centerD q * ε) ∧
    O.valuation (B.centerD q * ε) < H.radius ∧
    O.valuation (B.centerE q * matchedApertureE B ε q) < H.targetRadius := by
  let c := B.centerD q
  let d := B.centerE q
  let f := fun x => G.position x q
  have hfc : f c = d := BalancedTagGeometry.inside_position hq.1 hq.2
  have hc' : c ∈ openDisc O H.source H.radius := H.sourceDisc ▸ hq.2
  have hs' : c + ε * c ∈ openDisc O H.source H.radius := H.sourceDisc ▸ hsample
  have haff : RVAffineOn O (openDisc O H.source H.radius) f H.slope := H.affine
  have hf₀ : f c ≠ 0 := by rw [hfc]; exact hd
  obtain ⟨e, e', he, he', hz, hv, hr⟩ := rvAffine_exists_matched_apertures haff hc' hs' hc
    hf₀ (mul_ne_zero hε hc)
  have heeq : matchedApertureE B ε q = e' := by
    change (f (c + ε * c) - f c) / d = e'
    rw [← hv, hfc, mul_comm d, mul_div_cancel_right₀ _ hd]
  have ha : c * e = c * ε := hz.trans (mul_comm ε c)
  rw [hfc, ha] at hr
  refine ⟨heeq.symm ▸ he', ?_, ?_, ?_⟩
  · rwa [heeq]
  · rw [← openDisc_change_center O hc'] at hs'
    change O.valuation (c + ε * c - c) < H.radius at hs'
    change O.valuation (c * ε) < H.radius
    simpa only [add_sub_cancel_left, mul_comm c ε] using hs'
  · change O.valuation (d * matchedApertureE B ε q) < H.targetRadius
    rw [heeq, ← hfc, hv]
    have hfc' : f c ∈ openDisc O H.target H.targetRadius := H.imageDisc ▸ mem_image_of_mem f hc'
    have hfx' : f (c + ε * c) ∈ openDisc O H.target H.targetRadius := H.imageDisc ▸ mem_image_of_mem f hs'
    rwa [← openDisc_change_center O hfc'] at hfx'

/-- The graph of the matched aperture is definable over the base of the positioning data and
of the named source aperture. -/
theorem matchedApertureE_definable {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := K) F) (ε : S.carrier .vf) :
    DefinableRelation M₀ S.carrier (fun
      (a : SortedAssignment Z (RVVariables I)) (b : fieldAssignment 1 Z) =>
        matchedApertureE B ε.val (a .rv) = b .vf 0) := by
  let W := Fin 1 ⊕ Fin 5
  let v (i : W) : SortedTerm L E (WithBase S.carrier (VRVars W I)) .vf := .var (.inr i)
  let center (i : Fin 5) (s : TCsort) :
      SumVariables (RVVariables I) (MixedVariables 1 Empty) s → VRVars W I s :=
    match s with
    | .vf => Sum.elim PEmpty.elim (fun _ => .inr i)
    | .rv => Sum.elim id Empty.elim
  let pos (i j : Fin 5) (s : TCsort) :
      SumVariables (MixedVariables 1 I) (MixedVariables 1 Empty) s → VRVars W I s :=
    match s with
    | .vf => Sum.elim (fun _ => .inr i) (fun _ => .inr j)
    | .rv => Sum.elim id Empty.elim
  have cd : MixedPred S (fun (a : W → K) (q : I → RV0 O) => B.centerD q = a (.inr 0)) :=
    B.centerDDef.pullback_relabel (center 0)
  have ce : MixedPred S (fun (a : W → K) (q : I → RV0 O) => B.centerE q = a (.inr 1)) :=
    B.centerEDef.pullback_relabel (center 1)
  have cp : MixedPred S (fun (a : W → K) (q : I → RV0 O) => G.position (a (.inr 2)) q = a (.inr 3)) :=
    G.positionDef.pullback_relabel (pos 2 3)
  have cp₀ : MixedPred S (fun (a : W → K) (q : I → RV0 O) => G.position (a (.inr 0)) q = a (.inr 4)) :=
    G.positionDef.pullback_relabel (pos 0 4)
  have add : MixedPred S (fun (a : W → K) (_ : I → RV0 O) =>
      a (.inr 2) = a (.inr 0) + ε.val * a (.inr 0)) := by
    refine (mixedPred_vfTerms_eq (S := S) hF (v (.inr 2))
      (vfAddTerm F (v (.inr 0)) (vfMulTerm F (.var (.inl ε)) (v (.inr 0))))).congr fun _ _ => ?_
    rw [realize_vfAddTerm O hO.out P hF, realize_vfMulTerm O hO.out P hF]
    rfl
  have mul : MixedPred S (fun (a : W → K) (_ : I → RV0 O) =>
      a (.inl 0) * a (.inr 1) = a (.inr 3) - a (.inr 4)) := by
    refine (mixedPred_vfTerms_eq (S := S) hF (vfMulTerm F (v (.inl 0)) (v (.inr 1)))
      (vfSubTerm F (v (.inr 3)) (v (.inr 4)))).congr fun _ _ => ?_
    rw [realize_vfMulTerm O hO.out P hF, realize_vfSubTerm O hO.out P hF]
    rfl
  have z : MixedPred S (fun (a : W → K) (_ : I → RV0 O) => a (.inr 1) = 0) := MixedPred.eq_zero hF _
  have h := (cd.and (ce.and (cp.and (cp₀.and (add.and ((z.and (MixedPred.eq_zero hF (.inl 0))).or
    (z.not.and mul))))))).exists_vf (Y := Fin 5)
  have hgraph : MixedPred S (fun (a : Fin 1 → K) (q : I → RV0 O) => matchedApertureE B ε.val q = a 0) := by
    refine h.congr fun a q => ?_
    let c := B.centerD q
    let d := B.centerE q
    let x := c + ε.val * c
    let y := G.position x q
    let y₀ := G.position c q
    have eq : (d = 0 ∧ a 0 = 0) ∨ (d ≠ 0 ∧ a 0 * d = y - y₀) ↔ (y - y₀) / d = a 0 := by
      by_cases hd : d = 0
      · simp [hd, eq_comm]
      · simp [hd, div_eq_iff hd, eq_comm]
    change _ ↔ (y - y₀) / d = a 0
    rw [← eq]
    constructor
    · rintro ⟨p, hc, hd, hy, hy₀, hx, hh⟩
      change c = p 0 at hc
      change d = p 1 at hd
      change G.position (p 2) q = p 3 at hy
      change G.position (p 0) q = p 4 at hy₀
      change p 2 = p 0 + ε.val * p 0 at hx
      change (p 1 = 0 ∧ a 0 = 0) ∨ (p 1 ≠ 0 ∧ a 0 * p 1 = p 3 - p 4) at hh
      rw [← hy, ← hy₀, hx, ← hc, ← hd] at hh
      exact hh
    · intro hh
      exact ⟨![c,d,x,y,y₀],rfl,rfl,rfl,rfl,rfl,hh⟩
  let ρ (s : TCsort) : VRVars (Fin 1) I s → SumVariables (RVVariables I) (MixedVariables 1 Empty) s :=
    match s with
    | .vf => Sum.inr
    | .rv => Sum.inl
  exact hgraph.pullback_relabel ρ

/-- The matched apertures form a finite set, uniformly over all old tags. -/
theorem matchedApertureE_finite {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := K) F)
    (head : HeadPreparationHypotheses (L := L) O hO.out P S) (ε : S.carrier .vf)
    {τ : K} (hτ : τ ≠ 0) (small : O.valuation τ < 1) : (range (matchedApertureE B ε.val)).Finite := by
  let : Finite I := A.graphFamily.finiteTags
  exact finite_tagged_center_range O hO.out P S head hτ small (n := 0)
    (fun _ => matchedApertureE B ε.val)
    (tag_function_mixed_graph _ id (matchedApertureE_definable B hF ε)) Fin.elim0

/-- Every matched aperture belongs to the fixed base. -/
theorem matchedApertureE_mem_base {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := K) F) (pts : BaseVFPoints S)
    (head : HeadPreparationHypotheses (L := L) O hO.out P S) (ε : S.carrier .vf)
    {τ : K} (hτ : τ ≠ 0) (small : O.valuation τ < 1) (q : I → RV0 O) :
    matchedApertureE B ε.val q ∈ S.carrier .vf := by
  let : Finite I := A.graphFamily.finiteTags
  let f := matchedApertureE B ε.val
  let point (y : K) : (Fin 1 → K) × (Fin 0 → RV0 O) := (fun _ => y, Fin.elim0)
  let X := point '' range f
  have hfin : X.Finite := (matchedApertureE_finite B hF head ε hτ small).image point
  let ρ (s : TCsort) : SumVariables (RVVariables I) (MixedVariables 1 Empty) s →
      VRVars (Fin 1 ⊕ Empty) (Fin 0 ⊕ I) s :=
    match s with
    | .vf => Sum.elim PEmpty.elim Sum.inl
    | .rv => Sum.elim Sum.inr Empty.elim
  have h : MixedPred S (fun (a : Fin 1 ⊕ Empty → K) (t : Fin 0 ⊕ I → RV0 O) =>
      f (t ∘ Sum.inr) = a (.inl 0)) := (matchedApertureE_definable B hF ε).pullback_relabel ρ
  have hX : MixedPred S (fun (a : Fin 1 → K) (t : Fin 0 → RV0 O) => (a,t) ∈ X) := by
    refine h.exists_mixed.congr fun a t => ?_
    change (∃ (_ : Empty → K) (z : I → RV0 O), f z = a 0) ↔ _
    constructor
    · rintro ⟨_, z, hz⟩
      refine ⟨f z, mem_range_self z, Prod.ext ?_ ?_⟩
      · funext j
        rw [Fin.fin_one_eq_zero j]
        exact hz
      · exact funext fun j => j.elim0
    · rintro ⟨_, ⟨z, rfl⟩, hz⟩
      exact ⟨Empty.elim, z, congrFun (congrArg Prod.fst hz) 0⟩
  exact (finiteUnaryPoints_mem_base pts hfin hX (point (f q)) (mem_image_of_mem _ (mem_range_self q))).1

/-- The finite partition by the named target aperture has definable parts. -/
theorem matchedApertureE_fiber_definable {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := K) F) (ε a : S.carrier .vf) :
    isRVSet M₀ S {q : I → RV0 O | matchedApertureE B ε.val q = a.val} := by
  have h : SortedDefinableOver M₀ S.carrier
      {v : SortedAssignment Z (MixedVariables 1 I) | v .vf 0 = a.val} :=
    SortedDefinableOver.coordinate_eq_parameter (Var := MixedVariables 1 I) .vf 0 a
  exact tag_center_mem_definable _ (matchedApertureE_definable B hF ε) {(x,q) | x = a.val} h

end IntegrationTCVF.Section5.ContractionPair

/-! ## Measured comparison of caps and shells -/

namespace IntegrationTCVF.Section5.ContractionPair

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section3 IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)} {m : ℕ}
  {A : ContractionPair S 2 m 0} {G : TwoCellFamily A.nonproductFamily} {B : TwoCellCenterData G}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- The prepared label of an inside cap or shell still has value below the disc radius. -/
theorem unsignedValue_cappedDiscLead_lt {c z x : K} {r : O.ValueGroup}
    (hx : x ∈ openDisc O c r) (hz : O.valuation z < r) :
    unsignedValue O (cappedDiscLead O c z x) < r := by
  unfold cappedDiscLead
  split_ifs <;> rwa [unsignedValue_rv]

/-- A definable matching with the balanced label formulas on inside-focus tags is measured
when its prepared source labels lie below the corresponding disc radii. This includes the
cap, where the prepared leading term is the leading term of the cap displacement. -/
theorem measured_iso_of_inside_prepared_labels (I : RVAlgebraInputs S)
    (head : HeadPreparationHypotheses (L := L) O hO.out P S)
    {ε : K} (hε : ε ≠ 0) (small : O.valuation ε < 1)
    (U V : MuRVObject M₀ S 2) (e : U.carrier ≃ V.carrier)
    (he : SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) fun x => (e x).val))
    (hform : ∀ x, U.form x = V.form (e x))
    (tag : U.carrier → BalancedTagGeometry.insideTags B)
    (H : ∀ q : BalancedTagGeometry.insideTags B, A.BalancedTagGeometry B q.val)
    (hval : ∀ x, unsignedValue O (U.label x 0) < (H (tag x)).radius)
    (hopp : ∀ x, V.label (e x) 0 = oppositeParadigm O (U.label x 1) (H (tag x)).slope)
    (haff : ∀ x, V.label (e x) 1 = ((H (tag x)).slope : RV0 O) * U.label x 0) :
    U.Isomorphic V := by
  let Q := BalancedTagGeometry.insideTags B
  let : Finite A.nonproductFamily.tags := A.nonproductFamily.finiteTags
  let center (q : Q) := B.centerD q.val
  let radius (q : Q) := (H q).radius
  let position (x : K) (q : Q) := G.position x q.val
  let slope (q : Q) := (H q).slope
  have hc := finite_tagged_center_range O hO.out P S head hε small (n := 0) (fun _ => B.centerD)
    (tag_function_mixed_graph B.centerD id B.centerDDef) Fin.elim0
  have hp (x : K) := finite_tagged_center_range O hO.out P S head hε small
    (fun b => G.position (b 0)) G.positionDef (fun _ => x)
  have hc' : (range center).Finite := hc.subset (by rintro _ ⟨q, rfl⟩; exact mem_range_self q.val)
  have hp' (x : K) : (range (position x)).Finite :=
    (hp x).subset (by rintro _ ⟨q, rfl⟩; exact mem_range_self q.val)
  have hf (q : Q) : RVAffineOn O (openDisc O (center q) (radius q)) (fun x => position x q) (slope q) := by
    have hq : center q ∈ A.nonproductFamily.firstDomain q.val := q.property.2
    rw [(H q).sourceDisc] at hq
    rw [openDisc_change_center O hq]
    exact (H q).affine
  refine measured_iso_of_finite_positioning_slopes I U V e he hform (slope ∘ tag) hopp haff fun γ => ?_
  let X : Set U.carrier := {x | unsignedValue O (U.label x 0) = γ}
  change ((slope ∘ tag) '' X).Finite
  by_cases hX : X.Nonempty
  · obtain ⟨x, hx⟩ := hX
    refine (finite_balanced_slopes_above_value center radius position slope hc' hp' hf
      (U.nonzero x 0)).subset ?_
    rintro _ ⟨y, hy, rfl⟩
    have eq : unsignedValue O (U.label x 0) = unsignedValue O (U.label y 0) := hx.trans hy.symm
    exact ⟨tag y, eq ▸ hval y, rfl⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hX, image_empty]
    exact finite_empty

end IntegrationTCVF.Section5.ContractionPair

/-! ## Common invariance radii for the second heads -/

namespace IntegrationTCVF.Section5.ContractionPair

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)} {m r : ℕ}
  {A : ContractionPair S 2 m 0} {src : Fin r ≃ A.graphFamily.tags}
  {G : TwoCellFamily A.nonproductFamily} (B : TwoCellCenterData G)

local notation "M₀" => canonicalStructure (L := L) O hO.out P

/-- Head bounds in the two orders give bounds on both coordinate projections. -/
theorem aperture_projection_bounds {d e : K}
    (hb : ∀ σ : Equiv.Perm (Fin 2), ∀ p ∈ numberedFamily (A.graphFamily.permuteVF σ) src,
      O.valuation d ≤ O.valuation (p.1 0) ∧ O.valuation (p.1 0) * O.valuation e < O.valuation d)
    {q : A.graphFamily.tags → RV0 O} {i : Fin 2} {x : K} (hx : (x,q) ∈ A.graphFamily.factorProjection i) :
    O.valuation d ≤ O.valuation x ∧ O.valuation x * O.valuation e < O.valuation d := by
  obtain ⟨a,ha,hx⟩ := hx
  let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 i
  let p := (a ∘ σ,q ∘ src)
  have hp : p ∈ numberedFamily (A.graphFamily.permuteVF σ) src := by
    change ((a ∘ σ) ∘ σ.symm,(q ∘ src) ∘ src.symm) ∈ A.graphFamily.carrier
    simpa only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] using ha
  have h : p.1 0 = x := (congrArg a (Equiv.swap_apply_left 0 i)).trans hx
  exact h ▸ hb σ p hp

/-- Invariance of the numbered input implies invariance of the projection moved first. -/
theorem aperture_projection_add_order {d : K} (hd : d ≠ 0) {σ : Equiv.Perm (Fin 2)}
    (hi : ∀ t, IsInvariant O (fun _ : Fin 2 => O.valuation d)
      (vfFiber (numberedFamily (A.graphFamily.permuteVF σ) src) t))
    {q : A.graphFamily.tags → RV0 O} {c z : K} (hc : (c,q) ∈ A.graphFamily.factorProjection (σ 0))
    (hz : O.valuation z < O.valuation d) : (c + z,q) ∈ A.graphFamily.factorProjection (σ 0) := by
  obtain ⟨a,ha,hc⟩ := hc
  let b : Fin 2 → K := Fin.cons (c + z) ((a ∘ σ) ∘ Fin.succ)
  have ha' : a ∘ σ ∈ vfFiber (numberedFamily (A.graphFamily.permuteVF σ) src) (q ∘ src) := by
    change ((a ∘ σ) ∘ σ.symm,(q ∘ src) ∘ src.symm) ∈ A.graphFamily.carrier
    simpa only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] using ha
  have hb' : b ∈ vfFiber (numberedFamily (A.graphFamily.permuteVF σ) src) (q ∘ src) :=
    (isInvariant_const_iff ((map_ne_zero O.valuation).mpr hd)).mp (hi (q ∘ src)) (a ∘ σ) ha'
    (mem_openPolydisc.mpr fun i => Fin.cases (by
      change O.valuation (c + z - a (σ 0)) < O.valuation d
      rwa [hc,add_sub_cancel_left]) (fun j => by
      change O.valuation (a (σ j.succ) - a (σ j.succ)) < O.valuation d
      rw [sub_self,map_zero]
      exact pos_iff_ne_zero.mpr ((map_ne_zero O.valuation).mpr hd)) i)
  have hb : (b ∘ σ.symm,q) ∈ A.graphFamily.carrier := by
    change (b ∘ σ.symm,(q ∘ src) ∘ src.symm) ∈ A.graphFamily.carrier at hb'
    simpa only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] using hb'
  refine ⟨b ∘ σ.symm,hb,?_⟩
  change b (σ.symm (σ 0)) = c + z
  rw [σ.symm_apply_apply]
  rfl

/-- Invariance of the numbered input implies invariance of its first projection. -/
theorem aperture_projection_add {d : K} (hd : d ≠ 0)
    (hi : ∀ t, IsInvariant O (fun _ : Fin 2 => O.valuation d)
      (vfFiber (numberedFamily (A.graphFamily.permuteVF order12) src) t))
    {q : A.graphFamily.tags → RV0 O} {c z : K} (hc : (c,q) ∈ A.graphFamily.factorProjection 0)
    (hz : O.valuation z < O.valuation d) : (c + z,q) ∈ A.graphFamily.factorProjection 0 :=
  aperture_projection_add_order hd hi hc hz

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- If the cutoff allows every displacement from one point of an open disc,
it is bounded by that disc's radius. -/
theorem aperture_le_disc_radius {d x b : K} {r : O.ValueGroup}
    (hx : x ∈ openDisc O b r) (hadd : ∀ z, O.valuation z < O.valuation d → x + z ∈ openDisc O b r) :
    O.valuation d ≤ r := by
  by_contra! h
  obtain ⟨z,hz⟩ := O.valuation_surjective r
  have hzD := hadd z (hz.trans_lt h)
  rw [← openDisc_change_center O hx] at hzD
  change O.valuation (x + z - x) < r at hzD
  exact (lt_irrefl r) (by simpa only [add_sub_cancel_left,hz] using hzD)

/-- Squaring the common aperture leaves room for the slope on the target disc. -/
theorem matchedApertureE_below_cutoff (cell : IsTwoCellFamily S A.planeFamily)
    {d e : K} (hd : d ≠ 0) (he : e ≠ 0) (he₁ : O.valuation e ≤ 1)
    (hadd : ∀ {q : A.graphFamily.tags → RV0 O} {c z : K}, (c,q) ∈ A.graphFamily.factorProjection 0 →
      O.valuation z < O.valuation d → (c + z,q) ∈ A.graphFamily.factorProjection 0)
    (hbound : ∀ {q : A.graphFamily.tags → RV0 O} {i : Fin 2} {x : K}, (x,q) ∈ A.graphFamily.factorProjection i →
      O.valuation d ≤ O.valuation x ∧ O.valuation x * O.valuation e < O.valuation d)
    {q : A.graphFamily.tags → RV0 O} (hq : q ∈ BalancedTagGeometry.insideTags B)
    (H : A.BalancedTagGeometry B q) :
    let c := B.centerD q
    let b := B.centerE q
    let a := matchedApertureE B (e * e) q
    a ≠ 0 ∧ O.valuation a ≤ 1 ∧ O.valuation (b * a) < O.valuation d ∧
      rv O (b * a) = (H.slope : RV0 O) * rv O (c * (e * e)) := by
  let c := B.centerD q
  let b := B.centerE q
  let a := matchedApertureE B (e * e) q
  let μ := unsignedValueUnit O H.slope
  have hμ : μ ≠ 0 := ((Group.isUnit H.slope).map (unsignedValueUnit O)).ne_zero
  have he' : 0 < O.valuation e := pos_iff_ne_zero.mpr ((map_ne_zero O.valuation).mpr he)
  have hd' : 0 < O.valuation d := pos_iff_ne_zero.mpr ((map_ne_zero O.valuation).mpr hd)
  have hcX := (A.nonproduct_factorProjection q hq.1 0 c).mp hq.2
  have hbN := (BalancedTagGeometry.centers_inside_iff hq.1).mp hq.2
  have hbX := (A.nonproduct_factorProjection q hq.1 1 b).mp hbN
  have hc₀ : c ≠ 0 := (map_ne_zero O.valuation).mp ((hd'.trans_le (hbound hcX).1).ne')
  have hb₀ : b ≠ 0 := (map_ne_zero O.valuation).mp ((hd'.trans_le (hbound hbX).1).ne')
  have hcD : c ∈ openDisc O H.source H.radius := H.sourceDisc ▸ hq.2
  have hbD : b ∈ openDisc O H.target H.targetRadius := (H.targetDisc b).mp hbN
  have hdR : O.valuation d ≤ H.radius := aperture_le_disc_radius hcD fun z hz =>
    H.sourceDisc ▸ (A.nonproduct_factorProjection q hq.1 0 (c + z)).mpr (hadd hcX hz)
  have hRb : H.targetRadius ≤ O.valuation b := by
    by_contra! h
    have hzD : b + b ∈ openDisc O H.target H.targetRadius := by
      rw [← openDisc_change_center O hbD]
      change O.valuation (b + b - b) < H.targetRadius
      rwa [add_sub_cancel_left]
    have hzX := (A.nonproduct_factorProjection q hq.1 1 (b + b)).mp ((H.targetDisc _).mpr hzD)
    have hlt := (rv_eq_rv_iff_valuation O hb₀).mp (A.projection_rv_eq cell hzX hbX)
    exact (lt_irrefl (O.valuation b)) (by simpa only [add_sub_cancel_left] using hlt)
  have hR : H.targetRadius = μ * H.radius :=
    radius_eq_shift_mul O H.radius_ne hμ H.imageDisc (H.affine.toValAffine O)
  have hμd : μ * O.valuation d ≤ O.valuation b :=
    (mul_le_mul_of_nonneg_left hdR zero_le).trans (hR ▸ hRb)
  have hstep : O.valuation (c * (e * e)) < O.valuation d * O.valuation e := by
    rw [map_mul,map_mul,← mul_assoc]
    exact mul_lt_mul_of_pos_right (hbound hcX).2 he'
  have hsX : (c + (e * e) * c,q) ∈ A.graphFamily.factorProjection 0 :=
    hadd hcX (by rw [mul_comm (e * e)]; exact hstep.trans_le (mul_le_of_le_one_right' he₁))
  obtain ⟨ha₀,hlead,_,_⟩ := matchedApertureE_spec B (mul_ne_zero he he) hq H hc₀ hb₀
    ((A.nonproduct_factorProjection q hq.1 0 _).mpr hsX)
  have hva : O.valuation (b * a) = μ * O.valuation (c * (e * e)) := by
    simpa only [map_mul, unsignedValue_rv, unsignedValue_coe, μ] using congrArg (unsignedValue O) hlead
  have hsmall : O.valuation (b * a) < O.valuation d := by
    rw [hva]
    refine (mul_lt_mul_of_pos_left hstep (pos_iff_ne_zero.mpr hμ)).trans_le ?_
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hμd zero_le).trans (hbound hbX).2.le
  have ha₁ : O.valuation a ≤ 1 := by
    have hba := hsmall.trans_le (hbound hbX).1
    rw [map_mul] at hba
    exact (lt_of_mul_lt_mul_left' (show O.valuation b * O.valuation a < O.valuation b * 1 by simpa using hba)).le
  exact ⟨ha₀,ha₁,hsmall,hlead⟩

open Classical in
/-- Use the matched aperture on inside tags and the common aperture elsewhere. -/
@[expose] def matchedSecondAperture (ε : K) (q : A.graphFamily.tags → RV0 O) : K :=
  if q ∈ BalancedTagGeometry.insideTags B then matchedApertureE B ε q else ε

/-- The target aperture takes finitely many values. -/
theorem matchedSecondAperture_finite {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := K) F)
    (head : HeadPreparationHypotheses (L := L) O hO.out P S) (ε : S.carrier .vf)
    {τ : K} (hτ : τ ≠ 0) (small : O.valuation τ < 1) :
    (range (matchedSecondAperture B ε.val)).Finite := by
  refine ((matchedApertureE_finite B hF head ε hτ small).union (finite_singleton ε.val)).subset ?_
  rintro _ ⟨q,rfl⟩
  by_cases hq : q ∈ BalancedTagGeometry.insideTags B
  · exact Or.inl (by rw [matchedSecondAperture,ite_eq_left hq]; exact mem_range_self q)
  · exact Or.inr (by simp only [matchedSecondAperture,ite_eq_right hq,mem_singleton_iff])

/-- The target aperture values belong to the fixed base. -/
theorem matchedSecondAperture_mem_base {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := K) F) (pts : BaseVFPoints S)
    (head : HeadPreparationHypotheses (L := L) O hO.out P S) (ε : S.carrier .vf)
    {τ : K} (hτ : τ ≠ 0) (small : O.valuation τ < 1) (q : A.graphFamily.tags → RV0 O) :
    matchedSecondAperture B ε.val q ∈ S.carrier .vf := by
  by_cases hq : q ∈ BalancedTagGeometry.insideTags B
  · rw [matchedSecondAperture,ite_eq_left hq]
    exact matchedApertureE_mem_base B hF pts head ε hτ small q
  · rw [matchedSecondAperture,ite_eq_right hq]
    exact ε.property

/-- Each aperture fiber is definable over the fixed base. -/
theorem matchedSecondAperture_fiber_definable {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := K) F) (ε a : S.carrier .vf) :
    isRVSet M₀ S {q : A.graphFamily.tags → RV0 O | matchedSecondAperture B ε.val q = a.val} := by
  let Q := BalancedTagGeometry.insideTags B
  let W := {q : A.graphFamily.tags → RV0 O | matchedApertureE B ε.val q = a.val}
  have hQ := BalancedTagGeometry.insideTags_definable B
  have hW := matchedApertureE_fiber_definable B hF ε a
  by_cases h : ε.val = a.val
  · have heq : {q : A.graphFamily.tags → RV0 O | matchedSecondAperture B ε.val q = a.val} = (Q ∩ W) ∪ Qᶜ := by
      ext q
      by_cases hq : q ∈ BalancedTagGeometry.insideTags B <;> simp [matchedSecondAperture,Q,W,hq,h]
    rw [heq]
    exact (hQ.inter hW).union hQ.compl
  · have heq : {q : A.graphFamily.tags → RV0 O | matchedSecondAperture B ε.val q = a.val} = Q ∩ W := by
      ext q
      by_cases hq : q ∈ BalancedTagGeometry.insideTags B <;> simp [matchedSecondAperture,Q,W,hq,h]
    rw [heq]
    exact hQ.inter hW

/-- Every chosen second aperture is nonzero and at most one in value, and its
displacement lies below the common cutoff on the target projection. -/
theorem matchedSecondAperture_bounds (cell : IsTwoCellFamily S A.planeFamily)
    {d e : K} (hd : d ≠ 0) (he : e ≠ 0) (he₁ : O.valuation e ≤ 1)
    (hadd : ∀ {q : A.graphFamily.tags → RV0 O} {c z : K}, (c,q) ∈ A.graphFamily.factorProjection 0 →
      O.valuation z < O.valuation d → (c + z,q) ∈ A.graphFamily.factorProjection 0)
    (hbound : ∀ {q : A.graphFamily.tags → RV0 O} {i : Fin 2} {x : K}, (x,q) ∈ A.graphFamily.factorProjection i →
      O.valuation d ≤ O.valuation x ∧ O.valuation x * O.valuation e < O.valuation d)
    (q : A.graphFamily.tags → RV0 O) :
    let a := matchedSecondAperture B (e * e) q
    a ≠ 0 ∧ O.valuation a ≤ 1 ∧ ∀ x, (x,q) ∈ A.graphFamily.factorProjection 1 →
      O.valuation x * O.valuation a < O.valuation d := by
  by_cases hq : q ∈ BalancedTagGeometry.insideTags B
  · obtain ⟨H⟩ := exists_balancedTagGeometry B hq.1
    obtain ⟨ha₀,ha₁,hsmall,_⟩ := matchedApertureE_below_cutoff B cell hd he he₁ hadd hbound hq H
    have hb := (A.nonproduct_factorProjection q hq.1 1 _).mp ((BalancedTagGeometry.centers_inside_iff hq.1).mp hq.2)
    simp only [matchedSecondAperture,ite_eq_left hq]
    refine ⟨ha₀,ha₁,fun x hx => ?_⟩
    have hv : O.valuation x = O.valuation (B.centerE q) := by
      simpa only [unsignedValue_rv] using congrArg (unsignedValue O) (A.projection_rv_eq cell hx hb)
    rwa [map_mul,← hv] at hsmall
  · simp only [matchedSecondAperture,ite_eq_right hq,map_mul]
    refine ⟨mul_ne_zero he he,(mul_le_of_le_one_right' he₁).trans he₁,fun _ hx => ?_⟩
    exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right' he₁) zero_le).trans_lt (hbound hx).2

end IntegrationTCVF.Section5.ContractionPair

/-! ## Selected leads and cap markers -/

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] {O : ValuationSubring K}

/-- A focus outside a disc stays outside its caps if the cap displacement is
smaller than the disc radius. A zero focus gives the unmodified leading term. -/
theorem properAperture_exterior {c e x b : K} {r : O.ValueGroup}
    (hx : x ∈ openDisc O b r) (hc : c ∉ openDisc O b r)
    (hfocus : c = 0 ∨ rv O c = rv O x)
    (hsmall : O.valuation x * O.valuation e < r) :
    properApertureLead O c e x = rv O (x - c) ∧ properApertureMarker O c e x = rv O 1 := by
  rcases hfocus with rfl | hr
  · have hx₀ : x ≠ 0 := fun he => hc (he ▸ hx)
    have hne : rv O (0 : K) ≠ rv O x := by
      rw [map_zero]
      exact Ne.symm ((rv_eq_zero_iff O).not.mpr hx₀)
    simp only [properApertureLead,properApertureMarker,hne,ite_false,false_and,sub_zero,and_self]
  · have hv : O.valuation c = O.valuation x := by
      simpa only [unsignedValue_rv] using congrArg (unsignedValue O) hr
    have hle : r ≤ O.valuation (x - c) := by
      rw [← openDisc_change_center O hx] at hc
      refine le_of_not_gt fun h => hc ?_
      change O.valuation (c - x) < r
      rwa [← O.valuation.map_sub_swap x c]
    have hn : ¬ (O.valuation (x - c) < O.valuation (c * e)) := by
      rw [map_mul,hv]
      exact not_lt_of_ge (hsmall.le.trans hle)
    simp only [properApertureLead,properApertureMarker,hr,ite_true,true_and,cappedDiscLead,hn,ite_false,and_self]

/-- An RV-affine positioning map identifies the caps and scales their prepared
leading terms in the same way as it scales the shell leading terms. -/
theorem properAperture_matched {D : Set K} {f : K → K} {u : RV O} {c x e e' : K}
    (haff : RVAffineOn O D f u) (hc : c ∈ D) (hx : x ∈ D)
    (hsame : rv O c = rv O x) (hsame' : rv O (f c) = rv O (f x))
    (hz : rv O (f c * e') = (u : RV0 O) * rv O (c * e)) :
    properApertureLead O (f c) e' (f x) = (u : RV0 O) * properApertureLead O c e x ∧
      properApertureMarker O (f c) e' (f x) = properApertureMarker O c e x := by
  obtain ⟨hcaps,hlead⟩ := rvAffine_cappedDiscLead haff hc hx hz
  simp only [properApertureLead,properApertureMarker,hsame,hsame',ite_true,true_and,hcaps,hlead, and_self]

namespace ContractionPair

variable [LinearOrder K] [IsStrictOrderedRing K] [hO : Fact (IsOrderConvex O)]
  {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)] {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)} {m : ℕ}
  {A : ContractionPair S 2 m 0} {G : TwoCellFamily A.nonproductFamily} {B : TwoCellCenterData G}

/-- The second labels and markers correspond under positioning on an inside-focus tag. -/
theorem inside_properAperture_matched (cell : IsTwoCellFamily S A.planeFamily)
    {q : A.graphFamily.tags → RV0 O} (hq : q ∈ BalancedTagGeometry.insideTags B)
    (H : A.BalancedTagGeometry B q) {x e e' : K}
    (hx : (x,q) ∈ A.nonproductFamily.factorProjection 0)
    (hz : rv O (B.centerE q * e') = (H.slope : RV0 O) * rv O (B.centerD q * e)) :
    properApertureLead O (B.centerE q) e' (G.position x q) =
      (H.slope : RV0 O) * properApertureLead O (B.centerD q) e x ∧
    properApertureMarker O (B.centerE q) e' (G.position x q) = properApertureMarker O (B.centerD q) e x := by
  have hpos := BalancedTagGeometry.inside_position hq.1 hq.2
  have hD := A.nonproduct_factorProjection q hq.1 0
  have hE := A.nonproduct_factorProjection q hq.1 1
  have hc := (hD _).mp hq.2
  have hb := (hE _).mp ((BalancedTagGeometry.centers_inside_iff hq.1).mp hq.2)
  have hy := (hE _).mp (B.maps q (A.nonproduct_not_product q hq.1) x hx)
  exact hpos ▸ properAperture_matched H.affine (H.sourceDisc ▸ hq.2) (H.sourceDisc ▸ hx)
    (A.projection_rv_eq cell hc ((hD _).mp hx)) (hpos.symm ▸ A.projection_rv_eq cell hb hy)
    (hpos.symm ▸ hz)

/-- On an inside-focus tag the prepared source label remains below the disc radius. -/
theorem inside_properApertureLead_lt (cell : IsTwoCellFamily S A.planeFamily)
    {q : A.graphFamily.tags → RV0 O} (hq : q ∈ BalancedTagGeometry.insideTags B)
    (H : A.BalancedTagGeometry B q) {x e : K} (hx : (x,q) ∈ A.nonproductFamily.factorProjection 0)
    (hsmall : O.valuation (B.centerD q * e) < H.radius) :
    unsignedValue O (properApertureLead O (B.centerD q) e x) < H.radius := by
  have hD := A.nonproduct_factorProjection q hq.1 0
  have hsame := A.projection_rv_eq cell ((hD _).mp hq.2) ((hD _).mp hx)
  have hc : B.centerD q ∈ openDisc O H.source H.radius := H.sourceDisc ▸ hq.2
  have hx' : x ∈ openDisc O (B.centerD q) H.radius :=
    (openDisc_change_center O hc).symm ▸ (H.sourceDisc ▸ hx)
  simpa only [properApertureLead,ite_eq_left hsame] using unsignedValue_cappedDiscLead_lt hx' hsmall

/-- The inside comparison for the squared source aperture and the chosen
target aperture, in terms of the two complete second-head codes. -/
theorem inside_matchedSecondAperture_code (cell : IsTwoCellFamily S A.planeFamily)
    {d e : K} (hd : d ≠ 0) (he : e ≠ 0) (he₁ : O.valuation e ≤ 1)
    (hadd : ∀ {q : A.graphFamily.tags → RV0 O} {c z : K}, (c,q) ∈ A.graphFamily.factorProjection 0 →
      O.valuation z < O.valuation d → (c + z,q) ∈ A.graphFamily.factorProjection 0)
    (hbound : ∀ {q : A.graphFamily.tags → RV0 O} {i : Fin 2} {x : K}, (x,q) ∈ A.graphFamily.factorProjection i →
      O.valuation d ≤ O.valuation x ∧ O.valuation x * O.valuation e < O.valuation d)
    {q : A.graphFamily.tags → RV0 O} (hq : q ∈ BalancedTagGeometry.insideTags B)
    (H : A.BalancedTagGeometry B q) {x : K} (hx : (x,q) ∈ A.nonproductFamily.factorProjection 0) :
    let ε := e * e
    let ε' := matchedSecondAperture B ε q
    let c := B.centerD q
    let b := B.centerE q
    let y := G.position x q
    unsignedValue O (properApertureLead O c ε x) < H.radius ∧
      (properApertureLead O b ε' y,properApertureMarker O b ε' y) =
        ((H.slope : RV0 O) * properApertureLead O c ε x,properApertureMarker O c ε x) := by
  have hc := (A.nonproduct_factorProjection q hq.1 0 _).mp hq.2
  have hcD : B.centerD q ∈ openDisc O H.source H.radius := H.sourceDisc ▸ hq.2
  have hdR := aperture_le_disc_radius (d := d) hcD fun z hz =>
    H.sourceDisc ▸ (A.nonproduct_factorProjection q hq.1 0 _).mpr (hadd hc hz)
  have hsmall : O.valuation (B.centerD q * (e * e)) < H.radius := by
    rw [map_mul,map_mul]
    exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right' he₁) zero_le).trans_lt ((hbound hc).2.trans_le hdR)
  have hmatch := (matchedApertureE_below_cutoff B cell hd he he₁ hadd hbound hq H).2.2.2
  have hcode := inside_properAperture_matched cell hq H hx hmatch
  refine ⟨inside_properApertureLead_lt cell hq H hx hsmall,?_⟩
  simpa only [matchedSecondAperture,ite_eq_left hq] using Prod.ext hcode.1 hcode.2

private theorem projection_exterior_code {i : Fin 2} {q : A.graphFamily.tags → RV0 O}
    (hn : q ∉ A.graphFamily.productFibers) {c x b d e : K} {r : O.ValueGroup}
    (hdisc : ∀ y, (y,q) ∈ A.nonproductFamily.factorProjection i ↔ y ∈ openDisc O b r)
    (hx : (x,q) ∈ A.nonproductFamily.factorProjection i) (hc : (c,q) ∉ A.nonproductFamily.factorProjection i)
    (hfocus : c = 0 ∨ rv O c = rv O x)
    (hadd : ∀ z, O.valuation z < O.valuation d → (x + z,q) ∈ A.graphFamily.factorProjection i)
    (he₁ : O.valuation e ≤ 1) (hsmall : O.valuation x * O.valuation e < O.valuation d) :
    (properApertureLead O c (e * e) x,properApertureMarker O c (e * e) x) = (rv O (x - c),rv O 1) := by
  have hxD := (hdisc _).mp hx
  have hdr := aperture_le_disc_radius (d := d) hxD fun z hz =>
    (hdisc _).mp ((A.nonproduct_factorProjection q hn i _).mpr (hadd z hz))
  have hs : O.valuation x * O.valuation (e * e) < r := by
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right' he₁) zero_le).trans_lt (hsmall.trans_le hdr)
  exact Prod.ext_iff.mpr (properAperture_exterior hxD (fun h => hc ((hdisc _).mpr h)) hfocus hs)

/-- On an exterior tag the source second head contributes its translated
leading term and the non-cap marker. -/
theorem exterior_properAperture_code_source {q : A.graphFamily.tags → RV0 O}
    (hq : q ∈ BalancedTagGeometry.exteriorTags B) (H : A.BalancedTagGeometry B q)
    {x d e : K} (hx : (x,q) ∈ A.nonproductFamily.factorProjection 0)
    (hfocus : B.centerD q = 0 ∨ rv O (B.centerD q) = rv O x)
    (hadd : ∀ z, O.valuation z < O.valuation d → (x + z,q) ∈ A.graphFamily.factorProjection 0)
    (he₁ : O.valuation e ≤ 1) (hsmall : O.valuation x * O.valuation e < O.valuation d) :
    (properApertureLead O (B.centerD q) (e * e) x,properApertureMarker O (B.centerD q) (e * e) x) =
      (rv O (x - B.centerD q),rv O 1) :=
  projection_exterior_code hq.1 (fun y => by
    change y ∈ A.nonproductFamily.firstDomain q ↔ y ∈ openDisc O H.source H.radius
    rw [H.sourceDisc])
    hx hq.2 hfocus hadd he₁ hsmall

/-- On an exterior tag the target second head contributes its translated
leading term and the non-cap marker. -/
theorem exterior_properAperture_code_target {q : A.graphFamily.tags → RV0 O}
    (hq : q ∈ BalancedTagGeometry.exteriorTags B) (H : A.BalancedTagGeometry B q)
    {x d e : K} (hx : (x,q) ∈ A.nonproductFamily.factorProjection 1)
    (hfocus : B.centerE q = 0 ∨ rv O (B.centerE q) = rv O x)
    (hadd : ∀ z, O.valuation z < O.valuation d → (x + z,q) ∈ A.graphFamily.factorProjection 1)
    (he₁ : O.valuation e ≤ 1) (hsmall : O.valuation x * O.valuation e < O.valuation d) :
    let ε' := matchedSecondAperture B (e * e) q
    (properApertureLead O (B.centerE q) ε' x,properApertureMarker O (B.centerE q) ε' x) =
      (rv O (x - B.centerE q),rv O 1) := by
  have hi : q ∉ BalancedTagGeometry.insideTags B := fun h => hq.2 h.2
  have hc : (B.centerE q,q) ∉ A.nonproductFamily.factorProjection 1 :=
    fun h => hq.2 ((BalancedTagGeometry.centers_inside_iff hq.1).mpr h)
  simpa only [matchedSecondAperture,ite_eq_right hi] using
    projection_exterior_code hq.1 H.targetDisc hx hc hfocus hadd he₁ hsmall

end ContractionPair

end IntegrationTCVF.Section5
