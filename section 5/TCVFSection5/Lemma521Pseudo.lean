module

public import TCVFSection5.TwoCells
public import Section5.TwoCellAnnotation
public import TCVFSection5.Lemma514Preparation
public import Section5.RecordedFieldLabels
public import Section5.MixedFiniteFamilies
public import TCVFSection5.TwoCellComparison
public import Section5.NestedGeneratedBases
public import Section5.RecordedHeadHistories
public import Section5.RVLabelFunctions
public import TCVFSection5.Lemma521Charts
public import Section5.PositionedHeadFamilies
import all Section3.AffineSlopes
import all Section3.PolydiscImages
import all TCVFSection4.ContinuousCenters

/-!
# Positioned pseudo contraction runs

Geometry of positioning leaves, continuous choices of centers, and pseudo runs
whose fibers over the final tags and tail coordinates are two-cells.
-/

public section

namespace IntegrationTCVF.Section5

/-! ## Geometry of positioning leaves -/

section

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section5 FirstOrder Set

variable {K : Type*} [Field K] (O : ValuationSubring K)

private theorem translatedRVFiber_eq_openDisc (b z : K) (hz : z ≠ 0) :
    {x | rv O (x - b) = rv O z} = openDisc O (b + z) (O.valuation z) := by
  ext x
  change rv O (x - b) = rv O z ↔ O.valuation (x - (b + z)) < O.valuation z
  rw [rv_eq_rv_iff_valuation O hz, sub_sub]

private theorem translatedRVFiber_shape (b : K) (t : RV0 O) :
    IsPointOrOpen O {x | rv O (x - b) = t} := by
  obtain ⟨z, rfl⟩ := rv_surjective O t
  by_cases hz : z = 0
  · subst z
    exact Or.inl ⟨b, by ext x; simp [rv_eq_zero_iff, sub_eq_zero]⟩
  · exact Or.inr ⟨b + z, O.valuation z, (map_ne_zero _).mpr hz,
      translatedRVFiber_eq_openDisc O b z hz⟩

private theorem exists_translatedRVFiber {D : Set K} (hD : IsPointOrOpen O D) :
    ∃ (b : K) (t : RV0 O), D = {x | rv O (x - b) = t} := by
  rcases hD with ⟨b, rfl⟩ | ⟨c, r, hr, rfl⟩
  · exact ⟨b, 0, by ext x; simp [rv_eq_zero_iff, sub_eq_zero]⟩
  · obtain ⟨z, hz⟩ := O.valuation_surjective r
    have hz0 : z ≠ 0 := (map_ne_zero _).mp (hz.trans_ne hr)
    refine ⟨c - z, rv O z, ?_⟩
    rw [translatedRVFiber_eq_openDisc O _ _ hz0, sub_add_cancel, hz]

/-- A preparation fiber inside a positioning leaf inherits its constant or affine chart. -/
theorem restrict_affine_leaf {H : Type*} {P : UnaryPreparation O H} {x : K} {f : K → K}
    {E : Set K}
    (leaf : (∃ a, E = {a}) ∨ ∃ c r, r ≠ 0 ∧ E = openDisc O c r ∧
      ((∀ a ∈ E, ∀ b ∈ E, f a = f b) ∨ ∃ d s u, s ≠ 0 ∧
        f '' E = openDisc O d s ∧ RVAffineOn O E f u))
    (sub : P.label ⁻¹' {P.label x} ⊆ E) :
    let D := P.label ⁻¹' {P.label x}
    (∃ a, D = {a}) ∨ ∃ c r, r ≠ 0 ∧ D = openDisc O c r ∧
      ((∀ a ∈ D, ∀ b ∈ D, f a = f b) ∨ ∃ d s u, s ≠ 0 ∧
        f '' D = openDisc O d s ∧ RVAffineOn O D f u) := by
  intro D
  have hx : x ∈ D := rfl
  rcases leaf with ⟨a, hE⟩ | ⟨c, r, hr, hE, shape⟩
  · have hxa := Set.mem_singleton_iff.mp (hE ▸ sub hx)
    exact Or.inl ⟨x, Subset.antisymm (fun _ hy => hxa ▸ hE ▸ sub hy)
      (singleton_subset_iff.mpr hx)⟩
  by_cases hz : P.lead (P.label x) = 0
  · exact Or.inl ⟨x, P.label_fiber_eq_singleton x hz⟩
  let δ := O.valuation (x - P.offset (P.label x))
  have hδ : δ ≠ 0 := by
    change O.valuation (x - P.offset (P.label x)) ≠ 0
    rw [← unsignedValue_rv, P.leading x]
    exact (map_ne_zero _).mpr hz
  have hD : D = openDisc O x δ := P.label_fiber_eq_openDisc x hz
  refine Or.inr ⟨x, δ, hδ, hD, ?_⟩
  rcases shape with hc | ⟨b, s, u, hs, image, affine⟩
  · exact Or.inl (fun a ha b hb => hc a (sub ha) b (sub hb))
  obtain ⟨g, dtd⟩ := rvAffine_discToDisc O hr (hE ▸ affine) (hE ▸ image)
  have hsub : openDisc O x δ ⊆ openDisc O c r := by
    rw [← hD, ← hE]
    exact sub
  obtain ⟨d, s', hs', image'⟩ := dtd.2.2.1 x δ hδ hsub
  exact Or.inr ⟨d, s', u, hs', hD.symm ▸ image', fun a ha b hb => affine a (sub ha) b (sub hb)⟩

variable {O} {L : Language} {E : Type*} {M : SortedStructure L E (CanonicalSort O)}
  (S : SortedSubstructure M)

private theorem product_isTwoCell {U V : Set K}
    (poly : ∃ s₁ s₂ : RV0 O, U ×ˢ V ⊆ (rv O ⁻¹' {s₁}) ×ˢ (rv O ⁻¹' {s₂}))
    (hU : IsPointOrOpen O U) (hV : IsPointOrOpen O V) : IsTwoCell S (U ×ˢ V) := by
  obtain ⟨b, t, hV⟩ := exists_translatedRVFiber O hV
  obtain ⟨z, hz⟩ := rv_surjective O t
  have hzb : z + b ∈ V := by
    rw [hV]
    change rv O (z + b - b) = t
    rwa [add_sub_cancel_right]
  have hfst : Prod.fst '' (U ×ˢ V) = U := fst_image_prod _ ⟨_, hzb⟩
  refine ⟨fun _ => b, t, ⟨poly, ?_, ?_, Or.inl (fun _ _ _ _ => rfl)⟩⟩
  · rw [hfst]
    rcases hU with hpt | ⟨c, r, hr, hdisc⟩
    · exact Or.inl hpt
    · obtain ⟨s, _, hsub⟩ := poly
      exact Or.inr ⟨c, r, s, hr, hdisc, fun x hx => (@hsub (x, z + b) ⟨hx, hzb⟩).1⟩
  · intro a ha
    rw [hfst] at ha
    ext y
    change (a ∈ U ∧ y ∈ V) ↔ rv O (y - b) = t
    rw [and_iff_right ha, hV]
    rfl

/-- A positioned affine or constant leaf is a 2-cell in the opposite order. -/
theorem positionedCell_swap_isTwoCell {D : Set K} {f : K → K} {t : RV0 O}
    (poly : ∃ s₁ s₂ : RV0 O, positionedCell O D f t ⊆ (rv O ⁻¹' {s₁}) ×ˢ (rv O ⁻¹' {s₂}))
    (shape : (∃ a, D = {a}) ∨ ∃ (c : K) (r : O.ValueGroup), r ≠ 0 ∧ D = openDisc O c r ∧
      ((∀ x ∈ D, ∀ y ∈ D, f x = f y) ∨
        ∃ (b : K) (s : O.ValueGroup) (u : RV O), s ≠ 0 ∧ f '' D = openDisc O b s ∧ RVAffineOn O D f u))
    (setDef : SortedDefinableOver M S.carrier
      {x : fieldAssignment 2 (CanonicalSort O) | (x .vf 0, x .vf 1) ∈ positionedCell O D f t})
    (graphDef : DefinableRelation M S.carrier (fun x y : fieldAssignment 1 (CanonicalSort O) =>
      x .vf 0 ∈ D ∧ f (x .vf 0) = y .vf 0)) :
    IsTwoCell S (Prod.swap '' positionedCell O D f t) := by
  have swapPoly : ∃ s₁ s₂ : RV0 O,
      Prod.swap '' positionedCell O D f t ⊆ (rv O ⁻¹' {s₁}) ×ˢ (rv O ⁻¹' {s₂}) := by
    obtain ⟨s₁, s₂, h⟩ := poly
    exact ⟨s₂, s₁, fun _ ⟨p, hp, hp'⟩ => hp' ▸ ⟨(h hp).2, (h hp).1⟩⟩
  have constant {b : K} (hc : ∀ x ∈ D, f x = b) (hD : IsPointOrOpen O D) :
      IsTwoCell S (Prod.swap '' positionedCell O D f t) := by
    rw [constant_positioned_cell_product O D f b t hc, image_swap_prod] at swapPoly ⊢
    exact product_isTwoCell S swapPoly (translatedRVFiber_shape O b t) hD
  rcases shape with ⟨a, hD⟩ | ⟨c, r, hr, hD, hc | ⟨b, s, u, hs, image, affine⟩⟩
  · exact constant (b := f a) (fun x hx => congrArg f (Set.mem_singleton_iff.mp (hD ▸ hx)))
      (Or.inl ⟨a, hD⟩)
  · exact constant (b := f c) (fun x hx => hc x hx c (hD.symm ▸ mem_openDisc_center O hr c))
      (Or.inr ⟨c, r, hr, hD⟩)
  subst D
  obtain ⟨g, dtd⟩ := rvAffine_discToDisc O hr affine image
  rcases classify_affine_positioned_disc O c b r s hr hs t u affine dtd with
    ⟨_, ht, a, he⟩ | ⟨hsmall, htarget, hinv, _⟩
  · rw [he, image_swap_prod] at swapPoly ⊢
    exact product_isTwoCell S swapPoly
      (Or.inr ⟨a, unsignedValue O t, (map_ne_zero _).mpr ht, rfl⟩) (Or.inr ⟨c, r, hr, rfl⟩)
  have he : Prod.swap '' positionedCell O (openDisc O c r) f t =
      positionedCell O (openDisc O b s) g (oppositeParadigm O t u) := by
    rw [image_swap_eq_preimage_swap]
    ext p
    exact positionedCell_reverse_mem O _ affine hsmall htarget hinv p.2 p.1
  have gaffine : RVAffineOn O (openDisc O b s) g u⁻¹ := by
    intro x hx y hy
    have h := affine (g x) (hinv x hx).1 (g y) (hinv y hy).1
    rw [(hinv x hx).2, (hinv y hy).2] at h
    have hu : ((u⁻¹ : RV O) : RV0 O) * (u : RV0 O) = 1 := by
      rw [← WithZero.coe_mul, inv_mul_cancel, WithZero.coe_one]
    calc
      rv O (g x - g y) = (((u⁻¹ : RV O) : RV0 O) * (u : RV0 O)) * rv O (g x - g y) := by
        rw [hu]
        exact (one_mul (rv O (g x - g y))).symm
      _ = ((u⁻¹ : RV O) : RV0 O) * rv O (x - y) :=
        (mul_assoc ((u⁻¹ : RV O) : RV0 O) (u : RV0 O) (rv O (g x - g y))).trans
          (congrArg (fun v : RV0 O => ((u⁻¹ : RV O) : RV0 O) * v) h.symm)
  let ρ : ∀ i, MixedVariables 2 Empty i → MixedVariables 2 Empty i
    | .vf => Equiv.swap 0 1
    | .rv => id
  have swapDef : SortedDefinableOver M S.carrier
      {x : fieldAssignment 2 (CanonicalSort O) |
        (x .vf 0, x .vf 1) ∈ Prod.swap '' positionedCell O (openDisc O c r) f t} := by
    rw [image_swap_eq_preimage_swap]
    obtain ⟨φ, hφ⟩ := setDef.pullback_relabel ρ
    refine ⟨φ, fun x => Iff.trans ?_ (hφ x)⟩
    change (x .vf 1, x .vf 0) ∈ positionedCell O (openDisc O c r) f t ↔
      (x .vf (ρ .vf 0), x .vf (ρ .vf 1)) ∈ positionedCell O (openDisc O c r) f t
    rw [show ρ .vf 0 = 1 from Equiv.swap_apply_left _ _,
      show ρ .vf 1 = 0 from Equiv.swap_apply_right _ _]
  have invDef : DefinableRelation M S.carrier (fun x y : fieldAssignment 1 (CanonicalSort O) =>
      x .vf 0 ∈ openDisc O b s ∧ g (x .vf 0) = y .vf 0) := by
    apply graphDef.transpose.congr
    intro x y
    constructor
    · rintro ⟨hy, h⟩
      exact ⟨h ▸ dtd.1.mapsTo hy, h ▸ dtd.2.1.1 hy⟩
    · rintro ⟨hx, h⟩
      exact ⟨h ▸ (hinv _ hx).1, h ▸ (hinv _ hx).2⟩
  rw [he] at swapPoly swapDef ⊢
  have geom := (positionedCell_isTwoCell O swapPoly
    (Or.inr ⟨b, s, hs, rfl, Or.inr ⟨c, r, u⁻¹, hr, (dtd.1.symm dtd.2.1.symm).image_eq, gaffine⟩⟩)).1
  refine ⟨g, oppositeParadigm O t u, (isTwoCellWith_iff_of_definable S swapDef ?_).mpr geom⟩
  rw [positionedCell_fst_image]
  exact invDef

end

/-! ## Continuous replacement of centers -/

noncomputable section

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section5
  IntegrationTCVF.Section2 IntegrationTCVF.Section3 IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {O : ValuationSubring K} [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}}
  [L.Structure K] [L.Structure (Residue O)] {E : Type u} {P : E → RV0 O → RV0 O}
  {F : OrderedFieldTerms L} {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

attribute [local instance] Preorder.topology

/-- In an invariant tail domain, finitely many definable centres become continuous after
evaluating at definable nearby tuples. The same replacement works for all the centres. -/
theorem exists_continuous_center_replacement (I : CovarianceInputs (L := L) O P F)
    {d : K} (hd : d ∈ S.carrier .vf) (hd0 : d ≠ 0) {M : ℕ} :
    ∀ (p : ℕ) {q : ℕ} (Y : Set ((Fin q → K) × (Fin p → K)))
      (c : Fin M → (Fin q → K) → (Fin p → K) → K),
      MixedPred S (I := Fin q ⊕ Fin p) (R := Empty)
        (fun v _ => (v ∘ Sum.inl, v ∘ Sum.inr) ∈ Y) →
      (∀ j, MixedPred S (I := (Fin q ⊕ Fin p) ⊕ Unit) (R := Empty)
        (fun v _ => v (.inr ()) = c j (v ∘ Sum.inl ∘ Sum.inl) (v ∘ Sum.inl ∘ Sum.inr))) →
      (∀ z, IsInvariant O (fun _ : Fin p => O.valuation d) {y | (z, y) ∈ Y}) →
      ∃ ρ : (Fin q → K) → (Fin p → K) → Fin p → K,
        (∀ i, MixedPred S (I := (Fin q ⊕ Fin p) ⊕ Unit) (R := Empty)
          (fun v _ => v (.inr ()) = ρ (v ∘ Sum.inl ∘ Sum.inl) (v ∘ Sum.inl ∘ Sum.inr) i)) ∧
        (∀ z y i, SameClass O (O.valuation d) (y i) (ρ z y i)) ∧
        ∀ j z, ContinuousOn (fun y => c j z (ρ z y)) {y | (z, y) ∈ Y} := by
  have hF := I.section2.terms
  obtain ⟨e, he0, he⟩ := I.section2.nontrivial
  intro p
  induction p with
  | zero =>
    intro q Y c hY hgraph hinv
    refine ⟨fun _ y => y, fun i => i.elim0, fun _ _ i => i.elim0, fun j z => ?_⟩
    have eq : (fun y => c j z y) = fun _ => c j z Fin.elim0 :=
      funext fun y => congrArg (c j z) (Subsingleton.elim y _)
    rw [eq]
    exact continuousOn_const
  | succ p ih =>
    intro q Y c hY hgraph hinv
    let Y' : Set ((Fin (q + 1) → K) × (Fin p → K)) :=
      {w | (Fin.tail w.1, Fin.cons (w.1 0) w.2) ∈ Y}
    let c' (j : Fin M) (z : Fin (q + 1) → K) (y : Fin p → K) :=
      c j (Fin.tail z) (Fin.cons (z 0) y)
    let relabel : Fin q ⊕ Fin (p + 1) → Fin (q + 1) ⊕ Fin p :=
      Sum.elim (Sum.inl ∘ Fin.succ) (Fin.cons (.inl 0) Sum.inr)
    have split (v : Fin (q + 1) ⊕ Fin p → K) :
        v ∘ relabel ∘ Sum.inr = Fin.cons (v (.inl 0)) (v ∘ Sum.inr) := by
      funext i
      refine Fin.cases (motive := fun i => (v ∘ relabel ∘ Sum.inr) i =
        Fin.cons (α := fun _ => K) (v (.inl 0)) (v ∘ Sum.inr) i) ?_ (fun j => ?_) i <;> simp [relabel]
    have hY' : MixedPred S (I := Fin (q + 1) ⊕ Fin p) (R := Empty)
        (fun v _ => (v ∘ Sum.inl, v ∘ Sum.inr) ∈ Y') := by
      refine (hY.comap relabel id).congr fun v _ => ?_
      change (Fin.tail (v ∘ Sum.inl), v ∘ relabel ∘ Sum.inr) ∈ Y ↔ _
      rw [split]
      rfl
    have hc' (j : Fin M) : MixedPred S (I := (Fin (q + 1) ⊕ Fin p) ⊕ Unit) (R := Empty)
        (fun v _ => v (.inr ()) = c' j (v ∘ Sum.inl ∘ Sum.inl) (v ∘ Sum.inl ∘ Sum.inr)) := by
      refine ((hgraph j).comap (Sum.map relabel id) id).congr fun v _ => ?_
      change (v (.inr ()) = c j (Fin.tail (v ∘ Sum.inl ∘ Sum.inl))
        ((v ∘ Sum.inl) ∘ relabel ∘ Sum.inr)) ↔ _
      rw [split]
      rfl
    have hI' (z : Fin (q + 1) → K) : IsInvariant O (fun _ : Fin p => O.valuation d)
        {y | (z, y) ∈ Y'} := by
      refine isInvariant_iff.mpr fun a b hab => isInvariant_iff.mp (hinv (Fin.tail z))
        (Fin.cons (z 0) a) (Fin.cons (z 0) b) ?_
      refine Fin.cases ?_ (fun i => ?_)
      · simpa only [Fin.cons_zero] using sameClass_refl (O := O) (O.valuation d) (z 0)
      · simpa only [Fin.cons_succ] using hab i
    obtain ⟨ρ', hρ', hclose', hcont'⟩ := ih Y' c' hY' hc' hI'
    let ψ (z : Fin q → K) (y : Fin (p + 1) → K) := ρ' (Fin.cons (y 0) z) (Fin.tail y)
    let f (j : Fin M) (z : Fin q → K) (y : Fin (p + 1) → K) :=
      c j z (Fin.cons (y 0) (ψ z y))
    have hY'' (z : Fin q → K) (a : K) (y : Fin p → K) :
        (Fin.cons a z, y) ∈ Y' ↔ (z, Fin.cons a y) ∈ Y := by
      simp only [Y', mem_ofPred_eq, Fin.tail_cons, Fin.cons_zero]
    have hψ (i : Fin p) : MixedPred S (I := (Fin q ⊕ Fin (p + 1)) ⊕ Unit) (R := Empty)
        (fun v _ => v (.inr ()) = ψ (v ∘ Sum.inl ∘ Sum.inl) (v ∘ Sum.inl ∘ Sum.inr) i) := by
      let gather : Fin (q + 1) ⊕ Fin p → Fin q ⊕ Fin (p + 1) :=
        Sum.elim (Fin.cons (.inr 0) Sum.inl) (Sum.inr ∘ Fin.succ)
      refine ((hρ' i).comap (Sum.map gather id) id).congr fun v _ => ?_
      have eq : v ∘ Sum.inl ∘ gather ∘ Sum.inl =
          Fin.cons (v (.inl (.inr 0))) (v ∘ Sum.inl ∘ Sum.inl) := by
        funext i
        refine Fin.cases (motive := fun i => (v ∘ Sum.inl ∘ gather ∘ Sum.inl) i =
          Fin.cons (α := fun _ => K) (v (.inl (.inr 0))) (v ∘ Sum.inl ∘ Sum.inl) i)
          ?_ (fun j => ?_) i <;> simp [gather]
      change (v (.inr ()) = ρ' (v ∘ Sum.inl ∘ gather ∘ Sum.inl)
          (Fin.tail (v ∘ Sum.inl ∘ Sum.inr)) i) ↔ _
      rw [eq]
      rfl
    have hf (j : Fin M) : MixedPred S (I := (Fin q ⊕ Fin (p + 1)) ⊕ Unit) (R := Empty)
        (fun v _ => v (.inr ()) = f j (v ∘ Sum.inl ∘ Sum.inl) (v ∘ Sum.inl ∘ Sum.inr)) := by
      let X := (Fin q ⊕ Fin (p + 1)) ⊕ Unit
      let subst : X → X ⊕ Fin p := Sum.elim
        (Sum.elim (Sum.inl ∘ Sum.inl ∘ Sum.inl)
          (Fin.cases (.inl (.inl (.inr 0))) Sum.inr)) (Sum.inl ∘ Sum.inr)
      have hψ' : MixedPred S (I := X ⊕ Fin p) (R := Empty)
          (fun v _ => ∀ i, v (.inr i) = ψ (v ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl)
            (v ∘ Sum.inl ∘ Sum.inl ∘ Sum.inr) i) :=
        MixedPred.iInter fun i => (hψ i).comap
          (Sum.elim (Sum.inl ∘ Sum.inl) (fun _ => Sum.inr i)) id
      refine (((hgraph j).comap subst id).and hψ').exists_vf.congr fun v _ => ?_
      have heq (w : Fin p → K) : Sum.elim v w ∘ subst ∘ Sum.inl ∘ Sum.inr =
          Fin.cons (v (.inl (.inr 0))) w := by
        funext i
        refine Fin.cases (motive := fun i => (Sum.elim v w ∘ subst ∘ Sum.inl ∘ Sum.inr) i =
          Fin.cons (α := fun _ => K) (v (.inl (.inr 0))) w i) ?_ (fun j => ?_) i <;> simp [subst]
      have hs (w : Fin p → K) : Sum.elim v w ∘ subst ∘ Sum.inl ∘ Sum.inl =
          v ∘ Sum.inl ∘ Sum.inl := rfl
      constructor
      · rintro ⟨w, hw, hψw⟩
        change v (.inr ()) = c j (Sum.elim v w ∘ subst ∘ Sum.inl ∘ Sum.inl)
          (Sum.elim v w ∘ subst ∘ Sum.inl ∘ Sum.inr) at hw
        have hwψ : w = ψ (v ∘ Sum.inl ∘ Sum.inl) (v ∘ Sum.inl ∘ Sum.inr) := funext hψw
        simpa only [heq, hs, hwψ, f, Function.comp_apply] using hw
      · intro hv
        let w := ψ (v ∘ Sum.inl ∘ Sum.inl) (v ∘ Sum.inl ∘ Sum.inr)
        refine ⟨w, ?_, fun _ => rfl⟩
        change v (.inr ()) = c j (Sum.elim v w ∘ subst ∘ Sum.inl ∘ Sum.inl)
          (Sum.elim v w ∘ subst ∘ Sum.inl ∘ Sum.inr)
        simpa only [heq, hs, f, Function.comp_apply] using hv
    have ht (j : Fin M) (z : Fin q → K) (a : K) :
        ContinuousOn (fun y => f j z (Fin.cons a y)) {y | (z, Fin.cons a y) ∈ Y} := by
      simpa only [f, c', ψ, Fin.cons_zero, Fin.tail_cons, hY''] using hcont' j (Fin.cons a z)
    obtain ⟨r, hrgraph, hr⟩ := exists_center_replacement hF hd
      (mixedPred_continuousCenterBad hF hY hf) (continuousCenterBad_finite I hY hf ht)
    let ρ (z : Fin q → K) (y : Fin (p + 1) → K) : Fin (p + 1) → K :=
      Fin.cons (r z (y 0)) (ψ z (Fin.cons (r z (y 0)) (Fin.tail y)))
    refine ⟨ρ, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases (motive := fun i => MixedPred S (I := (Fin q ⊕ Fin (p + 1)) ⊕ Unit)
        (R := Empty) (fun v _ => v (.inr ()) = ρ (v ∘ Sum.inl ∘ Sum.inl) (v ∘ Sum.inl ∘ Sum.inr) i))
        ?_ (fun j => ?_) i
      · exact hrgraph.comap (Sum.map (Sum.map id (fun _ => 0)) id) id
      · simpa only [ρ, Fin.cons_succ, Function.comp_apply] using
          mixedPred_replaced_center (f := fun z y => ψ z y j) hrgraph (hψ j)
    · intro z y i
      refine Fin.cases (motive := fun i => SameClass O (O.valuation d) (y i) (ρ z y i)) ?_ (fun j => ?_) i
      · exact centerReplacement_sameClass (hr z (y 0))
      · simpa only [ρ, ψ, Fin.cons_succ, Fin.cons_zero, Fin.tail_cons, Fin.tail, Function.comp_apply] using
          hclose' (Fin.cons (r z (y 0)) z) (Fin.tail y) j
    · intro j z
      convert continuousOn_replaced_center he0 he hd0 hr hinv (ht j) (f := f j) ?_ z using 1
      · funext y
        simp only [f, ρ, Fin.cons_zero]
      · intro z y hy hgood
        by_contra hnot
        exact hgood ⟨y, hy, rfl, j, hnot⟩

/-- Finite continuous centres decide arbitrary definable unary tests at a definable nearby
tail. The tests may distinguish points and so need not have invariant fibers. -/
theorem exists_head_test_centers (I : CovarianceInputs (L := L) O P F) (Pin : PreparationInputs S)
    {n : ℕ} {J : Type} [Finite J] {d : K} (hd : d ∈ S.carrier .vf) (hd0 : d ≠ 0)
    (D : Set (K × (Fin n → K) × (J → RV0 O))) (Y : Set (Fin n → K))
    (hD : MixedPred S (I := Unit ⊕ Fin n) (R := J)
      (fun v t => (v (.inl ()), v ∘ Sum.inr, t) ∈ D))
    (hY : MixedPred S (I := Fin n) (R := Empty) (fun v _ => v ∈ Y))
    (hYi : IsInvariant O (fun _ : Fin n => O.valuation d) Y) :
    ∃ (ρ : (Fin n → K) → Fin n → K) (M : ℕ) (c : Fin M → (Fin n → K) → K),
      MixedPred S (I := Fin n ⊕ Fin n) (R := Empty)
        (fun v _ => v ∘ Sum.inr = ρ (v ∘ Sum.inl)) ∧
      (∀ b i, SameClass O (O.valuation d) (b i) (ρ b i)) ∧
      (∀ j, MixedPred S (I := Fin n ⊕ Unit) (R := Empty)
        (fun v _ => v (.inr ()) = c j (v ∘ Sum.inl))) ∧
      (∀ j, ContinuousOn (c j) Y) ∧
      ∀ b x y t, (∀ j, rv O (x - c j b) = rv O (y - c j b)) →
        ((x, ρ b, t) ∈ D ↔ (y, ρ b, t) ∈ D) := by
  let D' : Set (K × (Fin n → K) × (Fin 0 → K) × (J → RV0 O)) :=
    {p | (p.1, p.2.1, p.2.2.2) ∈ D}
  have hD' : MixedPred S (I := Unit ⊕ Fin n ⊕ Fin 0) (R := J)
      (fun v t => (v (.inl ()), v ∘ Sum.inr ∘ Sum.inl, v ∘ Sum.inr ∘ Sum.inr, t) ∈ D') :=
    hD.comap (Sum.map id Sum.inl) id
  obtain ⟨M, c₀, hgraph₀, _, htest⟩ := exists_continuous_centers_zero Pin D' univ hD'
  let Y' : Set ((Fin 0 → K) × (Fin n → K)) := {p | p.2 ∈ Y}
  let c' (j : Fin M) (_ : Fin 0 → K) (b : Fin n → K) := c₀ j b Fin.elim0
  have hgraph' (j : Fin M) : MixedPred S (I := (Fin 0 ⊕ Fin n) ⊕ Unit) (R := Empty)
      (fun v _ => v (.inr ()) = c' j (v ∘ Sum.inl ∘ Sum.inl) (v ∘ Sum.inl ∘ Sum.inr)) := by
    let ren : (Fin n ⊕ Fin 0) ⊕ Unit → (Fin 0 ⊕ Fin n) ⊕ Unit :=
      Sum.map (Sum.elim Sum.inr Fin.elim0) id
    refine ((hgraph₀ j).comap ren id).congr fun v _ => ?_
    exact Eq.congr rfl (congrArg (c₀ j (v ∘ Sum.inl ∘ Sum.inr)) (Subsingleton.elim _ _))
  obtain ⟨ρ', hρ', hclose, hcont⟩ := exists_continuous_center_replacement I hd hd0 n Y' c'
    (hY.comap Sum.inr id) hgraph' (fun _ => hYi)
  let ρ := ρ' Fin.elim0
  let c (j : Fin M) (b : Fin n → K) := c₀ j (ρ b) Fin.elim0
  have hgraph (i : Fin n) : MixedPred S (I := Fin n ⊕ Unit) (R := Empty)
      (fun v _ => v (.inr ()) = ρ (v ∘ Sum.inl) i) := by
    refine ((hρ' i).comap (Sum.map (Sum.elim Fin.elim0 id) id) id).congr fun v _ => ?_
    exact Eq.congr rfl (congrArg (fun z => ρ' z (v ∘ Sum.inl) i) (Subsingleton.elim _ _))
  refine ⟨ρ, M, c, ?_, hclose Fin.elim0, ?_, fun j => hcont j Fin.elim0, ?_⟩
  · have hcoord (i : Fin n) : MixedPred S (I := Fin n ⊕ Fin n) (R := Empty)
        (fun v _ => v (.inr i) = ρ (v ∘ Sum.inl) i) :=
      (hgraph i).comap (Sum.map id (fun _ => i)) id
    exact (MixedPred.iInter hcoord).congr fun _ _ => ⟨funext, fun h i => congrFun h i⟩
  · intro j
    let X := Fin n ⊕ Unit
    let ren : (Fin n ⊕ Fin 0) ⊕ Unit → X ⊕ Fin n :=
      Sum.elim (Sum.elim Sum.inr Fin.elim0) (Sum.inl ∘ Sum.inr)
    have hi (i : Fin n) : MixedPred S (I := X ⊕ Fin n) (R := Empty)
        (fun v _ => v (.inr i) = ρ (v ∘ Sum.inl ∘ Sum.inl) i) :=
      (hgraph i).comap (Sum.elim (Sum.inl ∘ Sum.inl) (fun _ => Sum.inr i)) id
    refine (((hgraph₀ j).comap ren id).and (MixedPred.iInter hi)).exists_vf.congr fun v _ => ?_
    have eq (w : Fin n → K) : Sum.elim v w ∘ ren ∘ Sum.inl ∘ Sum.inr = Fin.elim0 :=
      Subsingleton.elim _ _
    change (∃ w : Fin n → K, (v (.inr ()) = c₀ j w (Sum.elim v w ∘ ren ∘ Sum.inl ∘ Sum.inr)) ∧
      (∀ i, w i = ρ (v ∘ Sum.inl) i)) ↔ v (.inr ()) = c j (v ∘ Sum.inl)
    constructor
    · rintro ⟨w, hw, h⟩
      rw [eq, funext h] at hw
      exact hw
    · exact fun h => ⟨ρ (v ∘ Sum.inl), by rw [eq]; exact h, fun _ => rfl⟩
  · intro b x y t h
    exact htest (ρ b) Fin.elim0 x y t h

end

/-! ## Recorded heads -/

section

open GeneralizedEuler.Section2 GeneralizedEuler.Section5 FirstOrder

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {O : ValuationSubring K} {hO : IsOrderConvex O} {L : Language} [L.Structure K]
  [L.Structure (Residue O)] {E : Type*} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO P)}
  {n k : ℕ} {J : Type} [Finite J]

variable (A : RetainedFieldFamily (canonicalStructure (L := L) O hO P) S (n + 1) k)
  (code : SortedAssignment (CanonicalSort O) (MixedVariables (n + 1) A.tags) → J → RV0 O)
  (graph : DefinableRelation (canonicalStructure (L := L) O hO P) S.carrier
    (fun a (r : SortedAssignment (CanonicalSort O) (RVVariables J)) => code a = r .rv))

private theorem recordedVertical_mem (b : Fin n → K) (t : A.tags → RV0 O)
    (x : K) (r : J → RV0 O) :
    (x, b, Sum.elim r t) ∈ (A.withRecordedLabels code graph).verticalCarrier ↔
      (x, b, t) ∈ A.verticalCarrier ∧ code (mixedAssignment (Fin.cons x b) t) = r := by
  exact A.recordedCarrier_mem code (mixedAssignment (Fin.cons x b) (Sum.elim r t))

variable (H : HeadContractionData (A.withRecordedLabels code graph))

private theorem recordedHead_preserves {b : Fin n → K} {t : A.tags → RV0 O} {x y : K}
    (hx : (x, b, t) ∈ A.verticalCarrier) (hxy : (H.preparation b).label x =
      (H.preparation b).label y) :
    (y, b, t) ∈ A.verticalCarrier ∧
      code (mixedAssignment (Fin.cons y b) t) = code (mixedAssignment (Fin.cons x b) t) := by
  let r := code (mixedAssignment (Fin.cons x b) t)
  have h := (recordedVertical_mem A code graph b t x r).2 ⟨hx, rfl⟩
  exact (recordedVertical_mem A code graph b t y r).1
    ((H.constant b x y (Sum.elim r t) hxy).1 h)

/-- The same tag-independent head preparation preserves the original carrier after
forgetting the auxiliary labels used to choose it. -/
@[expose] def forgetRecordedHead : HeadContractionData A where
  length := H.length
  preparation := H.preparation
  mapGraph := H.mapGraph
  historyGraph := vertical_history_graph_definable O hO P S H.preparation H.mapGraph
  constant b x y t h := by
    exact ⟨fun hx => (recordedHead_preserves A code graph H hx h).1,
      fun hy => (recordedHead_preserves A code graph H hy h.symm).1⟩
  finiteOffsets := H.finiteOffsets
  finalLead := H.finalLead

/-- Points of the original carrier with the same history have the same auxiliary label. -/
theorem forgetRecordedHead_preserves {b : Fin n → K} {t : A.tags → RV0 O} {x y : K}
    (hx : (x, b, t) ∈ A.verticalCarrier)
    (hxy : ((forgetRecordedHead A code graph H).preparation b).label x =
      ((forgetRecordedHead A code graph H).preparation b).label y) :
    (y, b, t) ∈ A.verticalCarrier ∧
      code (mixedAssignment (Fin.cons y b) t) = code (mixedAssignment (Fin.cons x b) t) :=
  recordedHead_preserves A code graph H hx hxy

end

/-! ## Pseudo runs and head histories -/

noncomputable section

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {O : ValuationSubring K} [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}}
  [L.Structure K] [L.Structure (Residue O)] {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Fam" => RetainedFieldFamily M₀ S
local notation "Pt" => fun (n : ℕ) (I : Type) => PreparationPoint O (Fin n) I
local notation "Z" => CanonicalSort O

namespace TwoCellFiberRun

theorem toContractionRun {kind : SpecialKind} {before n k d : ℕ} {A : Fam n k}
    {T : Fam 0 d} {f} (h : TwoCellFiberRun kind before A T f) :
    ContractionRun kind A T f := by
  induction h with
  | here first second _ tail => exact .next first (.next second tail)
  | next head _ ih => exact .next head ih

end TwoCellFiberRun

namespace StandardContraction

/-- Package the prescribed two heads together with their composite lift. -/
@[expose] def ofTwoHeads {kind : SpecialKind} {k : ℕ} {A : RetainedFieldFamily M₀ S 2 k}
    {σ : Equiv.Perm (Fin 2)} {B : RetainedFieldFamily M₀ S 1 (k + 1)}
    {D : RetainedFieldFamily M₀ S 0 (k + 2)}
    {f : PreparationPoint O (Fin 2) A.tags → PreparationPoint O (Fin 2) B.tags}
    {g : PreparationPoint O (Fin 1) B.tags → PreparationPoint O (Fin 1) D.tags}
    (hstart : IsRVHeadStart A)
    (hproper : kind = .proper → IsProperInvariant O A.carrier)
    (first : ContractionHead kind (A.permuteVF σ) B f)
    (second : ContractionHead kind B D g) : StandardContraction kind A σ where
  headStart := hstart
  properDomain := hproper
  terminal := D
  lift := consLift f (consLift g id)
  run := .next first (.next second (.done D))
  arity := Nat.card D.tags
  tags := by
    letI := D.finiteTags
    exact (Finite.equivFin D.tags).symm

/-- Transfer a two-head tagged output while retaining its chosen composite. -/
@[expose] def ofTwoPseudoHeads {k : ℕ} {A : RetainedFieldFamily M₀ S 2 k}
    {σ : Equiv.Perm (Fin 2)} (hstart : IsRVHeadStart A)
    (H : TaggedHeadContractionData (A.permuteVF σ))
    (J : TaggedHeadContractionData H.target) :
    StandardContraction .pseudo A σ := by
  letI := J.target.finiteTags
  let out : TaggedStandardHeadOutput A σ :=
    ⟨J.target, .next H (.next J (.done J.target)), Nat.card J.target.tags,
      (Finite.equivFin J.target.tags).symm⟩
  exact { ofTaggedOutput out hstart with
    lift := consLift H.liftPoint (consLift J.liftPoint id)
    run := .next (.pseudo H) (.next (.pseudo J) (.done J.target)) }

/-- Decode the terminal tags to read the preimage of the actual composite of the heads. -/
theorem planeFiber_ofTwoHeads {kind : SpecialKind} {k : ℕ} {A : RetainedFieldFamily M₀ S 2 k}
    {σ : Equiv.Perm (Fin 2)} {B : RetainedFieldFamily M₀ S 1 (k + 1)}
    {D : RetainedFieldFamily M₀ S 0 (k + 2)}
    {f : PreparationPoint O (Fin 2) A.tags → PreparationPoint O (Fin 2) B.tags}
    {g : PreparationPoint O (Fin 1) B.tags → PreparationPoint O (Fin 1) D.tags}
    (hstart : IsRVHeadStart A)
    (hproper : kind = .proper → IsProperInvariant O A.carrier)
    (first : ContractionHead kind (A.permuteVF σ) B f) (second : ContractionHead kind B D g)
    (s : Fin (StandardContraction.ofTwoHeads hstart hproper first second).arity → RV0 O) :
    let C := StandardContraction.ofTwoHeads hstart hproper first second;
    C.planeFiber s = {z | ∃ t, (![z.1, z.2] ∘ σ, t) ∈ (A.permuteVF σ).carrier ∧
      (contractHead g ∘ contractHead f) (![z.1, z.2] ∘ σ, t) = (Fin.elim0, s ∘ C.tags.symm)} := by
  let C := StandardContraction.ofTwoHeads hstart hproper first second
  ext z
  change (∃ t, (![z.1, z.2], t) ∈ A.carrier ∧ C.contract (![z.1, z.2], t) = s) ↔ _
  have hm (t : A.tags → RV0 O) :
      (![z.1, z.2] ∘ σ, t) ∈ (A.permuteVF σ).carrier ↔ (![z.1, z.2], t) ∈ A.carrier := by
    change ((![z.1, z.2] ∘ σ) ∘ σ.symm, t) ∈ A.carrier ↔ _
    rw [show (![z.1, z.2] ∘ σ) ∘ σ.symm = ![z.1, z.2] from
      funext fun i => congrArg (![z.1, z.2]) (σ.apply_symm_apply i)]
  refine exists_congr fun t => and_congr (hm t).symm ?_
  let q := (contractHead g ∘ contractHead f) (![z.1, z.2] ∘ σ, t)
  change q.2 ∘ C.tags = s ↔ q = (Fin.elim0, s ∘ C.tags.symm)
  constructor
  · intro h
    refine Prod.ext (Subsingleton.elim _ _) (funext fun i => ?_)
    exact (congrArg q.2 (C.tags.apply_symm_apply i)).symm.trans (congrFun h (C.tags.symm i))
  · intro h
    funext j
    exact (congrFun (congrArg Prod.snd h) (C.tags j)).trans (congrArg s (C.tags.symm_apply_apply j))

theorem isTwoCell_planeFiber_ofTwoHeadCellFibers {kind : SpecialKind} {k : ℕ}
    {A : RetainedFieldFamily M₀ S 2 k} {B : RetainedFieldFamily M₀ S 1 (k + 1)}
    {D : RetainedFieldFamily M₀ S 0 (k + 2)}
    {f : PreparationPoint O (Fin 2) A.tags → PreparationPoint O (Fin 2) B.tags}
    {g : PreparationPoint O (Fin 1) B.tags → PreparationPoint O (Fin 1) D.tags}
    (hstart : IsRVHeadStart A)
    (hproper : kind = .proper → IsProperInvariant O A.carrier)
    (first : ContractionHead kind (A.permuteVF order12) B f)
    (second : ContractionHead kind B D g)
    (fibers : TwoHeadCellFibers (A := A.permuteVF order12) (B := B) (D := D) f g) :
    let C := StandardContraction.ofTwoHeads hstart hproper first second;
    ∀ s ∈ C.terminalObject.carrier, IsTwoCell (S.adjoinRV (range s)) (C.planeFiber s) := by
  intro C s hs
  let q : Pt 0 D.tags := (Fin.elim0, s ∘ C.tags.symm)
  have hq : q ∈ D.carrier := hs
  obtain ⟨U, t, hU, hfiber⟩ := fibers q hq
  have emb (z : K × K) :
      (Fin.cons z.1 (Fin.cons z.2 q.1), t) = (![z.1, z.2] ∘ order12, t) :=
    Prod.ext (funext fun i => by fin_cases i <;> rfl) rfl
  have hfiber' :
      (A.permuteVF order12).carrier ∩ (contractHead g ∘ contractHead f) ⁻¹' {q} =
        (fun z : K × K => (![z.1, z.2] ∘ order12, t)) '' U :=
    hfiber.trans (congrArg (fun e => e '' U) (funext emb))
  have hplane : C.planeFiber s = U := by
    change (StandardContraction.ofTwoHeads hstart hproper first second).planeFiber s = U
    rw [planeFiber_ofTwoHeads hstart hproper first second s]
    ext z
    constructor
    · rintro ⟨v, hz, eq⟩
      have hit : (![z.1, z.2] ∘ order12, v) ∈
          (A.permuteVF order12).carrier ∩ (contractHead g ∘ contractHead f) ⁻¹' {q} := ⟨hz, eq⟩
      rw [hfiber'] at hit
      obtain ⟨w, hw, he⟩ := hit
      have hwz : w = z := Prod.ext
        (congrArg (fun p : Pt 2 A.tags => p.1 0) he) (congrArg (fun p : Pt 2 A.tags => p.1 1) he)
      exact hwz ▸ hw
    · intro hz
      have hit := mem_image_of_mem (fun w : K × K => (![w.1, w.2] ∘ order12, t)) hz
      rw [← hfiber'] at hit
      exact ⟨t, hit.1, hit.2⟩
  have hbase : (M₀).termGenerated (centerAssignment O hO.out P S q.1) = S := by
    rw [show centerAssignment O hO.out P S q.1 = namedTuple S (fieldTupleAssignment q.1) by
      funext s
      cases s <;> rfl]
    exact generated_base_emptyField S (fieldTupleAssignment q.1)
  have hrange : range q.2 = range s := by
    ext v
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨C.tags.symm i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨C.tags i, congrArg s (C.tags.symm_apply_apply i)⟩
  rw [hbase, hrange] at hU
  exact hplane.symm ▸ hU

end StandardContraction

private theorem exists_head (head : HeadPreparationHypotheses (L := L) O hO.out P S)
    {n k : ℕ} (A : Fam (n + 1) k) : Nonempty (HeadContractionData A) :=
  head_contraction_data_exists hO.out P S head.minusOne head.minusOne_realizes
    head.fieldTerms head.fieldTerms_realize A (head.saturated n A.tags A.finiteTags) (head.immediate n)

/-- Use unary preparations before and after the distinguished two-head construction. -/
theorem exists_pseudoTwoCellFiberRun
    (head : HeadPreparationHypotheses (L := L) O hO.out P S) {n k : ℕ}
    (pair : ∀ {j : ℕ} (X : Fam (n + 2) j),
      ∃ (H : TaggedHeadContractionData X) (J : TaggedHeadContractionData H.target),
        TwoHeadCellFibers (A := X) (B := H.target) (D := J.target) H.liftPoint J.liftPoint)
    (before : ℕ) (A : Fam (n + 2 + before) k) (hstart : IsRVHeadStart A)
    (σ : Equiv.Perm (Fin (n + 2 + before))) :
    ∃ C : StandardContraction .pseudo A σ,
      TwoCellFiberRun .pseudo before (A.permuteVF σ) C.terminal C.lift := by
  have build (j : ℕ) {k' : ℕ} (X : Fam (n + 2 + j) k') :
      ∃ (d : ℕ) (T : Fam 0 d) (f : Pt (n + 2 + j) X.tags → Pt (n + 2 + j) T.tags),
        TwoCellFiberRun .pseudo j X T f := by
    induction j generalizing k' with
    | zero =>
      obtain ⟨H, J, fibers⟩ := pair X
      obtain ⟨T, tail⟩ := HeadContractionRun.exists_run (fun _ _ => exists_head head) J.target
      obtain ⟨f, run⟩ := (pseudoRun_iff J.target T).2 tail.toTagged
      exact ⟨_, T, _, .here (.pseudo H) (.pseudo J) fibers run⟩
    | succ j ih =>
      obtain ⟨H⟩ := exists_head head X
      obtain ⟨d, T, f, run⟩ := ih H.toTagged.target
      exact ⟨d, T, _, .next (.pseudo H.toTagged) run⟩
  obtain ⟨d, T, f, h⟩ := build before (A.permuteVF σ)
  have hrun := h.toContractionRun
  obtain rfl : k + (n + 2 + before) = d := hrun.selected_count
  letI := T.finiteTags
  let out : TaggedStandardHeadOutput A σ :=
    ⟨T, (pseudoRun_iff _ _).1 ⟨f, hrun⟩, Nat.card T.tags, (Finite.equivFin T.tags).symm⟩
  let C : StandardContraction .pseudo A σ :=
    { ofTaggedOutput out hstart with lift := f, run := hrun }
  exact ⟨C, h⟩

/-- The recorded family presents the original points at a specified history. -/
theorem recordedFamily_mem_headHistory {n k : ℕ} {A : Fam (n + 1) k} (H : HeadContractionData A)
    (x : K) (b : Fin n → K) (q : H.target.tags → RV0 O) :
    (x, b, q) ∈ H.recordedFamily.verticalCarrier ↔
      (x, b, q ∘ Sum.inr) ∈ A.verticalCarrier ∧
        (H.preparation b).label x = decodeHistory O H.length (q ∘ Sum.inl) := by
  let fields : Fin (n + 1) → K := Fin.cons x b
  have h := A.recordedCarrier_mem H.historyCode (mixedAssignment fields q)
  change (x, b, q) ∈ H.recordedFamily.verticalCarrier ↔
    (x, b, q ∘ Sum.inr) ∈ A.verticalCarrier ∧ _ at h
  refine h.trans (and_congr_right fun _ => ?_)
  change encodeHistory O H.length ((H.preparation (fields ∘ Fin.succ)).label
    (fields 0)) = q ∘ Sum.inl ↔ _
  rw [show fields ∘ Fin.succ = b from Fin.cons_comp_succ x b,
    show fields 0 = x from Fin.cons_zero (α := fun _ => K) x b]
  exact ⟨fun e => by rw [← e, decode_encode_history], fun e => by rw [e, encode_decode_history]⟩

/-- The original head leading term descends to a definable label on histories
that determine it. -/
theorem exists_headOriginalLead {n k : ℕ} {A : Fam (n + 1) k} (H : HeadContractionData A)
    (hstable : ∀ b t x y, (x, b, t) ∈ A.verticalCarrier →
      (H.preparation b).label x = (H.preparation b).label y → rv O x = rv O y) :
    ∃ lead : SortedAssignment Z (MixedVariables n H.target.tags) → Fin 1 → RV0 O,
      DefinableRelation M₀ S.carrier
        (fun (a : SortedAssignment Z (MixedVariables n H.target.tags))
          (r : SortedAssignment Z (RVVariables (Fin 1))) => lead a = r .rv) ∧
      ∀ x b q, (x, b, q) ∈ H.recordedFamily.verticalCarrier →
        lead (mixedAssignment b q) 0 = rv O x := by
  let U := MixedVariables n H.target.tags
  let R := RVVariables (Fin 1)
  let W := SumVariables U R
  let V := MixedVariables 1 Empty
  let relation (a : SortedAssignment Z U) (r : SortedAssignment Z R) : Prop :=
    ∃ x, (x, a .vf, a .rv) ∈ H.recordedFamily.verticalCarrier ∧ r .rv 0 = rv O x
  have defRelation : DefinableRelation M₀ S.carrier relation := by
    let ren : (s : TCsort) → VerticalVariables n H.recordedFamily.tags s → SumVariables W V s
      | .vf => Sum.elim (fun _ => .inr 0) (Sum.inl ∘ Sum.inl)
      | .rv => Sum.inl ∘ Sum.inl
    let T := SumVariables W V
    have leading := SortedDefinableOver.coordinate_eq_term
      (M := M₀) (A := S.carrier) (Var := T) .rv (.inl (.inr 0))
      (rvOfVF (.var (.inr (.inr 0))))
    unfold DefinableRelation
    convert definable_project_mixed ((H.recordedFamily.verticalCarrier_definable.pullback_relabel ren).inter
      leading) using 1
    ext z
    change (∃ x, (x, z .vf ∘ Sum.inl, z .rv ∘ Sum.inl) ∈ H.recordedFamily.verticalCarrier ∧
      z .rv (.inr 0) = rv O x) ↔ ∃ w : SortedAssignment Z V,
        (w .vf 0, z .vf ∘ Sum.inl, z .rv ∘ Sum.inl) ∈ H.recordedFamily.verticalCarrier ∧
          z .rv (.inr 0) = rv O (w .vf 0)
    exact ⟨fun ⟨x, hx⟩ => ⟨fieldTupleAssignment (fun _ => x), hx⟩,
      fun ⟨w, hw⟩ => ⟨w .vf 0, hw⟩⟩
  have unique (a : SortedAssignment Z U) (r s : SortedAssignment Z R)
      (hr : relation a r) (hs : relation a s) : r = s := by
    obtain ⟨x, hx, ex⟩ := hr
    obtain ⟨y, hy, ey⟩ := hs
    obtain ⟨hx, lx⟩ := (recordedFamily_mem_headHistory H x (a .vf) (a .rv)).1 hx
    have ly := ((recordedFamily_mem_headHistory H y (a .vf) (a .rv)).1 hy).2
    have e := ex.trans ((hstable _ _ _ _ hx (lx.trans ly.symm)).trans ey.symm)
    rw [← rvAssignment_eta r, ← rvAssignment_eta s]
    exact congrArg rvAssignment (funext fun j => (Fin.eq_zero j).symm ▸ e)
  obtain ⟨lead, ev, graph⟩ := definable_total_rv_label O hO.out P S relation defRelation unique
  exact ⟨lead, graph, fun x b q h => congrFun
    (ev (mixedAssignment b q) (rvAssignment fun _ => rv O x) ⟨x, h, rfl⟩) 0⟩

end

/-! ## Positioning consecutive heads -/

noncomputable section

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {O : ValuationSubring K} [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}}
  [L.Structure K] [L.Structure (Residue O)] {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Fam" => RetainedFieldFamily M₀ S
local notation "Z" => CanonicalSort O
local notation "U" => MixedVariables 1 Empty

variable {n k : ℕ}

/-- Charts at bases obtained by naming a finite tuple of field and RV parameters. -/
abbrev ChartsAtMixedBases (S : SortedSubstructure M₀) (n : ℕ) :=
  ∀ (I : Type), Finite I → ∀ p : SortedAssignment Z (VerticalPairVariables n I),
    PositioningChartHypotheses ((M₀).termGenerated (namedTuple S p))

theorem definable_of_iff {V : TCsort → Type} {D G : Set (SortedAssignment Z V)}
    {B : ∀ s : TCsort, Set (Z s)} (hd : SortedDefinableOver M₀ B D)
    (h : ∀ a, a ∈ D ↔ a ∈ G) : SortedDefinableOver M₀ B G := by
  obtain ⟨φ, hφ⟩ := hd
  exact ⟨φ, fun a => (h a).symm.trans (hφ a)⟩

private theorem positionLabel_rv {j : ℕ} (A : Fam (j + 1) k) :
    DefinableRelation M₀ S.carrier
      (fun (a : SortedAssignment Z (MixedVariables (j + 1) A.tags))
        (r : SortedAssignment Z (RVVariables (Fin 1))) => (fun _ : Fin 1 => rv O (a .vf 0)) = r .rv) := by
  unfold DefinableRelation
  have hd := SortedDefinableOver.coordinate_eq_term (M := M₀) (A := S.carrier)
    (Var := SumVariables (MixedVariables (j + 1) A.tags) (RVVariables (Fin 1)))
    .rv (.inr 0) (rvOfVF (.var (.inr (.inl 0))))
  apply definable_of_iff hd
  intro a
  simp only [Set.mem_ofPred_eq, eval_rvOfVF]
  exact ⟨fun e => funext fun i => (Fin.eq_zero i).symm ▸ e.symm,
    fun e => (congrFun e 0).symm⟩

private theorem positionLabel_join {V : TCsort → Type} {I J : Type}
    {f : SortedAssignment Z V → I → RV0 O} {g : SortedAssignment Z V → J → RV0 O}
    (df : DefinableRelation M₀ S.carrier (fun a (r : SortedAssignment Z (RVVariables I)) => f a = r .rv))
    (dg : DefinableRelation M₀ S.carrier (fun a (r : SortedAssignment Z (RVVariables J)) => g a = r .rv)) :
    DefinableRelation M₀ S.carrier
      (fun a (r : SortedAssignment Z (RVVariables (I ⊕ J))) => Sum.elim (f a) (g a) = r .rv) := by
  let ι : ∀ s, RVVariables I s → RVVariables (I ⊕ J) s
    | .vf => PEmpty.elim
    | .rv => Sum.inl
  let κ : ∀ s, RVVariables J s → RVVariables (I ⊕ J) s
    | .vf => PEmpty.elim
    | .rv => Sum.inr
  unfold DefinableRelation at df dg ⊢
  apply definable_of_iff ((df.pullback_relabel (fun s => Sum.map id (ι s))).inter
    (dg.pullback_relabel (fun s => Sum.map id (κ s))))
  intro a
  change (f (fun s => a s ∘ Sum.inl) = a .rv ∘ Sum.inr ∘ Sum.inl ∧
    g (fun s => a s ∘ Sum.inl) = a .rv ∘ Sum.inr ∘ Sum.inr) ↔
    Sum.elim (f (fun s => a s ∘ Sum.inl)) (g (fun s => a s ∘ Sum.inl)) = a .rv ∘ Sum.inr
  exact ⟨fun ⟨hf,hg⟩ => funext fun i => Sum.casesOn i (congrFun hf) (congrFun hg),
    fun h => ⟨congrArg (· ∘ Sum.inl) h, congrArg (· ∘ Sum.inr) h⟩⟩

private theorem positionLabel_pullback {I J : Type} (d : S.carrier .vf)
    (label : SortedAssignment Z (SumVariables (VerticalPairVariables n I) U) → J → RV0 O)
    (hd : DefinableRelation M₀ S.carrier (fun a (r : SortedAssignment Z (RVVariables J)) => label a = r .rv)) :
    DefinableRelation M₀ S.carrier
      (fun (a : SortedAssignment Z (MixedVariables (n + 1) I)) (r : SortedAssignment Z (RVVariables J)) =>
        label (appendAssignments (fun s => match s with
          | .vf => Sum.elim (fun _ => d.val) (a .vf ∘ Fin.succ)
          | .rv => a .rv) (fieldTupleAssignment (fun _ => a .vf 0))) = r .rv) := by
  unfold DefinableRelation at hd ⊢
  obtain ⟨φ, hφ⟩ := hd
  let W := SumVariables (MixedVariables (n + 1) I) (RVVariables J)
  let r : (s : TCsort) → SumVariables (SumVariables (VerticalPairVariables n I) U) (RVVariables J) s →
      WithBase S.carrier W s
    | .vf => Sum.elim (Sum.elim (Sum.elim (fun _ => .inl d) (fun i => .inr (.inl i.succ)))
        (fun _ => .inr (.inl 0))) PEmpty.elim
    | .rv => Sum.elim (Sum.elim (fun i => .inr (.inl i)) Empty.elim) (fun i => .inr (.inr i))
  refine ⟨φ.relabel (fun s => Sum.elim Sum.inl (r s)), fun a => ?_⟩
  let u : SortedAssignment Z (MixedVariables (n + 1) I) := fun s => a s ∘ Sum.inl
  let v : SortedAssignment Z (RVVariables J) := fun s => a s ∘ Sum.inr
  let p : SortedAssignment Z (VerticalPairVariables n I) := fun s => match s with
    | .vf => Sum.elim (fun _ => d.val) (u .vf ∘ Fin.succ)
    | .rv => u .rv
  let w := appendAssignments (appendAssignments p (fieldTupleAssignment (n := 1) (fun _ => u .vf 0))) v
  rw [SortedFormula.realize_relabel]
  have he : (fun s => Sum.elim Subtype.val (a s) ∘ Sum.elim Sum.inl (r s)) =
      fun s => Sum.elim Subtype.val (w s) := by
    funext s i
    cases s
    · rcases i with i | (((i | i) | i) | i) <;> first | rfl | exact i.elim
    · rcases i with i | ((i | i) | i) <;> first | rfl | exact i.elim
  rw [he]
  exact hφ w

/-- The second head's history determines the original leading term of both coordinates
and the affine leaf of the first head's positioning function. -/
theorem exists_positionedHeads
    (head : HeadPreparationHypotheses O hO.out P S) (chart : ChartsAtMixedBases S n)
    (basePoint : S.carrier .vf)
    {eps : K} (he : eps ≠ 0) (small : O.valuation eps < 1) (A : Fam (n + 2) k) :
    ∃ (H : HeadContractionData A) (J : HeadContractionData H.target),
      ∀ (b : Fin n → K) (q : J.target.tags → RV0 O) (x₀ : K),
        (x₀, b, q ∘ Sum.inr) ∈ H.target.verticalCarrier →
        let D := (J.preparation b).label ⁻¹' {(J.preparation b).label x₀}
        let f (x : K) := H.recordedCenter (Fin.cons x b) (q ∘ Sum.inr)
        let t := q (.inr (.inl (lastIndex H.length)))
        (∃ u v, positionedCell O D f t ⊆ (rv O ⁻¹' {u}) ×ˢ (rv O ⁻¹' {v})) ∧
        ((∃ a, D = {a}) ∨ ∃ c r, r ≠ 0 ∧ D = openDisc O c r ∧
          ((∀ a ∈ D, ∀ b ∈ D, f a = f b) ∨ ∃ d s u, s ≠ 0 ∧
            f '' D = openDisc O d s ∧ RVAffineOn O D f u)) := by
  classical
  let initial (a : SortedAssignment Z (MixedVariables (n + 2) A.tags)) (i : Fin 1) :=
    rv O (a .vf 0)
  have initialGraph : DefinableRelation M₀ S.carrier
      (fun a (r : SortedAssignment Z (RVVariables (Fin 1))) => initial a = r .rv) :=
    positionLabel_rv A
  let A' := A.withRecordedLabels initial initialGraph
  obtain ⟨H'⟩ := head_contraction_data_exists hO.out P S head.minusOne head.minusOne_realizes
    head.fieldTerms head.fieldTerms_realize A' (head.saturated _ A'.tags A'.finiteTags)
    (head.immediate _)
  let H := forgetRecordedHead A initial initialGraph H'
  have hold {x y : K} {b : Fin (n + 1) → K} {a : A.tags → RV0 O}
      (hx : (x,b,a) ∈ A.verticalCarrier)
      (hxy : (H.preparation b).label x = (H.preparation b).label y) : rv O x = rv O y :=
    (congrFun (forgetRecordedHead_preserves A initial initialGraph H' hx hxy).2 0).symm
  obtain ⟨oldLead, oldGraph, oldEval⟩ := exists_headOriginalLead H (fun _ _ _ _ => hold)
  let V := VerticalPairVariables n H.target.tags
  let dom (a : SortedAssignment Z (SumVariables V U)) : Prop :=
    (Fin.cons (a .vf (.inr 0)) (a .vf ∘ Sum.inl ∘ Sum.inr), a .rv ∘ Sum.inl) ∈ H.target.carrier
  let graph (a : SortedAssignment Z (SumVariables (SumVariables V U) U)) : Prop :=
    dom (fun s => a s ∘ Sum.inl) ∧
    H.recordedCenter (Fin.cons (a .vf (.inl (.inr 0))) (a .vf ∘ Sum.inl ∘ Sum.inl ∘ Sum.inr))
      (a .rv ∘ Sum.inl ∘ Sum.inl) = a .vf (.inr 0)
  let rename (s : TCsort) : MixedVariables (n + 1) H.target.tags s → SumVariables V U s :=
    match s with
    | .vf => Fin.cases (.inr 0) (Sum.inl ∘ Sum.inr)
    | .rv => Sum.inl
  have hd : SortedDefinableOver M₀ S.carrier {a | dom a} := by
    apply definable_of_iff (H.target.definable.pullback_relabel rename)
    intro a
    have h : a .vf ∘ rename .vf = Fin.cons (a .vf (.inr 0))
        (a .vf ∘ Sum.inl ∘ Sum.inr) := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    simpa only [mixedTuple, h, Set.mem_ofPred_eq, dom, rename]
  have hg : SortedDefinableOver M₀ S.carrier {a | graph a} := by
    have hC := H.recordedCenter_graph O hO.out P S head.fieldTerms head.minusOne
      head.minusOne_realizes head.fieldTerms_realize
    unfold DefinableRelation at hC
    apply definable_of_iff (hC.pullback_relabel (fun s => Sum.map (rename s) id))
    intro a
    have h : a .vf ∘ Sum.inl ∘ rename .vf = Fin.cons (a .vf (.inl (.inr 0)))
        (a .vf ∘ Sum.inl ∘ Sum.inl ∘ Sum.inr) := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    change ((a .vf ∘ Sum.inl ∘ rename .vf, a .rv ∘ Sum.inl ∘ Sum.inl) ∈ H.target.carrier ∧
      H.recordedCenter (a .vf ∘ Sum.inl ∘ rename .vf) (a .rv ∘ Sum.inl ∘ Sum.inl) =
        a .vf (.inr 0)) ↔ graph a
    rw [h]
    rfl
  let position (p : SortedAssignment Z V) (x : K) :=
    H.recordedCenter (Fin.cons x (p .vf ∘ Sum.inr)) (p .rv)
  have ge (p : SortedAssignment Z V) (x y : fieldAssignment 1 Z)
      (hx : appendAssignments p x ∈ {a | dom a}) :
      appendAssignments (appendAssignments p x) y ∈ {a | graph a} ↔ position p (x .vf 0) = y .vf 0 :=
    and_iff_right hx
  obtain ⟨l, label, labelGraph, leaf⟩ :=
    existsPositioningLeafLabel head (chart H.target.tags H.target.finiteTags)
      (head.saturated n H.target.tags H.target.finiteTags) he small _ _ hd hg position ge
  let chooseParam (b : Fin n → K) (r : H.target.tags → RV0 O) : SortedAssignment Z V
    | .vf => Sum.elim (fun _ => basePoint.val) b
    | .rv => r
  let baseCode (a : SortedAssignment Z (MixedVariables (n + 1) H.target.tags)) :=
    label (appendAssignments (chooseParam (a .vf ∘ Fin.succ) (a .rv))
      (fieldTupleAssignment (fun _ => a .vf 0)))
  have baseGraph : DefinableRelation M₀ S.carrier
      (fun a (r : SortedAssignment Z (RVVariables (Fin l))) => baseCode a = r .rv) :=
    positionLabel_pullback basePoint label labelGraph
  let secondCode (a : SortedAssignment Z (MixedVariables (n + 1) H.target.tags)) :
      (Fin 1 ⊕ (Fin 1 ⊕ Fin l)) → RV0 O :=
    Sum.elim (fun _ => rv O (a .vf 0)) (Sum.elim (oldLead a) (baseCode a))
  have secondGraph : DefinableRelation M₀ S.carrier
      (fun a (r : SortedAssignment Z (RVVariables (Fin 1 ⊕ (Fin 1 ⊕ Fin l)))) =>
        secondCode a = r .rv) :=
    positionLabel_join (positionLabel_rv H.target) (positionLabel_join oldGraph baseGraph)
  let B' := H.target.withRecordedLabels secondCode secondGraph
  obtain ⟨J'⟩ := head_contraction_data_exists hO.out P S head.minusOne head.minusOne_realizes
    head.fieldTerms head.fieldTerms_realize B' (head.saturated _ B'.tags B'.finiteTags)
    (head.immediate _)
  let J := forgetRecordedHead H.target secondCode secondGraph J'
  refine ⟨H,J,?_⟩
  intro b q x₀ hx₀ D f t
  let r := q ∘ Sum.inr
  let a (x : K) := mixedAssignment (Fin.cons x b) r
  have keep (x : K) (hx : x ∈ D) :
      (x,b,r) ∈ H.target.verticalCarrier ∧ secondCode (a x) = secondCode (a x₀) :=
    forgetRecordedHead_preserves H.target secondCode secondGraph J' hx₀ hx.symm
  have pp (z : K × K) (hz : z ∈ positionedCell O D f t) :
      (z.2, Fin.cons z.1 b, r) ∈ H.recordedFamily.verticalCarrier :=
    (H.recordedFamily_position _ _ _).2 ⟨(keep _ hz.1).1,hz.2⟩
  refine ⟨⟨rv O x₀, oldLead (a x₀) 0, fun z hz => ?_⟩, ?_⟩
  · have eq := (keep _ hz.1).2
    exact ⟨congrFun eq (.inl 0), (oldEval _ _ _ (pp z hz)).symm.trans
      (congrFun eq (.inr (.inl 0)))⟩
  · let p := chooseParam b r
    have hx : appendAssignments p (fieldTupleAssignment (fun _ => x₀)) ∈ {a | dom a} := hx₀
    obtain hleaf := leaf p x₀ hx
    apply restrict_affine_leaf O (P := J.preparation b) (x := x₀) (f := f) hleaf
    intro x hx
    exact ⟨(keep _ hx).1, funext fun i => congrFun (keep _ hx).2 (.inr (.inr i))⟩

end

/-! ## Exact fibers and their positioning -/

noncomputable section

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {O : ValuationSubring K} [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}}
  [L.Structure K] [L.Structure (Residue O)] {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Fam" => RetainedFieldFamily M₀ S
local notation "Z" => CanonicalSort O
local notation "Pt" => fun (n : ℕ) (I : Type) => PreparationPoint O (Fin n) I
local notation "U" => MixedVariables 1 Empty

variable {n k : ℕ}

private theorem contractHead_eq_iff {j l : ℕ} {B : Fam (j + 1) l}
    (H : HeadContractionData B) (x : K) (b : Fin j → K) (t : B.tags → RV0 O)
    (q : Pt j H.target.tags) :
    contractHead H.toTagged.liftPoint (Fin.cons x b,t) = q ↔
      b = q.1 ∧ t = q.2 ∘ Sum.inr ∧
        (H.preparation b).label x = decodeHistory O H.length (q.2 ∘ Sum.inl) := by
  have fold : contractHead H.toTagged.liftPoint (Fin.cons x b,t) =
      (b, Sum.elim (encodeHistory O H.length ((H.preparation b).label x)) t) := by
    simp only [contractHead, TaggedHeadContractionData.liftPoint, Fin.cons_comp_succ, Fin.cons_zero]
    rfl
  rw [fold]
  constructor
  · intro e
    have ht := congrArg Prod.snd e
    have hl := congrArg (fun r => decodeHistory O H.length (r ∘ Sum.inl)) ht
    rw [show Sum.elim (encodeHistory O H.length ((H.preparation b).label x)) t ∘ Sum.inl =
      encodeHistory O H.length ((H.preparation b).label x) from rfl, decode_encode_history] at hl
    exact ⟨congrArg Prod.fst e, congrArg (· ∘ Sum.inr) ht, hl⟩
  · rintro ⟨e, et, el⟩
    refine Prod.ext e (funext fun i => ?_)
    rcases i with i | i
    · change encodeHistory O H.length ((H.preparation b).label x) i = q.2 (.inl i)
      rw [el, encode_decode_history]
      rfl
    · exact congrFun et i

private theorem mixedFiberBase_le {I : Type} (b : Fin n → K) (q : I → RV0 O) :
    ∀ s, ((M₀).termGenerated (namedTuple S (mixedAssignment b q))).carrier s ⊆
      ((M₀).termGenerated (centerAssignment O hO.out P S b) |>.adjoinRV (range q)).carrier s := by
  let T := (M₀).termGenerated (centerAssignment O hO.out P S b)
  let W := T.adjoinRV (range q)
  apply termGenerated_carrier_subset_of_generators W _
  intro s i
  rcases i with i | i
  · apply T.subset_adjoinRV _ s
    cases s <;> exact ((M₀).termGeneratedAssignment
      (centerAssignment O hO.out P S b) _ (.inl i)).property
  cases s
  · exact T.subset_adjoinRV _ .vf ((M₀).termGeneratedAssignment
      (centerAssignment O hO.out P S b) .vf (.inr i)).property
  · exact T.subset_adjoinRV_rv _ (mem_range_self i)

/-- The positioning charts for each pair can be chosen uniformly over the
complementary field coordinates. -/
theorem exists_twoCellHeads
    (head : HeadPreparationHypotheses O hO.out P S) (chart : ChartsAtMixedBases S n)
    (basePoint : S.carrier .vf) {eps : K} (he : eps ≠ 0) (small : O.valuation eps < 1)
    (A : Fam (n + 2) k) :
    ∃ (H : TaggedHeadContractionData A) (J : TaggedHeadContractionData H.target),
      TwoHeadCellFibers (A := A) (B := H.target) (D := J.target) H.liftPoint J.liftPoint := by
  obtain ⟨H, J, geom⟩ := exists_positionedHeads head chart basePoint he small A
  refine ⟨H.toTagged, J.toTagged, ?_⟩
  intro q hq
  change q ∈ J.target.carrier at hq
  change Pt n J.target.tags at q
  obtain ⟨x₀, hx₀, hl₀⟩ := hq
  let r : H.target.tags → RV0 O := q.2 ∘ Sum.inr
  let old := r ∘ Sum.inr
  let T := J.preparation q.1
  let D := T.label ⁻¹' {T.label x₀}
  let f (x : K) := H.recordedCenter (Fin.cons x q.1) r
  let t := r (.inl (lastIndex H.length))
  let cell := positionedCell O D f t
  let B := ((M₀).termGenerated (centerAssignment O hO.out P S q.1)).adjoinRV (range q.2)
  have domain (x : K) : (x,q.1,q.2) ∈ J.recordedFamily.verticalCarrier ↔ x ∈ D := by
    have hist := recordedFamily_mem_headHistory J x q.1 q.2
    exact ⟨fun hx => (hist.1 hx).2.trans hl₀.symm, fun hx =>
      hist.2 ⟨(J.constant _ _ _ _ hx).2 hx₀, (show T.label x = T.label x₀ from hx).trans hl₀⟩⟩
  have positioned (z : K × K) :
      z ∈ cell ↔ (z.1,q.1,q.2) ∈ J.recordedFamily.verticalCarrier ∧
        (z.2,Fin.cons z.1 q.1,r) ∈ H.recordedFamily.verticalCarrier := by
    have position := H.recordedFamily_position (Fin.cons z.1 q.1) r z.2
    exact ⟨fun hz => ⟨(domain _).2 hz.1, position.2 ⟨(J.constant _ _ _ _ hz.1).2 hx₀,hz.2⟩⟩,
      fun hz => ⟨(domain _).1 hz.1, (position.1 hz.2).2⟩⟩
  let V := MixedVariables n J.target.tags
  let W := SumVariables V (MixedVariables 2 Empty)
  let first (s : TCsort) : MixedVariables (n + 2) H.recordedFamily.tags s → W s :=
    match s with
    | .vf => Fin.cases (.inr 1) (Fin.cases (.inr 0) Sum.inl)
    | .rv => Sum.inl ∘ Sum.inr
  let second (s : TCsort) : MixedVariables (n + 1) J.recordedFamily.tags s → W s :=
    match s with
    | .vf => Fin.cases (.inr 0) Sum.inl
    | .rv => Sum.inl
  let hC := (J.recordedFamily.definable.pullback_relabel second).inter
    (H.recordedFamily.definable.pullback_relabel first)
  let p := mixedAssignment q.1 q.2
  have inc := mixedFiberBase_le (S := S) q.1 q.2
  have setDef : SortedDefinableOver M₀ B.carrier
      {a : fieldAssignment 2 Z | (a .vf 0,a .vf 1) ∈ cell} := by
    apply definable_of_iff ((definable_scheme_at_fiber p _ hC).mono inc)
    intro a
    have fs : appendAssignments p a .vf ∘ first .vf = Fin.cons (a .vf 1) (Fin.cons (a .vf 0) q.1) :=
      funext fun i => Fin.cases rfl (fun j => Fin.cases rfl (fun _ => rfl) j) i
    have ss : appendAssignments p a .vf ∘ second .vf = Fin.cons (a .vf 0) q.1 :=
      funext fun i => Fin.cases rfl (fun _ => rfl) i
    have hp := (positioned (a .vf 0,a .vf 1)).symm
    change ((appendAssignments p a .vf ∘ second .vf,q.2) ∈ J.recordedFamily.carrier ∧
      (appendAssignments p a .vf ∘ first .vf,r) ∈ H.recordedFamily.carrier) ↔ _
    rw [fs,ss]
    exact hp
  have graphDef : DefinableRelation M₀ B.carrier (fun (a c : fieldAssignment 1 Z) =>
      a .vf 0 ∈ D ∧ f (a .vf 0) = c .vf 0) := by
    let G := SumVariables V (SumVariables U U)
    let center (s : TCsort) : SumVariables (MixedVariables (n + 1) H.target.tags) U s → G s :=
      match s with
      | .vf => Sum.elim (Fin.cases (.inr (.inl 0)) Sum.inl) (Sum.inr ∘ Sum.inr)
      | .rv => Sum.elim (Sum.inl ∘ Sum.inr) Empty.elim
    let src (s : TCsort) : MixedVariables (n + 1) J.recordedFamily.tags s → G s :=
      match s with
      | .vf => Fin.cases (.inr (.inl 0)) Sum.inl
      | .rv => Sum.inl
    have gc := H.recordedCenter_graph O hO.out P S head.fieldTerms head.minusOne
      head.minusOne_realizes head.fieldTerms_realize
    unfold DefinableRelation at gc ⊢
    apply definable_of_iff ((definable_scheme_at_fiber p _
      ((J.recordedFamily.definable.pullback_relabel src).inter (gc.pullback_relabel center))).mono inc)
    intro a
    let x := a .vf (.inl 0)
    have h₁ : appendAssignments p a .vf ∘ src .vf = Fin.cons x q.1 :=
      funext fun i => Fin.cases rfl (fun _ => rfl) i
    have h₂ : appendAssignments p a .vf ∘ center .vf ∘ Sum.inl = Fin.cons x q.1 :=
      funext fun i => Fin.cases rfl (fun _ => rfl) i
    change ((appendAssignments p a .vf ∘ src .vf,q.2) ∈ J.recordedFamily.carrier ∧
      (appendAssignments p a .vf ∘ center .vf ∘ Sum.inl,r) ∈ H.target.carrier ∧
      H.recordedCenter (appendAssignments p a .vf ∘ center .vf ∘ Sum.inl) r = a .vf (.inr 0)) ↔ _
    rw [h₁,h₂]
    change ((x,q.1,q.2) ∈ J.recordedFamily.verticalCarrier ∧
      (x,q.1,r) ∈ H.target.verticalCarrier ∧ f x = a .vf (.inr 0)) ↔
      x ∈ D ∧ f x = a .vf (.inr 0)
    rw [domain]
    exact and_congr_right (fun hx => and_iff_right ((J.constant _ _ _ _ hx).2 hx₀))
  obtain ⟨poly,shape⟩ := geom q.1 q.2 x₀ hx₀
  refine ⟨Prod.swap '' cell,old,positionedCell_swap_isTwoCell B poly shape setDef graphDef,?_⟩
  have equivalence (y x : K) (b : Fin n → K) (o : A.tags → RV0 O) :
      ((Fin.cons y (Fin.cons x b),o) ∈ A.carrier ∧
        (contractHead J.toTagged.liftPoint ∘ contractHead H.toTagged.liftPoint)
          (Fin.cons y (Fin.cons x b),o) = q) ↔
        b = q.1 ∧ o = old ∧ (x,y) ∈ cell := by
    let r' : H.target.tags → RV0 O :=
      (contractHead H.toTagged.liftPoint (Fin.cons y (Fin.cons x b),o)).2
    have h₀ : contractHead H.toTagged.liftPoint (Fin.cons y (Fin.cons x b),o) = (Fin.cons x b,r') :=
      Prod.ext (Fin.cons_comp_succ y (Fin.cons x b)) rfl
    have h₁ : (contractHead J.toTagged.liftPoint ∘ contractHead H.toTagged.liftPoint)
        (Fin.cons y (Fin.cons x b),o) = contractHead J.toTagged.liftPoint (Fin.cons x b,r') :=
      congrArg (contractHead J.toTagged.liftPoint) h₀
    have h₂ := contractHead_eq_iff J x b r' q
    refine (and_congr_right (fun _ =>
      ⟨fun h => h₂.1 (h₁.symm.trans h), fun h => h₁.trans (h₂.2 h)⟩)).trans ?_
    constructor
    · rintro ⟨ha,rfl,er,el⟩
      have e₁ : contractHead H.toTagged.liftPoint (Fin.cons y (Fin.cons x q.1),o) =
          (Fin.cons x q.1,r) := h₀.trans (Prod.ext rfl er)
      obtain ⟨_,eo,ey⟩ := (contractHead_eq_iff H _ _ _ _).1 e₁
      change o = old at eo
      have ha' : (Fin.cons y (Fin.cons x q.1),old) ∈ A.carrier := eo ▸ ha
      exact ⟨rfl,eo,(positioned (x,y)).2 ⟨(recordedFamily_mem_headHistory J _ _ _).2
        ⟨(J.constant _ _ _ _ (el.trans hl₀.symm)).2 hx₀,el⟩,
        (recordedFamily_mem_headHistory H _ _ _).2 ⟨ha',ey⟩⟩⟩
    · rintro ⟨rfl,rfl,hxy⟩
      obtain ⟨hx,hy⟩ := (positioned (x,y)).1 hxy
      obtain ⟨ha,ey⟩ := (recordedFamily_mem_headHistory H _ _ _).1 hy
      have e₁ := (contractHead_eq_iff H y (Fin.cons x q.1) old (Fin.cons x q.1,r)).2 ⟨rfl,rfl,ey⟩
      exact ⟨ha,rfl,congrArg Prod.snd (h₀.symm.trans e₁),
        ((recordedFamily_mem_headHistory J _ _ _).1 hx).2⟩
  ext a
  let y := a.1 0
  let x := a.1 (Fin.succ 0)
  let b := a.1 ∘ Fin.succ ∘ Fin.succ
  have ea : (Fin.cons y (Fin.cons x b),a.2) = a := by
    refine Prod.ext (funext fun i => ?_) rfl
    exact Fin.cases rfl (fun j => Fin.cases rfl (fun _ => rfl) j) i
  constructor
  · intro ha
    obtain ⟨eb,eo,hxy⟩ := (equivalence y x b a.2).1 (ea ▸ ha)
    refine ⟨(y,x),⟨(x,y),hxy,rfl⟩,?_⟩
    change (Fin.cons y (Fin.cons x q.1),old) = a
    rw [eb,eo] at ea
    exact ea
  · rintro ⟨z,⟨w,hw,rfl⟩,rfl⟩
    exact (equivalence w.2 w.1 q.1 old).2 ⟨rfl,rfl,hw⟩

end

end IntegrationTCVF.Section5
