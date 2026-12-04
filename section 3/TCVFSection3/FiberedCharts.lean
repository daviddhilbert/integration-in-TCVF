module

public import TCVFSection3.ProductHoms
public import Section4.SubframeCarrier
public import Section4.ValueMembershipPartition
public import Section4.GraphCharts
public import Section4.RefinedChartTest
public import Section4.DefinableValueFrames
public import Section4.CellProducts
public import Section4.CanonicalRectangles
public import Section4.CanonicalChartMaps
import all Section4.SliceComparison
import all Section4.SubframeCarrier
import all Section4.PositiveRectangles
import all Section4.RefinedChartTest
import all Section4.ValueStratification
import all Section4.CellProducts
import all Section4.SignedShears
import all Section2.RVSplitCoordinates
import all Section2.RVCoordinatePrimitives
import all Section4.CanonicalChartMaps
import all Section4.CanonicalRectangles

/-!
# Charts adapted to a family of fibers

This module works in the first paper's linear model of the positive part of `RV`: an `F`-vector
space `T` with a linear value map `v : T → V`, a linear section `s` and the subspace `G` of the
values of the base. A chart (`ChartPiece`) of a set in `T^k` is a frame of rank `r`, a value domain
`D ⊆ V^r` and a residue set `R`; its points are `assemble z b` with `v ∘ z ∈ D` and `b ∈ R`.

Let `Z η ⊆ T^k × T^l` be finitely many sets that are invariant under the shears of the first paper
and separated over a value partition: on each value cell `W λ` of `V^{k + l}`, membership of
`(t, y)` in `Z η` is a test `H λ` on the residues of `t` alone. Then every chart of a set in `T^k`
is cut into finitely many charts on which membership of `(assemble z b, y)` in `Z η` depends only
on the values `(v ∘ z, v ∘ y)` (`fibered_refinement`). The value domain is stratified by the value
cells it meets (`stratify_memberships`); on a stratum of rank `r'`, an independent point of the
stratum and the shears show that the residue tests do not depend on the free coordinates
(`cell_product`), and the residue set is cut by the remaining tests.

This is the step of Lemma 3.17 that makes the sets `⋃_{t ∈ V} t × A^♯_{ρ(t)}` products.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section4 FirstOrder

section Combine

variable {α : Type*} {m n : ℕ}

theorem combine_comp_castAdd (a : Fin m → α) (b : Fin n → α) : combine a b ∘ Fin.castAdd n = a :=
  funext fun i => combine_castAdd a b i

theorem combine_comp_natAdd (a : Fin m → α) (b : Fin n → α) : combine a b ∘ Fin.natAdd m = b :=
  funext fun j => combine_natAdd a b j

theorem combine_eta (w : Fin (m + n) → α) : combine (w ∘ Fin.castAdd n) (w ∘ Fin.natAdd m) = w :=
  combine_split w

end Combine

variable {F T V : Type*} [Field F] [AddCommGroup T] [Module F T] [AddCommGroup V] [Module F V]
  {v : T →ₗ[F] V} (s : V →ₗ[F] T) (hs : v.comp s = LinearMap.id) {G : Submodule F V}
  {J : Language} [J.Structure V]

/-- A frame applied to the first block of a tuple, the second block unchanged. -/
theorem definableMap_combine_eval (lang : ValueLanguage (J := J) G) {r k l : ℕ}
    (A : ValueFrame G r k) :
    (G : Set V).DefinableMap J
      (fun w : Fin (r + l) → V => combine (A.eval (w ∘ Fin.castAdd l)) (w ∘ Fin.natAdd r)) := by
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · have hcast : (G : Set V).DefinableMap J (fun w : Fin (r + l) → V => w ∘ Fin.castAdd l) :=
      fun _ => Set.DefinableFun.proj J
    have h := Set.DefinableFun.comp hcast (lang.frame A j)
    convert h using 1
    funext w
    exact combine_castAdd _ _ j
  · convert Set.DefinableFun.proj (A := (G : Set V)) J (i := Fin.natAdd r j) using 1
    funext w
    exact combine_natAdd _ _ j

/-- The set of first blocks of the tuples in a cell, after a frame. -/
theorem definable_frame_projection (lang : ValueLanguage (J := J) G) {r k l : ℕ}
    (A : ValueFrame G r k) {W : Set (Fin (k + l) → V)} (hW : (G : Set V).Definable J W) :
    (G : Set V).Definable J {γ : Fin r → V | ∃ δ : Fin l → V, combine (A.eval γ) δ ∈ W} := by
  have h := ((hW.preimage_map (definableMap_combine_eval lang (l := l) A)).image_comp
    (Fin.castAdd l))
  convert h using 1
  ext γ
  constructor
  · rintro ⟨δ, hδ⟩
    refine ⟨combine γ δ, ?_, combine_comp_castAdd γ δ⟩
    change combine (A.eval (combine γ δ ∘ Fin.castAdd l)) (combine γ δ ∘ Fin.natAdd r) ∈ W
    rw [combine_comp_castAdd, combine_comp_natAdd]
    exact hδ
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w ∘ Fin.natAdd r, hw⟩

include hs in
/-- **Charts adapted to a family of fibers.** Let `Z η ⊆ T^k × T^l` be shear-invariant and
separated over the value cells `W λ` (`λ` with `idx λ = η`), with residue tests `H λ` on the first
factor. Every chart `c` is cut into finitely many charts `p j`, each obtained from `c` by
restricting the value domain to a definable set `S` and cutting the residues by the tests, on
which membership in `Z η` depends only on the values: `(assemble z b, y) ∈ Z η` iff
`(v ∘ z, v ∘ y) ∈ Jset j η`, for definable sets `Jset j η`. -/
theorem fibered_refinement (lang : ValueLanguage (J := J) G)
    (sat : RealizesAffineAvoidance G (fun _ D => (G : Set V).Definable J D))
    {k l : ℕ} {ι Λ : Type} [Fintype Λ] (Z : ι → Set ((Fin k → T) × (Fin l → T)))
    (idx : Λ → ι) (W : Λ → Set (Fin (k + l) → V)) (hW : ∀ c, (G : Set V).Definable J (W c))
    (H : Λ → Set (Fin k → v.ker))
    (part : ∀ η (w : Fin (k + l) → V), ∃! c, idx c = η ∧ w ∈ W c)
    (sep : ∀ c t y, combine (v ∘ t) (v ∘ y) ∈ W c →
      ((t, y) ∈ Z (idx c) ↔ splitUnit v s hs ∘ t ∈ H c))
    (inv : ∀ η (L : (V ⧸ G) →ₗ[F] v.ker) t y, (t, y) ∈ Z η →
      (shear v G L ∘ t, shear v G L ∘ y) ∈ Z η)
    (c : ChartPiece v G J k) :
    ∃ (m : ℕ) (p : Fin m → ChartPiece v G J k)
      (Jset : (j : Fin m) → ι → Set (Fin ((p j).value.rank + l) → V)),
      (∀ j η, (G : Set V).Definable J (Jset j η)) ∧
      Pairwise (fun i j => Disjoint ((p i).carrier s) ((p j).carrier s)) ∧
      (⋃ j, (p j).carrier s) = c.carrier s ∧
      (∀ j η z, v ∘ z ∈ (p j).value.domain → ∀ b ∈ (p j).residue, ∀ y,
        ((p j).value.frame.assemble v s z b, y) ∈ Z η ↔ combine (v ∘ z) (v ∘ y) ∈ Jset j η) ∧
      ∀ j, ∃ (S : Set (Fin c.value.rank → V)) (_ : (G : Set V).Definable J S)
        (act τ : Λ → Bool), ∀ x, x ∈ (p j).carrier s ↔ x ∈ c.carrier s ∧
          (v ∘ x) ∘ c.value.frame.free ∈ S ∧ ∀ e,
            ((act e = true ∧ ∃ y, combine (v ∘ x) (v ∘ y) ∈ W e ∧ (x, y) ∈ Z (idx e)) ↔
              τ e = true) := by
  classical
  let A := c.value.frame
  let r := c.value.rank
  -- the first blocks of the value cells
  let Pr (e : Λ) : Set (Fin r → V) := {γ | ∃ δ : Fin l → V, combine (A.eval γ) δ ∈ W e}
  let Fam : Option Λ → Set (Fin r → V) := fun o => o.elim c.value.domain Pr
  have hFam (o : Option Λ) : (G : Set V).Definable J (Fam o) := by
    cases o with
    | none => exact c.value.definable
    | some e => exact definable_frame_projection lang A (hW e)
  obtain ⟨l₁, q, active, uniq, mem⟩ := stratify_memberships lang sat Fam hFam
  -- the strata inside the value domain
  let K := {t : Fin l₁ // active t none = true}
  let e₁ := Fintype.equivFin K
  let qk : Fin (Fintype.card K) → DefinablePiece J G r := fun i => q (e₁.symm i).val
  have actk (i : Fin (Fintype.card K)) : active (e₁.symm i).val none = true := (e₁.symm i).property
  have cover : ∀ γ, γ ∈ c.value.domain ↔ ∃ i, γ ∈ (qk i).support := by
    intro γ
    constructor
    · intro hγ
      obtain ⟨t, ht, -⟩ := uniq γ
      have hact : active t none = true := (mem t none γ ht).mp hγ
      exact ⟨e₁ ⟨t, hact⟩, by
        change γ ∈ (q (e₁.symm (e₁ ⟨t, hact⟩)).val).support
        rw [Equiv.symm_apply_apply]
        exact ht⟩
    · rintro ⟨i, hi⟩
      exact (mem _ none γ hi).mpr (actk i)
  have disj : Pairwise (fun i j => Disjoint (qk i).support (qk j).support) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun γ hi hj => hij ?_
    have h := (uniq γ).unique hi hj
    exact e₁.symm.injective (Subtype.ext h)
  obtain ⟨sdisj, scover⟩ := A.subframe_partition s hs c.value.domain c.residue qk cover disj
  -- the subframe charts
  let sub (i : Fin (Fintype.card K)) : ChartPiece v G J k := A.subframeChart c.residue (qk i)
  let act (i : Fin (Fintype.card K)) (e : Λ) : Bool := active (e₁.symm i).val (some e)
  have act_iff (i : Fin (Fintype.card K)) (e : Λ) (γ : Fin r → V) (hγ : γ ∈ (qk i).support) :
      γ ∈ Pr e ↔ act i e = true := mem _ (some e) γ hγ
  -- the residue tests in the coordinates of a subframe chart
  let R (i : Fin (Fintype.card K)) (e : Λ) (a : Fin (qk i).rank → v.ker)
      (b : (sub i).value.frame.dependent → v.ker) : Prop :=
    actRows (sub i).value.frame.rows a + (sub i).value.frame.padResidue b ∈ H e
  -- membership in `Z` on a subframe chart
  have sepSub (i : Fin (Fintype.card K)) (e : Λ) (z : Fin (qk i).rank → T)
      (b : (sub i).value.frame.dependent → v.ker) (y : Fin l → T)
      (hw : combine (v ∘ (sub i).value.frame.assemble v s z b) (v ∘ y) ∈ W e) :
      ((sub i).value.frame.assemble v s z b, y) ∈ Z (idx e) ↔
        R i e (splitUnit v s hs ∘ z) b := by
    rw [sep e _ y hw]
    change _ ↔ actRows _ _ + _ ∈ H e
    rw [(sub i).value.frame.assembled_units v s hs z b]
    exact Iff.rfl
  -- on an active cell the tests do not depend on the free coordinates
  have free (i : Fin (Fintype.card K)) (e : Λ) (he : act i e = true) :
      ∀ a b, R i e a b ↔ R i e 0 b := by
    obtain ⟨β, hβ, hind⟩ := (qk i).independent
    obtain ⟨δ, hδ⟩ : (qk i).frame.eval β ∈ Pr e := (act_iff i e _ ⟨β, hβ, rfl⟩).mpr he
    let C := (sub i).value.frame
    have hvz (a : Fin (qk i).rank → v.ker) : v ∘ (fun j => s (β j) + (a j).val) = β := by
      funext j
      change v (s (β j) + (a j).val) = β j
      have h3 : v (s (β j)) = β j := LinearMap.congr_fun hs (β j)
      rw [map_add, h3, (a j).property, add_zero]
    have hval (a : Fin (qk i).rank → v.ker) (b : C.dependent → v.ker) :
        v ∘ C.assemble v s (fun j => s (β j) + (a j).val) b = A.eval ((qk i).frame.eval β) :=
      ((C.assemble_value v s hs _ b).trans (congrArg C.eval (hvz a))).trans
        (A.comp_eval (qk i).frame β)
    have hδv : v ∘ (s ∘ δ) = δ := funext fun j => LinearMap.congr_fun hs (δ j)
    have hsv {m : ℕ} (L : (V ⧸ G) →ₗ[F] v.ker) (x : Fin m → T) :
        v ∘ (shear v G L ∘ x) = v ∘ x := funext fun j => shear_preserves_value v G L (x j)
    have hshear (L : (V ⧸ G) →ₗ[F] v.ker) (a : Fin (qk i).rank → v.ker) :
        shear v G L ∘ (fun j : Fin (sub i).value.rank => s (β j) + (a j).val) =
          fun j : Fin (sub i).value.rank => s (β j) + ((fun k => a k + L (G.mkQ (β k))) j).val := by
      funext j
      change shear v G L (s (β j) + (a j).val) = _
      rw [shear_def]
      have h3 : v (s (β j)) = β j := LinearMap.congr_fun hs (β j)
      have hv : v (s (β j) + (a j).val) = β j := by
        rw [map_add, h3, (a j).property, add_zero]
      rw [hv]
      simp only [Submodule.coe_add]
      abel
    refine cell_product v G s hs β hind (R i e) fun L a b hab => ?_
    have hin : combine (v ∘ C.assemble v s (fun j => s (β j) + (a j).val) b) (v ∘ (s ∘ δ)) ∈
        W e := by
      rw [hval a b, hδv]
      exact hδ
    have hmem := (sep e _ _ hin).mpr (by
      rw [C.lift_units v s hs β a b]
      exact hab)
    have hsh := inv (idx e) L _ _ hmem
    rw [C.shear_assemble v s hs L, hshear L a] at hsh
    have hin' : combine (v ∘ C.assemble v s
        (fun j => s (β j) + ((fun k => a k + L (G.mkQ (β k))) j).val) b)
        (v ∘ (shear v G L ∘ (s ∘ δ))) ∈ W e := by
      rw [hsv, hval, hδv]
      exact hδ
    have h5 := (sep e _ _ hin').mp hsh
    rw [C.lift_units v s hs β _ b] at h5
    exact h5
  -- the output charts
  let Ix := Fin (Fintype.card K) × (Λ → Bool)
  -- values and the residue tests on a subframe chart
  have hvt (i : Fin (Fintype.card K)) (z : Fin (qk i).rank → T)
      (b : (sub i).value.frame.dependent → v.ker) :
      v ∘ (sub i).value.frame.assemble v s z b = A.eval ((qk i).frame.eval (v ∘ z)) :=
    ((sub i).value.frame.assemble_value v s hs z b).trans (A.comp_eval (qk i).frame (v ∘ z))
  have psi (i : Fin (Fintype.card K)) (e : Λ) (he : act i e = true) (z : Fin (qk i).rank → T)
      (hz : v ∘ z ∈ (qk i).domain) (b : (sub i).value.frame.dependent → v.ker) :
      (∃ y, combine (v ∘ (sub i).value.frame.assemble v s z b) (v ∘ y) ∈ W e ∧
        ((sub i).value.frame.assemble v s z b, y) ∈ Z (idx e)) ↔ R i e 0 b := by
    constructor
    · rintro ⟨y, hw, hy⟩
      exact (free i e he _ b).mp ((sepSub i e z b y hw).mp hy)
    · intro hr
      obtain ⟨δ, hδ⟩ : (qk i).frame.eval (v ∘ z) ∈ Pr e :=
        (act_iff i e _ ⟨_, hz, rfl⟩).mpr he
      have hδv : v ∘ (s ∘ δ) = δ := funext fun j => LinearMap.congr_fun hs (δ j)
      have hw : combine (v ∘ (sub i).value.frame.assemble v s z b) (v ∘ (s ∘ δ)) ∈ W e := by
        rw [hvt, hδv]
        exact hδ
      exact ⟨s ∘ δ, hw, (sepSub i e z b _ hw).mpr ((free i e he _ b).mpr hr)⟩
  let chart (x : Ix) : ChartPiece v G J k :=
    ⟨(sub x.1).value, {b | b ∈ (sub x.1).residue ∧ ∀ e,
      (act x.1 e = true ∧ R x.1 e 0 b) ↔ x.2 e = true}⟩
  have chart_sub (x : Ix) : (chart x).carrier s ⊆ (sub x.1).carrier s := by
    rintro _ ⟨⟨z, b⟩, ⟨hz, hb⟩, rfl⟩
    exact ⟨(z, b), ⟨hz, hb.1⟩, rfl⟩
  have chart_mem (x : Ix) (z : Fin (qk x.1).rank → T) (hz : v ∘ z ∈ (qk x.1).domain)
      (b : (sub x.1).value.frame.dependent → v.ker) :
      (sub x.1).value.frame.assemble v s z b ∈ (chart x).carrier s ↔
        b ∈ (sub x.1).residue ∧ ∀ e, (act x.1 e = true ∧ R x.1 e 0 b) ↔ x.2 e = true :=
    (chart x).assemble_mem s z hz b
  have law (x : Ix) (η : ι) (z : Fin (qk x.1).rank → T) (hz : v ∘ z ∈ (qk x.1).domain)
      (b : (sub x.1).value.frame.dependent → v.ker) (hb : b ∈ (chart x).residue)
      (y : Fin l → T) :
      ((sub x.1).value.frame.assemble v s z b, y) ∈ Z η ↔
        ∃ e, idx e = η ∧ act x.1 e = true ∧ x.2 e = true ∧
          combine ((sub x.1).value.frame.eval (v ∘ z)) (v ∘ y) ∈ W e := by
    obtain ⟨i, τ⟩ := x
    have hvt' : v ∘ (sub i).value.frame.assemble v s z b = (sub i).value.frame.eval (v ∘ z) :=
      (sub i).value.frame.assemble_value v s hs z b
    obtain ⟨e₀, ⟨he₀, hw₀⟩, huniq⟩ :=
      part η (combine (v ∘ (sub i).value.frame.assemble v s z b) (v ∘ y))
    have hact : act i e₀ = true := by
      refine (act_iff i e₀ _ ⟨_, hz, rfl⟩).mp ⟨v ∘ y, ?_⟩
      rw [← hvt i z b]
      exact hw₀
    subst he₀
    constructor
    · intro hmem
      have hr := (free i e₀ hact _ b).mp ((sepSub i e₀ z b y hw₀).mp hmem)
      have hτ := (hb.2 e₀).mp ⟨hact, hr⟩
      refine ⟨e₀, rfl, hact, hτ, ?_⟩
      rw [← hvt']
      exact hw₀
    · rintro ⟨e, he, -, hτ, hw⟩
      have hw' : combine (v ∘ (sub i).value.frame.assemble v s z b) (v ∘ y) ∈ W e := by
        rw [hvt']
        exact hw
      have hee : e = e₀ := huniq e ⟨he, hw'⟩
      subst hee
      have hr := (hb.2 e).mpr hτ
      exact (sepSub i e z b y hw').mpr ((free i e hr.1 _ b).mpr hr.2)
  have charac (x : Ix) (x' : Fin k → T) : x' ∈ (chart x).carrier s ↔ x' ∈ c.carrier s ∧
      (v ∘ x') ∘ A.free ∈ (qk x.1).support ∧ ∀ e,
        ((act x.1 e = true ∧ ∃ y, combine (v ∘ x') (v ∘ y) ∈ W e ∧ (x', y) ∈ Z (idx e)) ↔
          x.2 e = true) := by
    obtain ⟨i, τ⟩ := x
    have hsubc : (sub i).carrier s = A.assemblySet s c.value.domain c.residue ∩
        {x | (v ∘ x) ∘ A.free ∈ (qk i).support} :=
      A.subframe_carrier s hs c.value.domain c.residue (qk i)
        (fun γ hγ => (cover γ).mpr ⟨i, hγ⟩)
    constructor
    · intro hx'
      have hs' := chart_sub (i, τ) hx'
      rw [hsubc] at hs'
      obtain ⟨⟨z, b⟩, ⟨hz, hb⟩, rfl⟩ := hx'
      refine ⟨hs'.1, hs'.2, fun e => ?_⟩
      rw [← hb.2 e]
      constructor
      · rintro ⟨he, hpsi⟩
        exact ⟨he, (psi i e he z hz b).mp hpsi⟩
      · rintro ⟨he, hr⟩
        exact ⟨he, (psi i e he z hz b).mpr hr⟩
    · rintro ⟨hc, hsup, hpat⟩
      have hx's : x' ∈ (sub i).carrier s := by
        rw [hsubc]
        exact ⟨hc, hsup⟩
      obtain ⟨⟨z, b⟩, ⟨hz, hb⟩, rfl⟩ := hx's
      refine ⟨(z, b), ⟨hz, hb, fun e => ?_⟩, rfl⟩
      rw [← hpat e]
      constructor
      · rintro ⟨he, hr⟩
        exact ⟨he, (psi i e he z hz b).mpr hr⟩
      · rintro ⟨he, hpsi⟩
        exact ⟨he, (psi i e he z hz b).mp hpsi⟩
  let e₂ := Fintype.equivFin Ix
  refine ⟨Fintype.card Ix, fun j => chart (e₂.symm j), fun j η =>
    {w | ∃ e, idx e = η ∧ act (e₂.symm j).1 e = true ∧ (e₂.symm j).2 e = true ∧
      combine ((sub (e₂.symm j).1).value.frame.eval (w ∘ Fin.castAdd l))
        (w ∘ Fin.natAdd (qk (e₂.symm j).1).rank) ∈ W e}, ?_, ?_, ?_, ?_, ?_⟩
  · -- definability of the value sets
    intro j η
    have h := Set.definable_iUnion_of_finite (fun e : {e : Λ // idx e = η ∧
        act (e₂.symm j).1 e = true ∧ (e₂.symm j).2 e = true} =>
      (hW e.val).preimage_map (definableMap_combine_eval lang (l := l)
        (sub (e₂.symm j).1).value.frame))
    convert h using 1
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, Subtype.exists, exists_prop]
    constructor
    · rintro ⟨e, h1, h2, h3, h4⟩
      exact ⟨e, ⟨h1, h2, h3⟩, h4⟩
    · rintro ⟨e, ⟨h1, h2, h3⟩, h4⟩
      exact ⟨e, h1, h2, h3, h4⟩
  · -- disjointness
    intro j j' hjj'
    have hne : e₂.symm j ≠ e₂.symm j' := fun h => hjj' (e₂.symm.injective h)
    change Disjoint ((chart (e₂.symm j)).carrier s) ((chart (e₂.symm j')).carrier s)
    generalize e₂.symm j = x at hne
    generalize e₂.symm j' = x' at hne
    obtain ⟨i, τ⟩ := x
    obtain ⟨i', τ'⟩ := x'
    by_cases hi : i = i'
    · subst hi
      have hτ : τ ≠ τ' := fun h => hne (by rw [h])
      refine Set.disjoint_left.mpr ?_
      rintro _ ⟨⟨z, b⟩, ⟨hz, hb⟩, rfl⟩ hmem
      obtain ⟨⟨z', b'⟩, ⟨-, hb'⟩, heq⟩ := hmem
      have hsame := (sub i).value.frame.assemble_injective v s (a₁ := (z', b')) (a₂ := (z, b)) heq
      have hbb : b' = b := congrArg Prod.snd hsame
      rw [hbb] at hb'
      apply hτ
      funext e
      exact Bool.eq_iff_iff.mpr ((hb.2 e).symm.trans (hb'.2 e))
    · exact (sdisj hi).mono (chart_sub (i, τ)) (chart_sub (i', τ'))
  · -- cover
    have h1 : (⋃ j, (chart (e₂.symm j)).carrier s) = ⋃ x, (chart x).carrier s :=
      e₂.symm.surjective.iUnion_comp (fun x => (chart x).carrier s)
    change (⋃ j, (chart (e₂.symm j)).carrier s) = c.carrier s
    rw [h1]
    change _ = A.assemblySet s c.value.domain c.residue
    rw [← scover]
    apply Set.Subset.antisymm
    · rintro t ⟨_, ⟨x, rfl⟩, ht⟩
      exact Set.mem_iUnion.mpr ⟨x.1, chart_sub x ht⟩
    · rintro t ht
      obtain ⟨i, ⟨⟨z, b⟩, ⟨hz, hb⟩, rfl⟩⟩ := Set.mem_iUnion.mp ht
      let τ : Λ → Bool := fun e => decide (act i e = true ∧ R i e 0 b)
      refine Set.mem_iUnion.mpr ⟨(i, τ), (chart_mem (i, τ) z hz b).mpr ⟨hb, fun e => ?_⟩⟩
      simp only [τ, decide_eq_true_eq]
  · -- the law
    intro j η z hz b hb y
    refine (law (e₂.symm j) η z hz b hb y).trans ?_
    refine exists_congr fun e => and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_right fun _ => ?_
    exact (congrArg (· ∈ W e) (congrArg₂ combine
      (congrArg (sub (e₂.symm j).1).value.frame.eval (combine_comp_castAdd (v ∘ z) (v ∘ y)))
      (combine_comp_natAdd (v ∘ z) (v ∘ y)))).to_iff.symm
  · -- the carriers
    intro j
    exact ⟨(qk (e₂.symm j).1).support, support_definable lang _, act (e₂.symm j).1,
      (e₂.symm j).2, fun x' => charac (e₂.symm j) x'⟩

end IntegrationTCVF.Section3

/-!
# Definable sets in the linear model of the positive part of `RV`

For the canonical structure of the first paper over a base, with the data of its Lemma 4.20 (the
field of exponents `F`, the linear value map `v`, a linear section `s` carrying the values of the
base into the base, the subspace `G` of the values of the base, the definability of the
coordinate primitives and quantifier elimination over the base), a definable set of positive
tuples in `RV` is, in the linear model,

* separated: there is a finite partition of the values into `G`-definable cells on each of which
  membership is a test on the residues (`canonical_separated_partition`), and
* invariant under the shears of the first paper (`canonical_shear_invariant`).

Both are the inputs of the first paper's `canonical_rectangles`; they are extracted here from its
proof, for use with sets of other shapes.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 FirstOrder

set_option backward.isDefEq.respectTransparency false

variable {K F : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Field F]
  {O : ValuationSubring K} [Module F (Additive (PositiveRV O))] [Module F (Additive O.ValueGroupˣ)]
  (v : Additive (PositiveRV O) →ₗ[F] Additive O.ValueGroupˣ)
  (hv : ∀ x, v x = Additive.ofMul (positiveValueMap O x.toMul))
  (s : Additive O.ValueGroupˣ →ₗ[F] Additive (PositiveRV O)) (hs : v.comp s = LinearMap.id)
  (G : Submodule F (Additive O.ValueGroupˣ))
  {J JG JH : Language} [J.Structure K] [J.Structure (Residue O)]
  [JG.Structure O.ValueGroupˣ] [JH.Structure (Residue O)] (B : Set (Residue O))
  (hO : IsOrderConvex O) (P : F → RV0 O → RV0 O)
  (g : F → PositiveField K →* PositiveField K)
  (agrees : ∀ e, AgreesWithFieldPower O (g e) (P e))
  (units : ∀ e (x : PositiveField K), O.valuation (x : K) = 1 → O.valuation (g e x : K) = 1)
  (clamp : ∀ e t, ¬ IsPositiveRV O t → P e t = 0)
  (powers : ∀ e (x : Additive (PositiveRV O)), positiveRVToRV0 O (e • x).toMul =
    P e (positiveRVToRV0 O x.toMul))

local instance canonicalFibersAdditiveStructure : JG.Structure (Additive O.ValueGroupˣ) :=
  inferInstanceAs (JG.Structure O.ValueGroupˣ)

include g agrees units clamp powers in
/-- A definable set of tuples in `RV` is separated in the linear model: on each cell `V i` of a
finite `G`-definable partition of the values, membership of `s(a) + b` is a test `b ∈ R i` on
the residues. -/
theorem canonical_separated_partition
    (primitives : RVCoordinateDefinability (L := J) (JG := JG) (JH := JH) hO
      (G : Set (Additive O.ValueGroupˣ)) B (fun e γ => (e • Additive.ofMul γ).toMul) P)
    (C : SortedSubstructure (canonicalStructure (L := J) O hO P))
    (base : ∀ t : C.carrier .rv,
      ((linearValueSection v hv s hs).encode t.val).1 ∈ (G : Set (Additive O.ValueGroupˣ)) ∧
      ((linearValueSection v hv s hs).encode t.val).2 ∈ B)
    {n : ℕ}
    (qe : ∀ φ : SortedFormula J F (FullRVVariables C (Fin n)),
      ∃ q : SortedFormula J F (FullRVVariables C (Fin n)), q.IsQF ∧
        ∀ x, q.realize (canonicalStructure (L := J) O hO P) x ↔
          φ.realize (canonicalStructure (L := J) O hO P) x)
    (U : Set (Fin n → RV0 O)) (hU : isRVSet _ C U) :
    ∃ (N : ℕ) (V : Fin N → Set (Fin n → Additive O.ValueGroupˣ)) (R : Fin N → Set (Fin n → v.ker)),
      (∀ i, (G : Set (Additive O.ValueGroupˣ)).Definable JG (V i)) ∧ (∀ a, ∃! i, a ∈ V i) ∧
      ∀ a b i, a ∈ V i → (codeTuple O (fun j => s (a j) + (b j).val) ∈ U ↔ b ∈ R i) := by
  classical
  let old := linearValueSection v hv s hs
  let p (e : F) (γ : O.ValueGroupˣ) := (e • Additive.ofMul γ).toMul
  have hpow (e γ) : P e (old.representative γ) = old.representative (p e γ) :=
    (powers e _).symm.trans (congrArg (fun t : Additive (PositiveRV O) => positiveRVToRV0 O t.toMul)
      (s.map_smul e _).symm)
  let pos := old.canonicalCoordinatePresentation primitives g agrees clamp units hpow
  have sep := pos.separated_rv_pullback C hU qe base
    (old.separated_decoded_coordinate_graph primitives)
  let Q := residuePullback (n := n) (JH := JH) v B
  have separated := SeparatedSets.preimage (id : (Fin n → Additive O.ValueGroupˣ) → _)
    (fun t : Fin n → v.ker => kernelResidue v ∘ t)
    (left' := fun D => (G : Set (Additive O.ValueGroupˣ)).Definable JG D) (fun h => h)
    (right' := Q) (fun h => ⟨_, h, rfl⟩) sep
  have separated' : SeparatedSets (fun D => (G : Set (Additive O.ValueGroupˣ)).Definable JG D) Q
      {x : (Fin n → Additive O.ValueGroupˣ) × (Fin n → v.ker) |
        codeTuple O (fun j => s (x.1 j) + (x.2 j).val) ∈ U} := by
    convert separated using 1
    ext x
    change (fun i => positiveRVToRV0 O (s (x.1 i) + (x.2 i).val).toMul) ∈ U ↔
      (fun i => old.join (x.1 i).toMul (kernelResidue v (x.2 i))) ∈ U
    exact (congrArg (· ∈ U) (funext fun i =>
      (kernelResidue_join v hv s hs (x.1 i) (x.2 i)).symm)).to_iff
  obtain ⟨N, V, R, hdef, huniq, htest⟩ := separated_partition Set.definable_univ
    (fun a b => a.inter b) (fun a => a.compl) (⟨∅, Set.definable_empty, rfl⟩ : Q ∅)
    (by rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩; exact ⟨_, ha.union hb, rfl⟩) separated'
  exact ⟨N, V, R, fun i => (hdef i).1, huniq, fun a b i hi => htest a b i hi⟩

include g agrees units clamp powers in
/-- A definable set of tuples in `RV` is invariant under the shears in the linear model. -/
theorem canonical_shear_invariant
    (C : SortedSubstructure (canonicalStructure (L := J) O hO P))
    (base : ∀ t : C.carrier .rv,
      ((linearValueSection v hv s hs).encode t.val).1 ∈ (G : Set (Additive O.ValueGroupˣ)) ∧
      ((linearValueSection v hv s hs).encode t.val).2 ∈ B)
    {n : ℕ}
    (qe : ∀ φ : SortedFormula J F (FullRVVariables C (Fin n)),
      ∃ q : SortedFormula J F (FullRVVariables C (Fin n)), q.IsQF ∧
        ∀ x, q.realize (canonicalStructure (L := J) O hO P) x ↔
          φ.realize (canonicalStructure (L := J) O hO P) x)
    (U : Set (Fin n → RV0 O)) (hU : isRVSet _ C U)
    (L : (Additive O.ValueGroupˣ ⧸ G) →ₗ[F] v.ker) (x : Fin n → Additive (PositiveRV O))
    (hx : codeTuple O x ∈ U) : codeTuple O (shear v G L ∘ x) ∈ U := by
  let f := signedShear v hv s hs G L
  have fixed (t : C.carrier .rv) : f t.val = t.val := signedShear_base v hv s hs G L _ (base t).1
  have h := ((signedShear_reduct (J := J) v hv s hs G L hO g P agrees units clamp powers).setInvariant
    C fixed qe hU (fun i => positiveRVToRV0 O (x i).toMul)).mpr hx
  convert h using 1
  exact funext fun i => (signedShear_positive v hv s hs G L (x i)).symm

end IntegrationTCVF.Section3
