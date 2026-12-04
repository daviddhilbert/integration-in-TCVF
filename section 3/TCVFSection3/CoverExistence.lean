module

public import TCVFSection3.HeightInduction
public import TCVFSection3.Surjectivity
import all Section4.NormalRectangles
import all Section4.ResidueWeights
import all Section4.DefinableResidueMatrices
import all Section4.RectangleClasses
import all Section4.CanonicalChartMaps
import all Section4.SignedRectangleFactors
import all Section4.SignedValueGeneration

/-!
# Covers exist

Every part of an object of `μΓRV[k]` cut out by a definable set has a cover by weighted rectangles
(`exists_cover`). For a set `V ⊆ RV^n` with the identity label and a volume form `ω`, each piece
`ρ : V' → V` of Lemma 3.17 applied to the graph of `ω` is a chart of a weighted rectangle
(`piece_chart_exists`): its domain `V'` is the product of its residue factor and of the positive
pullback of the absolute values of the signed labels of its value coordinates, `ρ` is monomial, and
the volume form of the rectangle is the transported one of the proof of surjectivity. A general
object is cut by the first paper's lexicographic tags into pieces with injective labels, and the
charts of the images of the labels are carried back along the labels (`WChart.transport`).
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
open GeneralizedEuler.Section5 GeneralizedEuler.Section4.ValueObject
open GeneralizedEuler.Section4.NormalRectangle FirstOrder Set

set_option backward.isDefEq.respectTransparency false

variable {K F : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]

section PieceCharts

variable [Field F] [LinearOrder F] [Module F (Additive (PositiveRV O))]
  [Module F (Additive O.ValueGroupˣ)]
  {J JG JS : Language} [J.Structure K] [J.Structure (Residue O)] [JG.Structure O.ValueGroupˣ]
  [JS.Structure (SignedValueGroup O)] {P : F → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}
  {v : Additive (PositiveRV O) →ₗ[F] Additive O.ValueGroupˣ}
  {G : Submodule F (Additive O.ValueGroupˣ)} {A : Set (SignedValueGroup O)}

local instance ceAdditiveStructure : JG.Structure (Additive O.ValueGroupˣ) :=
  inferInstanceAs (JG.Structure O.ValueGroupˣ)

local instance ceSignedStructure : JS.Structure (SignTypeˣ × Additive O.ValueGroupˣ) :=
  inferInstanceAs (JS.Structure (SignedValueGroup O))

local notation "M₀" => canonicalStructure (L := J) O hO.out P
local notation "lab" => signedLabel O hO.out

variable (interpret : SignedInterpretation (J := JG) (H := JS) (G : Set (Additive O.ValueGroupˣ)) A)
  (hv : ∀ x, v x = Additive.ofMul (positiveValueMap O x.toMul))
  (powers : ∀ e (x : Additive (PositiveRV O)), positiveRVToRV0 O (e • x).toMul =
    P e (positiveRVToRV0 O x.toMul))
  (reflect : ∀ {k} {D : Set (Fin k → SignedValueGroup O)},
    isRVSet (canonicalStructure (L := J) O hO.out P) S
      (sharp (canonicalStructure (L := J) O hO.out P) (signedLabel O hO.out) D) →
    A.Definable JS D)
  (neg : rv O (-1) ∈ S.carrier .rv)

include hv in
omit [LinearOrder F] in
/-- A positive residue is the code of an element of trivial value. -/
theorem positiveResidue_eq_code {x : RV0 O} (hx : x ∈ positiveResidues) :
    ∃ u : v.ker, positiveRVToRV0 O u.val.toMul = x := by
  obtain ⟨r, hr, rfl⟩ := hx
  obtain ⟨t, ht, htr⟩ := exists_kernel_of_pos hv hr
  exact ⟨⟨t, ht⟩, htr⟩

include hv in
omit [LinearOrder F] in
/-- A set of tuples of positive residues is the set of the unit tuples of its preimage. -/
theorem unitSet_preimage {m : ℕ} {U : Set (Fin m → RV0 O)}
    (hU : ∀ x ∈ U, ∀ i, x i ∈ positiveResidues) :
    unitSet O v (Equiv.refl _) {u | unitTuple O v (Equiv.refl _) u ∈ U} = U := by
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact hu
  · intro hx
    choose u hu using fun i => positiveResidue_eq_code hv (hU x hx i)
    refine ⟨u, ?_, ?_⟩
    · change unitTuple O v (Equiv.refl _) u ∈ U
      convert hx using 1
      funext i
      exact hu i
    · funext i
      exact hu i

include hv in
omit [LinearOrder F] in
/-- Membership in a positive pullback through the signed labels. -/
theorem mem_positiveSharp_iff {r : ℕ} {I : Set (Fin r → SignedValueGroup O)}
    {z : Fin r → RV0 O} :
    z ∈ positiveSharp O v {γ | positiveValueLabel O ∘ γ ∈ I} ↔
      (∀ j, IsPositiveRV O (z j)) ∧ lab ∘ z ∈ I := by
  constructor
  · rintro ⟨ζ, hζ, rfl⟩
    refine ⟨fun j => positiveRVToRV0_pos O _, ?_⟩
    have e : lab ∘ codeTuple O ζ = positiveValueLabel O ∘ (v ∘ ζ) :=
      funext fun j => signedLabel_codeTuple v hv ζ j
    rw [e]
    exact hζ
  · rintro ⟨hpos, hI⟩
    choose ζ hζ using fun j => exists_positiveRV_of_positive O (hpos j)
    refine ⟨fun j => Additive.ofMul (ζ j), ?_, funext hζ⟩
    have e : positiveValueLabel O ∘ (v ∘ fun j => Additive.ofMul (ζ j)) = lab ∘ z := by
      funext j
      show positiveValueLabel O (v (Additive.ofMul (ζ j))) = lab (z j)
      rw [← hζ j]
      exact (signedLabel_codeTuple v hv (fun j => Additive.ofMul (ζ j)) j).symm
    change positiveValueLabel O ∘ (v ∘ fun j => Additive.ofMul (ζ j)) ∈ I
    rw [e]
    exact hI

variable {n : ℕ} {V : Set (Fin n → RV0 O)}
  (hV : isRVSet (canonicalStructure (L := J) O hO.out P) S V) (hnzV : ∀ x ∈ V, ∀ i, x i ≠ 0)
  {ω : (Fin n → RV0 O) → SignedValueGroup O}
  (hω : isRVSet (canonicalStructure (L := J) O hO.out P) S {w : Fin n ⊕ Fin 1 → RV0 O |
    w ∘ Sum.inl ∈ V ∧
    signedValue O hO.out (w (.inr 0)) = ω (w ∘ Sum.inl)})

include neg in
omit [Module F (Additive (PositiveRV O))] [Module F (Additive O.ValueGroupˣ)] in
/-- The base contains an element whose signed label is the sign of the determinant. -/
theorem exists_base_detSign (M : Matrix (Fin n) (Fin n) F) :
    ∃ ε ∈ S.carrier .rv, ε ≠ 0 ∧ lab ε = signElement O (detSign M) := by
  unfold detSign
  split_ifs
  · exact ⟨1, one_mem_base, rv_one_ne_zero, by rw [signedLabel_one, map_one]⟩
  · exact ⟨rv O (-1), neg, rv_neg_one_ne_zero, signedLabel_rv_neg_one⟩

include interpret hv powers reflect neg in
/-- **A monomial piece of Lemma 3.17 is the chart of a weighted rectangle.** -/
theorem piece_chart_exists (p : FiberedPiece S (formGraph V ω))
    (hmono : MonomialOn S p.domain p.map) (himg : p.map '' p.domain ⊆ V) :
    ∃ (R : WRect (S := S) (v := v) (G := G) (JG := JG) (JS := JS) (A := A) n)
      (g : WChart R (MuGammaRVObject.ofSet V hV hnzV ω hω)), g.image = p.map '' p.domain := by
  classical
  have hmono' := hmono
  obtain ⟨hpos, M, c, hdet, _, hc0, hρ⟩ := hmono'
  have hnzD : ∀ t ∈ p.domain, ∀ i, t i ≠ 0 := fun t ht i => (hpos t ht i).ne_zero
  obtain ⟨ε, hεS, hε0, hεlab⟩ := exists_base_detSign (S := S) neg M
  have htr := isRVSet_transportedForm p.map_definable hω hnzV hnzD himg hεS hε0
  have hI : A.Definable JS p.valueLabels := reflect (p.isRVSet_sharp_valueLabels hnzD)
  have hσ := reflect (p.isRVSet_sharp_valueFormGraph hv powers hmono himg ε htr)
  let D : Set (Fin p.valueDim → Additive O.ValueGroupˣ) :=
    {γ | positiveValueLabel O ∘ γ ∈ p.valueLabels}
  have hD : (G : Set (Additive O.ValueGroupˣ)).Definable JG D :=
    (interpret p.valueLabels).mp hI (fun _ => 1)
  have hsD : signedSet D = p.valueLabels := by
    ext x
    constructor
    · rintro ⟨γ, hγ, rfl⟩
      exact hγ
    · intro hx
      refine ⟨fun j => Additive.ofMul (x j).2, ?_, ?_⟩
      · change positiveValueLabel O ∘ (fun j => Additive.ofMul (x j).2) ∈ p.valueLabels
        convert hx using 1
        funext j
        obtain ⟨t, ht, rfl⟩ := hx
        refine Prod.ext ?_ rfl
        exact ((signedLabel_pos O hO.out (hnzD t ht _)).mpr (hpos t ht _)).symm
      · funext j
        obtain ⟨t, ht, rfl⟩ := hx
        refine Prod.ext ?_ rfl
        exact ((signedLabel_pos O hO.out (hnzD t ht _)).mpr (hpos t ht _)).symm
  let Uk : Set (Fin p.residueDim → v.ker) := {u | unitTuple O v (Equiv.refl _) u ∈ p.residueSet}
  have hUk : unitSet O v (Equiv.refl _) Uk = p.residueSet :=
    unitSet_preimage hv (fun x hx i => p.residueSet_pos x hx i)
  let N : NormalRectangle (JG := JG) (G := G) O v hO.out P S n :=
    ⟨p.residueDim, p.valueDim, p.dim_eq, Uk, D, hUk ▸ p.residueSet_definable, hD⟩
  let σ : (Fin p.valueDim → SignedValueGroup O) → SignedValueGroup O := fun x =>
    if h : x ∈ p.valueLabels then p.valueForm ε ⟨x, h⟩ else 1
  have hσ' : A.Definable JS {w : Fin (N.r + 1) → SignedValueGroup O |
      ∃ x : signedSet N.values, x.val = Fin.init w ∧ w (Fin.last N.r) = σ x.val} := by
    convert hσ using 1
    ext w
    constructor
    · rintro ⟨x, hx, hw⟩
      have hx' : x.val ∈ p.valueLabels := hsD ▸ x.property
      refine ⟨⟨x.val, hx'⟩, hx, hw.trans ?_⟩
      simp only [σ]
      rw [dite_eq_left hx']
    · rintro ⟨x, hx, hw⟩
      refine ⟨⟨x.val, hsD.symm ▸ x.property⟩, hx, hw.trans ?_⟩
      simp only [σ]
      rw [dite_eq_left x.property]
  let R : WRect (S := S) (v := v) (G := G) (JG := JG) (JS := JS) (A := A) n := ⟨N, σ, hσ'⟩
  -- coordinates
  have hcu (q : Fin R.rect.m ⊕ Fin R.rect.r → RV0 O) : p.upart (q ∘ R.canon.symm) = q ∘ Sum.inl := by
    funext j
    simp [FiberedPiece.upart, WRect.canon, R, N]
  have hcz (q : Fin R.rect.m ⊕ Fin R.rect.r → RV0 O) : p.zpart (q ∘ R.canon.symm) = q ∘ Sum.inr := by
    funext j
    simp [FiberedPiece.zpart, WRect.canon, R, N]
  have hcc (q : Fin R.rect.m ⊕ Fin R.rect.r → RV0 O) : (q ∘ R.canon.symm) ∘ R.canon = q := by
    funext j
    simp
  have hdom (q : Fin R.rect.m ⊕ Fin R.rect.r → RV0 O) :
      q ∈ R.rect.points ↔ q ∘ R.canon.symm ∈ p.domain := by
    change q ∘ Sum.inl ∈ unitSet O v (Equiv.refl _) Uk ∧ q ∘ Sum.inr ∈ positiveSharp O v D ↔ _
    rw [hUk, mem_positiveSharp_iff hv]
    constructor
    · rintro ⟨hu, hzpos, hzl⟩
      obtain ⟨t0, ht0, ht0l⟩ := hzl
      refine (p.transfer himg ht0 ?_ ?_ ?_).1
      · rw [hcu]
        exact hu
      · rw [hcz]
        exact fun j => (hzpos j).ne_zero
      · rw [hcz]
        exact ht0l.symm
    · intro ht
      have h1 := p.upart_mem himg ht
      rw [hcu] at h1
      refine ⟨h1, fun j => ?_, ⟨_, ht, ?_⟩⟩
      · have := hpos _ ht (Fin.cast p.dim_eq (Fin.natAdd p.residueDim j))
        have e := congrFun (hcz q) j
        change (q ∘ R.canon.symm) (Fin.cast p.dim_eq (Fin.natAdd p.residueDim j)) = q (.inr j) at e
        show IsPositiveRV O (q (Sum.inr j))
        rw [← e]
        exact this
      · show lab ∘ p.zpart (q ∘ R.canon.symm) = _
        rw [hcz]
  let X := MuGammaRVObject.ofSet V hV hnzV ω hω
  let F₀ (q : R.rect.points) : X.carrier :=
    ⟨p.map (q.val ∘ R.canon.symm), himg ⟨_, (hdom q.val).mp q.property, rfl⟩⟩
  refine ⟨R, ⟨F₀, ?_, ?_, c, hc0, M, hdet, ?_, ?_⟩, ?_⟩
  · intro q q' h
    have h1 : p.map (q.val ∘ R.canon.symm) = p.map (q'.val ∘ R.canon.symm) := congrArg Subtype.val h
    have h2 := p.injOn ((hdom q.val).mp q.property) ((hdom q'.val).mp q'.property) h1
    apply Subtype.ext
    rw [← hcc q.val, ← hcc q'.val, h2]
  · have h := isRVSet_precomp (M := M₀) (S := S)
      (Sum.map R.canon.symm id : Fin n ⊕ Fin n → (Fin R.rect.m ⊕ Fin R.rect.r) ⊕ Fin n)
      p.map_definable
    refine (congrArg (isRVSet M₀ S) (Set.ext fun w => ?_)).mpr h
    constructor
    · rintro ⟨q, hq, hF⟩
      refine ⟨?_, ?_⟩
      · change (w ∘ Sum.inl) ∘ R.canon.symm ∈ p.domain
        rw [← hq]
        exact (hdom q.val).mp q.property
      · change w ∘ Sum.inr = p.map ((w ∘ Sum.inl) ∘ R.canon.symm)
        rw [← hF, ← hq]
    · rintro ⟨h1, h2⟩
      change (w ∘ Sum.inl) ∘ R.canon.symm ∈ p.domain at h1
      change w ∘ Sum.inr = p.map ((w ∘ Sum.inl) ∘ R.canon.symm) at h2
      exact ⟨⟨w ∘ Sum.inl, (hdom _).mpr h1⟩, rfl, h2.symm⟩
  · intro q
    change p.map (q.val ∘ R.canon.symm) = _
    rw [hρ _ ((hdom q.val).mp q.property)]
    funext i
    exact (scaledMonomial_one c M _ i).symm
  · intro q
    have ht := (hdom q.val).mp q.property
    have hmem : (fun i => lab (q.val (Sum.inr i))) ∈ p.valueLabels :=
      ⟨_, ht, by show lab ∘ p.zpart _ = _; rw [hcz]; rfl⟩
    change σ (fun i => lab (q.val (Sum.inr i))) = ω (p.map (q.val ∘ R.canon.symm)) *
      valueJacobian O (fun i => lab (q.val (R.canon.symm i)))
        (fun i => lab (p.map (q.val ∘ R.canon.symm) i)) * signElement O (detSign M)
    simp only [σ]
    rw [dite_eq_left hmem, p.valueForm_eq hv powers hmono himg ε ⟨_, hmem⟩ ht (by
      show _ = lab ∘ p.zpart _
      rw [hcz]
      rfl), ← hεlab]
    rfl
  · ext y
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨_, (hdom q.val).mp q.property, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      have hq : t ∘ R.canon ∈ R.rect.points := by
        rw [hdom]
        convert ht using 1
        funext i
        simp
      refine ⟨⟨t ∘ R.canon, hq⟩, ?_⟩
      change p.map ((t ∘ R.canon) ∘ R.canon.symm) = p.map t
      congr 1
      funext i
      simp

include interpret hv powers reflect neg in
/-- **An object with the identity label is covered**, by the charts of the pieces of a monomial
decomposition of the graph of its volume form. -/
theorem ofSet_cover_exists (hdec : HasFiberedDecompositionWith S (formGraph V ω) (MonomialOn S)) :
    Nonempty (WCover (v := v) (G := G) (JG := JG) (JS := JS) (A := A)
      (MuGammaRVObject.ofSet V hV hnzV ω hω) V) := by
  obtain ⟨N, p, hmono, hdisj, hcover⟩ := hdec
  rw [formGraph_projection] at hcover
  have himg (i : Fin N) : (p i).map '' (p i).domain ⊆ V := fun y hy => by
    have h' : y ∈ ⋃ i, (p i).map '' (p i).domain := mem_iUnion.mpr ⟨i, hy⟩
    rw [hcover] at h'
    exact h'
  choose R g hg using fun i => piece_chart_exists interpret hv powers reflect neg hV hnzV hω (p i)
    (hmono i) (himg i)
  exact ⟨⟨N, R, g, fun i j hij => by
    change Disjoint (g i).image (g j).image
    rw [hg, hg]
    exact hdisj hij, by simp_rw [hg]; exact hcover⟩⟩

end PieceCharts

/-! ### Transport of charts -/

section Transport

variable [Field F] [LinearOrder F] [Module F (Additive (PositiveRV O))]
  [Module F (Additive O.ValueGroupˣ)]
  {J JG JS : Language} [J.Structure K] [J.Structure (Residue O)] [JG.Structure O.ValueGroupˣ]
  [JS.Structure (SignedValueGroup O)] {P : F → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}
  {v : Additive (PositiveRV O) →ₗ[F] Additive O.ValueGroupˣ}
  {G : Submodule F (Additive O.ValueGroupˣ)} {A : Set (SignedValueGroup O)}
  {k : ℕ}

local instance trAdditiveStructure : JG.Structure (Additive O.ValueGroupˣ) :=
  inferInstanceAs (JG.Structure O.ValueGroupˣ)

local instance trSignedStructure : JS.Structure (SignTypeˣ × Additive O.ValueGroupˣ) :=
  inferInstanceAs (JS.Structure (SignedValueGroup O))

local notation "M₀" => canonicalStructure (L := J) O hO.out P

/-- **A chart carried along a map of objects that preserves the labels and the volume forms.** -/
@[expose]
def WChart.transport {R : WRect (S := S) (v := v) (G := G) (JG := JG) (JS := JS) (A := A) k}
    {X Y : MuGammaRVObject M₀ S k} (g : WChart R Y) (Ψ : Y.carrier → X.carrier)
    (hinj : Function.Injective Ψ)
    (hgraph : isRVSet M₀ S {w : Fin Y.arity ⊕ Fin X.arity → RV0 O |
      ∃ y : Y.carrier, y.val = w ∘ Sum.inl ∧ (Ψ y).val = w ∘ Sum.inr})
    (hlabel : ∀ y, (X.label (Ψ y) : Fin k → RV0 O) = Y.label y)
    (hform : ∀ y, X.form (Ψ y) = Y.form y) : WChart R X where
  toFun p := Ψ (g.toFun p)
  injective := hinj.comp g.injective
  graph := definable_rvGraph_comp (M := M₀) (A := S.carrier) g.toFun Ψ g.graph hgraph
  c := g.c
  c_ne := g.c_ne
  M := g.M
  det_ne := g.det_ne
  label p := (hlabel _).trans (g.label p)
  form p := by
    rw [hform, hlabel]
    exact g.form p

theorem WChart.transport_image
    {R : WRect (S := S) (v := v) (G := G) (JG := JG) (JS := JS) (A := A) k}
    {X Y : MuGammaRVObject M₀ S k} (g : WChart R Y) (Ψ : Y.carrier → X.carrier)
    (hinj : Function.Injective Ψ)
    (hgraph : isRVSet M₀ S {w : Fin Y.arity ⊕ Fin X.arity → RV0 O |
      ∃ y : Y.carrier, y.val = w ∘ Sum.inl ∧ (Ψ y).val = w ∘ Sum.inr})
    (hlabel : ∀ y, (X.label (Ψ y) : Fin k → RV0 O) = Y.label y)
    (hform : ∀ y, X.form (Ψ y) = Y.form y) :
    (g.transport Ψ hinj hgraph hlabel hform).image =
      (fun y => (Ψ y).val) '' {y | y.val ∈ g.image} := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨g.toFun p, ⟨p, rfl⟩, rfl⟩
  · rintro ⟨y, ⟨p, hp⟩, rfl⟩
    have e : g.toFun p = y := Subtype.ext hp
    exact ⟨p, by rw [← e]; rfl⟩

end Transport

/-! ### Operations on covers -/

section Operations

variable [Field F] [LinearOrder F] [Module F (Additive (PositiveRV O))]
  [Module F (Additive O.ValueGroupˣ)]
  {J JG JS : Language} [J.Structure K] [J.Structure (Residue O)] [JG.Structure O.ValueGroupˣ]
  [JS.Structure (SignedValueGroup O)] {P : F → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}
  {v : Additive (PositiveRV O) →ₗ[F] Additive O.ValueGroupˣ}
  {G : Submodule F (Additive O.ValueGroupˣ)} {A : Set (SignedValueGroup O)}
  {k : ℕ}

local instance opAdditiveStructure : JG.Structure (Additive O.ValueGroupˣ) :=
  inferInstanceAs (JG.Structure O.ValueGroupˣ)

local instance opSignedStructure : JS.Structure (SignTypeˣ × Additive O.ValueGroupˣ) :=
  inferInstanceAs (JS.Structure (SignedValueGroup O))

local notation "M₀" => canonicalStructure (L := J) O hO.out P

/-- A cover of a part, read as a cover of an equal part. -/
@[expose]
def WCover.congrSet {X : MuGammaRVObject M₀ S k} {X' X'' : Set (Fin X.arity → RV0 O)}
    (C : WCover (v := v) (G := G) (JG := JG) (JS := JS) (A := A) X X') (h : X' = X'') :
    WCover (v := v) (G := G) (JG := JG) (JS := JS) (A := A) X X'' :=
  ⟨C.n, C.rect, C.chart, C.disjoint, C.cover.trans h⟩

theorem WCover.chart_image_subset {X : MuGammaRVObject M₀ S k} {X' : Set (Fin X.arity → RV0 O)}
    (C : WCover (v := v) (G := G) (JG := JG) (JS := JS) (A := A) X X') (i : Fin C.n) :
    (C.chart i).image ⊆ X' := fun x hx =>
  (Set.ext_iff.mp C.cover x).mp (mem_iUnion.mpr ⟨i, hx⟩)

/-- **The cover of a disjoint union** given by covers of the parts. -/
@[expose]
def WCover.sigma {X : MuGammaRVObject M₀ S k} {ι : Type*} [Fintype ι]
    {B : ι → Set (Fin X.arity → RV0 O)}
    (C : ∀ t, WCover (v := v) (G := G) (JG := JG) (JS := JS) (A := A) X (B t))
    (hdisj : Pairwise fun t t' => Disjoint (B t) (B t')) :
    WCover (v := v) (G := G) (JG := JG) (JS := JS) (A := A) X (⋃ t, B t) :=
  (WCover.ofFamily (fun a : Σ t, Fin (C t).n => (C a.1).rect a.2)
    (fun a => (C a.1).chart a.2) (by
      rintro ⟨t, i⟩ ⟨t', i'⟩ ne
      by_cases ht : t = t'
      · subst ht
        exact (C t).disjoint (fun e => ne (congrArg (Sigma.mk t) e))
      · exact (hdisj ht).mono ((C t).chart_image_subset i) ((C t').chart_image_subset i'))).congrSet
    (by
      ext x
      simp only [mem_iUnion]
      constructor
      · rintro ⟨⟨t, i⟩, h⟩
        exact ⟨t, (C t).chart_image_subset i h⟩
      · rintro ⟨t, h⟩
        obtain ⟨i, hi⟩ := mem_iUnion.mp ((Set.ext_iff.mp (C t).cover x).mpr h)
        exact ⟨⟨t, i⟩, hi⟩)

/-- **A cover carried along a map of objects** that preserves the labels and the volume forms. -/
@[expose]
def WCover.transport {X Y : MuGammaRVObject M₀ S k} {Y' : Set (Fin Y.arity → RV0 O)}
    (C : WCover (v := v) (G := G) (JG := JG) (JS := JS) (A := A) Y Y') (Ψ : Y.carrier → X.carrier)
    (hinj : Function.Injective Ψ)
    (hgraph : isRVSet M₀ S {w : Fin Y.arity ⊕ Fin X.arity → RV0 O |
      ∃ y : Y.carrier, y.val = w ∘ Sum.inl ∧ (Ψ y).val = w ∘ Sum.inr})
    (hlabel : ∀ y, (X.label (Ψ y) : Fin k → RV0 O) = Y.label y)
    (hform : ∀ y, X.form (Ψ y) = Y.form y) :
    WCover (v := v) (G := G) (JG := JG) (JS := JS) (A := A) X
      ((fun y => (Ψ y).val) '' {y | y.val ∈ Y'}) where
  n := C.n
  rect := C.rect
  chart i := (C.chart i).transport Ψ hinj hgraph hlabel hform
  disjoint i j hij := Set.disjoint_left.mpr fun x hx hx' => by
    obtain ⟨y, hy, rfl⟩ := (Set.ext_iff.mp (WChart.transport_image (C.chart i) Ψ hinj hgraph hlabel
      hform) x).mp hx
    obtain ⟨y', hy', e⟩ := (Set.ext_iff.mp (WChart.transport_image (C.chart j) Ψ hinj hgraph hlabel
      hform) _).mp hx'
    have e' : y' = y := hinj (Subtype.ext e)
    subst e'
    exact Set.disjoint_left.mp (C.disjoint hij) hy hy'
  cover := by
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      obtain ⟨y, hy, rfl⟩ := (Set.ext_iff.mp (WChart.transport_image (C.chart i) Ψ hinj hgraph hlabel
        hform) x).mp hi
      exact ⟨y, C.chart_image_subset i hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp ((Set.ext_iff.mp C.cover y.val).mpr hy)
      exact ⟨i, (Set.ext_iff.mp (WChart.transport_image (C.chart i) Ψ hinj hgraph hlabel hform)
        _).mpr ⟨y, hi, rfl⟩⟩

end Operations

/-! ### Existence -/

section Existence

variable [Field F] [LinearOrder F] [Module F (Additive (PositiveRV O))]
  [Module F (Additive O.ValueGroupˣ)]
  {J JG JS : Language} [J.Structure K] [J.Structure (Residue O)] [JG.Structure O.ValueGroupˣ]
  [JS.Structure (SignedValueGroup O)] {P : F → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}
  {v : Additive (PositiveRV O) →ₗ[F] Additive O.ValueGroupˣ}
  {G : Submodule F (Additive O.ValueGroupˣ)} {A : Set (SignedValueGroup O)}
  {k : ℕ}

local instance exAdditiveStructure : JG.Structure (Additive O.ValueGroupˣ) :=
  inferInstanceAs (JG.Structure O.ValueGroupˣ)

local instance exSignedStructure : JS.Structure (SignTypeˣ × Additive O.ValueGroupˣ) :=
  inferInstanceAs (JS.Structure (SignedValueGroup O))

local notation "M₀" => canonicalStructure (L := J) O hO.out P

variable (interpret : SignedInterpretation (J := JG) (H := JS) (G : Set (Additive O.ValueGroupˣ)) A)
  (hv : ∀ x, v x = Additive.ofMul (positiveValueMap O x.toMul))
  (powers : ∀ e (x : Additive (PositiveRV O)), positiveRVToRV0 O (e • x).toMul =
    P e (positiveRVToRV0 O x.toMul))
  (reflect : ∀ {k} {D : Set (Fin k → SignedValueGroup O)},
    isRVSet (canonicalStructure (L := J) O hO.out P) S
      (sharp (canonicalStructure (L := J) O hO.out P) (signedLabel O hO.out) D) →
    A.Definable JS D)
  (neg : rv O (-1) ∈ S.carrier .rv)
  (sat : RVCountableSaturation S)
  (decomp : ∀ {n : ℕ} (V : Set (Fin n → RV0 O)) (ω : (Fin n → RV0 O) → SignedValueGroup O),
    isRVSet (canonicalStructure (L := J) O hO.out P) S {w : Fin n ⊕ Fin 1 → RV0 O |
      w ∘ Sum.inl ∈ V ∧ signedValue O hO.out (w (.inr 0)) = ω (w ∘ Sum.inl)} →
    (∀ x ∈ V, ∀ i, x i ≠ 0) → HasFiberedDecompositionWith S (formGraph V ω) (MonomialOn S))

include interpret hv powers reflect neg decomp in
/-- **A part of an object with an injective label is covered**, through the image of the label. -/
theorem exists_cover_injective (X : MuGammaRVObject M₀ S k) {Q : Set (Fin X.arity → RV0 O)}
    (hQ : isRVSet M₀ S Q) (hQX : Q ⊆ X.carrier)
    (hinj : Function.Injective fun x : (X.restrict Q hQ hQX).carrier =>
      ((X.restrict Q hQ hQX).label x : Fin k → RV0 O)) :
    Nonempty (WCover (v := v) (G := G) (JG := JG) (JS := JS) (A := A) X Q) := by
  classical
  let W := X.restrict Q hQ hQX
  let L := range fun x : W.carrier => (W.label x : Fin k → RV0 O)
  have hL : isRVSet M₀ S L := definable_range_of_rvGraph W.label W.graph
  have hnzL : ∀ y ∈ L, ∀ i, y i ≠ 0 := by
    rintro _ ⟨x, rfl⟩ i
    exact label_ne_zero W.toRVObject x i
  have hωL := W.isRVSet_imageForm hinj
  obtain ⟨CY⟩ := ofSet_cover_exists (v := v) (G := G) (JG := JG) (A := A) interpret hv powers
    reflect neg hL hnzL hωL (decomp L W.imageForm hωL hnzL)
  let Y := MuGammaRVObject.ofSet L hL hnzL W.imageForm hωL
  let Ψ : Y.carrier → X.carrier := fun y =>
    ⟨(y.property.choose : W.carrier).val, hQX (y.property.choose : W.carrier).property⟩
  have hΨl (y : Y.carrier) : (W.label (y.property.choose : W.carrier) : Fin k → RV0 O) = y.val :=
    y.property.choose_spec
  have hΨinj : Function.Injective Ψ := by
    intro y y' h
    have h1 : (y.property.choose : W.carrier) = y'.property.choose :=
      Subtype.ext (by have e := congrArg Subtype.val h; exact e)
    apply Subtype.ext
    rw [← hΨl y, ← hΨl y', h1]
  have hlabel (y : Y.carrier) : (X.label (Ψ y) : Fin k → RV0 O) = Y.label y := hΨl y
  have hform (y : Y.carrier) : X.form (Ψ y) = Y.form y := by
    change X.form ⟨_, _⟩ = W.imageForm y.val
    have e := W.imageForm_label hinj (y.property.choose : W.carrier)
    rw [hΨl y] at e
    exact e.symm
  have hgraph : isRVSet M₀ S {w : Fin Y.arity ⊕ Fin X.arity → RV0 O |
      ∃ y : Y.carrier, y.val = w ∘ Sum.inl ∧ (Ψ y).val = w ∘ Sum.inr} := by
    have hX : isRVSet M₀ S {w : Fin X.arity ⊕ Fin k → RV0 O | ∃ x : X.carrier,
        x.val = w ∘ Sum.inl ∧ X.label x = w ∘ Sum.inr} := X.graph
    have h := isRVSet_inter (isRVSet_precomp (M := M₀) (S := S)
      (Sum.swap : Fin X.arity ⊕ Fin k → Fin k ⊕ Fin X.arity) hX)
      (isRVSet_precomp (M := M₀) (S := S) (Sum.inr : Fin X.arity → Fin k ⊕ Fin X.arity) hQ)
    refine (congrArg (isRVSet M₀ S) (Set.ext fun w => ?_)).mpr h
    constructor
    · rintro ⟨y, hy, hΨ⟩
      refine ⟨⟨Ψ y, hΨ, ?_⟩, ?_⟩
      · show (X.label (Ψ y) : Fin k → RV0 O) = w ∘ Sum.inl
        rw [hlabel, ← hy]
        rfl
      · change w ∘ Sum.inr ∈ Q
        rw [← hΨ]
        exact (y.property.choose : W.carrier).property
    · rintro ⟨⟨x, hx, hxl⟩, hq⟩
      change w ∘ Sum.inr ∈ Q at hq
      have hxQ : x.val ∈ Q := by rw [hx]; exact hq
      let x' : W.carrier := ⟨x.val, hxQ⟩
      have hx'l : (W.label x' : Fin k → RV0 O) = w ∘ Sum.inl := by
        change (X.label ⟨x.val, hQX hxQ⟩ : Fin k → RV0 O) = _
        rw [show (⟨x.val, hQX hxQ⟩ : X.carrier) = x from Subtype.ext rfl]
        exact hxl
      refine ⟨⟨w ∘ Sum.inl, ⟨x', hx'l⟩⟩, rfl, ?_⟩
      have h1 : ((⟨w ∘ Sum.inl, ⟨x', hx'l⟩⟩ : Y.carrier).property.choose : W.carrier) = x' :=
        hinj ((hΨl ⟨w ∘ Sum.inl, ⟨x', hx'l⟩⟩).trans hx'l.symm)
      change ((⟨w ∘ Sum.inl, ⟨x', hx'l⟩⟩ : Y.carrier).property.choose : W.carrier).val = _
      rw [h1]
      exact hx
  refine ⟨(CY.transport Ψ hΨinj hgraph hlabel hform).congrSet ?_⟩
  ext x
  constructor
  · rintro ⟨y, -, rfl⟩
    exact (y.property.choose : W.carrier).property
  · intro hx
    let x' : W.carrier := ⟨x, hx⟩
    refine ⟨⟨W.label x', ⟨x', rfl⟩⟩, ⟨x', rfl⟩, ?_⟩
    have h1 : ((⟨W.label x', ⟨x', rfl⟩⟩ : Y.carrier).property.choose : W.carrier) = x' :=
      hinj (hΨl _)
    change ((⟨W.label x', ⟨x', rfl⟩⟩ : Y.carrier).property.choose : W.carrier).val = x
    rw [h1]

include interpret hv powers reflect neg sat decomp in
/-- **Every definable part of an object of `μΓRV[k]` has a cover.** -/
theorem exists_cover (X : MuGammaRVObject M₀ S k) {B : Set (Fin X.arity → RV0 O)}
    (hB : isRVSet M₀ S B) (hBX : B ⊆ X.carrier) :
    Nonempty (WCover (v := v) (G := G) (JG := JG) (JS := JS) (A := A) X B) := by
  classical
  let Z := X.restrict B hB hBX
  let _ := rvLinearOrder O hO.out
  let lt (x y : Fin Z.arity → RV0 O) := toLex x < toLex y
  have hlt := canonical_lex_definable (J := J) O hO.out P S (n := Z.arity)
  obtain ⟨N, hdisjT, hcoverT⟩ := Z.tag_partition lt (fun D hD hanti hne => sat D hD hanti hne)
  have hQ (t : Fin N) : isRVSet M₀ S (Z.tagPiece lt t.val) := Z.tagPiece_definable lt hlt t.val
  have hQB (t : Fin N) : Z.tagPiece lt t.val ⊆ B := fun _ h => h.1
  have hinj (t : Fin N) := Z.tagPiece_injective lt (fun a b => lt_trans a b) (fun _ => lt_irrefl _)
    (fun a b ne => lt_or_gt_of_ne (fun he => ne (toLex.injective he))) t.val
  have piece (t : Fin N) : Nonempty (WCover (v := v) (G := G) (JG := JG) (JS := JS) (A := A) X
      (Z.tagPiece lt t.val)) :=
    exists_cover_injective interpret hv powers reflect neg decomp X (hQ t)
      ((hQB t).trans hBX) (hinj t)
  exact ⟨(WCover.sigma (fun t => Classical.choice (piece t)) fun t t' h => hdisjT h).congrSet
    hcoverT⟩

end Existence

end IntegrationTCVF.Section3
