module

public import TCVFSection3.MonomialPieces
public import TCVFSection3.Proposition323
import all Section4.SignedRectangleFactors

/-!
# Doubly bounded pieces of Lemma 3.17

The paper's lemma that the definable images of doubly bounded sets are doubly bounded, in the form
used for Remark 3.27 and Proposition 3.31: on a piece of the decomposition of Lemma 3.17 the map is
monomial, `ρ(t)_i = c_i Π_j P(M_ij)(t_j)` with `det M ≠ 0`, so in the additive coordinates
`u = |vrv|` it is affine, `u(ρ t) = M u(t) + u(c)` (`MonomialOn.labelValue_map`), and
`u(t) = M⁻¹ (u(ρ t) - u(c))` (`MonomialOn.labelValue_eq_inv`). Hence if the image is doubly
bounded so is the domain (`MonomialOn.values_bounded`), and the value set `I` of a piece of a
doubly bounded object is doubly bounded (`FiberedPiece.valueLabels_bounded`).
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5 FirstOrder Set

variable {K F : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]

section Pieces

variable [Field F] [Module F (Additive (PositiveRV O))] [Module F (Additive O.ValueGroupˣ)]
  {J : Language} [J.Structure K] [J.Structure (Residue O)]
  {P : F → RV0 O → RV0 O} {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}
  {v : Additive (PositiveRV O) →ₗ[F] Additive O.ValueGroupˣ}
  (hv : ∀ x, v x = Additive.ofMul (positiveValueMap O x.toMul))
  (powers : ∀ e (x : Additive (PositiveRV O)), positiveRVToRV0 O (e • x).toMul =
    P e (positiveRVToRV0 O x.toMul))

local notation "lab" => signedLabel O hO.out

variable (O) in
/-- The additive value `|vrv(x)|` of a leading term, in `|Γ|`. -/
@[expose]
def labelValue (x : RV0 O) : Additive O.ValueGroupˣ := Additive.ofMul (signedLabel O hO.out x).2

theorem labelValue_mul {s t : RV0 O} (hs : s ≠ 0) (ht : t ≠ 0) :
    labelValue O (s * t) = labelValue O s + labelValue O t := by
  unfold labelValue
  rw [signedLabel_mul' hs ht, Prod.snd_mul, ofMul_mul]

theorem labelValue_prod {n : ℕ} {t : Fin n → RV0 O} (ht : ∀ i, t i ≠ 0) :
    labelValue O (∏ i, t i) = ∑ i, labelValue O (t i) := by
  unfold labelValue
  rw [signedLabel_prod _ fun i _ => ht i, Prod.snd_prod, ofMul_prod]

include hv powers in
/-- `|vrv(P(e)(a))| = e |vrv(a)|` for a positive `a`. -/
theorem labelValue_power (e : F) {a : RV0 O} (ha : IsPositiveRV O a) :
    labelValue O (P e a) = e • labelValue O a := by
  obtain ⟨x, rfl⟩ := exists_positiveRV_of_positive O ha
  have hlab (y : PositiveRV O) :
      lab (positiveRVToRV0 O y) = positiveValueLabel O (v (Additive.ofMul y)) := by
    rw [hv]
    exact signedLabel_code O hO.out y
  have hP : P e (positiveRVToRV0 O x) = positiveRVToRV0 O (e • Additive.ofMul x).toMul := by
    have h := powers e (Additive.ofMul x)
    rw [toMul_ofMul] at h
    exact h.symm
  unfold labelValue
  rw [hP, hlab, hlab, ofMul_toMul, map_smul]
  rfl

include hv powers in
/-- **A monomial map is affine in the additive values**: `u(ρ t)_i = u(c_i) + Σ_j M_ij u(t_j)`. -/
theorem MonomialOn.labelValue_map {n : ℕ} {D : Set (Fin n → RV0 O)}
    {ρ : (Fin n → RV0 O) → Fin n → RV0 O} {M : Matrix (Fin n) (Fin n) F} {c : Fin n → RV0 O}
    (hpos : ∀ t ∈ D, ∀ i, IsPositiveRV O (t i)) (hc0 : ∀ i, c i ≠ 0)
    (hρ : ∀ t ∈ D, ρ t = fun i => c i * ∏ j, P (M i j) (t j)) {t : Fin n → RV0 O} (ht : t ∈ D)
    (i : Fin n) : labelValue O (ρ t i) = labelValue O (c i) + ∑ j, M i j • labelValue O (t j) := by
  have hPne (j : Fin n) : P (M i j) (t j) ≠ 0 :=
    (isPositiveRV_power powers (M i j) (hpos t ht j)).ne_zero
  rw [hρ t ht, labelValue_mul (hc0 i) (Finset.prod_ne_zero_iff.mpr fun j _ => hPne j),
    labelValue_prod hPne]
  congr 1
  exact Finset.sum_congr rfl fun j _ => labelValue_power hv powers (M i j) (hpos t ht j)

include hv powers in
/-- **The inverse of a monomial map in the additive values**: `u(t) = M⁻¹ (u(ρ t) - u(c))`. -/
theorem MonomialOn.labelValue_eq_inv {n : ℕ} {D : Set (Fin n → RV0 O)}
    {ρ : (Fin n → RV0 O) → Fin n → RV0 O} {M : Matrix (Fin n) (Fin n) F} {c : Fin n → RV0 O}
    (hdet : M.det ≠ 0) (hpos : ∀ t ∈ D, ∀ i, IsPositiveRV O (t i)) (hc0 : ∀ i, c i ≠ 0)
    (hρ : ∀ t ∈ D, ρ t = fun i => c i * ∏ j, P (M i j) (t j)) {t : Fin n → RV0 O} (ht : t ∈ D)
    (j : Fin n) :
    labelValue O (t j) = ∑ i, M⁻¹ j i • (labelValue O (ρ t i) - labelValue O (c i)) := by
  have hinv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdet)
  have e (i : Fin n) : labelValue O (ρ t i) - labelValue O (c i) =
      ∑ l, M i l • labelValue O (t l) := by
    rw [MonomialOn.labelValue_map hv powers hpos hc0 hρ ht i, add_sub_cancel_left]
  simp only [e, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  have h1 (l : Fin n) : ∑ i, M⁻¹ j i * M i l = (M⁻¹ * M) j l := (Matrix.mul_apply).symm
  simp only [h1, hinv, Matrix.one_apply]
  simp [ite_smul, Finset.sum_ite_eq]

variable [LinearOrder F] [IsStrictOrderedRing F] [IsStrictOrderedModule F (Additive O.ValueGroupˣ)]

include hv powers in
/-- **If the image of a monomial map with `det M ≠ 0` is doubly bounded, so is its domain.** -/
theorem MonomialOn.values_bounded {n : ℕ} {D : Set (Fin n → RV0 O)}
    {ρ : (Fin n → RV0 O) → Fin n → RV0 O} (hmono : MonomialOn S D ρ) {γ : Additive O.ValueGroupˣ}
    (hγ : ∀ t ∈ D, ∀ i, |labelValue O (ρ t i)| ≤ γ) :
    ∃ β : Additive O.ValueGroupˣ, ∀ t ∈ D, ∀ j, |labelValue O (t j)| ≤ β := by
  obtain ⟨hpos, M, c, hdet, -, hc0, hρ⟩ := hmono
  let B : Fin n → Fin n → Additive O.ValueGroupˣ := fun j i =>
    |M⁻¹ j i| • (max γ 0 + |labelValue O (c i)|)
  have hB (j i : Fin n) : 0 ≤ B j i :=
    smul_nonneg (abs_nonneg _) (add_nonneg (le_max_right _ _) (abs_nonneg _))
  refine ⟨∑ j, ∑ i, B j i, fun t ht j => ?_⟩
  rw [MonomialOn.labelValue_eq_inv hv powers hdet hpos hc0 hρ ht j]
  have hterm (i : Fin n) : |M⁻¹ j i • (labelValue O (ρ t i) - labelValue O (c i))| ≤ B j i := by
    rw [abs_smul]
    exact smul_le_smul_of_nonneg_left ((abs_sub _ _).trans
      (add_le_add ((hγ t ht i).trans (le_max_left _ _)) le_rfl)) (abs_nonneg _)
  calc |∑ i, M⁻¹ j i • (labelValue O (ρ t i) - labelValue O (c i))|
      ≤ ∑ i, |M⁻¹ j i • (labelValue O (ρ t i) - labelValue O (c i))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, B j i := Finset.sum_le_sum fun i _ => hterm i
    _ ≤ ∑ j', ∑ i, B j' i := Finset.single_le_sum (f := fun j' => ∑ i, B j' i)
        (fun j' _ => Finset.sum_nonneg fun i _ => hB j' i) (Finset.mem_univ j)

variable {A : Set (SignedValueGroup O)} {n : ℕ} {V : Set (Fin n → RV0 O)}
  {ω : (Fin n → RV0 O) → SignedValueGroup O}

include hv powers in
/-- **The value set of a monomial piece of a doubly bounded set is doubly bounded.** -/
theorem FiberedPiece.valueLabels_bounded
    {p : FiberedPiece S (formGraph V ω)} (hmono : MonomialOn S p.domain p.map)
    (himg : p.map '' p.domain ⊆ V) {γ : Additive O.ValueGroupˣ}
    (hV : ∀ y ∈ V, ∀ i, |labelValue O (y i)| ≤ γ) :
    ∃ β : Additive O.ValueGroupˣ, ∀ δ ∈ p.valueLabels, ∀ j, |Additive.ofMul (δ j).2| ≤ β := by
  obtain ⟨β, hβ⟩ := hmono.values_bounded hv powers fun t ht i => hV _ (himg ⟨t, ht, rfl⟩) i
  refine ⟨β, fun δ hδ j => ?_⟩
  obtain ⟨t, ht, rfl⟩ := hδ
  exact hβ t ht _

end Pieces

end IntegrationTCVF.Section3

/-!
# Definition 3.26 · Doubly bounded objects

A set in `RV` is doubly bounded when the values of its points lie in a box `[-γ, γ]^n` of `|Γ|`;
an object `(U, f, ω)` of `μΓRV[k]` is doubly bounded when `f(U)` is
(`MuGammaRVObject.IsDoublyBounded`). The doubly bounded objects form the full subcategory
`μΓRV^db[*]` (`muGammaRVdb`). It is closed under restrictions to definable subsets and products
and contains the objects of degree `0` (`muGammaRVdbProducts`), and it contains `μΓRES[*]`: the
labels of a residue object take finitely many values
(`MuGammaRVObject.isDoublyBounded_of_isResidue`,
from Lemma 3.16). The inclusions give the homomorphisms `K₊ μΓRES[*] → K₊ μΓRV^db[*]`
(`resToDB`) and `K μΓRV^db[*] → K μΓRV[*]` (`dbToRV`).
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5 FirstOrder Set

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]

section General

variable {L : Language} {E : Type*} {M : SortedStructure L E (CanonicalSort O)}
  {S : SortedSubstructure M}

/-- **Definition 3.26**: an object `(U, f, ω)` of `μΓRV[k]` is *doubly bounded* when `f(U)` is: the
values `|vrv|` of the coordinates of its labels lie in `[-γ, γ]` for some `γ ∈ |Γ|`. -/
@[expose]
def MuGammaRVObject.IsDoublyBounded {k : ℕ} (U : MuGammaRVObject M S k) : Prop :=
  ∃ γ : Additive O.ValueGroupˣ, ∀ (x : U.carrier) (j : Fin k),
    |Additive.ofMul (signedLabel O hO.out (U.label x j)).2| ≤ γ

variable (M S) in
/-- The presentation of `K₊ μΓRV^db[*]` (Definition 3.26). -/
@[expose]
def muGammaRVdb : GradedScissors :=
  (muGammaRV M S).full fun U => MuGammaRVObject.IsDoublyBounded U

theorem MuGammaRVObject.restrict_isDoublyBounded {k : ℕ} {U : MuGammaRVObject M S k}
    (hU : U.IsDoublyBounded) (A : Set (Fin U.arity → RV0 O)) (hA : isRVSet M S A)
    (hAU : A ⊆ U.carrier) : (U.restrict A hA hAU).IsDoublyBounded :=
  let ⟨γ, h⟩ := hU
  ⟨γ, fun x j => h ⟨x.val, hAU x.property⟩ j⟩

/-- The objects of degree `0` are doubly bounded. -/
theorem MuGammaRVObject.isDoublyBounded_of_degree_zero (U : MuGammaRVObject M S 0) :
    U.IsDoublyBounded :=
  ⟨0, fun _ j => j.elim0⟩

/-- An object whose labels take finitely many signed values is doubly bounded. -/
theorem MuGammaRVObject.isDoublyBounded_of_finite {k : ℕ} (U : MuGammaRVObject M S k)
    (h : (Set.range fun x : U.carrier => fun j => signedLabel O hO.out (U.label x j)).Finite) :
    U.IsDoublyBounded := by
  obtain ⟨γ, hγ⟩ := ((h.prod (Set.finite_univ (α := Fin k))).image
    fun p : (Fin k → SignedValueGroup O) × Fin k => |Additive.ofMul (p.1 p.2).2|).bddAbove
  exact ⟨γ, fun x j => hγ ⟨(_, j), ⟨⟨x, rfl⟩, Set.mem_univ _⟩, rfl⟩⟩

end General

section Canonical

variable {L : Language} [L.Structure K] [L.Structure (Residue O)] {E : Type*}
  {P : E → RV0 O → RV0 O} {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

/-- A product of doubly bounded objects is doubly bounded. -/
theorem MuGammaRVObject.prod_isDoublyBounded {k l : ℕ} {U : MuGammaRVObject M₀ S k}
    {V : MuGammaRVObject M₀ S l} (hU : U.IsDoublyBounded) (hV : V.IsDoublyBounded) :
    (U.prod V).IsDoublyBounded := by
  obtain ⟨γ, hγ⟩ := hU
  obtain ⟨δ, hδ⟩ := hV
  refine ⟨max γ δ, fun x d => ?_⟩
  obtain ⟨d, rfl⟩ := finSumFinEquiv.surjective d
  rcases d with a | a
  · rw [prod_label_inl]
    exact (hγ _ a).trans (le_max_left _ _)
  · rw [prod_label_inr]
    exact (hδ _ a).trans (le_max_right _ _)

variable (laws : OrdinaryRVProjectionLaws (canonicalStructure (L := L) O hO.out P))
  (sat : RVCountableSaturation S)

/-- The products of `μΓRV^db`: it is closed under products and restrictions to definable subsets
and contains the point with the volume form `1`, so the homogeneous part of degree `k` of
`K μΓRV^db[*]` is the Grothendieck group of `μΓRV^db[k]`. -/
@[expose]
def muGammaRVdbProducts : (muGammaRVdb M₀ S).LevelProducts :=
  muGammaRVFullProducts laws sat (fun U => MuGammaRVObject.IsDoublyBounded U)
    (fun hU hV => MuGammaRVObject.prod_isDoublyBounded hU hV)
    (fun A hA hAU hU => MuGammaRVObject.restrict_isDoublyBounded hU A hA hAU)
    (MuGammaRVObject.isDoublyBounded_of_degree_zero _)

variable (T : RVValueSection O)
  (separate : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)),
    isRVSet (canonicalStructure (L := L) O hO.out P) S D →
    SeparatedSets (fun _ => True) (fun _ => True)
      {w : (I → O.ValueGroupˣ) × (I → Residue O) | (fun i => T.join (w.1 i) (w.2 i)) ∈ D})
  (witness : ∀ {n} (D : Set (Fin n → RV0 O)),
    isRVSet (canonicalStructure (L := L) O hO.out P) S D → D.Nonempty →
    ∃ x ∈ D, ∀ i, x i ∈ S.carrier .rv)

include separate witness in
/-- **`μΓRES[k] ⊆ μΓRV^db[k]`**: by Lemma 3.16, the labels of a residue object take finitely many
signed values. -/
theorem MuGammaRVObject.isDoublyBounded_of_isResidue {k : ℕ} (W : MuGammaRVObject M₀ S k)
    (hW : W.IsResidue) : W.IsDoublyBounded := by
  classical
  obtain ⟨n, Q, -, -, hcover, hconst⟩ := exists_formLabel_partition T separate witness W hW
  apply W.isDoublyBounded_of_finite
  let pick : Fin n → Fin k → SignedValueGroup O := fun i =>
    if h : ∃ x : W.carrier, x.val ∈ Q i then fun j => signedLabel O hO.out (W.label h.choose j)
    else 1
  refine (Set.finite_range pick).subset ?_
  rintro _ ⟨x, rfl⟩
  have hx : x.val ∈ ⋃ i, Q i := by
    rw [hcover]
    exact x.property
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  have h : ∃ y : W.carrier, y.val ∈ Q i := ⟨x, hi⟩
  refine ⟨i, ?_⟩
  change (if h : ∃ x : W.carrier, x.val ∈ Q i then
    fun j => signedLabel O hO.out (W.label h.choose j) else 1) = _
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact (hconst i h.choose x h.choose_spec hi).2

/-- **`K₊ μΓRES[*] → K₊ μΓRV^db[*]`**, induced by the inclusion. -/
@[expose]
def resToDB : (muGammaRES M₀ S).Semiring →+* (muGammaRVdb M₀ S).Semiring :=
  GradedScissors.semiringMap (muGammaRES M₀ S) (muGammaRVdb M₀ S)
    (fun U => ⟨U.1, U.1.isDoublyBounded_of_isResidue T separate witness U.2⟩) id id id id id

theorem resToDB_cls {k : ℕ} (U : (muGammaRES M₀ S).Obj k) :
    resToDB T separate witness ((muGammaRES M₀ S).cls U) =
      (muGammaRVdb M₀ S).cls ⟨U.1, U.1.isDoublyBounded_of_isResidue T separate witness U.2⟩ :=
  GradedScissors.semiringMap_cls (muGammaRES M₀ S) (muGammaRVdb M₀ S)
    (fun U => ⟨U.1, U.1.isDoublyBounded_of_isResidue T separate witness U.2⟩) id id id id id U

/-- The inclusion `K₊ μΓRV^db[*] → K₊ μΓRV[*]` on classes. -/
theorem dbInclusion_cls {k : ℕ} (U : (muGammaRVdb M₀ S).Obj k) :
    GradedScissors.fullInclusion (muGammaRV M₀ S) (fun U => MuGammaRVObject.IsDoublyBounded U)
      ((muGammaRVdb M₀ S).cls U) = (muGammaRV M₀ S).cls U.1 :=
  GradedScissors.fullInclusion_cls (muGammaRV M₀ S) (fun U => MuGammaRVObject.IsDoublyBounded U) U

/-- The inclusions `μΓRES ⊆ μΓRV^db ⊆ μΓRV` compose to the inclusion `μΓRES ⊆ μΓRV`. -/
theorem dbInclusion_comp_resToDB :
    (GradedScissors.fullInclusion (muGammaRV M₀ S)
      (fun U => MuGammaRVObject.IsDoublyBounded U)).comp (resToDB T separate witness) =
      GradedScissors.fullInclusion (muGammaRV M₀ S) (fun U => MuGammaRVObject.IsResidue U) :=
  GradedScissors.semiringHom_ext _ fun U =>
    (congrArg (GradedScissors.fullInclusion (muGammaRV M₀ S)
      (fun U => MuGammaRVObject.IsDoublyBounded U)) (resToDB_cls T separate witness U)).trans
      ((dbInclusion_cls _).trans (resInclusion_cls U).symm)

/-- **`K μΓRV^db[*] → K μΓRV[*]`**, induced by the inclusion. -/
@[expose]
def dbToRV : (muGammaRVdb M₀ S).Ring →+* (muGammaRV M₀ S).Ring :=
  GradedScissors.ringMap (muGammaRVdb M₀ S) (muGammaRV M₀ S) (fun U => U.1) id id id id id

theorem dbToRV_rcls {k : ℕ} (U : (muGammaRVdb M₀ S).Obj k) :
    dbToRV ((muGammaRVdb M₀ S).rcls U) = (muGammaRV M₀ S).rcls U.1 :=
  GradedScissors.ringMap_rcls (muGammaRVdb M₀ S) (muGammaRV M₀ S) (fun U => U.1) id id id id id U

/-- `K₊ μΓRV^db[*] → K μΓRV^db[*] → K μΓRV[*]` is `K₊ μΓRV^db[*] → K₊ μΓRV[*] → K μΓRV[*]`. -/
theorem dbToRV_toRing (x : (muGammaRVdb M₀ S).Semiring) :
    dbToRV ((muGammaRVdb M₀ S).toRing x) =
      (muGammaRV M₀ S).toRing (GradedScissors.fullInclusion (muGammaRV M₀ S)
        (fun U => MuGammaRVObject.IsDoublyBounded U) x) := by
  have h : (dbToRV (S := S)).comp (muGammaRVdb M₀ S).toRing =
      ((muGammaRV M₀ S).toRing).comp (GradedScissors.fullInclusion (muGammaRV M₀ S)
        (fun U => MuGammaRVObject.IsDoublyBounded U)) :=
    GradedScissors.semiringHom_ext _ fun U => by
      change dbToRV ((muGammaRVdb M₀ S).toRing ((muGammaRVdb M₀ S).cls U)) =
        (muGammaRV M₀ S).toRing (GradedScissors.fullInclusion (muGammaRV M₀ S)
          (fun U => MuGammaRVObject.IsDoublyBounded U) ((muGammaRVdb M₀ S).cls U))
      rw [GradedScissors.toRing_cls, dbToRV_rcls, dbInclusion_cls, GradedScissors.toRing_cls]
  exact RingHom.congr_fun h x

end Canonical

end IntegrationTCVF.Section3
