module

public import TCVFSection3.LocalBijection
public import TCVFSection3.ResidueRays
public import TCVFSection3.ResidueReflections
public import TCVFSection3.StrictPartials
import all Section2.ResidueTopology
import all Section3.TorsorRegularity

/-!
# Remark 3.9 · Differentiable pieces of `F†`

For a morphism `F : (U, f) → (V, g)` of `RV[k]`, the correspondence `F†` is the union of the graphs
of finitely many pairwise disjoint definable bijections `F†_i` such that `F†_i` is differentiable
at every point of its domain whenever that domain has `RV`-dimension `k`
(`exists_rvCorrespondence_differentiable_pieces`).

Differentiability is that of §2.3. At a point `u` with nonzero coordinates, a map `φ` between sets
in `RV` induces the map `φ*(s) = φ(u s) / φ(u)` between the multiplicative translations by `u` and
`φ(u)`; read in residue coordinates near `1` this is `normalizedMap`. The map `φ` is
*differentiable at `u`* with normalized derivative `D` when `φ*` is differentiable at `1` with
derivative `D` (`HasNormalizedDerivative`): `φ*(s) = φ*(1) + D (s - 1) + o(|s - 1|)`. The entries of
`D` are then the normalized partial derivatives (`HasNormalizedDerivative.hasNormalizedPartials`),
so `det D` is the normalized Jacobian. At a point of a correspondence, `φ` is its local function
(`IsLocalFunctionAt`).

* **Generic differentiability** (`exists_hasNormalizedDerivative`): a map with a definable graph
  and nonzero values on a definable set of tuples with nonzero coordinates is differentiable at
  some point of every nonempty open subset of its domain. A box is cut into finitely many value
  classes of the map, one of which has nonempty interior; there the map is a map of residue
  torsors, `C¹` in residue charts off a set of smaller dimension by the first paper's generic
  smoothness (`TorsorGenericSmoothness`). A definable `C¹` map of the residue field has strict
  partial derivatives, by the mean value theorem for definable functions of one variable
  (`OrderJetOn.hasStrictPartialsAt`), hence is differentiable, and differentiability in residue
  charts gives differentiability in the sense of §2.3 (`hasNormalizedDerivative_of_torChart`).
* **Definability of the differentiability locus** (`isRVSet_derivLocus`): the points where a map
  with a definable graph is differentiable form a definable set. Differentiability of a coordinate
  of `φ*` at `1` is an `ε`-`δ` condition in the residue field; its ordered-field part is the
  embedding in `RV` of a residue-field set defined without parameters (`isRVSet_embedded`), and the
  values of `φ*` enter through its graph (`isRVSet_normalizedValue`).
* **Refinement** (`exists_differentiable_refinement`): a definable bijection graph is cut into the
  part over the interior of its differentiability locus, an open set on which it is
  differentiable everywhere, and the rest, whose domain has empty interior, hence `RV`-dimension
  less than `k`.
* **Assembly**: the bijection pieces of `exists_rvCorrespondence_pieces` are made pairwise
  disjoint (`exists_rvCorrespondence_disjoint_pieces`) and each is refined
  (`exists_rvCorrespondence_differentiable_pieces'`).
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 FirstOrder FirstOrder.Language Set Filter Topology

set_option backward.isDefEq.respectTransparency false

universe u

/-! ### The ordered-field part of the differentiability test -/

section Test

variable {k : Type*} [Field k] [LinearOrder k]

/-- The ordered-field part of the differentiability test at `1` of one coordinate, for
`r = (d, s; ε, δ, t, y, y₀)` with `d, s ∈ kⁿ`: if `ε > 0` then `δ > 0`, and if moreover
`0 ≤ t < δ` and `|s_j - 1| ≤ t` for all `j`, then `|y - y₀ - Σ_j d_j (s_j - 1)| ≤ ε t`. -/
@[expose]
def diffTestSet (k : Type*) [Field k] [LinearOrder k] (n : ℕ) :
    Set ((Fin n ⊕ Fin n) ⊕ Fin 5 → k) :=
  {r | 0 < r (.inr 0) → 0 < r (.inr 1) ∧ (0 ≤ r (.inr 2) → r (.inr 2) < r (.inr 1) →
    (∀ j, |r (.inl (.inr j)) - 1| ≤ r (.inr 2)) →
      |r (.inr 3) - r (.inr 4) - ∑ j, r (.inl (.inl j)) * (r (.inl (.inr j)) - 1)| ≤
        r (.inr 0) * r (.inr 2))}

/-- The point `(d, s; ε, δ, t, y, y₀)` of the differentiability test. -/
@[expose]
def diffTestVec {n : ℕ} (d s : Fin n → k) (ε δ t y y₀ : k) : (Fin n ⊕ Fin n) ⊕ Fin 5 → k :=
  Sum.elim (Sum.elim d s) ![ε, δ, t, y, y₀]

variable {L : Language} [L.Structure k]

/-- A finite sum of definable functions is definable. -/
theorem fieldDefinableFun_sum (F : OrderedFieldTerms L)
    (hF : InterpretsOrderedFieldTerms (A := k) F) {A : Set k} {I : Type*} :
    ∀ {n : ℕ} {f : Fin n → (I → k) → k}, (∀ j, A.DefinableFun L (f j)) →
      A.DefinableFun L (fun x => ∑ j, f j x)
  | 0, f, _ => by simpa using fieldDefinableFun_zero F hF (A := A) (I := I)
  | n + 1, f, hf => by
    simp only [Fin.sum_univ_succ]
    exact fieldDefinableFun_add F hF (hf 0) (fieldDefinableFun_sum F hF fun j => hf j.succ)

/-- The differentiability test is defined without parameters by ordered-field terms. -/
theorem definable_diffTestSet [IsStrictOrderedRing k] (F : OrderedFieldTerms L)
    (hF : InterpretsOrderedFieldTerms (A := k) F) (n : ℕ) :
    (∅ : Set k).Definable L (diffTestSet k n) := by
  have hc (l : (Fin n ⊕ Fin n) ⊕ Fin 5) :
      (∅ : Set k).DefinableFun L (fun r : (Fin n ⊕ Fin n) ⊕ Fin 5 → k => r l) :=
    (Term.var l : L.Term ((Fin n ⊕ Fin n) ⊕ Fin 5)).definableFun_realize (M := k)
  have h0 := fieldDefinableFun_zero F hF (A := (∅ : Set k)) (I := (Fin n ⊕ Fin n) ⊕ Fin 5)
  have h1 := fieldDefinableFun_one F hF (A := (∅ : Set k)) (I := (Fin n ⊕ Fin n) ⊕ Fin 5)
  have hlt {f g : ((Fin n ⊕ Fin n) ⊕ Fin 5 → k) → k} (hf : (∅ : Set k).DefinableFun L f)
      (hg : (∅ : Set k).DefinableFun L g) : (∅ : Set k).Definable L {r | f r < g r} :=
    definable_lt_of_fun F hF hf hg
  have hle {f g : ((Fin n ⊕ Fin n) ⊕ Fin 5 → k) → k} (hf : (∅ : Set k).DefinableFun L f)
      (hg : (∅ : Set k).DefinableFun L g) : (∅ : Set k).Definable L {r | f r ≤ g r} :=
    definable_le_of_fun F hF hf hg
  -- `|a| ≤ b`, i.e. `0 - b ≤ a ∧ a ≤ b`
  have habs {f g : ((Fin n ⊕ Fin n) ⊕ Fin 5 → k) → k} (hf : (∅ : Set k).DefinableFun L f)
      (hg : (∅ : Set k).DefinableFun L g) : (∅ : Set k).Definable L {r | |f r| ≤ g r} := by
    have h := (hle (fieldDefinableFun_sub F hF h0 hg) hf).inter (hle hf hg)
    convert h using 1
    ext r
    simp only [mem_ofPred_eq, mem_inter_iff, zero_sub]
    exact abs_le
  have hbox : (∅ : Set k).Definable L
      {r : (Fin n ⊕ Fin n) ⊕ Fin 5 → k | ∀ j, |r (.inl (.inr j)) - 1| ≤ r (.inr 2)} := by
    have h := Set.definable_iInter_of_finite (fun j : Fin n =>
      habs (fieldDefinableFun_sub F hF (hc (.inl (.inr j))) h1) (hc (.inr 2)))
    convert h using 1
    ext r
    simp only [mem_ofPred_eq, mem_iInter]
  have hsum := fieldDefinableFun_sum F hF (f := fun (j : Fin n) (r : (Fin n ⊕ Fin n) ⊕ Fin 5 → k) =>
    r (.inl (.inl j)) * (r (.inl (.inr j)) - 1))
    (fun j => fieldDefinableFun_mul F hF (hc _) (fieldDefinableFun_sub F hF (hc _) h1))
  have hrem := fieldDefinableFun_sub F hF
    (fieldDefinableFun_sub F hF (hc (.inr 3)) (hc (.inr 4))) hsum
  have h := (hlt h0 (hc (.inr 0))).compl.union ((hlt h0 (hc (.inr 1))).inter
    ((hle h0 (hc (.inr 2))).compl.union ((hlt (hc (.inr 2)) (hc (.inr 1))).compl.union
      (hbox.compl.union (habs hrem (fieldDefinableFun_mul F hF (hc (.inr 0)) (hc (.inr 2))))))))
  convert h using 1
  ext r
  simp only [diffTestSet, mem_ofPred_eq, mem_union, mem_inter_iff, mem_compl_iff]
  tauto

/-- **Differentiability at `1` as a test on `(d, s; ε, δ, t, g(s), g(1))`.** -/
theorem exists_diffTest_iff {n : ℕ} (g : (Fin n → k) → k) :
    (∃ d : Fin n → k, ∀ ε > 0, ∃ δ > 0, ∀ (t : k) (s : Fin n → k), 0 ≤ t → t < δ →
        (∀ j, |s j - 1| ≤ t) → |g s - g 1 - ∑ j, d j * (s j - 1)| ≤ ε * t) ↔
      ∃ d : Fin n → k, ∀ ε : k, ∃ δ : k, ∀ (t : k) (s : Fin n → k),
        diffTestVec d s ε δ t (g s) (g 1) ∈ diffTestSet k n := by
  simp only [diffTestSet, diffTestVec, mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr,
    Matrix.cons_val]
  constructor
  · rintro ⟨d, h⟩
    refine ⟨d, fun ε => ?_⟩
    by_cases hε : 0 < ε
    · obtain ⟨δ, hδ, H⟩ := h ε hε
      exact ⟨δ, fun t s _ => ⟨hδ, H t s⟩⟩
    · exact ⟨0, fun t s h => absurd h hε⟩
  · rintro ⟨d, h⟩
    refine ⟨d, fun ε hε => ?_⟩
    obtain ⟨δ, hδ⟩ := h ε
    exact ⟨δ, (hδ 0 1 hε).1, fun t s => (hδ t s hε).2⟩

end Test

section General

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]

/-- The order of `RV` (first paper, `rvLinearOrder`). -/
@[instance_reducible]
local instance dpRVOrder : LinearOrder (RV0 O) := rvLinearOrder O hO.out

local instance dpRVOrderTopology : OrderTopology (RV0 O) := ⟨rfl⟩

local instance dpResidueOrderTopology : OrderTopology (Residue O) := ⟨rfl⟩

/-! ### Differentiability at a point -/

section Charts

/-- The map `φ*` of §2.3 at `u`, in residue coordinates: `s ↦ rv⁻¹(φ(u s)_i / φ(u)_i)`, the map
induced by `φ` between the multiplicative translations by `u` and by `φ(u)`. -/
@[expose]
def normalizedMap {n m : ℕ} (φ : (Fin n → RV0 O) → Fin m → RV0 O) (u : Fin n → RV0 O)
    (s : Fin n → Residue O) (i : Fin m) : Residue O :=
  rvResidue O (φ (normalizedChart O u s) i / φ u i)

/-- **Differentiability at a point (§2.3)**: `φ` is differentiable at `u` with normalized
derivative `D` when `φ*` is differentiable at `1` with derivative `D`: for every `ε > 0` there is
a `δ > 0` such that, on the box of radius `t < δ` about `1`, every coordinate of
`φ*(s) - φ*(1) - D (s - 1)` has absolute value at most `ε t`. -/
@[expose]
def HasNormalizedDerivative {n m : ℕ} (φ : (Fin n → RV0 O) → Fin m → RV0 O) (u : Fin n → RV0 O)
    (D : Matrix (Fin m) (Fin n) (Residue O)) : Prop :=
  ∀ i, ∀ ε > 0, ∃ δ > 0, ∀ (t : Residue O) (s : Fin n → Residue O), 0 ≤ t → t < δ →
    (∀ j, |s j - 1| ≤ t) →
      |normalizedMap φ u s i - normalizedMap φ u 1 i - ∑ j, D i j * (s j - 1)| ≤ ε * t

/-- **The derivative gives the normalized partial derivatives**: the entries of the normalized
derivative are the normalized partial derivatives. -/
theorem HasNormalizedDerivative.hasNormalizedPartials {n m : ℕ}
    {φ : (Fin n → RV0 O) → Fin m → RV0 O} {u : Fin n → RV0 O}
    {D : Matrix (Fin m) (Fin n) (Residue O)} (h : HasNormalizedDerivative φ u D) :
    HasNormalizedPartials O φ u D := by
  classical
  intro i j
  rw [IntegrationTCVF.Section2.hasOrderDerivativeAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, H⟩ := h i (ε / 2) (by positivity)
  refine ⟨δ, hδ, fun x hx hlt => ?_⟩
  have hbox (l : Fin n) : |Function.update (1 : Fin n → Residue O) j (1 + x) l - 1| ≤ |x| := by
    by_cases hl : l = j
    · subst hl
      simp
    · simp [Function.update_of_ne hl]
  have key := H |x| (Function.update 1 j (1 + x)) (abs_nonneg x) hlt hbox
  have hsum : ∑ l, D i l * (Function.update (1 : Fin n → Residue O) j (1 + x) l - 1) =
      D i j * x := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hl
      simp [Function.update_of_ne hl]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  rw [hsum] at key
  have h1 : Function.update (1 : Fin n → Residue O) j 1 = 1 := by simp
  have hpos : 0 < |x| := abs_pos.mpr hx
  change |(rvResidue O (φ (normalizedChart O u (Function.update 1 j (1 + x))) i / φ u i) -
      rvResidue O (φ (normalizedChart O u (Function.update 1 j 1)) i / φ u i)) / x - D i j| < ε
  rw [h1]
  simp only [normalizedMap] at key
  have heq : (rvResidue O (φ (normalizedChart O u (Function.update 1 j (1 + x))) i / φ u i) -
      rvResidue O (φ (normalizedChart O u 1) i / φ u i)) / x - D i j =
      (rvResidue O (φ (normalizedChart O u (Function.update 1 j (1 + x))) i / φ u i) -
      rvResidue O (φ (normalizedChart O u 1) i / φ u i) - D i j * x) / x := by
    field_simp
  rw [heq, abs_div, div_lt_iff₀ hpos]
  have hlt' : ε / 2 * |x| < ε * |x| := mul_lt_mul_of_pos_right (by linarith) hpos
  linarith

/-- The normalized chart at a point with nonzero coordinates is continuous at `1`. -/
theorem tendsto_normalizedChart {n : ℕ} {u : Fin n → RV0 O} (hu : ∀ i, u i ≠ 0) :
    Tendsto (normalizedChart O u) (𝓝 1) (𝓝 u) := by
  rw [tendsto_pi_nhds]
  intro l
  have h1 : ContinuousAt (fun s : Residue O => u l * residueRV O s) 1 :=
    (continuous_rv_mul (hu l)).continuousAt.comp (f := residueRV O)
      (continuousAt_residueRV one_ne_zero)
  have h2 : Tendsto (fun s : Fin n → Residue O => u l * residueRV O (s l)) (𝓝 1)
      (𝓝 (u l * residueRV O 1)) :=
    h1.tendsto.comp ((continuous_apply l).tendsto (1 : Fin n → Residue O))
  rw [residueRV_one] at h2
  rwa [show u l * (1 : RV0 O) = u l from mul_one (u l)] at h2

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem div_ne_zero_rv {a b : RV0 O} (ha : a ≠ 0) (hb : b ≠ 0) : a / b ≠ 0 :=
  div_ne_zero (G₀ := RV0 O) ha hb

/-- **Differentiability from residue charts.** If near `x` the map `ψ` reads `y ↦ s · c(y / t)` in
the residue charts of `t` and `s`, and `c` has strict partial derivatives `Dc` at the residue
coordinates `r = x / t`, then `ψ` is differentiable at `x` with normalized derivative
`r_j / c_i(r) · Dc_{ij}`. -/
theorem hasNormalizedDerivative_of_torChart {n m : ℕ} {t : Fin n → RV0 O} {s : Fin m → RV0 O}
    (hs : ∀ i, s i ≠ 0) (c : (Fin n → Residue O) → Fin m → Residue O)
    (ψ : (Fin n → RV0 O) → Fin m → RV0 O) {x : Fin n → RV0 O} (hx : ∀ l, x l ≠ 0)
    (hxt : ∀ l, x l / t l ∈ range (residueRV O))
    (hloc : ∀ᶠ y in 𝓝 x, ψ y = torChart O s (c (torCoord O t y)))
    (hc : ∀ i, c (torCoord O t x) i ≠ 0) (Dc : Matrix (Fin m) (Fin n) (Residue O))
    (hD : HasStrictPartialsAt c (torCoord O t x) Dc) :
    HasNormalizedDerivative ψ x
      (Matrix.of fun i j => torCoord O t x j / c (torCoord O t x) i * Dc i j) := by
  set r := torCoord O t x with hr
  have hxr (l : Fin n) : x l / t l = residueRV O (r l) :=
    (residueRV_rvResidue_of_mem_range O (hxt l)).symm
  have hcoord (z : Fin n → Residue O) :
      torCoord O t (normalizedChart O x z) = fun l => r l * z l := by
    funext l
    simp only [torCoord, normalizedChart]
    rw [mul_div_right_comm (α := RV0 O), hxr l, ← residueRV_mul, rvResidue_residueRV]
  have hψx : ψ x = torChart O s (c r) := hloc.self_of_nhds.trans (by rw [hr])
  -- near `1`, `φ*` is `c(r z) / c(r)`
  have hnear : ∀ᶠ z in 𝓝 (1 : Fin n → Residue O),
      ∀ i, normalizedMap ψ x z i = c (fun l => r l * z l) i / c r i := by
    filter_upwards [(tendsto_normalizedChart hx).eventually hloc] with z hz i
    simp only [normalizedMap]
    rw [hz, hψx, hcoord z]
    simp only [torChart]
    rw [mul_div_mul_left (G₀ := RV0 O) _ _ (hs i), div_eq_mul_inv (G := RV0 O),
      ← residueRV_inv, ← residueRV_mul, rvResidue_residueRV, div_eq_mul_inv]
  obtain ⟨δ₀, hδ₀, hbox⟩ := exists_box_subset hnear
  have hone : ∀ i, normalizedMap ψ x 1 i = c r i / c r i := by
    intro i
    have h := hbox 1 (fun l => by simp [hδ₀]) i
    rwa [show (fun l => r l * (1 : Fin n → Residue O) l) = r from funext fun l => by simp] at h
  intro i ε hε
  set R : Residue O := ∑ l, |r l| + 1 with hRdef
  have hR : 0 < R := by
    have : 0 ≤ ∑ l, |r l| := Finset.sum_nonneg fun l _ => abs_nonneg _
    linarith
  have hci : 0 < |c r i| := abs_pos.mpr (hc i)
  obtain ⟨δ₁, hδ₁, H⟩ := hD.sum_estimate (ε := ε * |c r i| / R) (by positivity)
  refine ⟨min δ₀ (δ₁ / R), lt_min hδ₀ (by positivity), fun τ z hτ hτδ hz => ?_⟩
  have hz0 (l : Fin n) : |z l - 1| < δ₀ :=
    lt_of_le_of_lt (hz l) (lt_of_lt_of_le hτδ (min_le_left _ _))
  have hzi := hbox z (fun l => by simpa using hz0 l) i
  have hτR : R * τ < δ₁ := by
    have h := lt_of_lt_of_le hτδ (min_le_right _ _)
    rw [lt_div_iff₀ hR] at h
    linarith
  have hyl (l : Fin n) : |r l * z l - r l| ≤ |r l| * τ := by
    rw [show r l * z l - r l = r l * (z l - 1) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_left (hz l) (abs_nonneg _)
  have hrl (l : Fin n) : |r l| ≤ R := by
    have := Finset.single_le_sum (fun c _ => abs_nonneg (r c)) (Finset.mem_univ l)
    linarith
  have hy (l : Fin n) : |r l * z l - r l| < δ₁ :=
    lt_of_le_of_lt ((hyl l).trans (mul_le_mul_of_nonneg_right (hrl l) hτ)) hτR
  have Hy := H (fun l => r l * z l) hy i
  have hsumle : ∑ l, |r l * z l - r l| ≤ R * τ := by
    calc ∑ l, |r l * z l - r l| ≤ ∑ l, |r l| * τ := Finset.sum_le_sum fun l _ => hyl l
      _ = (∑ l, |r l|) * τ := by rw [Finset.sum_mul]
      _ ≤ R * τ := mul_le_mul_of_nonneg_right (by linarith) hτ
  rw [hzi, hone i]
  simp only [Matrix.of_apply]
  have hsum' : ∑ j, r j / c r i * Dc i j * (z j - 1) =
      (∑ j, Dc i j * (r j * z j - r j)) / c r i := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  rw [hsum', ← sub_div, ← sub_div, abs_div, div_le_iff₀ hci]
  calc |c (fun l => r l * z l) i - c r i - ∑ j, Dc i j * (r j * z j - r j)|
      ≤ ε * |c r i| / R * ∑ l, |r l * z l - r l| := Hy
    _ ≤ ε * |c r i| / R * (R * τ) := mul_le_mul_of_nonneg_left hsumle (by positivity)
    _ = ε * τ * |c r i| := by field_simp

end Charts

/-! ### Generic differentiability -/

section Generic

variable {J : Language.{u, u}} [J.Structure K] [J.Structure (Residue O)] {E : Type u}
  {P : E → RV0 O → RV0 O} {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}

local notation "M₀" => canonicalStructure (L := J) O hO.out P

local notation "𝔸" => allParams (J := J) (P := P)

variable (tsmooth : TorsorGenericSmoothness O (canonicalStructure (L := J) O hO.out P))
  (induced : HasInducedResidueDefinability O (canonicalStructure (L := J) O hO.out P))
  (pure : ResidueUnaryCalculus (L := J) O)

include tsmooth induced pure in
/-- **Generic differentiability in one torsor**, from the first paper's generic smoothness of maps
of residue torsors and the mean value theorem in the residue field: a map with definable
coordinate graphs from an open set of `tor(α)` with nonzero coordinates to the nonzero part of
`tor(β)` is differentiable at some point. -/
theorem exists_hasNormalizedDerivative_torsor {n m : ℕ} {W : Set (Fin n → RV0 O)}
    (hWdef : isRVSet M₀ 𝔸 W) (hWo : IsOpen W) {x₀ : Fin n → RV0 O} (hx₀ : x₀ ∈ W)
    (hWα : ∀ x ∈ W, ∀ i, x i ≠ 0 ∧ unsignedValue O (x i) = unsignedValue O (x₀ i))
    {β : Fin m → O.ValueGroup} {s : Fin m → RV0 O} (hs : IsTorChart β s)
    (ψ : (Fin n → RV0 O) → Fin m → RV0 O)
    (hψ : ∀ x ∈ W, ∀ j, ψ x j ≠ 0 ∧ unsignedValue O (ψ x j) = β j)
    (hψdef : ∀ j, isRVSet M₀ 𝔸
      {w : Option (Fin n) → RV0 O | w ∘ some ∈ W ∧ w none = ψ (w ∘ some) j}) :
    ∃ x ∈ W, ∃ D, HasNormalizedDerivative ψ x D := by
  classical
  let α : Fin n → O.ValueGroup := fun i => unsignedValue O (x₀ i)
  have hWtor : ∀ x ∈ W, x ∈ torsorSet O α := fun x hx i => Or.inr (hWα x hx i).2
  -- a positive chart of `tor(α)`
  choose a ha using fun i => rv_surjective O (x₀ i)
  let t : Fin n → RV0 O := fun i => rv O |a i|
  have hpos (i : Fin n) : 0 < t i := by
    refine (zero_lt_rv_iff O hO.out).mpr (abs_pos.mpr fun h => (hWα x₀ hx₀ i).1 ?_)
    rw [← ha i, h]
    exact map_zero (rv O)
  have ht : IsTorChart α t := fun i => ⟨(hpos i).ne', by
    change unsignedValue O (rv O |a i|) = unsignedValue O (x₀ i)
    rw [← ha i, unsignedValue_rv, unsignedValue_rv, valuation_abs]⟩
  -- the map, extended by `s` off `W`
  let f : (Fin n → RV0 O) → Fin m → RV0 O := fun x => if x ∈ W then ψ x else s
  have hf : MapsTo f (torsorSet O α) (torsorSet O β) := by
    intro x _
    by_cases hx : x ∈ W
    · simp only [f, hx, ite_true]
      exact fun j => Or.inr (hψ x hx j).2
    · simp only [f, hx, ite_false]
      exact fun j => Or.inr (hs j).2
  have hgraph (j : Fin m) : SortedDefinableOver M₀ (fun _ => univ)
      {w : ∀ s, RVVariables (Option (Fin n)) s → CanonicalSort O s |
        w .rv ∘ some ∈ torsorSet O α ∧ w .rv none = f (w .rv ∘ some) j} := by
    have h2 : isRVSet M₀ 𝔸 {w : Option (Fin n) → RV0 O |
        w ∘ some ∈ torsorSet O α ∧ w ∘ some ∉ W ∧ w none = s j} :=
      isRVSet_inter (isRVSet_precomp some (isRVSet_torsorSet (J := J) (P := P) x₀))
        (isRVSet_inter (isRVSet_compl (isRVSet_precomp some hWdef))
          (isRVSet_eq_param none (s j) (mem_univ _)))
    have h3 := SortedDefinableOver.union (hψdef j) h2
    convert h3 using 1
    ext w
    simp only [mem_ofPred_eq, mem_union]
    by_cases hx : w .rv ∘ some ∈ W
    · simp only [f, hx, ite_true, not_true_eq_false, false_and, and_false, or_false, true_and]
      exact ⟨fun h => h.2, fun h => ⟨hWtor _ hx, h⟩⟩
    · simp only [f, hx, ite_false, false_and, false_or, not_false_eq_true, true_and]
  obtain ⟨U, hUsub, hUopen, hUdim, ⟨Jt⟩⟩ := tsmooth α β f hf hgraph t s ht hpos hs 1
  have hint : interior (torsorSet O α \ U) = ∅ := dimensionWithBot_lt_arity_iff.mp hUdim
  -- a point of `W` where the map is smooth
  obtain ⟨x₁, hx₁W, hx₁U⟩ : (W ∩ U).Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    have hsub : W ⊆ interior (torsorSet O α \ U) :=
      interior_maximal (fun x hx => ⟨hWtor x hx, fun hU =>
        (eq_empty_iff_forall_notMem.mp hne) x ⟨hx, hU⟩⟩) hWo
    rw [hint] at hsub
    exact hsub hx₀
  have hmem : torCoord O t x₁ ∈ torCoord O t '' U := ⟨x₁, hx₁U, rfl⟩
  have hfx (y : Fin n → RV0 O) (hy : y ∈ W) : f y = ψ y := by simp only [f, hy, ite_true]
  -- the map in residue charts is definable, hence strictly differentiable at a smooth point
  have dg : (univ : Set (Residue O)).DefinableMap J (torConj O t s f) := fun j =>
    torConj_definableFun O hO.out P induced hf ht hs j (hgraph j)
  have hstrict := IntegrationTCVF.Section3.OrderJetOn.hasStrictPartialsAt pure dg hUopen le_rfl Jt hmem
  exact ⟨x₁, hx₁W, _, hasNormalizedDerivative_of_torChart (fun i => (hs i).1) (torConj O t s f) ψ (fun l => (hWα _ hx₁W l).1)
    (div_mem_range_residueRV ht (hWtor _ hx₁W))
    (by
      filter_upwards [hWo.mem_nhds hx₁W] with y hy
      change ψ y = torChart O s (torCoord O s (f (torChart O t (torCoord O t y))))
      rw [torChart_torCoord ht (hWtor _ hy), hfx y hy]
      exact (torChart_torCoord hs fun j => Or.inr (hψ _ hy j).2).symm)
    (fun i => by
      change torCoord O s (f (torChart O t (torCoord O t x₁))) i ≠ 0
      rw [torChart_torCoord ht (hWtor _ hx₁W), hfx x₁ hx₁W]
      exact torCoord_ne_zero hs (fun j => Or.inr (hψ _ hx₁W j).2) (hψ _ hx₁W i).1)
    _ hstrict⟩

variable (laws : OrdinaryRVProjectionLaws (canonicalStructure (L := J) O hO.out P))
  (T : RVValueSection O)
  (separate : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)),
    isRVSet (canonicalStructure (L := J) O hO.out P) S D →
    SeparatedSets (fun _ => True) (fun _ => True)
      {w : (I → O.ValueGroupˣ) × (I → Residue O) | (fun i => T.join (w.1 i) (w.2 i)) ∈ D})

include laws tsmooth induced pure separate in
/-- **Generic differentiability**: a map with a definable graph and nonzero values on a definable
set of tuples with nonzero coordinates is differentiable at some point of every nonempty open
subset of its domain. -/
theorem exists_hasNormalizedDerivative {n m : ℕ} {Dom : Set (Fin n → RV0 O)}
    (ψ : (Fin n → RV0 O) → Fin m → RV0 O)
    (hgraph : isRVSet M₀ S
      {w : Fin n ⊕ Fin m → RV0 O | w ∘ Sum.inl ∈ Dom ∧ w ∘ Sum.inr = ψ (w ∘ Sum.inl)})
    (hDnz : ∀ u ∈ Dom, ∀ i, u i ≠ 0) (hnz : ∀ u ∈ Dom, ∀ j, ψ u j ≠ 0)
    {W : Set (Fin n → RV0 O)} (hWo : IsOpen W) (hWne : W.Nonempty) (hWD : W ⊆ Dom) :
    ∃ x ∈ W, ∃ D, HasNormalizedDerivative ψ x D := by
  classical
  obtain ⟨x₀, hx₀⟩ := hWne
  have hx₀nz := hDnz x₀ (hWD hx₀)
  -- a box around `x₀` in `W` on which the unsigned values are those of `x₀`
  let A : Set (Fin n → RV0 O) := {x | ∀ i, unsignedValue O (x i) = unsignedValue O (x₀ i)}
  have hAo : IsOpen A := by
    have h : A = ⋂ i, (fun x : Fin n → RV0 O => x i) ⁻¹'
        (unsignedValue O ⁻¹' {unsignedValue O (x₀ i)}) := by
      ext x
      simp [A]
    rw [h]
    exact isOpen_iInter_of_finite fun i => (unsignedValue_fiber_isOpen O hO.out
      ((map_ne_zero (G₀ := RV0 O) (M₀' := O.ValueGroup) (unsignedValue O)).mpr
        (hx₀nz i))).preimage (continuous_apply i)
  have hx₀A : x₀ ∈ interior (W ∩ A) := by
    rw [(hWo.inter hAo).interior_eq]
    exact ⟨hx₀, fun i => rfl⟩
  obtain ⟨a, b, hab, hbox⟩ := (mem_interior_iff_box _ x₀).mp hx₀A
  let B : Set (Fin n → RV0 O) := {x | ∀ i, a i < x i ∧ x i < b i}
  have hBsub : B ⊆ W ∩ A := fun x hx => hbox x hx
  have hBD : B ⊆ Dom := fun x hx => hWD (hBsub hx).1
  -- the value classes of `ψ` on `B`
  let α : Fin n → O.ValueGroupˣ := fun i => RVValueSection.valueCoordinate (x₀ i)
  have hvc : ∀ x ∈ B, ∀ i, RVValueSection.valueCoordinate (x i) = α i := fun x hx i =>
    Units.ext (by
      rw [RVValueSection.coe_valueCoordinate (hDnz x (hBD hx) i),
        RVValueSection.coe_valueCoordinate (hx₀nz i)]
      exact (hBsub hx).2 i)
  have hfin := finite_valueClasses T separate ψ hgraph hnz α
  let Z (β : Fin m → O.ValueGroupˣ) : Set (Fin n → RV0 O) :=
    {x | x ∈ B ∧ ∀ j, unsignedValue O (ψ x j) = unsignedValue O (T.representative (β j))}
  have hZdef (β : Fin m → O.ValueGroupˣ) : isRVSet M₀ 𝔸 (Z β) := by
    have h1 := isRVSet_inter (isRVSet_all hgraph) (isRVSet_iInter fun j : Fin m =>
      isRVSet_unsignedValue_eq_param (J := J) (P := P) (I := Fin n ⊕ Fin m) (.inr j)
        (T.representative (β j)))
    have h2 := isRVSet_inter (isRVSet_box (J := J) (P := P) a b)
      (isRVSet_project (M := M₀) (S := 𝔸) h1)
    convert h2 using 1
    ext x
    simp only [Z, B, mem_ofPred_eq, mem_inter_iff, mem_iInter, Sum.elim_inr]
    constructor
    · rintro ⟨hx, hv⟩
      exact ⟨hx, ψ x, ⟨hBD hx, rfl⟩, hv⟩
    · rintro ⟨hx, y, ⟨-, hy⟩, hv⟩
      refine ⟨hx, fun j => ?_⟩
      have hyj : y j = ψ x j := congrFun hy j
      rw [← hyj]
      exact hv j
  have hcover : B ⊆ ⋃ β ∈ hfin.toFinset, Z β := by
    intro x hx
    refine mem_iUnion₂.mpr ⟨fun j => RVValueSection.valueCoordinate (ψ x j),
      hfin.mem_toFinset.mpr ⟨x, hBD hx, hvc x hx, fun j => rfl⟩, hx, fun j => ?_⟩
    rw [T.unsignedValue_representative, RVValueSection.coe_valueCoordinate (hnz x (hBD hx) j)]
  obtain ⟨β, -, x₁, hx₁⟩ : ∃ β ∈ hfin.toFinset, (interior (Z β)).Nonempty := by
    by_contra h
    have h0 := interior_biUnion_eq_empty laws hfin.toFinset Z (fun β _ => hZdef β)
      (fun β hβ => not_nonempty_iff_eq_empty.mp fun hne => h ⟨β, hβ, hne⟩)
    have hx₀' : x₀ ∈ interior (⋃ β ∈ hfin.toFinset, Z β) := by
      refine interior_mono hcover ?_
      rw [(isOpen_box a b).interior_eq]
      exact hab
    rw [h0] at hx₀'
    exact hx₀'
  -- a point of differentiability in a box in the interior of one value class
  obtain ⟨a₂, b₂, hab₂, hbox₂⟩ := (mem_interior_iff_box _ x₁).mp hx₁
  have hB₂Z : ∀ x, (∀ i, a₂ i < x i ∧ x i < b₂ i) → x ∈ Z β := fun x hx => hbox₂ x hx
  obtain ⟨x, hxB₂, D, hD⟩ := exists_hasNormalizedDerivative_torsor tsmooth induced pure
    (isRVSet_box (J := J) (P := P) a₂ b₂) (isOpen_box a₂ b₂) (x₀ := x₁) hab₂
    (fun x hx i => ⟨hDnz x (hBD (hB₂Z x hx).1) i,
      ((hBsub (hB₂Z x hx).1).2 i).trans ((hBsub (hB₂Z x₁ hab₂).1).2 i).symm⟩)
    (β := fun j => (β j : O.ValueGroup)) (s := fun j => T.representative (β j))
    (fun j => ⟨T.representative_ne_zero _, T.unsignedValue_representative _⟩) ψ
    (fun x hx j => ⟨hnz x (hBD (hB₂Z x hx).1) j,
      ((hB₂Z x hx).2 j).trans (T.unsignedValue_representative _)⟩)
    (fun j => isRVSet_coordGraph (isRVSet_all hgraph) (isRVSet_box (J := J) (P := P) a₂ b₂)
      (fun x hx => hBD (hB₂Z x hx).1) j)
  exact ⟨x, (hBsub (hB₂Z x hxB₂).1).1, D, hD⟩

end Generic

/-! ### Definability of the differentiability locus -/

section Definability

variable {J : Language.{u, u}} [J.Structure K] [J.Structure (Residue O)] {E : Type u}
  {P : E → RV0 O → RV0 O} {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}

local notation "M₀" => canonicalStructure (L := J) O hO.out P

private theorem isRVSet_union₂ {I : Type} {A B : Set (I → RV0 O)} (hA : isRVSet M₀ S A)
    (hB : isRVSet M₀ S B) : isRVSet M₀ S (A ∪ B) :=
  SortedDefinableOver.union hA hB

/-- The residue field, embedded in `RV` with its zero, is definable. -/
theorem isRVSet_coord_mem_residueRange {I : Type} (a : I) :
    isRVSet M₀ S {w : I → RV0 O | w a ∈ range (residueRV O)} := by
  have h : isRVSet M₀ S ({w : I → RV0 O | w a = 0} ∪ {w | unsignedValue O (w a) = 1}) :=
    SortedDefinableOver.union
      (isRVSet_eq_param (S := S) a 0 (S.closed .rvZero (fun i => i.elim0) (fun i => i.elim0)))
      (isRVSet_unit (S := S) a)
  convert h using 1
  ext w
  simp only [range_residueRV, mem_ofPred_eq, mem_union]

open Classical in
omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem residueRV_rvResidue_eq (z : RV0 O) :
    residueRV O (rvResidue O z) = if z ∈ range (residueRV O) then z else 0 := by
  split_ifs with h
  · exact residueRV_rvResidue_of_mem_range O h
  · rw [rvResidue_eq_zero_of_not_mem_range O h, residueRV_zero]

/-- `y` is the value at the residues `σ` of the coordinate `i` of `φ*` at `u`, embedded in `RV`. -/
@[expose]
def IsNormalizedValue {n m : ℕ} (φ : (Fin n → RV0 O) → Fin m → RV0 O) (i : Fin m)
    (u σ : Fin n → RV0 O) (y : RV0 O) : Prop :=
  (∀ j, σ j ∈ range (residueRV O)) ∧
    y = residueRV O (normalizedMap φ u (fun j => rvResidue O (σ j)) i)

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem normalizedChart_rvResidue {n : ℕ} (u σ : Fin n → RV0 O)
    (hσ : ∀ j, σ j ∈ range (residueRV O)) :
    normalizedChart O u (fun j => rvResidue O (σ j)) = fun l => u l * σ l := by
  funext l
  simp only [normalizedChart, residueRV_rvResidue_of_mem_range O (hσ l)]

/-- **The graph of `φ*` is definable**: the tuples `(u, σ, y)` with `σ` residues and
`y = rv⁻¹(φ(u σ)_i / φ(u)_i)` (embedded in `RV`), for a map `φ` with a definable graph. -/
theorem isRVSet_normalizedValue {n m : ℕ} (ψ : (Fin n → RV0 O) → Fin m → RV0 O)
    (hψ : isRVSet M₀ S {v : Fin n ⊕ Fin m → RV0 O | v ∘ Sum.inr = ψ (v ∘ Sum.inl)})
    (i : Fin m) :
    isRVSet M₀ S {w : (Fin n ⊕ Fin n) ⊕ Unit → RV0 O |
      IsNormalizedValue ψ i (fun l => w (.inl (.inl l))) (fun j => w (.inl (.inr j)))
        (w (.inr ()))} := by
  classical
  -- coordinates: `u`, `σ`, `y`; then `p = u σ`, `q = ψ(p)`, `c = ψ(u)`, `z = q_i / c_i`
  let X := (Fin n ⊕ Fin n) ⊕ Unit
  let Y := (Fin n ⊕ Fin m) ⊕ (Fin m ⊕ Unit)
  let ui : Fin n → X ⊕ Y := fun l => .inl (.inl (.inl l))
  let σi : Fin n → X ⊕ Y := fun j => .inl (.inl (.inr j))
  let yi : X ⊕ Y := .inl (.inr ())
  let pi : Fin n → X ⊕ Y := fun l => .inr (.inl (.inl l))
  let qi : Fin m → X ⊕ Y := fun a => .inr (.inl (.inr a))
  let ci : Fin m → X ⊕ Y := fun a => .inr (.inr (.inl a))
  let zi : X ⊕ Y := .inr (.inr (.inr ()))
  have hY : isRVSet M₀ S (({w : X ⊕ Y → RV0 O | w zi ∈ range (residueRV O)} ∩
      {w | w yi = w zi}) ∪ ({w | w zi ∈ range (residueRV O)}ᶜ ∩ {w | w yi = 0})) :=
    SortedDefinableOver.union (isRVSet_inter (isRVSet_coord_mem_residueRange (S := S) zi)
      (isRVSet_eq (S := S) yi zi))
      (isRVSet_inter (isRVSet_compl (isRVSet_coord_mem_residueRange (S := S) zi))
        (isRVSet_eq_param (S := S) yi 0 (S.closed .rvZero (fun i => i.elim0) (fun i => i.elim0))))
  have hD := isRVSet_inter (isRVSet_inter (isRVSet_inter (isRVSet_inter (isRVSet_inter
    (isRVSet_iInter fun j => isRVSet_coord_mem_residueRange (S := S) (σi j))
    (isRVSet_iInter fun l => isRVSet_mul (S := S) (ui l) (σi l) (pi l)))
    (isRVSet_precomp (M := M₀) (S := S) (Sum.elim pi qi) hψ))
    (isRVSet_precomp (M := M₀) (S := S) (Sum.elim ui ci) hψ))
    (isRVSet_div (S := S) (qi i) (ci i) zi))
    hY
  convert isRVSet_project (M := M₀) (S := S) hD using 1
  ext w
  simp only [IsNormalizedValue, mem_ofPred_eq, mem_inter_iff, mem_union, mem_compl_iff,
    mem_iInter, Function.comp_def, Sum.elim_inl, Sum.elim_inr, ui, σi, yi, pi, qi, ci, zi]
  set u : Fin n → RV0 O := fun l => w (.inl (.inl l))
  set σ : Fin n → RV0 O := fun j => w (.inl (.inr j))
  constructor
  · rintro ⟨hσ, hy⟩
    let p : Fin n → RV0 O := fun l => u l * σ l
    let q := ψ p
    let c := ψ u
    let z := q i / c i
    refine ⟨Sum.elim (Sum.elim p q) (Sum.elim c (fun _ => z)),
      ⟨⟨⟨⟨⟨hσ, fun l => rfl⟩, rfl⟩, rfl⟩, rfl⟩, ?_⟩⟩
    have hy' : w (.inr ()) = residueRV O (rvResidue O z) := by
      rw [hy]
      simp only [normalizedMap]
      rw [normalizedChart_rvResidue u σ hσ]
    rw [residueRV_rvResidue_eq] at hy'
    by_cases hz : z ∈ range (residueRV O)
    · rw [ite_eq_left hz] at hy'
      exact Or.inl ⟨hz, hy'⟩
    · rw [ite_eq_right hz] at hy'
      exact Or.inr ⟨hz, hy'⟩
  · rintro ⟨e, ⟨⟨⟨⟨⟨hσ, hp⟩, hq⟩, hc⟩, hz⟩, hy⟩⟩
    refine ⟨hσ, ?_⟩
    have hp' : (fun l => e (.inl (.inl l))) = fun l => u l * σ l := funext hp
    have hq' : e (.inl (.inr i)) = ψ (fun l => e (.inl (.inl l))) i := congrFun hq i
    have hc' : e (.inr (.inl i)) = ψ u i := congrFun hc i
    have hz' : e (.inr (.inr ())) = e (.inl (.inr i)) / e (.inr (.inl i)) := hz
    simp only [normalizedMap]
    rw [normalizedChart_rvResidue u σ hσ, residueRV_rvResidue_eq, ← hp', ← hq', ← hc', ← hz']
    rcases hy with ⟨hzR, hyz⟩ | ⟨hzR, hy0⟩
    · rw [ite_eq_left hzR, hyz]
    · rw [ite_eq_right hzR, hy0]

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem mem_embeddedResidueSet_iff_of_mem_range {I : Type} {D : Set (I → Residue O)}
    {w : I → RV0 O} (hw : ∀ l, w l ∈ range (residueRV O)) :
    w ∈ embeddedResidueSet O D ↔ rvResidue O ∘ w ∈ D := by
  rw [embeddedResidueSet_eq_image]
  constructor
  · rintro ⟨r, hr, rfl⟩
    convert hr using 1
    funext l
    simp
  · intro h
    exact ⟨_, h, funext fun l => residueRV_rvResidue_of_mem_range O (hw l)⟩

/-- The points where `φ` is differentiable (§2.3). -/
@[expose]
def derivLocus {n m : ℕ} (φ : (Fin n → RV0 O) → Fin m → RV0 O) : Set (Fin n → RV0 O) :=
  {u | ∃ D, HasNormalizedDerivative φ u D}

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem rvResidue_one' : rvResidue O (1 : RV0 O) = 1 := by
  rw [← residueRV_one, rvResidue_residueRV]

/-- **The differentiability test in `RV`** for the coordinate `i`: the residues `d, ε, δ` of `RV`,
and for all residues `t, σ` of `RV`, the embedded values `y = φ*(σ)_i` and `y₀ = φ*(σ₁)_i` with
`σ₁ = 1` pass the test. -/
theorem rowDeriv_iff_rv {n m : ℕ} (ψ : (Fin n → RV0 O) → Fin m → RV0 O) (u : Fin n → RV0 O)
    (i : Fin m) :
    (∃ d : Fin n → Residue O, ∀ ε > 0, ∃ δ > 0, ∀ (t : Residue O) (s : Fin n → Residue O),
        0 ≤ t → t < δ → (∀ j, |s j - 1| ≤ t) →
          |normalizedMap ψ u s i - normalizedMap ψ u 1 i - ∑ j, d j * (s j - 1)| ≤ ε * t) ↔
      ∃ dR : Fin n → RV0 O, (∀ j, dR j ∈ range (residueRV O)) ∧
        ∀ εR : Unit → RV0 O, εR () ∈ range (residueRV O) →
          ∃ δR : Unit → RV0 O, δR () ∈ range (residueRV O) ∧
            ∀ v : (Fin n ⊕ Fin n) ⊕ Fin 3 → RV0 O,
              (v (.inr 0) ∈ range (residueRV O) ∧
                IsNormalizedValue ψ i u (fun j => v (.inl (.inl j))) (v (.inr 1)) ∧
                (∀ j, v (.inl (.inr j)) = 1) ∧
                IsNormalizedValue ψ i u (fun j => v (.inl (.inr j))) (v (.inr 2))) →
              diffTestVec dR (fun j => v (.inl (.inl j))) (εR ()) (δR ()) (v (.inr 0))
                (v (.inr 1)) (v (.inr 2)) ∈ embeddedResidueSet O (diffTestSet (Residue O) n) := by
  rw [exists_diffTest_iff (fun s => normalizedMap ψ u s i)]
  have hR (r : Residue O) : residueRV O r ∈ range (residueRV O) := ⟨r, rfl⟩
  have h1R : (1 : RV0 O) ∈ range (residueRV O) := ⟨1, residueRV_one O⟩
  constructor
  · rintro ⟨d, h⟩
    refine ⟨fun j => residueRV O (d j), fun j => hR _, fun εR hε => ?_⟩
    obtain ⟨δ, hδ⟩ := h (rvResidue O (εR ()))
    refine ⟨fun _ => residueRV O δ, hR δ, fun v hv => ?_⟩
    obtain ⟨ht, ⟨hs, hy⟩, h1, ⟨-, hy₀⟩⟩ := hv
    have hσ₁ : (fun j => rvResidue O (v (.inl (.inr j)))) = 1 := by
      funext j
      rw [h1 j, rvResidue_one']
      rfl
    rw [hσ₁] at hy₀
    have hall : ∀ l, diffTestVec (fun j => residueRV O (d j)) (fun j => v (.inl (.inl j))) (εR ())
        (residueRV O δ) (v (.inr 0)) (v (.inr 1)) (v (.inr 2)) l ∈ range (residueRV O) := by
      rintro ((l | l) | l)
      · exact hR _
      · exact hs l
      · fin_cases l
        exacts [hε, hR δ, ht, hy ▸ hR _, hy₀ ▸ hR _]
    rw [mem_embeddedResidueSet_iff_of_mem_range hall]
    convert hδ (rvResidue O (v (.inr 0))) (fun j => rvResidue O (v (.inl (.inl j)))) using 1
    funext l
    rcases l with (l | l) | l
    · simp [diffTestVec]
    · simp [diffTestVec]
    · fin_cases l <;> simp [diffTestVec, hy, hy₀]
  · rintro ⟨dR, -, h⟩
    refine ⟨fun j => rvResidue O (dR j), fun ε => ?_⟩
    obtain ⟨δR, -, hδ⟩ := h (fun _ => residueRV O ε) (hR ε)
    refine ⟨rvResidue O (δR ()), fun t s => ?_⟩
    let v : (Fin n ⊕ Fin n) ⊕ Fin 3 → RV0 O :=
      Sum.elim (Sum.elim (fun j => residueRV O (s j)) (fun _ => 1))
        ![residueRV O t, residueRV O (normalizedMap ψ u s i),
          residueRV O (normalizedMap ψ u 1 i)]
    have hσ₁ : (fun j => rvResidue O (v (.inl (.inr j)))) = 1 := by
      funext j
      simp only [v, Sum.elim_inl, Sum.elim_inr, rvResidue_one']
      rfl
    have hmem := hδ v ⟨hR t, ⟨fun j => hR _, by simp [v]⟩, fun j => rfl,
      ⟨fun j => h1R, by rw [hσ₁]; rfl⟩⟩
    rw [embeddedResidueSet_eq_image] at hmem
    obtain ⟨r, hr, hre⟩ := hmem
    convert hr using 1
    funext l
    have hl := congrFun hre l
    simp only [Function.comp_apply] at hl
    rw [← rvResidue_residueRV O (r l), hl]
    rcases l with (l | l) | l
    · simp [diffTestVec]
    · simp [diffTestVec, v]
    · fin_cases l <;> simp [diffTestVec, v]

/-- **The differentiability locus of a map with a definable graph is definable.** -/
theorem isRVSet_derivLocus (hres : ResidueFieldQE O J) {n m : ℕ}
    (ψ : (Fin n → RV0 O) → Fin m → RV0 O)
    (hψ : isRVSet M₀ S {v : Fin n ⊕ Fin m → RV0 O | v ∘ Sum.inr = ψ (v ∘ Sum.inl)}) :
    isRVSet M₀ S (derivLocus ψ) := by
  classical
  have key (i : Fin m) : isRVSet M₀ S {u | ∃ d : Fin n → Residue O, ∀ ε > 0, ∃ δ > 0,
      ∀ (t : Residue O) (s : Fin n → Residue O), 0 ≤ t → t < δ → (∀ j, |s j - 1| ≤ t) →
        |normalizedMap ψ u s i - normalizedMap ψ u 1 i - ∑ j, d j * (s j - 1)| ≤ ε * t} := by
    have hG := isRVSet_normalizedValue ψ hψ i
    have hemb := isRVSet_embedded (S := S) hres (D := diffTestSet (Residue O) n)
      (fun F hF => definable_diffTestSet F hF n)
    -- the coordinates `u, d, ε, δ` and `σ, σ₁, (t, y, y₀)`
    let X : Type := ((Fin n ⊕ Fin n) ⊕ Unit) ⊕ Unit
    let Y : Type := (Fin n ⊕ Fin n) ⊕ Fin 3
    let ua : Fin n → X ⊕ Y := fun l => .inl (.inl (.inl (.inl l)))
    let da : Fin n → X ⊕ Y := fun l => .inl (.inl (.inl (.inr l)))
    let εa : X ⊕ Y := .inl (.inl (.inr ()))
    let δa : X ⊕ Y := .inl (.inr ())
    let sa : Fin n → X ⊕ Y := fun j => .inr (.inl (.inl j))
    let σa : Fin n → X ⊕ Y := fun j => .inr (.inl (.inr j))
    let ta : X ⊕ Y := .inr (.inr 0)
    let ya : X ⊕ Y := .inr (.inr 1)
    let y₀a : X ⊕ Y := .inr (.inr 2)
    have hG' (a b : Fin n → X ⊕ Y) (c : X ⊕ Y) : isRVSet M₀ S
        {w : X ⊕ Y → RV0 O | IsNormalizedValue ψ i (fun l => w (a l)) (fun j => w (b j)) (w c)} :=
      isRVSet_precomp (M := M₀) (S := S) (Sum.elim (Sum.elim a b) fun _ => c) hG
    have hhyp : isRVSet M₀ S {w : X ⊕ Y → RV0 O | w ta ∈ range (residueRV O) ∧
        IsNormalizedValue ψ i (fun l => w (ua l)) (fun j => w (sa j)) (w ya) ∧
        (∀ j, w (σa j) = 1) ∧
        IsNormalizedValue ψ i (fun l => w (ua l)) (fun j => w (σa j)) (w y₀a)} := by
      have h := isRVSet_inter (isRVSet_coord_mem_residueRange (S := S) ta)
        (isRVSet_inter (hG' ua sa ya) (isRVSet_inter
          (isRVSet_iInter fun j => isRVSet_eq_param (S := S) (σa j) 1 (one_mem_base (S := S)))
          (hG' ua σa y₀a)))
      convert h using 1
      ext w
      simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
    have htest : isRVSet M₀ S {w : X ⊕ Y → RV0 O |
        diffTestVec (fun l => w (da l)) (fun j => w (sa j)) (w εa) (w δa) (w ta) (w ya) (w y₀a) ∈
          embeddedResidueSet O (diffTestSet (Residue O) n)} := by
      have h := isRVSet_precomp (M := M₀) (S := S)
        (Sum.elim (Sum.elim da sa) ![εa, δa, ta, ya, y₀a]) hemb
      convert h using 1
      ext w
      simp only [mem_ofPred_eq]
      have he : diffTestVec (fun l => w (da l)) (fun j => w (sa j)) (w εa) (w δa) (w ta) (w ya)
          (w y₀a) = w ∘ Sum.elim (Sum.elim da sa) ![εa, δa, ta, ya, y₀a] := by
        funext l
        rcases l with (l | l) | l
        · rfl
        · rfl
        · fin_cases l <;> rfl
      rw [he]
    have h4 := isRVSet_forall (M := M₀) (S := S) (J := Y) (isRVSet_imp hhyp htest)
    have h3 := isRVSet_project (M := M₀) (S := S) (J := Unit)
      (isRVSet_inter (isRVSet_coord_mem_residueRange (S := S) (.inr ())) h4)
    have h2 := isRVSet_forall (M := M₀) (S := S) (J := Unit)
      (isRVSet_imp (isRVSet_coord_mem_residueRange (S := S) (.inr ())) h3)
    have h1 := isRVSet_project (M := M₀) (S := S) (J := Fin n)
      (isRVSet_inter (isRVSet_iInter fun j => isRVSet_coord_mem_residueRange (S := S)
        (Sum.inr j : Fin n ⊕ Fin n)) h2)
    convert h1 using 1
    ext u
    rw [mem_ofPred_eq, rowDeriv_iff_rv]
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, Sum.elim_inl, Sum.elim_inr, ua, da, εa,
      δa, sa, σa, ta, ya, y₀a]
    exact Iff.rfl
  have h := isRVSet_iInter fun i => key i
  convert h using 1
  ext u
  simp only [derivLocus, HasNormalizedDerivative, mem_ofPred_eq, mem_iInter]
  constructor
  · rintro ⟨D, hD⟩ i
    exact ⟨D i, hD i⟩
  · intro hD
    choose D hD using hD
    exact ⟨Matrix.of D, hD⟩

end Definability

/-! ### Refinement of a definable bijection -/

section Refinement

variable {J : Language.{u, u}} [J.Structure K] [J.Structure (Residue O)] {E : Type u}
  {P : E → RV0 O → RV0 O} {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}

local notation "M₀" => canonicalStructure (L := J) O hO.out P

variable (laws : OrdinaryRVProjectionLaws (canonicalStructure (L := J) O hO.out P))
  (tsmooth : TorsorGenericSmoothness O (canonicalStructure (L := J) O hO.out P))
  (induced : HasInducedResidueDefinability O (canonicalStructure (L := J) O hO.out P))
  (pure : ResidueUnaryCalculus (L := J) O)
  (T : RVValueSection O)
  (separate : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)),
    isRVSet (canonicalStructure (L := J) O hO.out P) S D →
    SeparatedSets (fun _ => True) (fun _ => True)
      {w : (I → O.ValueGroupˣ) × (I → Residue O) | (fun i => T.join (w.1 i) (w.2 i)) ∈ D})
  (hres : ResidueFieldQE O J)

omit hO in
/-- A set with empty interior after removing its interior. -/
theorem interior_sdiff_interior_eq_empty {X : Type*} [TopologicalSpace X] (A : Set X) :
    interior (A \ interior A) = ∅ :=
  eq_empty_of_forall_notMem fun _ hx => (interior_subset hx).2 (interior_mono sdiff_subset hx)

include laws tsmooth induced pure separate hres in
/-- **Refinement of a definable bijection.** A definable bijection graph `C ⊆ RV^k × RV^k` between
tuples with nonzero coordinates is the disjoint union of two definable bijection graphs: `C₁`,
whose domain is open and which is differentiable at every point of it (a local function that is
differentiable in the sense of §2.3, with its normalized partial derivatives), and `C₂`, whose
domain has `RV`-dimension less than `k`. -/
theorem exists_differentiable_refinement {k : ℕ} {C : Set ((Fin k → RV0 O) × (Fin k → RV0 O))}
    (hC : isRVSet M₀ S {w : Fin k ⊕ Fin k → RV0 O | (w ∘ Sum.inl, w ∘ Sum.inr) ∈ C})
    (hbij : ∀ p ∈ C, ∀ q ∈ C, (p.1 = q.1 ↔ p.2 = q.2))
    (hnz : ∀ p ∈ C, ∀ l, p.1 l ≠ 0 ∧ p.2 l ≠ 0) :
    ∃ C₁ C₂ : Set ((Fin k → RV0 O) × (Fin k → RV0 O)), C = C₁ ∪ C₂ ∧ Disjoint C₁ C₂ ∧
      isRVSet M₀ S {w : Fin k ⊕ Fin k → RV0 O | (w ∘ Sum.inl, w ∘ Sum.inr) ∈ C₁} ∧
      isRVSet M₀ S {w : Fin k ⊕ Fin k → RV0 O | (w ∘ Sum.inl, w ∘ Sum.inr) ∈ C₂} ∧
      IsOpen (Prod.fst '' C₁) ∧
      (∀ p ∈ C₁, ∃ φ D, IsLocalFunctionAt O C₁ p.1 p.2 φ ∧ HasNormalizedDerivative φ p.1 D ∧
        HasNormalizedPartials O φ p.1 D) ∧
      RVDimLT O (Prod.fst '' C₂) k := by
  classical
  -- the domain and the map
  let Dom : Set (Fin k → RV0 O) := Prod.fst '' C
  have hDom : isRVSet M₀ S Dom := by
    convert isRVSet_project (M := M₀) (S := S) hC using 1
    ext u
    simp only [Dom, mem_image, mem_ofPred_eq, Sum.elim_comp_inl, Sum.elim_comp_inr]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.2, hp⟩
    · rintro ⟨v, hv⟩
      exact ⟨(u, v), hv, rfl⟩
  let ψ : (Fin k → RV0 O) → Fin k → RV0 O := fun u =>
    if h : ∃ v, (u, v) ∈ C then h.choose else 0
  have hψC (u : Fin k → RV0 O) (hu : u ∈ Dom) : (u, ψ u) ∈ C := by
    obtain ⟨p, hp, rfl⟩ := hu
    have h : ∃ v, (p.1, v) ∈ C := ⟨p.2, hp⟩
    simp only [ψ, h, ↓reduceDIte]
    exact h.choose_spec
  have hCψ (u v : Fin k → RV0 O) (h : (u, v) ∈ C) : v = ψ u :=
    (hbij (u, v) h (u, ψ u) (hψC u ⟨_, h, rfl⟩)).mp rfl
  have hψ0 (u : Fin k → RV0 O) (hu : u ∉ Dom) : ψ u = 0 := by
    have h : ¬ ∃ v, (u, v) ∈ C := fun ⟨v, hv⟩ => hu ⟨_, hv, rfl⟩
    simp only [ψ, h, ↓reduceDIte]
  -- the graph of `ψ` over its domain, and everywhere
  have hgraph : isRVSet M₀ S
      {w : Fin k ⊕ Fin k → RV0 O | w ∘ Sum.inl ∈ Dom ∧ w ∘ Sum.inr = ψ (w ∘ Sum.inl)} := by
    convert hC using 1
    ext w
    simp only [mem_ofPred_eq]
    constructor
    · rintro ⟨hw, he⟩
      rw [he]
      exact hψC _ hw
    · intro hw
      exact ⟨⟨_, hw, rfl⟩, hCψ _ _ hw⟩
  have hzero : isRVSet M₀ S {w : Fin k ⊕ Fin k → RV0 O | w ∘ Sum.inl ∉ Dom ∧ w ∘ Sum.inr = 0} := by
    have h := isRVSet_inter (isRVSet_compl (isRVSet_precomp (M := M₀) (S := S) Sum.inl hDom))
      (isRVSet_iInter fun l : Fin k => isRVSet_eq_param (S := S) (Sum.inr l : Fin k ⊕ Fin k) 0
        (S.closed .rvZero (fun i => i.elim0) (fun i => i.elim0)))
    convert h using 1
    ext w
    simp only [mem_ofPred_eq, mem_inter_iff, mem_compl_iff, mem_iInter, funext_iff,
      Function.comp_apply, Pi.zero_apply]
  have htotal : isRVSet M₀ S {v : Fin k ⊕ Fin k → RV0 O | v ∘ Sum.inr = ψ (v ∘ Sum.inl)} := by
    convert isRVSet_union₂ hgraph hzero using 1
    ext w
    simp only [mem_ofPred_eq, mem_union]
    by_cases hw : w ∘ Sum.inl ∈ Dom
    · simp [hw]
    · simp [hw, hψ0 _ hw]
  have hDnz : ∀ u ∈ Dom, ∀ l, u l ≠ 0 := by
    rintro _ ⟨p, hp, rfl⟩ l
    exact (hnz p hp l).1
  have hψnz : ∀ u ∈ Dom, ∀ l, ψ u l ≠ 0 := fun u hu l => (hnz _ (hψC u hu) l).2
  -- the open part of the differentiability locus
  let G : Set (Fin k → RV0 O) := interior (Dom ∩ derivLocus ψ)
  have hPL := isRVSet_derivLocus (S := S) hres ψ htotal
  have hG : isRVSet M₀ S G := isRVSet_interior (isRVSet_inter hDom hPL)
  have hGD : G ⊆ Dom := fun u hu => (interior_subset hu).1
  let C₁ := {p ∈ C | p.1 ∈ G}
  let C₂ := {p ∈ C | p.1 ∉ G}
  have himage₁ : Prod.fst '' C₁ = G := by
    ext u
    constructor
    · rintro ⟨p, ⟨-, hp⟩, rfl⟩
      exact hp
    · intro hu
      exact ⟨(u, ψ u), ⟨hψC u (hGD hu), hu⟩, rfl⟩
  have himage₂ : Prod.fst '' C₂ = Dom \ G := by
    ext u
    constructor
    · rintro ⟨p, ⟨hp, hpG⟩, rfl⟩
      exact ⟨⟨p, hp, rfl⟩, hpG⟩
    · rintro ⟨hu, huG⟩
      exact ⟨(u, ψ u), ⟨hψC u hu, huG⟩, rfl⟩
  refine ⟨C₁, C₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext p
    by_cases hp : p.1 ∈ G <;> simp [C₁, C₂, hp]
  · exact Set.disjoint_left.mpr fun p hp₁ hp₂ => hp₂.2 hp₁.2
  · exact isRVSet_inter hC (isRVSet_precomp (M := M₀) (S := S) Sum.inl hG)
  · exact isRVSet_inter hC (isRVSet_compl (isRVSet_precomp (M := M₀) (S := S) Sum.inl hG))
  · rw [himage₁]
    exact isOpen_interior
  · rintro p ⟨hp, hpG⟩
    have hd := (interior_subset hpG).2.choose_spec
    refine ⟨ψ, (interior_subset hpG).2.choose, ⟨G, univ, isOpen_interior, isOpen_univ, hpG,
      mem_univ _, mapsTo_univ _ _, fun x hx y _ => ?_⟩, hd, hd.hasNormalizedPartials⟩
    constructor
    · rintro ⟨hxy, -⟩
      exact hCψ x y hxy
    · rintro rfl
      exact ⟨hψC x (hGD hx), hx⟩
  · -- the rest of the domain has empty interior
    rw [himage₂]
    have h₂ : interior (interior Dom \ derivLocus ψ) = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => ?_
      obtain ⟨y, hy, D, hD⟩ := exists_hasNormalizedDerivative tsmooth induced pure laws T
        separate ψ hgraph hDnz hψnz isOpen_interior ⟨x, hx⟩
        fun z hz => interior_subset (interior_subset hz).1
      exact (interior_subset hy).2 ⟨D, hD⟩
    have hsub : Dom \ G ⊆ ((Dom \ interior Dom) ∪ (interior Dom \ derivLocus ψ)) ∪
        ((Dom ∩ derivLocus ψ) \ G) := by
      rintro u ⟨hu, huG⟩
      by_cases h1 : u ∈ interior Dom
      · by_cases h2 : u ∈ derivLocus ψ
        · exact Or.inr ⟨⟨hu, h2⟩, huG⟩
        · exact Or.inl (Or.inr ⟨h1, h2⟩)
      · exact Or.inl (Or.inl ⟨hu, h1⟩)
    refine RVDimLT.mono O (rvDimLT_union laws (isRVSet_union₂
      (isRVSet_inter hDom (isRVSet_compl (isRVSet_interior hDom)))
      (isRVSet_inter (isRVSet_interior hDom) (isRVSet_compl hPL)))
      (isRVSet_inter (isRVSet_inter hDom hPL) (isRVSet_compl hG))
      (rvDimLT_union laws (isRVSet_inter hDom (isRVSet_compl (isRVSet_interior hDom)))
        (isRVSet_inter (isRVSet_interior hDom) (isRVSet_compl hPL))
        (rvDimLT_of_interior_eq_empty (interior_sdiff_interior_eq_empty Dom))
        (rvDimLT_of_interior_eq_empty h₂))
      (rvDimLT_of_interior_eq_empty (interior_sdiff_interior_eq_empty _))) hsub

end Refinement

/-! ### Remark 3.9 -/

section Main

variable {J : Language.{u, u}} [J.Structure K] [J.Structure (Residue O)] {E : Type u}
  {P : E → RV0 O → RV0 O} {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}

local notation "M₀" => canonicalStructure (L := J) O hO.out P

variable (laws : OrdinaryRVProjectionLaws (canonicalStructure (L := J) O hO.out P))
  (sat : RVCountableSaturation S)
  (tsmooth : TorsorGenericSmoothness O (canonicalStructure (L := J) O hO.out P))
  (induced : HasInducedResidueDefinability O (canonicalStructure (L := J) O hO.out P))
  (pure : ResidueUnaryCalculus (L := J) O)
  (T : RVValueSection O)
  (separate : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)),
    isRVSet (canonicalStructure (L := J) O hO.out P) S D →
    SeparatedSets (fun _ => True) (fun _ => True)
      {w : (I → O.ValueGroupˣ) × (I → Residue O) | (fun i => T.join (w.1 i) (w.2 i)) ∈ D})
  (hres : ResidueFieldQE O J)

include sat in
/-- **`F†` is the disjoint union of the graphs of finitely many definable bijections**: the pieces
of `exists_rvCorrespondence_pieces`, each with the earlier ones removed. -/
theorem exists_rvCorrespondence_disjoint_pieces {k : ℕ} (U V : RVObject M₀ S k)
    (F : U.carrier ≃ V.carrier)
    (hF : SortedDefinableOver M₀ S.carrier
      (rvGraph (X := CanonicalSort O) fun x : U.carrier => (F x).val)) :
    ∃ (N : ℕ) (C : Fin N → Set ((Fin k → RV0 O) × (Fin k → RV0 O))),
      (∀ i, isRVSet M₀ S {w : Fin k ⊕ Fin k → RV0 O | (w ∘ Sum.inl, w ∘ Sum.inr) ∈ C i}) ∧
      (∀ i, ∀ p ∈ C i, ∀ q ∈ C i, (p.1 = q.1 ↔ p.2 = q.2)) ∧
      Pairwise (fun i j => Disjoint (C i) (C j)) ∧
      rvCorrespondence U V F = ⋃ i, C i := by
  classical
  obtain ⟨N, C₀, hdef, hbij, hcov⟩ := exists_rvCorrespondence_pieces sat U V F hF
  let C : Fin N → Set ((Fin k → RV0 O) × (Fin k → RV0 O)) := fun i =>
    C₀ i ∩ ⋂ j : Fin N, {p | j < i → p ∉ C₀ j}
  refine ⟨N, C, fun i => ?_, fun i p hp q hq => hbij i p hp.1 q hq.1, ?_, ?_⟩
  · have hj (j : Fin N) : isRVSet M₀ S
        {w : Fin k ⊕ Fin k → RV0 O | j < i → (w ∘ Sum.inl, w ∘ Sum.inr) ∉ C₀ j} := by
      by_cases hji : j < i
      · convert isRVSet_compl (hdef j) using 1
        ext w
        simp [hji]
      · convert isRVSet_univ (S := S) (I := Fin k ⊕ Fin k) using 1
        ext w
        simp [hji]
    convert isRVSet_inter (hdef i) (isRVSet_iInter hj) using 1
    ext w
    simp [C]
  · intro i j hij
    refine Set.disjoint_left.mpr fun p hpi hpj => ?_
    rcases lt_or_gt_of_ne hij with h | h
    · exact (mem_iInter.mp hpj.2 i) h hpi.1
    · exact (mem_iInter.mp hpi.2 j) h hpj.1
  · rw [hcov]
    ext p
    simp only [mem_iUnion]
    constructor
    · rintro ⟨i₀, h₀⟩
      obtain ⟨i, hi, hmin⟩ := WellFounded.has_min wellFounded_lt {i | p ∈ C₀ i} ⟨i₀, h₀⟩
      exact ⟨i, hi, mem_iInter.mpr fun j hj hpj => hmin j hpj hj⟩
    · rintro ⟨i, hi, -⟩
      exact ⟨i, hi⟩

include laws sat tsmooth induced pure separate hres in
/-- **Remark 3.9: `F†` decomposes into finitely many definable bijections, differentiable at every
point when their domain has `RV`-dimension `k`.** For a morphism `F : (U, f) → (V, g)` of
`RV[k]`, a bijection with a definable graph, `F† = {(f(u), g(F(u)))}` is the union of finitely
many pairwise disjoint definable sets `C i`, each the graph of a bijection, such that each `C i`
either has a domain of `RV`-dimension less than `k`, or has an open domain at each point of which
it is differentiable: a local function (§2.3) that is differentiable in the sense of §2.3, whose
normalized derivative is the matrix of its normalized partial derivatives. -/
theorem exists_rvCorrespondence_differentiable_pieces' {k : ℕ} (U V : RVObject M₀ S k)
    (F : U.carrier ≃ V.carrier)
    (hF : SortedDefinableOver M₀ S.carrier
      (rvGraph (X := CanonicalSort O) fun x : U.carrier => (F x).val)) :
    ∃ (N : ℕ) (C : Fin N → Set ((Fin k → RV0 O) × (Fin k → RV0 O))),
      (∀ i, isRVSet M₀ S {w : Fin k ⊕ Fin k → RV0 O | (w ∘ Sum.inl, w ∘ Sum.inr) ∈ C i}) ∧
      (∀ i, ∀ p ∈ C i, ∀ q ∈ C i, (p.1 = q.1 ↔ p.2 = q.2)) ∧
      Pairwise (fun i j => Disjoint (C i) (C j)) ∧
      rvCorrespondence U V F = ⋃ i, C i ∧
      ∀ i, RVDimLT O (Prod.fst '' C i) k ∨
        (IsOpen (Prod.fst '' C i) ∧ ∀ p ∈ C i, ∃ φ D,
          IsLocalFunctionAt O (C i) p.1 p.2 φ ∧ HasNormalizedDerivative φ p.1 D ∧
            HasNormalizedPartials O φ p.1 D) := by
  classical
  obtain ⟨N, C, hdef, hbij, hdisj, hcov⟩ := exists_rvCorrespondence_disjoint_pieces sat U V F hF
  have hnz (i : Fin N) : ∀ p ∈ C i, ∀ l, p.1 l ≠ 0 ∧ p.2 l ≠ 0 := by
    intro p hp l
    have hp' : p ∈ rvCorrespondence U V F := hcov ▸ mem_iUnion.mpr ⟨i, hp⟩
    obtain ⟨x, rfl⟩ := hp'
    exact ⟨label_ne_zero U x l, label_ne_zero V (F x) l⟩
  choose C₁ C₂ hC hdisj₁₂ hdef₁ hdef₂ hopen hdiff hsmall using fun i =>
    exists_differentiable_refinement laws tsmooth induced pure T separate hres (hdef i) (hbij i)
      (hnz i)
  let e : Fin (N * 2) ≃ Fin N × Fin 2 := finProdFinEquiv.symm
  let D : Fin (N * 2) → Set ((Fin k → RV0 O) × (Fin k → RV0 O)) := fun a =>
    if (e a).2 = 0 then C₁ (e a).1 else C₂ (e a).1
  have hD₁ (a : Fin (N * 2)) (h : (e a).2 = 0) : D a = C₁ (e a).1 := by simp [D, h]
  have hD₂ (a : Fin (N * 2)) (h : (e a).2 ≠ 0) : D a = C₂ (e a).1 := by simp [D, h]
  have hDsub (a : Fin (N * 2)) : D a ⊆ C (e a).1 := by
    by_cases h : (e a).2 = 0
    · rw [hD₁ a h, hC]
      exact subset_union_left
    · rw [hD₂ a h, hC]
      exact subset_union_right
  refine ⟨N * 2, D, fun a => ?_, fun a p hp q hq => hbij _ p (hDsub a hp) q (hDsub a hq),
    fun a b hab => ?_, ?_, fun a => ?_⟩
  · by_cases h : (e a).2 = 0
    · rw [hD₁ a h]
      exact hdef₁ _
    · rw [hD₂ a h]
      exact hdef₂ _
  · show Disjoint (D a) (D b)
    by_cases hi : (e a).1 = (e b).1
    · have h2 : (e a).2 ≠ (e b).2 := fun h2 => hab (e.injective (Prod.ext hi h2))
      have hfin (c : Fin 2) : c = 0 ∨ c = 1 := by fin_cases c <;> simp
      rcases hfin (e a).2 with ha | ha <;> rcases hfin (e b).2 with hb | hb
      · exact absurd (ha.trans hb.symm) h2
      · rw [hD₁ a ha, hD₂ b (by rw [hb]; decide), ← hi]
        exact hdisj₁₂ _
      · rw [hD₂ a (by rw [ha]; decide), hD₁ b hb, ← hi]
        exact (hdisj₁₂ _).symm
      · exact absurd (ha.trans hb.symm) h2
    · exact (hdisj hi).mono (hDsub a) (hDsub b)
  · rw [hcov]
    ext p
    simp only [mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      rw [hC i] at hi
      rcases hi with hi | hi
      · refine ⟨e.symm (i, 0), ?_⟩
        rw [hD₁ _ (by simp)]
        simpa using hi
      · refine ⟨e.symm (i, 1), ?_⟩
        rw [hD₂ _ (by simp)]
        simpa using hi
    · rintro ⟨a, ha⟩
      exact ⟨_, hDsub a ha⟩
  · by_cases h : (e a).2 = 0
    · rw [hD₁ a h]
      exact Or.inr ⟨hopen _, hdiff _⟩
    · rw [hD₂ a h]
      exact Or.inl (hsmall _)

include laws sat tsmooth induced pure separate hres in
/-- **Remark 3.9 in the paper's form**: for a morphism `F : (U, f) → (V, g)` of `RV[k]`, the
correspondence `F†` decomposes into the graphs of finitely many pairwise disjoint definable
bijections `F†_i` such that each `F†_i` is differentiable everywhere if `dom(F†_i)` has
`RV`-dimension `k`: its domain is open, and at every point of its graph it is a local function
that is differentiable in the sense of §2.3, with its normalized partial derivatives. -/
theorem exists_rvCorrespondence_differentiable_pieces {k : ℕ} (U V : RVObject M₀ S k)
    (F : U.carrier ≃ V.carrier)
    (hF : SortedDefinableOver M₀ S.carrier
      (rvGraph (X := CanonicalSort O) fun x : U.carrier => (F x).val)) :
    ∃ (N : ℕ) (C : Fin N → Set ((Fin k → RV0 O) × (Fin k → RV0 O))),
      (∀ i, isRVSet M₀ S {w : Fin k ⊕ Fin k → RV0 O | (w ∘ Sum.inl, w ∘ Sum.inr) ∈ C i}) ∧
      (∀ i, ∀ p ∈ C i, ∀ q ∈ C i, (p.1 = q.1 ↔ p.2 = q.2)) ∧
      Pairwise (fun i j => Disjoint (C i) (C j)) ∧
      rvCorrespondence U V F = ⋃ i, C i ∧
      ∀ i, ¬ RVDimLT O (Prod.fst '' C i) k →
        IsOpen (Prod.fst '' C i) ∧ ∀ p ∈ C i, ∃ φ D,
          IsLocalFunctionAt O (C i) p.1 p.2 φ ∧ HasNormalizedDerivative φ p.1 D ∧
            HasNormalizedPartials O φ p.1 D := by
  obtain ⟨N, C, hdef, hbij, hdisj, hcov, hdiff⟩ :=
    exists_rvCorrespondence_differentiable_pieces' laws sat tsmooth induced pure T separate hres
      U V F hF
  exact ⟨N, C, hdef, hbij, hdisj, hcov, fun i hi => (hdiff i).resolve_left hi⟩

end Main

end General

end IntegrationTCVF.Section3
