module

public import TCVFSection3.NormalizedCalculus
public import TCVFSection3.DifferentiablePieces
import all Section2.ResidueTopology

/-!
# Remark 3.5 for `μRV[k]` and `μΓRV[k]` · The Jacobian condition under identities, composites and
inverses

A morphism `F : (U, f, ω) → (V, g, σ)` of `μRV[k]` or `μΓRV[k]` (Definition 3.10) is a definable
bijection satisfying the identity of total weights in `|Γ|` at every point and, off a definable
set of `RV`-dimension less than `k`, the Jacobian identity: the correspondence `F†` has a normalized
Jacobian `J` at `(f(x), g(F(x)))` and the volume forms differ by `jcb_RV`. This file shows that the
Jacobian condition, for any identity `P x J` between the volume forms and the Jacobian, passes to
identities, composites and inverses, given the corresponding algebraic step for `P`.

* **Differentiable local functions** (`exists_small_local_derivative`): off a small definable set,
  `F†` is a local function at `(f(x), g(F(x)))` whose local function is differentiable at `f(x)`
  (§2.3), by Remark 3.9 (`exists_rvCorrespondence_differentiable_pieces`), the local bijection
  property (`rvCorrespondence_isLocalBijectionAt`) and the continuity of differentiable maps.
  Two local functions of the same correspondence at the same pair agree near the point when one
  of them is continuous (`IsLocalFunctionAt.eventuallyEq`), so the normalized partial derivatives
  of the local function in the Jacobian condition are the derivative of this one
  (`GenericJacobian.upgrade`).
* **Identities** (`GenericJacobian.refl`): the diagonal is a local function with the identity as
  local function at the points whose label is interior to the image of the label.
* **Composites** (`GenericJacobian.trans`): off a small set, the local function of `(G ∘ F)†`
  agrees near `f(x)` with the composite of those of `F†` and `G†` (`exists_small_comp_locality`),
  by the continuity of the maps induced on labels by `F` and `G ∘ F` on the lexicographic tag
  pieces of `U`; the chain rule (`HasNormalizedDerivative.comp`) gives the derivative `E D`.
* **Inverses** (`GenericJacobian.symm`): `(F⁻¹)†` is the transpose of `F†`; the derivatives `D` of
  `F` and `E` of `F⁻¹` satisfy `E D = 1` (`HasNormalizedDerivative.mul_eq_one_of_leftInverse`).
* Preimages and images of small definable sets under definable bijections are small
  (`rvDimLT_preimage_of_equiv`), by the invariance of `RV`-dimension.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5 FirstOrder Set
open Filter Topology

set_option backward.isDefEq.respectTransparency false

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]

/-- The order of `RV` (first paper, `rvLinearOrder`). -/
@[instance_reducible]
local instance rcRVOrder : LinearOrder (RV0 O) := rvLinearOrder O hO.out

local instance rcRVOrderTopology : OrderTopology (RV0 O) := ⟨rfl⟩

local instance rcResidueOrderTopology : OrderTopology (Residue O) := ⟨rfl⟩

/-! ### Jacobian algebra -/

section Algebra

omit [LinearOrder K] [IsStrictOrderedRing K] hO

/-- `jcb_RV(u, v; J₁) · jcb_RV(v, w; J₂) = jcb_RV(u, w; J₂ J₁)`. -/
theorem rvJacobian_mul_rvJacobian {k : ℕ} (u v w : Fin k → RV0 O) (hv : ∀ i, v i ≠ 0)
    (J₁ J₂ : Residue O) :
    rvJacobian O u v J₁ * rvJacobian O v w J₂ = rvJacobian O u w (J₂ * J₁) := by
  have hp : ∏ i, v i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hv i
  simp only [rvJacobian, residueRV_mul]
  field_simp

/-- `jcb_RV(v, u; J⁻¹) = jcb_RV(u, v; J)⁻¹`. -/
theorem rvJacobian_swap_inv {k : ℕ} (u v : Fin k → RV0 O) (J : Residue O) :
    rvJacobian O v u J⁻¹ = (rvJacobian O u v J)⁻¹ := by
  rw [rvJacobian, rvJacobian, residueRV_inv]
  rw [mul_inv (α := RV0 O), mul_inv (α := RV0 O), inv_inv (G := RV0 O)]
  rw [mul_comm ((∏ i, v i)⁻¹) (∏ i, u i)]

/-- `jcb_RV(u, u; 1) = 1` at a point with nonzero coordinates. -/
theorem rvJacobian_self_one {k : ℕ} (u : Fin k → RV0 O) (hu : ∀ i, u i ≠ 0) :
    rvJacobian O u u 1 = 1 := by
  have hp : ∏ i, u i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hu i
  rw [rvJacobian, residueRV_one, mul_one (M := RV0 O), inv_mul_cancel₀ (G₀ := RV0 O) hp]

/-- The `|Γ|`-Jacobian is a cocycle. -/
theorem absGammaJacobian_mul_absGammaJacobian {k : ℕ} (u v w : Fin k → RV0 O)
    (hv : ∀ i, v i ≠ 0) :
    absGammaJacobian O u v * absGammaJacobian O v w = absGammaJacobian O u w := by
  have hp : ∏ i, unsignedValue O (v i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => unsignedValue_ne_zero O (hv i)
  simp only [absGammaJacobian]
  field_simp

/-- `|jcb_Γ|(v, u) = |jcb_Γ|(u, v)⁻¹`. -/
theorem absGammaJacobian_swap {k : ℕ} (u v : Fin k → RV0 O) :
    absGammaJacobian O v u = (absGammaJacobian O u v)⁻¹ := by
  simp only [absGammaJacobian, mul_inv, inv_inv]
  exact mul_comm _ _

/-- `|jcb_Γ|(u, u) = 1` at a point with nonzero coordinates. -/
theorem absGammaJacobian_self {k : ℕ} (u : Fin k → RV0 O) (hu : ∀ i, u i ≠ 0) :
    absGammaJacobian O u u = 1 := by
  have hp : ∏ i, unsignedValue O (u i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => unsignedValue_ne_zero O (hu i)
  exact inv_mul_cancel₀ hp

end Algebra

/-! ### Local functions -/

section Local

variable {n m : ℕ}

/-- **Two local functions agree near the point**: if `φ` and `φ'` are local functions of `C` at a
pair `(u, v) ∈ C` and `φ` is continuous at `u`, then `φ = φ'` near `u`. -/
theorem IsLocalFunctionAt.eventuallyEq {C : Set ((Fin n → RV0 O) × (Fin m → RV0 O))}
    {u : Fin n → RV0 O} {v : Fin m → RV0 O} {φ φ' : (Fin n → RV0 O) → Fin m → RV0 O}
    (h : IsLocalFunctionAt O C u v φ) (h' : IsLocalFunctionAt O C u v φ') (huv : (u, v) ∈ C)
    (hc : ContinuousAt φ u) : φ =ᶠ[𝓝 u] φ' := by
  have hφu : φ u = v := h.apply_eq O huv
  obtain ⟨U₁, V₁, hU₁, hV₁, hu₁, hv₁, hmaps₁, hC₁⟩ := h
  obtain ⟨U₂, V₂, hU₂, hV₂, hu₂, hv₂, -, hC₂⟩ := h'
  have hV : φ ⁻¹' V₂ ∈ 𝓝 u := hc.preimage_mem_nhds (hV₂.mem_nhds (hφu ▸ hv₂))
  filter_upwards [hU₁.mem_nhds hu₁, hU₂.mem_nhds hu₂, hV] with x hx₁ hx₂ hxV
  have hmem : (x, φ x) ∈ C := (hC₁ x hx₁ (φ x) (hmaps₁ hx₁)).mpr rfl
  exact (hC₂ x hx₂ (φ x) hxV).mp hmem

/-- **A local function of `C` followed by a local function of the transpose is the identity near
the point**, when the first is continuous. -/
theorem IsLocalFunctionAt.comp_swap_eventuallyEq {C : Set ((Fin n → RV0 O) × (Fin m → RV0 O))}
    {u : Fin n → RV0 O} {v : Fin m → RV0 O} {φ : (Fin n → RV0 O) → Fin m → RV0 O}
    {ψ : (Fin m → RV0 O) → Fin n → RV0 O}
    (h : IsLocalFunctionAt O C u v φ) (h' : IsLocalFunctionAt O (Prod.swap ⁻¹' C) v u ψ)
    (huv : (u, v) ∈ C) (hc : ContinuousAt φ u) : ψ ∘ φ =ᶠ[𝓝 u] id := by
  have hφu : φ u = v := h.apply_eq O huv
  obtain ⟨U₁, V₁, hU₁, hV₁, hu₁, hv₁, hmaps₁, hC₁⟩ := h
  obtain ⟨V₂, U₂, hV₂, hU₂, hv₂, hu₂, -, hC₂⟩ := h'
  have hV : φ ⁻¹' V₂ ∈ 𝓝 u := hc.preimage_mem_nhds (hV₂.mem_nhds (hφu ▸ hv₂))
  filter_upwards [hU₁.mem_nhds hu₁, hU₂.mem_nhds hu₂, hV] with x hx₁ hx₂ hxV
  have hmem : (x, φ x) ∈ C := (hC₁ x hx₁ (φ x) (hmaps₁ hx₁)).mpr rfl
  exact ((hC₂ (φ x) hxV x hx₂).mp hmem).symm

end Local

/-! ### The correspondence of an inverse -/

section Correspondence

variable {L : Language} {E : Type*} {M : SortedStructure L E (CanonicalSort O)}
  {S : SortedSubstructure M}

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- `(F⁻¹)†` is the transpose of `F†`. -/
theorem rvCorrespondence_symm {k : ℕ} (U V : RVObject M S k) (F : U.carrier ≃ V.carrier) :
    rvCorrespondence V U F.symm = Prod.swap ⁻¹' rvCorrespondence U V F := by
  ext p
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨F.symm y, by simp⟩
  · rintro ⟨x, hx⟩
    refine ⟨F x, ?_⟩
    rw [← Prod.swap_swap p, ← hx]
    simp

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- `(G ∘ F)† ⊆ G† ∘ F†`. -/
theorem rvCorrespondence_trans_sub {k : ℕ} (U V W : RVObject M S k) (F : U.carrier ≃ V.carrier)
    (G : V.carrier ≃ W.carrier) :
    rvCorrespondence U W (F.trans G) ⊆
      {p | ∃ b, (p.1, b) ∈ rvCorrespondence U V F ∧ (b, p.2) ∈ rvCorrespondence V W G} := by
  rintro _ ⟨x, rfl⟩
  exact ⟨_, ⟨x, rfl⟩, ⟨F x, rfl⟩⟩

end Correspondence

/-! ### Small sets under definable bijections -/

section Canonical

variable {J : Language.{u, u}} [J.Structure K] [J.Structure (Residue O)] {E : Type u}
  {P : E → RV0 O → RV0 O} {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}

local notation "M₀" => canonicalStructure (L := J) O hO.out P

/-- The image `F(A)` of a subset of `U` under a bijection `F : U → V`. -/
@[expose]
def equivImage {k : ℕ} {U V : RVObject M₀ S k} (F : U.carrier ≃ V.carrier)
    (A : Set (Fin U.arity → RV0 O)) : Set (Fin V.arity → RV0 O) :=
  {v | ∃ x : U.carrier, x.val ∈ A ∧ (F x).val = v}

/-- The image of a definable set under a bijection with a definable graph is definable. -/
theorem isRVSet_equivImage {k : ℕ} {U V : RVObject M₀ S k} (F : U.carrier ≃ V.carrier)
    (hF : SortedDefinableOver M₀ S.carrier
      (rvGraph (X := CanonicalSort O) fun x : U.carrier => (F x).val))
    {A : Set (Fin U.arity → RV0 O)} (hA : isRVSet M₀ S A) : isRVSet M₀ S (equivImage F A) := by
  have hE : isRVSet M₀ S {w : Fin U.arity ⊕ Fin V.arity → RV0 O | ∃ x : U.carrier,
      x.val = w ∘ Sum.inl ∧ (F x).val = w ∘ Sum.inr} := hF
  have h1 : isRVSet M₀ S {w : Fin U.arity ⊕ Fin V.arity → RV0 O | w ∘ Sum.inl ∈ A} :=
    isRVSet_precomp (M := M₀) (S := S) Sum.inl hA
  have h2 := isRVSet_inter hE h1
  have h3 := isRVSet_precomp (M := M₀) (S := S)
    (Sum.swap : Fin U.arity ⊕ Fin V.arity → Fin V.arity ⊕ Fin U.arity) h2
  have h := isRVSet_project (M := M₀) (S := S) h3
  convert h using 1
  ext v
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.val, ⟨x, rfl, rfl⟩, hx⟩
  · rintro ⟨u, ⟨x, hx, hy⟩, hA'⟩
    refine ⟨x, ?_, hy⟩
    have : x.val = u := hx
    rw [this]
    exact hA'

variable (laws : OrdinaryRVProjectionLaws (canonicalStructure (L := J) O hO.out P))

include laws in
/-- **A definable bijection preserves `RV`-dimension**: a definable subset of `U` and its image
under `F` have the same `RV`-dimension bound. -/
theorem rvDimLT_equivImage_iff {k n : ℕ} {U V : RVObject M₀ S k} (F : U.carrier ≃ V.carrier)
    (hF : SortedDefinableOver M₀ S.carrier
      (rvGraph (X := CanonicalSort O) fun x : U.carrier => (F x).val))
    {A : Set (Fin U.arity → RV0 O)} (hA : isRVSet M₀ S A) (hAU : A ⊆ U.carrier) :
    RVDimLT O (equivImage F A) n ↔ RVDimLT O A n := by
  classical
  have hFe : ∀ y : V.carrier, y.val ∈ equivImage F A → (F.symm y).val ∈ A := by
    rintro y ⟨x, hxA, hx⟩
    have e : F.symm y = x := by
      rw [Equiv.symm_apply_eq]
      exact Subtype.ext hx.symm
    rw [e]
    exact hxA
  have himg : equivImage F A ⊆ V.carrier := by
    rintro _ ⟨x, -, rfl⟩
    exact (F x).property
  let G : A ≃ equivImage F A :=
    { toFun := fun x => ⟨(F ⟨x.val, hAU x.property⟩).val, ⟨_, x.property, rfl⟩⟩
      invFun := fun y => ⟨(F.symm ⟨y.val, himg y.property⟩).val, hFe _ y.property⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun y => Subtype.ext (by simp) }
  have hG : SortedDefinableOver M₀ S.carrier
      (rvGraph (X := CanonicalSort O) fun x : A => (G x).val) := by
    have hFg : isRVSet M₀ S {w : Fin U.arity ⊕ Fin V.arity → RV0 O | ∃ x : U.carrier,
        x.val = w ∘ Sum.inl ∧ (F x).val = w ∘ Sum.inr} := hF
    have h := isRVSet_inter hFg (isRVSet_precomp (M := M₀) (S := S) Sum.inl hA)
    unfold isRVSet at h
    convert h using 1
    ext a
    change (∃ x : A, x.val = a .rv ∘ Sum.inl ∧ (G x).val = a .rv ∘ Sum.inr) ↔
      (∃ x : U.carrier, x.val = a .rv ∘ Sum.inl ∧ (F x).val = a .rv ∘ Sum.inr) ∧
        a .rv ∘ Sum.inl ∈ A
    constructor
    · rintro ⟨x, hx, hGx⟩
      exact ⟨⟨⟨x.val, hAU x.property⟩, hx, hGx⟩, hx ▸ x.property⟩
    · rintro ⟨⟨x, hx, hFx⟩, hA'⟩
      refine ⟨⟨a .rv ∘ Sum.inl, hA'⟩, rfl, ?_⟩
      have e : (⟨a .rv ∘ Sum.inl, hAU hA'⟩ : U.carrier) = x := Subtype.ext hx.symm
      change (F ⟨a .rv ∘ Sum.inl, hAU hA'⟩).val = _
      rw [e]
      exact hFx
  have heq := OrdinaryRVProjectionLaws.dim_eq laws (A := A) (B := equivImage F A)
    ⟨G, hG.mono fun _ => subset_univ _⟩
  unfold RVDimLT
  rw [heq]

include laws in
/-- **The preimage of a small definable set under a definable bijection is small.** -/
theorem rvDimLT_preimage_of_equiv {k : ℕ} {U V : RVObject M₀ S k} (F : U.carrier ≃ V.carrier)
    (hF : SortedDefinableOver M₀ S.carrier
      (rvGraph (X := CanonicalSort O) fun x : U.carrier => (F x).val))
    {X : Set (Fin V.arity → RV0 O)} (hX : isRVSet M₀ S X) (hXk : RVDimLT O X k) :
    isRVSet M₀ S {u | ∃ x : U.carrier, x.val = u ∧ (F x).val ∈ X} ∧
      RVDimLT O {u | ∃ x : U.carrier, x.val = u ∧ (F x).val ∈ X} k := by
  have hA := isRVSet_preimage_of_graph U V F hF hX
  refine ⟨hA, (rvDimLT_equivImage_iff laws F hF hA ?_).mp (RVDimLT.mono O hXk ?_)⟩
  · rintro _ ⟨x, rfl, -⟩
    exact x.property
  · rintro _ ⟨x, ⟨x', hx', hX'⟩, rfl⟩
    have : x = x' := Subtype.ext hx'.symm
    rw [this]
    exact hX'

/-! ### Identities -/

/-- **The diagonal is a local function** at `(f(x), f(x))` with the identity as local function,
when `f(x)` is interior to the image of the label. -/
theorem isLocalFunctionAt_refl {k : ℕ} (U : RVObject M₀ S k) (x : U.carrier)
    (hx : x.val ∉ labelBoundary U) :
    IsLocalFunctionAt O (rvCorrespondence U U (Equiv.refl U.carrier)) (U.label x) (U.label x)
      id := by
  have hint := label_mem_interior U x hx
  refine ⟨_, _, isOpen_interior, isOpen_interior, hint, hint, fun _ h => h, fun a ha b _ => ?_⟩
  constructor
  · rintro ⟨y, hy⟩
    exact (congrArg Prod.snd hy).symm.trans (congrArg Prod.fst hy)
  · rintro rfl
    obtain ⟨y, hy⟩ := interior_subset ha
    exact ⟨y, Prod.ext hy hy⟩

/-! ### Composites -/

variable (sat : RVCountableSaturation S)
  (tsmooth : TorsorGenericSmoothness O (canonicalStructure (L := J) O hO.out P))
  (T : RVValueSection O)
  (separate : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)),
    isRVSet (canonicalStructure (L := J) O hO.out P) S D →
    SeparatedSets (fun _ => True) (fun _ => True)
      {w : (I → O.ValueGroupˣ) × (I → Residue O) | (fun i => T.join (w.1 i) (w.2 i)) ∈ D})

include laws sat tsmooth separate in
/-- **Locality of composites**: off a definable set of `RV`-dimension less than `k`, for any local
functions `φ₁` of `F†` at `(f(x), g(F(x)))`, `φ₂` of `G†` at `(g(F(x)), h(G(F(x))))` and `φ₃` of
`(G ∘ F)†` at `(f(x), h(G(F(x))))`, `φ₃ = φ₂ ∘ φ₁` near `f(x)`. On a lexicographic tag piece `Q` of
`U` the label is injective, and the maps induced on labels by `F` and `G ∘ F` on `Q` are
continuous at `f(x)` off a small set, with `f(x)` interior to `f(Q)`. -/
theorem exists_small_comp_locality {k : ℕ} (U V W : RVObject M₀ S k) (F : U.carrier ≃ V.carrier)
    (G : V.carrier ≃ W.carrier)
    (hF : SortedDefinableOver M₀ S.carrier
      (rvGraph (X := CanonicalSort O) fun x : U.carrier => (F x).val))
    (hGF : SortedDefinableOver M₀ S.carrier
      (rvGraph (X := CanonicalSort O) fun x : U.carrier => ((F.trans G) x).val)) :
    ∃ B : Set (Fin U.arity → RV0 O), isRVSet M₀ S B ∧ RVDimLT O B k ∧
      ∀ x : U.carrier, x.val ∉ B → ∀ φ₁ φ₂ φ₃ : (Fin k → RV0 O) → Fin k → RV0 O,
        IsLocalFunctionAt O (rvCorrespondence U V F) (U.label x) (V.label (F x)) φ₁ →
        IsLocalFunctionAt O (rvCorrespondence V W G) (V.label (F x)) (W.label (G (F x))) φ₂ →
        IsLocalFunctionAt O (rvCorrespondence U W (F.trans G)) (U.label x) (W.label (G (F x))) φ₃ →
        φ₃ =ᶠ[𝓝 (U.label x : Fin k → RV0 O)] φ₂ ∘ φ₁ := by
  classical
  let lt (x y : Fin U.arity → RV0 O) := toLex x < toLex y
  have hlt := canonical_lex_definable (J := J) O hO.out P S (n := U.arity)
  obtain ⟨N, -, cover⟩ := U.tag_partition lt (fun D hD hanti hne => sat D hD hanti hne)
  let Q (i : Fin N) : Set (Fin U.arity → RV0 O) := U.tagPiece lt i.val
  have hQ (i : Fin N) : isRVSet M₀ S (Q i) := U.tagPiece_definable lt hlt i.val
  have hQU (i : Fin N) : Q i ⊆ U.carrier := fun _ hx => hx.1
  have hinj (i : Fin N) : ∀ z z' : U.carrier, z.val ∈ Q i → z'.val ∈ Q i →
      U.label z = U.label z' → z = z' := by
    intro z z' hz hz' h
    have := U.tagPiece_injective lt (fun a b => lt_trans a b) (fun _ => lt_irrefl _)
      (fun a b ne => lt_or_gt_of_ne (fun he => ne (toLex.injective he))) i.val
      (a₁ := ⟨z.val, hz⟩) (a₂ := ⟨z'.val, hz'⟩) h
    exact Subtype.ext
      (congrArg (fun a : U.tagPiece lt i.val => (a : Fin U.arity → RV0 O)) this)
  have hcont (i : Fin N) (Z : RVObject M₀ S k) (H : U.carrier → Z.carrier)
      (hH : SortedDefinableOver M₀ S.carrier
        (rvGraph (X := CanonicalSort O) fun x : U.carrier => (H x).val)) :=
    exists_small_discontinuity tsmooth laws T separate (corrPieceMap U Z H (Q i))
      (isRVSet_corrPieceDom U Z H hH (hQ i))
      (isRVSet_corrPiece_graph U Z H hH (hQ i) (hinj i))
      (fun _ ⟨z, _, hz⟩ j => by rw [← hz]; exact U.nonzero z j)
      (fun _ ⟨z, hzQ, hz⟩ j => by
        rw [← hz, corrPieceMap_spec U Z H (hinj i) z hzQ]
        exact Z.nonzero _ j)
  choose Y₁ hY₁ hY₁k hY₁c using fun i => hcont i V F hF
  choose Y₂ hY₂ hY₂k hY₂c using fun i => hcont i W (F.trans G) hGF
  let Pre (Y : Set (Fin k → RV0 O)) : Set (Fin U.arity → RV0 O) :=
    {x | ∃ h : x ∈ U.carrier, U.label ⟨x, h⟩ ∈ Y}
  let LB (i : Fin N) : Set (Fin U.arity → RV0 O) :=
    labelBoundary (restrictRVObject U (Q i) (hQ i) (hQU i))
  let Bad (i : Fin N) := Pre (Y₁ i) ∪ Pre (Y₂ i) ∪ LB i
  have hLB (i : Fin N) : isRVSet M₀ S (LB i) := isRVSet_labelBoundary _
  have hBad (i : Fin N) : isRVSet M₀ S (Bad i) :=
    SortedDefinableOver.union (SortedDefinableOver.union (isRVSet_label_preimage U (hY₁ i))
      (isRVSet_label_preimage U (hY₂ i))) (hLB i)
  have hBadk (i : Fin N) : RVDimLT O (Bad i) k :=
    rvDimLT_union laws (SortedDefinableOver.union (isRVSet_label_preimage U (hY₁ i))
      (isRVSet_label_preimage U (hY₂ i))) (hLB i)
      (rvDimLT_union laws (isRVSet_label_preimage U (hY₁ i)) (isRVSet_label_preimage U (hY₂ i))
        (rvDimLT_label_preimage_small laws sat U (hY₁ i) (hY₁k i))
        (rvDimLT_label_preimage_small laws sat U (hY₂ i) (hY₂k i)))
      (rvDimLT_labelBoundary laws sat _)
  refine ⟨⋃ i, Bad i, isRVSet_iUnion hBad, rvDimLT_iUnion laws _ hBad hBadk,
    fun x hx φ₁ φ₂ φ₃ h₁ h₂ h₃ => ?_⟩
  obtain ⟨i, hi⟩ : ∃ i : Fin N, x.val ∈ Q i := by
    have : x.val ∈ ⋃ i : Fin N, U.tagPiece lt i.val := by rw [cover]; exact x.property
    exact mem_iUnion.mp this
  have hnot : x.val ∉ Bad i := fun h => hx (mem_iUnion.mpr ⟨i, h⟩)
  have hn1 : U.label x ∉ Y₁ i := fun h => hnot (Or.inl (Or.inl ⟨x.property, h⟩))
  have hn2 : U.label x ∉ Y₂ i := fun h => hnot (Or.inl (Or.inr ⟨x.property, h⟩))
  have hnLB : x.val ∉ LB i := fun h => hnot (Or.inr h)
  have hrange : (range fun y : Q i => U.label ⟨y.val, hQU i y.property⟩) =
      corrPieceDom U (Q i) := by
    ext u
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨⟨y.val, hQU i y.property⟩, y.property, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z.val, hz⟩, rfl⟩
  have hint : U.label x ∈ interior (corrPieceDom U (Q i)) := by
    have := label_mem_interior (restrictRVObject U (Q i) (hQ i) (hQU i)) ⟨x.val, hi⟩ hnLB
    rw [← hrange]
    exact this
  have hc1 := hY₁c i (U.label x) hint hn1
  have hc2 := hY₂c i (U.label x) hint hn2
  have hψ1 := corrPieceMap_spec U V F (hinj i) x hi
  have hψ2 := corrPieceMap_spec U W (F.trans G) (hinj i) x hi
  obtain ⟨U₁, V₁, hU₁, hV₁, hu₁, hv₁, -, hC₁⟩ := h₁
  obtain ⟨U₂, V₂, hU₂, hV₂, hu₂, hv₂, -, hC₂⟩ := h₂
  obtain ⟨U₃, V₃, hU₃, hV₃, hu₃, hv₃, -, hC₃⟩ := h₃
  have hpre1 : corrPieceMap U V F (Q i) ⁻¹' (V₁ ∩ U₂) ∈ 𝓝 (U.label x) :=
    hc1.preimage_mem_nhds ((hV₁.inter hU₂).mem_nhds (hψ1 ▸ ⟨hv₁, hu₂⟩))
  have hpre2 : corrPieceMap U W (F.trans G) (Q i) ⁻¹' (V₂ ∩ V₃) ∈ 𝓝 (U.label x) :=
    hc2.preimage_mem_nhds ((hV₂.inter hV₃).mem_nhds (hψ2 ▸ ⟨hv₂, hv₃⟩))
  filter_upwards [isOpen_interior.mem_nhds hint, hU₁.mem_nhds hu₁, hU₃.mem_nhds hu₃, hpre1,
    hpre2] with x' hx'D hx'1 hx'3 hx'p1 hx'p2
  obtain ⟨z, hzQ, hzx⟩ := interior_subset hx'D
  have hz1 := corrPieceMap_spec U V F (hinj i) z hzQ
  have hz2 := corrPieceMap_spec U W (F.trans G) (hinj i) z hzQ
  rw [hzx] at hz1 hz2
  rw [Set.mem_preimage, hz1] at hx'p1
  rw [Set.mem_preimage, hz2] at hx'p2
  have e1 : (V.label (F z) : Fin k → RV0 O) = φ₁ x' :=
    (hC₁ x' hx'1 _ hx'p1.1).mp ⟨z, Prod.ext hzx rfl⟩
  have e2 : (W.label (G (F z)) : Fin k → RV0 O) = φ₂ (V.label (F z)) :=
    (hC₂ _ hx'p1.2 _ hx'p2.1).mp ⟨F z, rfl⟩
  have e3 : (W.label (G (F z)) : Fin k → RV0 O) = φ₃ x' :=
    (hC₃ x' hx'3 _ hx'p2.2).mp ⟨z, Prod.ext hzx rfl⟩
  change φ₃ x' = φ₂ (φ₁ x')
  rw [← e3, e2, e1]

/-! ### Differentiable local functions -/

variable (induced : HasInducedResidueDefinability O (canonicalStructure (L := J) O hO.out P))
  (pure : ResidueUnaryCalculus (L := J) O) (hres : ResidueFieldQE O J)

include laws sat tsmooth induced pure separate hres in
/-- **Off a small definable set, `F†` is a local function at `(f(x), g(F(x)))` whose local
function is differentiable at `f(x)`.** By Remark 3.9 `F†` is the union of finitely many graphs of
definable bijections, each differentiable at every point of its graph when its domain is not
small; at the points over a small domain the label lies in a small set. Off a further small set
`F†` is a local bijection, with a continuous local function, which agrees near `f(x)` with the
differentiable function of the piece through `(f(x), g(F(x)))`, since the latter is continuous. -/
theorem exists_small_local_derivative {k : ℕ} (U V : RVObject M₀ S k) (F : U.carrier ≃ V.carrier)
    (hF : SortedDefinableOver M₀ S.carrier
      (rvGraph (X := CanonicalSort O) fun x : U.carrier => (F x).val)) :
    ∃ B : Set (Fin U.arity → RV0 O), isRVSet M₀ S B ∧ RVDimLT O B k ∧
      ∀ x : U.carrier, x.val ∉ B → ∃ (φ : (Fin k → RV0 O) → Fin k → RV0 O)
        (D : Matrix (Fin k) (Fin k) (Residue O)),
        IsLocalFunctionAt O (rvCorrespondence U V F) (U.label x) (V.label (F x)) φ ∧
          HasNormalizedDerivative φ (U.label x) D := by
  classical
  obtain ⟨N, C, hdef, -, -, hcov, hdiff⟩ := exists_rvCorrespondence_differentiable_pieces laws
    sat tsmooth induced pure T separate hres U V F hF
  obtain ⟨B₀, hB₀, hB₀k, hloc⟩ :=
    rvCorrespondence_isLocalBijectionAt laws sat tsmooth T separate U V F hF
  let Dm (i : Fin N) : Set (Fin k → RV0 O) := Prod.fst '' C i
  have hDm (i : Fin N) : isRVSet M₀ S (Dm i) := by
    convert isRVSet_project (M := M₀) (S := S) (hdef i) using 1
    ext u
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q.2, by simpa using hq⟩
    · rintro ⟨v, hv⟩
      exact ⟨(u, v), by simpa using hv, rfl⟩
  let Pre (Y : Set (Fin k → RV0 O)) : Set (Fin U.arity → RV0 O) :=
    {x | ∃ h : x ∈ U.carrier, U.label ⟨x, h⟩ ∈ Y}
  let Y (i : Fin N) : Set (Fin U.arity → RV0 O) := if RVDimLT O (Dm i) k then Pre (Dm i) else ∅
  have hY (i : Fin N) : isRVSet M₀ S (Y i) := by
    by_cases h : RVDimLT O (Dm i) k
    · simp only [Y, h, ite_true]
      exact isRVSet_label_preimage U (hDm i)
    · simp only [Y, h, ite_false]
      simpa using isRVSet_iUnion (M := M₀) (S := S)
        (D := fun i : Fin 0 => (i.elim0 : Set (Fin U.arity → RV0 O)))
  have hYk (i : Fin N) : RVDimLT O (Y i) k := by
    by_cases h : RVDimLT O (Dm i) k
    · simp only [Y, h, ite_true]
      exact rvDimLT_label_preimage_small laws sat U (hDm i) h
    · simp only [Y, h, ite_false]
      exact rvDimLT_empty O k
  refine ⟨B₀ ∪ ⋃ i, Y i, SortedDefinableOver.union hB₀ (isRVSet_iUnion hY),
    rvDimLT_union laws hB₀ (isRVSet_iUnion hY) hB₀k (rvDimLT_iUnion laws Y hY hYk),
    fun x hx => ?_⟩
  have hpair : ((U.label x : Fin k → RV0 O), (V.label (F x) : Fin k → RV0 O)) ∈
      rvCorrespondence U V F := ⟨x, rfl⟩
  rw [hcov] at hpair
  obtain ⟨i, hi⟩ := mem_iUnion.mp hpair
  have hbig : ¬ RVDimLT O (Dm i) k := by
    intro h
    apply hx
    refine Or.inr (mem_iUnion.mpr ⟨i, ?_⟩)
    simp only [Y, h, ite_true]
    exact ⟨x.property, _, hi, rfl⟩
  obtain ⟨-, hpiece⟩ := hdiff i hbig
  obtain ⟨φi, D, ⟨Ui, Vi, hUi, hVi, hui, hvi, -, hCi⟩, hDi, -⟩ := hpiece _ hi
  obtain ⟨A, B', φ, -, hA, hB', hu, hv, hφ, -, -, -, -, hC⟩ := hloc x fun h => hx (Or.inl h)
  have hφi : φi (U.label x) = V.label (F x) := ((hCi _ hui _ hvi).mp hi).symm
  have hcont : ContinuousAt φi (U.label x) := HasNormalizedDerivative.continuousAt hDi
    (fun j => label_ne_zero U x j) (fun j => by rw [hφi]; exact label_ne_zero V (F x) j)
  have heq : φi =ᶠ[𝓝 (U.label x : Fin k → RV0 O)] φ := by
    have hV : φi ⁻¹' (Vi ∩ B') ∈ 𝓝 (U.label x : Fin k → RV0 O) :=
      hcont.preimage_mem_nhds ((hVi.inter hB').mem_nhds (hφi ▸ ⟨hvi, hv⟩))
    filter_upwards [hUi.mem_nhds hui, hA.mem_nhds hu, hV] with x' hx'i hx'A hx'V
    have hmem : (x', φi x') ∈ C i := (hCi x' hx'i (φi x') hx'V.1).mpr rfl
    have hmem' : (x', φi x') ∈ rvCorrespondence U V F := by
      rw [hcov]
      exact mem_iUnion.mpr ⟨i, hmem⟩
    exact (hC x' hx'A (φi x') hx'V.2).mp hmem'
  exact ⟨φ, D, ⟨A, B', hA, hB', hu, hv, hφ, hC⟩,
    hDi.congr_of_eventuallyEq (fun j => label_ne_zero U x j) heq⟩

/-! ### The Jacobian condition -/

/-- **The Jacobian condition of Definition 3.10** for a bijection `F : U → V`, with the identity
`P x J` between the volume forms at `x` and the normalized Jacobian `J`: off a definable set of
`RV`-dimension less than `k`, `F†` has a normalized Jacobian `J` at `(f(x), g(F(x)))` with
`P x J`. -/
@[expose]
def GenericJacobian {k : ℕ} (U V : RVObject M₀ S k) (F : U.carrier ≃ V.carrier)
    (Q : U.carrier → Residue O → Prop) : Prop :=
  ∃ B : Set (Fin U.arity → RV0 O), isRVSet M₀ S B ∧ RVDimLT O B k ∧
    ∀ x : U.carrier, x.val ∉ B → ∃ Jc : Residue O,
      HasNormalizedJacobian O (rvCorrespondence U V F) (U.label x) (V.label (F x)) Jc ∧ Q x Jc

include laws sat tsmooth induced pure separate hres in
/-- **The Jacobian condition with a differentiable local function**: off a small definable set the
normalized Jacobian is the determinant of the derivative of a differentiable local function. -/
theorem GenericJacobian.upgrade {k : ℕ} {U V : RVObject M₀ S k} {F : U.carrier ≃ V.carrier}
    (hF : SortedDefinableOver M₀ S.carrier
      (rvGraph (X := CanonicalSort O) fun x : U.carrier => (F x).val))
    {Q : U.carrier → Residue O → Prop} (h : GenericJacobian U V F Q) :
    ∃ B : Set (Fin U.arity → RV0 O), isRVSet M₀ S B ∧ RVDimLT O B k ∧
      ∀ x : U.carrier, x.val ∉ B → ∃ (φ : (Fin k → RV0 O) → Fin k → RV0 O)
        (D : Matrix (Fin k) (Fin k) (Residue O)),
        IsLocalFunctionAt O (rvCorrespondence U V F) (U.label x) (V.label (F x)) φ ∧
          HasNormalizedDerivative φ (U.label x) D ∧ Q x D.det := by
  obtain ⟨B₁, hB₁, hB₁k, hgen⟩ := h
  obtain ⟨B₂, hB₂, hB₂k, hder⟩ :=
    exists_small_local_derivative laws sat tsmooth T separate induced pure hres U V F hF
  refine ⟨B₁ ∪ B₂, SortedDefinableOver.union hB₁ hB₂, rvDimLT_union laws hB₁ hB₂ hB₁k hB₂k,
    fun x hx => ?_⟩
  obtain ⟨Jc, ⟨φ₁, D₁, hloc₁, hpart₁, hdet₁⟩, hQ⟩ := hgen x fun h => hx (Or.inl h)
  obtain ⟨φ, D, hloc, hD⟩ := hder x fun h => hx (Or.inr h)
  have hpair : ((U.label x : Fin k → RV0 O), (V.label (F x) : Fin k → RV0 O)) ∈
      rvCorrespondence U V F := ⟨x, rfl⟩
  have hφx : φ (U.label x) = V.label (F x) := hloc.apply_eq O hpair
  have hcont : ContinuousAt φ (U.label x) := HasNormalizedDerivative.continuousAt hD
    (fun j => label_ne_zero U x j) (fun j => by rw [hφx]; exact label_ne_zero V (F x) j)
  have heq := hloc.eventuallyEq hloc₁ hpair hcont
  have hpart : HasNormalizedPartials O φ₁ (U.label x) D :=
    hD.hasNormalizedPartials.congr_of_eventuallyEq (fun j => label_ne_zero U x j) heq
  have hDD : D = D₁ := hpart.unique hpart₁
  refine ⟨φ, D, hloc, hD, ?_⟩
  rw [hDD, hdet₁]
  exact hQ

/-- **Identities** satisfy the Jacobian condition, with the normalized Jacobian `1`. -/
theorem GenericJacobian.refl (laws : OrdinaryRVProjectionLaws M₀) (sat : RVCountableSaturation S)
    {k : ℕ} (U : RVObject M₀ S k) {Q : U.carrier → Residue O → Prop} (hQ : ∀ x, Q x 1) :
    GenericJacobian U U (Equiv.refl U.carrier) Q := by
  refine ⟨labelBoundary U, isRVSet_labelBoundary U, rvDimLT_labelBoundary laws sat U,
    fun x hx => ⟨1, ⟨id, 1, isLocalFunctionAt_refl U x hx, ?_, Matrix.det_one⟩, hQ x⟩⟩
  exact (hasNormalizedDerivative_id (fun j => label_ne_zero U x j)).hasNormalizedPartials

include laws sat tsmooth induced pure separate hres in
/-- **Composites** satisfy the Jacobian condition: off a small set the local function of
`(G ∘ F)†` is the composite of those of `F†` and `G†` near `f(x)`, with derivative `E D`, so the
normalized Jacobians multiply. -/
theorem GenericJacobian.trans {k : ℕ} {U V W : RVObject M₀ S k} {F : U.carrier ≃ V.carrier}
    {G : V.carrier ≃ W.carrier}
    (hF : SortedDefinableOver M₀ S.carrier
      (rvGraph (X := CanonicalSort O) fun x : U.carrier => (F x).val))
    (hG : SortedDefinableOver M₀ S.carrier
      (rvGraph (X := CanonicalSort O) fun y : V.carrier => (G y).val))
    {QF : U.carrier → Residue O → Prop} {QG : V.carrier → Residue O → Prop}
    {QGF : U.carrier → Residue O → Prop} (hFQ : GenericJacobian U V F QF)
    (hGQ : GenericJacobian V W G QG)
    (hcomb : ∀ x J₁ J₂, QF x J₁ → QG (F x) J₂ → QGF x (J₂ * J₁)) :
    GenericJacobian U W (F.trans G) QGF := by
  have hGF : SortedDefinableOver M₀ S.carrier
      (rvGraph (X := CanonicalSort O) fun x : U.carrier => ((F.trans G) x).val) :=
    definable_rvGraph_comp F G hF hG
  obtain ⟨B₁, hB₁, hB₁k, h₁⟩ := hFQ.upgrade laws sat tsmooth T separate induced pure hres hF
  obtain ⟨B₂, hB₂, hB₂k, h₂⟩ := hGQ.upgrade laws sat tsmooth T separate induced pure hres hG
  obtain ⟨hpre, hprek⟩ := rvDimLT_preimage_of_equiv laws F hF hB₂ hB₂k
  obtain ⟨B₃, hB₃, hB₃k, h₃⟩ :=
    rvCorrespondence_isLocalBijectionAt laws sat tsmooth T separate U W (F.trans G) hGF
  obtain ⟨B₄, hB₄, hB₄k, h₄⟩ :=
    exists_small_comp_locality laws sat tsmooth T separate U V W F G hF hGF
  let Pre := {u | ∃ x : U.carrier, x.val = u ∧ (F x).val ∈ B₂}
  have hdef := SortedDefinableOver.union (SortedDefinableOver.union hB₁ hpre)
    (SortedDefinableOver.union hB₃ hB₄)
  refine ⟨(B₁ ∪ Pre) ∪ (B₃ ∪ B₄), hdef, rvDimLT_union laws
    (SortedDefinableOver.union hB₁ hpre) (SortedDefinableOver.union hB₃ hB₄)
    (rvDimLT_union laws hB₁ hpre hB₁k hprek) (rvDimLT_union laws hB₃ hB₄ hB₃k hB₄k),
    fun x hx => ?_⟩
  obtain ⟨φ₁, D, hloc₁, hD, hQF⟩ := h₁ x fun h => hx (Or.inl (Or.inl h))
  obtain ⟨φ₂, E, hloc₂, hE, hQG⟩ := h₂ (F x) fun h => hx (Or.inl (Or.inr ⟨x, rfl, h⟩))
  obtain ⟨φ₃, hloc₃⟩ := (h₃ x fun h => hx (Or.inr (Or.inl h))).isLocalFunctionAt
  have heq := h₄ x (fun h => hx (Or.inr (Or.inr h))) φ₁ φ₂ φ₃ hloc₁ hloc₂ hloc₃
  have hφ₁x : φ₁ (U.label x) = V.label (F x) := hloc₁.apply_eq O ⟨x, rfl⟩
  have hE' : HasNormalizedDerivative φ₂ (φ₁ (U.label x)) E := by
    rw [hφ₁x]
    exact hE
  have hcomp := HasNormalizedDerivative.comp hE' hD (fun j => label_ne_zero U x j)
    (fun j => by rw [hφ₁x]; exact label_ne_zero V (F x) j)
    (fun j => by rw [hφ₁x, hloc₂.apply_eq O ⟨F x, rfl⟩]; exact label_ne_zero W (G (F x)) j)
  have hder₃ : HasNormalizedDerivative φ₃ (U.label x) (E * D) :=
    hcomp.congr_of_eventuallyEq (fun j => label_ne_zero U x j) heq.symm
  refine ⟨(E * D).det, ⟨φ₃, E * D, hloc₃, hder₃.hasNormalizedPartials, rfl⟩, ?_⟩
  rw [Matrix.det_mul]
  exact hcomb x _ _ hQF hQG

include laws sat tsmooth induced pure separate hres in
/-- **Inverses** satisfy the Jacobian condition: `(F⁻¹)†` is the transpose of `F†`, and off a
small set the derivatives `D` of `F` at `f(x)` and `E` of `F⁻¹` at `g(F(x))` satisfy `E D = 1`, so
the normalized Jacobian of `F⁻¹` is the inverse of that of `F`. -/
theorem GenericJacobian.symm {k : ℕ} {U V : RVObject M₀ S k} {F : U.carrier ≃ V.carrier}
    (hF : SortedDefinableOver M₀ S.carrier
      (rvGraph (X := CanonicalSort O) fun x : U.carrier => (F x).val))
    {QF : U.carrier → Residue O → Prop} {QI : V.carrier → Residue O → Prop}
    (hFQ : GenericJacobian U V F QF)
    (hcomb : ∀ x J, J ≠ 0 → QF x J → QI (F x) J⁻¹) :
    GenericJacobian V U F.symm QI := by
  have hFs : SortedDefinableOver M₀ S.carrier
      (rvGraph (X := CanonicalSort O) fun y : V.carrier => (F.symm y).val) :=
    definable_rvGraph_inverse F hF
  obtain ⟨B₁, hB₁, hB₁k, h₁⟩ := hFQ.upgrade laws sat tsmooth T separate induced pure hres hF
  have hB₁U : B₁ ∩ U.carrier ⊆ U.carrier := inter_subset_right
  have hB₁' : isRVSet M₀ S (B₁ ∩ U.carrier) := isRVSet_inter hB₁ U.definable
  have himg := isRVSet_equivImage F hF hB₁'
  have himgk : RVDimLT O (equivImage F (B₁ ∩ U.carrier)) k :=
    (rvDimLT_equivImage_iff laws F hF hB₁' hB₁U).mpr (RVDimLT.mono O hB₁k inter_subset_left)
  obtain ⟨B₂, hB₂, hB₂k, h₂⟩ :=
    exists_small_local_derivative laws sat tsmooth T separate induced pure hres V U F.symm hFs
  refine ⟨equivImage F (B₁ ∩ U.carrier) ∪ B₂, SortedDefinableOver.union himg hB₂,
    rvDimLT_union laws himg hB₂ himgk hB₂k, fun y hy => ?_⟩
  have hFy : F (F.symm y) = y := F.apply_symm_apply y
  obtain ⟨φ, D, hloc, hD, hQ⟩ := h₁ (F.symm y) fun h =>
    hy (Or.inl ⟨F.symm y, ⟨h, (F.symm y).property⟩, by rw [hFy]⟩)
  obtain ⟨ψ, E, hlocψ, hE⟩ := h₂ y fun h => hy (Or.inr h)
  have hpair : ((U.label (F.symm y) : Fin k → RV0 O), (V.label (F (F.symm y)) : Fin k → RV0 O)) ∈
      rvCorrespondence U V F := ⟨F.symm y, rfl⟩
  have hφx : φ (U.label (F.symm y)) = V.label y := by
    rw [hloc.apply_eq O hpair, hFy]
  have hcont : ContinuousAt φ (U.label (F.symm y)) := HasNormalizedDerivative.continuousAt hD
    (fun j => label_ne_zero U _ j) (fun j => by rw [hφx]; exact label_ne_zero V y j)
  have hlocψ' : IsLocalFunctionAt O (Prod.swap ⁻¹' rvCorrespondence U V F)
      (V.label (F (F.symm y))) (U.label (F.symm y)) ψ := by
    rw [← rvCorrespondence_symm U V F, hFy]
    exact hlocψ
  have hid := hloc.comp_swap_eventuallyEq hlocψ' hpair hcont
  have hE' : HasNormalizedDerivative ψ (φ (U.label (F.symm y))) E := by
    rw [hφx]
    exact hE
  have hED : E * D = 1 := HasNormalizedDerivative.mul_eq_one_of_leftInverse hD hE'
    (fun j => label_ne_zero U _ j) (fun j => by rw [hφx]; exact label_ne_zero V y j) hid
  have hdet : E.det * D.det = 1 := by rw [← Matrix.det_mul, hED, Matrix.det_one]
  have hD0 : D.det ≠ 0 := right_ne_zero_of_mul_eq_one hdet
  have hEdet : E.det = D.det⁻¹ := eq_inv_of_mul_eq_one_left hdet
  refine ⟨E.det, ⟨ψ, E, hlocψ, hE.hasNormalizedPartials, rfl⟩, ?_⟩
  rw [hEdet]
  have := hcomb (F.symm y) D.det hD0 hQ
  rw [hFy] at this
  exact this

end Canonical

end IntegrationTCVF.Section3
