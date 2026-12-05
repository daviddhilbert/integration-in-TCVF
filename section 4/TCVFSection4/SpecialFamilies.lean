module

public import TCVFSection4.ContinuousSpecial

/-!
# Special covariant bijections valid on classes of subsets

For Proposition 4.13 a special covariant bijection on `H` must restrict to one on each piece
`A_i`. `IsSpecialCovariantFor S kind good A 𝒞 f`: a special covariant bijection on `A` whose
centripetal steps satisfy the condition `good` and stay valid, with the locus cut down
(`Centripetal.restrictLocus`), on every member of the class `𝒞` of subsets of the current set;
along a composite the class is transported (`hmap`). It restricts to a special covariant
bijection with continuous foci on every definable member of `𝒞` in the domain of `kind`
(`IsSpecialCovariantFor.restrict`), when `good` asks for continuous foci.

The classes used are the `ρ`-invariant subsets (`invClass ρ A`). The proof of Proposition 4.13
prepares the field coordinates from the last to the first; the coordinates before the current
one are frozen: never moved, and read by the foci only through their leading terms
(`Centripetal.FrozenBelow`). The sets it prepares depend on those coordinates only through their
leading terms (`CylindricalBelow`).
-/

public section

noncomputable section

namespace IntegrationTCVF.Section4

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3 FirstOrder
  FirstOrder.Language Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

attribute [local instance] Preorder.topology

/-! ### Classes and frozen coordinates -/

section Notions

variable {n r : ℕ}

variable (O) in
/-- The `ρ`-invariant subsets of `A`. -/
@[expose]
def invClass (ρ : O.ValueGroup) (A : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))) :
    Set (Set ((Fin (n + 1) → K) × (Fin r → RV0 O))) :=
  {B | B ⊆ A ∧ ∀ t, IsInvariant O (fun _ : Fin (n + 1) => ρ) (vfFiber B t)}

/-- The coordinates before `k` are frozen: `T` moves a coordinate `≥ k`, and its focus reads the
coordinates `< k` only through their leading terms. -/
structure Centripetal.FrozenBelow (k : ℕ) (T : Centripetal O n r) : Prop where
  coord_ge : k ≤ T.coord.val
  focus_eq : ∀ y y' : (Fin (n + 1) → K) × (Fin r → RV0 O),
    (∀ i : Fin (n + 1), i.val < k → rv O (y.1 i) = rv O (y'.1 i)) →
    (∀ i : Fin (n + 1), k ≤ i.val → y.1 i = y'.1 i) → y.2 = y'.2 → T.focus y = T.focus y'

/-- Membership depends on the coordinates `< k` only through their leading terms (for
`k = n + 1`: an `RV`-pullback). -/
@[expose]
def CylindricalBelow (k : ℕ) (B : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))) : Prop :=
  ∀ y ∈ B, ∀ y' : (Fin (n + 1) → K) × (Fin r → RV0 O),
    (∀ i : Fin (n + 1), i.val < k → rv O (y'.1 i) = rv O (y.1 i)) →
    (∀ i : Fin (n + 1), k ≤ i.val → y'.1 i = y.1 i) → y'.2 = y.2 → y' ∈ B

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem Centripetal.FrozenBelow.mono {k : ℕ} {T : Centripetal O n r}
    (h : T.FrozenBelow (k + 1)) : T.FrozenBelow k where
  coord_ge := (Nat.le_succ k).trans h.coord_ge
  focus_eq y y' h1 h2 h3 := h.focus_eq y y' (fun i hi => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
      · exact h1 i hi
      · rw [h2 i hi.ge])
    (fun i hi => h2 i (Nat.le_of_succ_le hi)) h3

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- `CylindricalBelow (n + 1)` is the property of `RV`-pullbacks. -/
theorem cylindricalBelow_top_iff {B : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))} :
    CylindricalBelow (n + 1) B ↔ rvHull O B ⊆ B := by
  constructor
  · rintro h y ⟨y₀, hy₀, he⟩
    refine h y₀ hy₀ y (fun i _ => (congrFun (congrArg Prod.fst he) i).symm) (fun i hi =>
      absurd i.isLt (not_lt.mpr hi)) (congrArg Prod.snd he).symm
  · intro h y hy y' h1 _ h3
    exact h ⟨y, hy, Prod.ext (funext fun i => (h1 i i.isLt).symm) h3.symm⟩

/-- The condition on the steps in the proof of Proposition 4.13: frozen below `k`, with a
continuous focus. -/
abbrev FrozenGood (k : ℕ) : ∀ r : ℕ, Set ((Fin (n + 1) → K) × (Fin r → RV0 O)) →
    Centripetal O n r → Prop :=
  fun _ A T => T.FrozenBelow k ∧ T.FocusContinuousOn A

end Notions

/-! ### Chains valid on a class of subsets -/

/-- A special covariant bijection on `A` whose centripetal steps satisfy `good` and stay valid,
with the locus cut down, on every member of the class `𝒞` (transported along composites).
The images of these members are admissible domains for the subsequent steps. -/
inductive IsSpecialCovariantFor (S : SortedSubstructure M₀) (kind : SpecialKind) {n : ℕ}
    (good : ∀ r : ℕ, Set ((Fin (n + 1) → K) × (Fin r → RV0 O)) → Centripetal O n r → Prop) :
    {r r' : ℕ} → Set ((Fin (n + 1) → K) × (Fin r → RV0 O)) →
      Set (Set ((Fin (n + 1) → K) × (Fin r → RV0 O))) →
      ((Fin (n + 1) → K) × (Fin r → RV0 O) → (Fin (n + 1) → K) × (Fin r' → RV0 O)) → Prop
  | id {r : ℕ} (A : Set ((Fin (n + 1) → K) × (Fin r → RV0 O)))
      (𝒞 : Set (Set ((Fin (n + 1) → K) × (Fin r → RV0 O)))) (hA : kind.Domain O A) :
      IsSpecialCovariantFor S kind good A 𝒞 id
  | regularize {r : ℕ} (A : Set ((Fin (n + 1) → K) × (Fin r → RV0 O)))
      (𝒞 : Set (Set ((Fin (n + 1) → K) × (Fin r → RV0 O)))) (hA : kind.Domain O A) :
      IsSpecialCovariantFor S kind good A 𝒞 (regularize O)
  | centripetal {r : ℕ} (A : Set ((Fin (n + 1) → K) × (Fin r → RV0 O)))
      (𝒞 : Set (Set ((Fin (n + 1) → K) × (Fin r → RV0 O)))) (T : Centripetal O n r)
      (hT : T.Valid kind A) (hdef : CentripetalDefinable S T) (hgood : good r A T)
      (hres : ∀ B ∈ 𝒞, B ⊆ A → (T.restrictLocus B).Valid kind B)
      (himage : ∀ B ∈ 𝒞, B ⊆ A → kind.Domain O (T.lift '' B)) :
      IsSpecialCovariantFor S kind good A 𝒞 T.lift
  | comp {r r' r'' : ℕ} {A : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))}
      {𝒞 : Set (Set ((Fin (n + 1) → K) × (Fin r → RV0 O)))}
      {𝒞' : Set (Set ((Fin (n + 1) → K) × (Fin r' → RV0 O)))}
      {f : (Fin (n + 1) → K) × (Fin r → RV0 O) → (Fin (n + 1) → K) × (Fin r' → RV0 O)}
      {g : (Fin (n + 1) → K) × (Fin r' → RV0 O) → (Fin (n + 1) → K) × (Fin r'' → RV0 O)}
      (hf : IsSpecialCovariantFor S kind good A 𝒞 f)
      (hg : IsSpecialCovariantFor S kind good (f '' A) 𝒞' g)
      (hmap : ∀ B ∈ 𝒞, B ⊆ A → f '' B ∈ 𝒞') :
      IsSpecialCovariantFor S kind good A 𝒞 (g ∘ f)
  | congr {r r' : ℕ} {A : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))}
      {𝒞 : Set (Set ((Fin (n + 1) → K) × (Fin r → RV0 O)))}
      {f g : (Fin (n + 1) → K) × (Fin r → RV0 O) → (Fin (n + 1) → K) × (Fin r' → RV0 O)}
      (hf : IsSpecialCovariantFor S kind good A 𝒞 f) (he : EqOn f g A) :
      IsSpecialCovariantFor S kind good A 𝒞 g

namespace IsSpecialCovariantFor

/-- Forgetting the class. -/
theorem toSpecial {S : SortedSubstructure M₀} {kind : SpecialKind} {n : ℕ}
    {good : ∀ r : ℕ, Set ((Fin (n + 1) → K) × (Fin r → RV0 O)) → Centripetal O n r → Prop}
    {r r' : ℕ} {A : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))}
    {𝒞 : Set (Set ((Fin (n + 1) → K) × (Fin r → RV0 O)))}
    {f : (Fin (n + 1) → K) × (Fin r → RV0 O) → (Fin (n + 1) → K) × (Fin r' → RV0 O)}
    (h : IsSpecialCovariantFor S kind good A 𝒞 f) : IsSpecialCovariant S kind A f := by
  induction h with
  | id A _ hA => exact .id A hA
  | regularize A _ hA => exact .regularize A hA
  | centripetal A _ T hT hdef _ _ _ => exact .centripetal A T hT hdef hT.domain
  | comp _ _ _ ihf ihg => exact .comp ihf ihg
  | congr _ he ih => exact .congr ih he

/-- Forgetting the class, keeping continuity when the steps have continuous foci. -/
theorem toCont {S : SortedSubstructure M₀} {kind : SpecialKind} {n : ℕ}
    {good : ∀ r : ℕ, Set ((Fin (n + 1) → K) × (Fin r → RV0 O)) → Centripetal O n r → Prop}
    {r r' : ℕ} {A : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))}
    {𝒞 : Set (Set ((Fin (n + 1) → K) × (Fin r → RV0 O)))}
    {f : (Fin (n + 1) → K) × (Fin r → RV0 O) → (Fin (n + 1) → K) × (Fin r' → RV0 O)}
    (h : IsSpecialCovariantFor S kind good A 𝒞 f)
    (hcont : ∀ (r : ℕ) (A : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))) (T : Centripetal O n r),
      good r A T → T.FocusContinuousOn A) :
    IsContSpecialCovariant S kind A f := by
  induction h with
  | id A _ hA => exact .id A hA
  | regularize A _ hA => exact .regularize A hA
  | centripetal A _ T hT hdef hgood _ _ =>
    exact .centripetal A T hT hdef (hcont _ A T hgood) hT.domain
  | comp _ _ _ ihf ihg => exact .comp ihf ihg
  | congr _ he ih => exact .congr ih he

/-- Weakening the condition on the steps. -/
theorem mono_good {S : SortedSubstructure M₀} {kind : SpecialKind} {n : ℕ}
    {good good' : ∀ r : ℕ, Set ((Fin (n + 1) → K) × (Fin r → RV0 O)) → Centripetal O n r → Prop}
    {r r' : ℕ} {A : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))}
    {𝒞 : Set (Set ((Fin (n + 1) → K) × (Fin r → RV0 O)))}
    {f : (Fin (n + 1) → K) × (Fin r → RV0 O) → (Fin (n + 1) → K) × (Fin r' → RV0 O)}
    (h : IsSpecialCovariantFor S kind good A 𝒞 f)
    (hgg : ∀ (r : ℕ) (A : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))) (T : Centripetal O n r),
      good r A T → good' r A T) :
    IsSpecialCovariantFor S kind good' A 𝒞 f := by
  induction h with
  | id A 𝒞 hA => exact .id A 𝒞 hA
  | regularize A 𝒞 hA => exact .regularize A 𝒞 hA
  | centripetal A 𝒞 T hT hdef hgood hres himage =>
    exact .centripetal A 𝒞 T hT hdef (hgg _ A T hgood) hres himage
  | comp _ _ hmap ihf ihg => exact .comp ihf ihg hmap
  | congr _ he ih => exact .congr ih he

/-- A smaller class. -/
theorem mono_class {S : SortedSubstructure M₀} {kind : SpecialKind} {n : ℕ}
    {good : ∀ r : ℕ, Set ((Fin (n + 1) → K) × (Fin r → RV0 O)) → Centripetal O n r → Prop}
    {r r' : ℕ} {A : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))}
    {𝒞 𝒟 : Set (Set ((Fin (n + 1) → K) × (Fin r → RV0 O)))}
    {f : (Fin (n + 1) → K) × (Fin r → RV0 O) → (Fin (n + 1) → K) × (Fin r' → RV0 O)}
    (h : IsSpecialCovariantFor S kind good A 𝒞 f) (h𝒟 : 𝒟 ⊆ 𝒞) :
    IsSpecialCovariantFor S kind good A 𝒟 f := by
  induction h with
  | id A _ hA => exact .id A 𝒟 hA
  | regularize A _ hA => exact .regularize A 𝒟 hA
  | centripetal A _ T hT hdef hgood hres himage =>
    exact .centripetal A 𝒟 T hT hdef hgood
      (fun B hB => hres B (h𝒟 hB)) (fun B hB => himage B (h𝒟 hB))
  | comp _ _ hmap ihf ihg =>
    exact .comp (ihf h𝒟) (ihg le_rfl) fun B hB => hmap B (h𝒟 hB)
  | congr _ he ih => exact .congr (ih h𝒟) he

/-- The old `RV`-coordinates are kept along the chain. -/
theorem exists_rvIndex {S : SortedSubstructure M₀} {kind : SpecialKind} {n : ℕ}
    {good : ∀ r : ℕ, Set ((Fin (n + 1) → K) × (Fin r → RV0 O)) → Centripetal O n r → Prop}
    {r r' : ℕ} {A : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))}
    {𝒞 : Set (Set ((Fin (n + 1) → K) × (Fin r → RV0 O)))}
    {f : (Fin (n + 1) → K) × (Fin r → RV0 O) → (Fin (n + 1) → K) × (Fin r' → RV0 O)}
    (h : IsSpecialCovariantFor S kind good A 𝒞 f) :
    ∃ σ : Fin r → Fin r', ∀ p ∈ A, (f p).2 ∘ σ = p.2 := by
  induction h with
  | id A 𝒞 _ => exact ⟨_root_.id, fun _ _ => rfl⟩
  | regularize A 𝒞 _ =>
    refine ⟨Fin.natAdd (n + 1), fun p _ => funext fun j => ?_⟩
    simp [Section4.regularize]
  | centripetal A 𝒞 T hT hdef hgood hres _ =>
    refine ⟨Fin.castSucc, fun p _ => funext fun j => ?_⟩
    simp [Centripetal.lift]
  | @comp r₁ r₂ r₃ A 𝒞 𝒞' f g hf hg hmap ihf ihg =>
    obtain ⟨σ, hσ⟩ := ihf
    obtain ⟨τ, hτ⟩ := ihg
    refine ⟨τ ∘ σ, fun p hp => ?_⟩
    have h1 := hτ (f p) ⟨p, hp, rfl⟩
    have h2 := hσ p hp
    rw [← h2, ← h1]
    rfl
  | congr hf he ih =>
    obtain ⟨σ, hσ⟩ := ih
    exact ⟨σ, fun p hp => by rw [← he hp]; exact hσ p hp⟩

variable {F : OrderedFieldTerms L} (hF : InterpretsOrderedFieldTerms (A := K) F)
include hF

/-- **Restriction to a member of the class**: if the steps have continuous foci, the chain
restricts to a special covariant bijection with continuous foci on every definable member of the
class in the domain of `kind`. -/
theorem restrict {S : SortedSubstructure M₀} {kind : SpecialKind} {n : ℕ}
    {good : ∀ r : ℕ, Set ((Fin (n + 1) → K) × (Fin r → RV0 O)) → Centripetal O n r → Prop}
    {r r' : ℕ} {A : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))}
    {𝒞 : Set (Set ((Fin (n + 1) → K) × (Fin r → RV0 O)))}
    {f : (Fin (n + 1) → K) × (Fin r → RV0 O) → (Fin (n + 1) → K) × (Fin r' → RV0 O)}
    (h : IsSpecialCovariantFor S kind good A 𝒞 f)
    (hcont : ∀ (r : ℕ) (A : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))) (T : Centripetal O n r),
      good r A T → T.FocusContinuousOn A)
    {B : Set ((Fin (n + 1) → K) × (Fin r → RV0 O))} (hB𝒞 : B ∈ 𝒞) (hBA : B ⊆ A)
    (hB : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ B))
    (hBd : kind.Domain O B) :
    IsContSpecialCovariant S kind B f := by
  suffices IsContSpecialCovariant S kind B f ∧ kind.Domain O (f '' B) from this.1
  induction h with
  | id A 𝒞 _ => exact ⟨.id B hBd, by simpa only [image_id] using hBd⟩
  | regularize A 𝒞 _ => exact ⟨.regularize B hBd, hBd.regularize⟩
  | centripetal A 𝒞 T hT hdef hgood hres himage =>
    refine ⟨.congr (.centripetal B (T.restrictLocus B) (hres B hB𝒞 hBA) (hdef.restrictLocus hB)
      (fun t => (hcont _ A T hgood t).mono fun a ha => ⟨hBA ha.1, ha.2.1⟩) hBd)
      Centripetal.restrictLocus_lift_eqOn, himage B hB𝒞 hBA⟩
  | comp hf hg hmap ihf ihg =>
    obtain ⟨hfB, hfBd⟩ := ihf hB𝒞 hBA hB hBd
    obtain ⟨hgB, hgBd⟩ := ihg (hmap B hB𝒞 hBA) (image_mono hBA)
      (mixedPred_image (hfB.toSpecial.mixedPred_graph hF hB)) hfBd
    exact ⟨.comp hfB hgB, by simpa only [image_comp] using hgBd⟩
  | congr hf he ih =>
    obtain ⟨hfB, hfBd⟩ := ih hB𝒞 hBA hB hBd
    exact ⟨.congr hfB (he.mono hBA), (he.mono hBA).image_eq ▸ hfBd⟩

end IsSpecialCovariantFor

end IntegrationTCVF.Section4
