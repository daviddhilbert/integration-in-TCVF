module

public import Section2.RVGeneratedClosure
public import Section3.DiscMapPartitions
public import Section5.TwoCellDefinition

/-!
# Affine maps, balanced positioning functions, and cells

Maps are represented by functions on the field. All conditions on a map, including
definability of its graph, are restricted to its stated domain.
-/

public section

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 FirstOrder Set
open GeneralizedEuler.Section5 (fieldAssignment DefinableRelation)

variable {K : Type*} [Field K] (O : ValuationSubring K)

/-- A v-affine injection on the open disc with center `c` and radius `r`.
The shift belongs to the nonzero part of the multiplicative value group. -/
@[expose] def IsVAffine (c : K) (r : O.ValueGroup) (f : K → K) : Prop :=
  r ≠ 0 ∧ InjOn f (openDisc O c r) ∧
    ∃ γ : O.ValueGroup, γ ≠ 0 ∧ ValAffineOn O (openDisc O c r) f γ

/-- An rv-affine injection on the open disc with center `c` and radius `r`. -/
@[expose] def IsRVAffine (c : K) (r : O.ValueGroup) (f : K → K) : Prop :=
  r ≠ 0 ∧ InjOn f (openDisc O c r) ∧ ∃ t : RV O, RVAffineOn O (openDisc O c r) f t

theorem IsVAffine.existsUnique_shift [DenselyOrdered O.ValueGroup]
    {c : K} {r : O.ValueGroup} {f : K → K} (h : IsVAffine O c r f) :
    ∃! γ : O.ValueGroup, γ ≠ 0 ∧ ValAffineOn O (openDisc O c r) f γ := by
  obtain ⟨hr, _, γ, hγ⟩ := h
  exact ⟨γ, hγ, fun _ hδ => ValAffineOn.unique O (openDisc_nontrivial O c hr) hδ.2 hγ.2⟩

theorem IsRVAffine.existsUnique_slope [DenselyOrdered O.ValueGroup]
    {c : K} {r : O.ValueGroup} {f : K → K} (h : IsRVAffine O c r f) :
    ∃! t : RV O, RVAffineOn O (openDisc O c r) f t := by
  obtain ⟨hr, _, t, ht⟩ := h
  exact ⟨t, ht, fun _ hu => RVAffineOn.unique O (openDisc_nontrivial O c hr) hu ht⟩

/-- A point, or an open disc contained in one leading-term fiber. -/
abbrev IsOneCell := GeneralizedEuler.Section5.IsOneCell O

/-- In multiplicative notation the image is a point or an open disc of radius
`r ≤ unsignedValue O t`. -/
abbrev ImageRadiusAtLeast := GeneralizedEuler.Section5.ImageRadiusAtLeast O

variable {O} {L : Language} {E : Type*} {M : SortedStructure L E (CanonicalSort O)}
  (S : SortedSubstructure M)

/-- A definable set with a definable balanced positioning function on its first
projection. The geometric predicate supplies the two open discs, the disc-to-disc
bijection, its RV slope, and both translated leading-term fibers. -/
structure IsBalancedIn (A : Set (K × K)) (f : K → K) : Prop where
  setDef : SortedDefinableOver M S.carrier
    {x : fieldAssignment 2 (CanonicalSort O) | (x .vf 0, x .vf 1) ∈ A}
  graphDef : DefinableRelation M S.carrier (fun (x y : fieldAssignment 1 (CanonicalSort O)) =>
    x .vf 0 ∈ Prod.fst '' A ∧ f (x .vf 0) = y .vf 0)
  geometry : GeneralizedEuler.Section5.IsBalancedIn O A f

/-- A 2-cell with specified positioning function and paradigm. The product of RV
fibers is a fiber of Section 2's `polydiscRVMap` in the two field coordinates.
The equation for the vertical fiber also covers the zero paradigm. -/
structure IsTwoCellWith (A : Set (K × K)) (ε : K → K) (t : RV0 O) : Prop where
  polydisc : ∃ s₁ s₂ : RV0 O, A ⊆ (rv O ⁻¹' {s₁}) ×ˢ (rv O ⁻¹' {s₂})
  oneCell : IsOneCell O (Prod.fst '' A)
  positioned : ∀ a ∈ Prod.fst '' A,
    GeneralizedEuler.Section5.verticalFiber A a = {y | rv O (y - ε a) = t}
  kind : let D := Prod.fst '' A
    (∀ a ∈ D, ∀ b ∈ D, ε a = ε b) ∨
    (t ≠ 0 ∧ InjOn ε D ∧ (∃ g, DiscToDiscOn O D (ε '' D) ε g) ∧
      ImageRadiusAtLeast O (ε '' D) t) ∨
    IsBalancedIn S A ε

/-- In tuple coordinates the simultaneous leading-term map has one value on the
cell, and retains any auxiliary RV tuple attached to it. -/
theorem IsTwoCellWith.polydiscRVMap_eq {A : Set (K × K)} {ε : K → K} {t : RV0 O}
    (h : IsTwoCellWith S A ε t) :
    ∃ q : Fin 2 → RV0 O, ∀ p ∈ A, ∀ {m : ℕ} (s : Fin m → RV0 O),
      polydiscRVMap O (![p.1, p.2], s) = (q, s) := by
  obtain ⟨u, v, hA⟩ := h.polydisc
  refine ⟨![u, v], fun p hp _ _ => Prod.ext (funext fun i => ?_) rfl⟩
  fin_cases i
  · exact (hA hp).1
  · exact (hA hp).2

/-- For a definable set and a positioning function definable on its first projection,
the two papers' witnessed 2-cell predicates agree. -/
theorem isTwoCellWith_iff_of_definable {A : Set (K × K)} {ε : K → K} {t : RV0 O}
    (hA : SortedDefinableOver M S.carrier
      {x : fieldAssignment 2 (CanonicalSort O) | (x .vf 0, x .vf 1) ∈ A})
    (hε : DefinableRelation M S.carrier (fun (x y : fieldAssignment 1 (CanonicalSort O)) =>
      x .vf 0 ∈ Prod.fst '' A ∧ ε (x .vf 0) = y .vf 0)) :
    IsTwoCellWith S A ε t ↔ GeneralizedEuler.Section5.IsTwoCell O A ε t := by
  constructor
  · intro h
    exact ⟨h.polydisc, h.oneCell, h.positioned, h.kind.imp_right (Or.imp_right (·.geometry))⟩
  · intro h
    exact ⟨h.polydisc, h.oneCell, h.positioned,
      h.kind.imp_right (Or.imp_right fun g => ⟨hA, hε, g⟩)⟩

/-- A set in the field plane is a 2-cell if it admits positioning data. -/
@[expose] def IsTwoCell (A : Set (K × K)) : Prop :=
  ∃ ε t, IsTwoCellWith S A ε t

variable {m : ℕ}

/-- Every fiber over the RV projection is a 1-cell. -/
@[expose] def IsOneCellFamily (A : Set (K × (Fin m → RV0 O))) : Prop :=
  ∀ s ∈ Prod.snd '' A, IsOneCell O {a | (a, s) ∈ A}

/-- Every fiber over the RV projection admits its own positioning data. Definability
in a fiber allows its RV coordinates as parameters over the original base. -/
@[expose] def IsTwoCellFamily (A : Set ((K × K) × (Fin m → RV0 O))) : Prop :=
  ∀ s ∈ Prod.snd '' A, IsTwoCell (S.adjoinRV (Set.range s)) {p | (p, s) ∈ A}

end IntegrationTCVF.Section5
