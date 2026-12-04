module

public import TCVFSection3.Surjectivity
public import TCVFSection3.Restriction
public import TCVFSection3.Scaling
public import TCVFSection3.MonomialSigns
public import TCVFSection3.GenericContinuity
import all Section2.ResidueTopology
import all Section3.TorsorRegularity

/-!
# Remark 3.9 · The correspondence `F†` of a morphism of `RV[k]`

A map `F : U → V` between objects `(U, f)`, `(V, g)` of `RV[k]` induces the correspondence
`F† = {(f(u), g(F(u))) : u ∈ U} ⊆ f(U) × g(V)` (`rvCorrespondence`; for objects with volume forms it is
`FormedSet.correspondence`). For a morphism, a bijection with a definable graph:

* `F†` is definable (`isRVSet_rvCorrespondence`) and finite-to-finite (`rvCorrespondence_finite_left`,
  `rvCorrespondence_finite_right`), since `f` and `g` have finite fibres;
* `F†` is the union of the graphs of finitely many definable bijections (`exists_rvCorrespondence_pieces`):
  cut `U` by the first paper's lexicographic tags of `f` and the preimages under `F` of the tags of
  `g`; on each piece both `f` and `g ∘ F` are injective.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5 FirstOrder Set

set_option backward.isDefEq.respectTransparency false

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]

/-! ### The correspondence -/

section General

variable {L : Language} {E : Type*} {M : SortedStructure L E (CanonicalSort O)}
  {S : SortedSubstructure M}

/-- **Remark 3.9**: the correspondence `F† = {(f(u), g(F(u))) : u ∈ U}` induced by `F : U → V`. -/
@[expose]
def rvCorrespondence {k : ℕ} (U V : RVObject M S k) (F : U.carrier → V.carrier) :
    Set ((Fin k → RV0 O) × (Fin k → RV0 O)) :=
  Set.range fun x => ((U.label x : Fin k → RV0 O), (V.label (F x) : Fin k → RV0 O))

/-- For objects with volume forms, `F†` is `FormedSet.correspondence`. -/
theorem MuGammaRVObject.correspondence_eq {k : ℕ} (U V : MuGammaRVObject M S k)
    (F : U.carrier → V.carrier) :
    FormedSet.correspondence U.data V.data F = rvCorrespondence U.toRVObject V.toRVObject F :=
  rfl

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- **`F†` is finite-to-one**: above a point of `f(U)` lie finitely many points. -/
theorem rvCorrespondence_finite_left {k : ℕ} (U V : RVObject M S k) (F : U.carrier → V.carrier)
    (a : Fin k → RV0 O) : {b | (a, b) ∈ rvCorrespondence U V F}.Finite := by
  refine ((U.finiteFibers a).image fun x => (V.label (F x) : Fin k → RV0 O)).subset ?_
  rintro b ⟨x, hx⟩
  exact ⟨x, congrArg Prod.fst hx, congrArg Prod.snd hx⟩

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- **`F†` is one-to-finite** when `F` is injective. -/
theorem rvCorrespondence_finite_right {k : ℕ} (U V : RVObject M S k) {F : U.carrier → V.carrier}
    (hF : Function.Injective F) (b : Fin k → RV0 O) :
    {a | (a, b) ∈ rvCorrespondence U V F}.Finite := by
  have hfin : (F ⁻¹' (V.label ⁻¹' {b})).Finite := (V.finiteFibers b).preimage hF.injOn
  refine (hfin.image fun x => (U.label x : Fin k → RV0 O)).subset ?_
  rintro a ⟨x, hx⟩
  exact ⟨x, congrArg Prod.snd hx, congrArg Prod.fst hx⟩

end General

section Canonical

variable {L : Language} [L.Structure K] [L.Structure (Residue O)] {E : Type*}
  {P : E → RV0 O → RV0 O} {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

/-- **`F†` is definable** for a map `F` with a definable graph. -/
theorem isRVSet_rvCorrespondence {k : ℕ} (U V : RVObject M₀ S k) (F : U.carrier → V.carrier)
    (hF : SortedDefinableOver M₀ S.carrier
      (rvGraph (X := CanonicalSort O) fun x : U.carrier => (F x).val)) :
    isRVSet M₀ S {w : Fin k ⊕ Fin k → RV0 O |
      (w ∘ Sum.inl, w ∘ Sum.inr) ∈ rvCorrespondence U V F} := by
  convert isRVSet_rvCorrespondence_on U V F hF U.definable using 1
  ext w
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, x.property, congrArg Prod.fst hx, congrArg Prod.snd hx⟩
  · rintro ⟨x, -, ha, hb⟩
    exact ⟨x, Prod.ext ha hb⟩

/-- The preimage under a map with a definable graph of a definable set is definable. -/
theorem isRVSet_preimage_of_graph {k : ℕ} (U V : RVObject M₀ S k) (F : U.carrier → V.carrier)
    (hF : SortedDefinableOver M₀ S.carrier
      (rvGraph (X := CanonicalSort O) fun x : U.carrier => (F x).val))
    {T : Set (Fin V.arity → RV0 O)} (hT : isRVSet M₀ S T) :
    isRVSet M₀ S {u : Fin U.arity → RV0 O | ∃ x : U.carrier, x.val = u ∧ (F x).val ∈ T} := by
  have hE : isRVSet M₀ S {w : Fin U.arity ⊕ Fin V.arity → RV0 O | ∃ x : U.carrier,
      x.val = w ∘ Sum.inl ∧ (F x).val = w ∘ Sum.inr} := hF
  have h := isRVSet_project (M := M₀) (S := S)
    (isRVSet_inter hE (isRVSet_precomp (M := M₀) (S := S) Sum.inr hT))
  convert h using 1
  ext u
  constructor
  · rintro ⟨x, hx, hT⟩
    refine ⟨(F x).val, ⟨x, hx, rfl⟩, hT⟩
  · rintro ⟨y, ⟨x, hx, hy⟩, hT⟩
    refine ⟨x, hx, ?_⟩
    rw [show (F x).val = y from hy]
    exact hT

variable (sat : RVCountableSaturation S)

include sat in
/-- **Remark 3.9: `F†` is the union of the graphs of finitely many definable bijections.** Cut `U`
by the lexicographic tags of `f` and the preimages under `F` of the tags of `g`: on each piece `f`
and `g ∘ F` are injective, so the part of `F†` over the piece is the graph of a bijection. -/
theorem exists_rvCorrespondence_pieces {k : ℕ} (U V : RVObject M₀ S k) (F : U.carrier ≃ V.carrier)
    (hF : SortedDefinableOver M₀ S.carrier
      (rvGraph (X := CanonicalSort O) fun x : U.carrier => (F x).val)) :
    ∃ (N : ℕ) (C : Fin N → Set ((Fin k → RV0 O) × (Fin k → RV0 O))),
      (∀ i, isRVSet M₀ S {w : Fin k ⊕ Fin k → RV0 O | (w ∘ Sum.inl, w ∘ Sum.inr) ∈ C i}) ∧
      (∀ i, ∀ p ∈ C i, ∀ q ∈ C i, (p.1 = q.1 ↔ p.2 = q.2)) ∧
      rvCorrespondence U V F = ⋃ i, C i := by
  classical
  let _ := rvLinearOrder O hO.out
  let ltU (x y : Fin U.arity → RV0 O) := toLex x < toLex y
  let ltV (x y : Fin V.arity → RV0 O) := toLex x < toLex y
  have hltU := canonical_lex_definable (J := L) O hO.out P S (n := U.arity)
  have hltV := canonical_lex_definable (J := L) O hO.out P S (n := V.arity)
  obtain ⟨NU, -, hcovU⟩ := U.tag_partition ltU (fun D hD hanti hne => sat D hD hanti hne)
  obtain ⟨NV, -, hcovV⟩ := V.tag_partition ltV (fun D hD hanti hne => sat D hD hanti hne)
  have hinjU := fun t => U.tagPiece_injective ltU (fun a b => lt_trans a b) (fun _ => lt_irrefl _)
    (fun a b ne => lt_or_gt_of_ne (fun he => ne (toLex.injective he))) t
  have hinjV := fun t => V.tagPiece_injective ltV (fun a b => lt_trans a b) (fun _ => lt_irrefl _)
    (fun a b ne => lt_or_gt_of_ne (fun he => ne (toLex.injective he))) t
  -- the pieces, indexed by pairs of tags
  let e : Fin (NU * NV) ≃ Fin NU × Fin NV := finProdFinEquiv.symm
  let Q (i : Fin (NU * NV)) : Set (Fin U.arity → RV0 O) :=
    U.tagPiece ltU (e i).1.val ∩
      {u | ∃ x : U.carrier, x.val = u ∧ (F x).val ∈ V.tagPiece ltV (e i).2.val}
  have hQ (i) : isRVSet M₀ S (Q i) :=
    isRVSet_inter (U.tagPiece_definable ltU hltU _)
      (isRVSet_preimage_of_graph U V F hF (V.tagPiece_definable ltV hltV _))
  let C (i : Fin (NU * NV)) : Set ((Fin k → RV0 O) × (Fin k → RV0 O)) :=
    {p | ∃ x : U.carrier, x.val ∈ Q i ∧ (U.label x : Fin k → RV0 O) = p.1 ∧
      (V.label (F x) : Fin k → RV0 O) = p.2}
  refine ⟨NU * NV, C, fun i => ?_, fun i p hp q hq => ?_, ?_⟩
  · convert isRVSet_rvCorrespondence_on U V F hF (hQ i) using 1
    ext w
    exact Iff.rfl
  · obtain ⟨x, hxQ, hx1, hx2⟩ := hp
    obtain ⟨y, hyQ, hy1, hy2⟩ := hq
    have hxV : (F x).val ∈ V.tagPiece ltV (e i).2.val := by
      obtain ⟨x', hx', h⟩ := hxQ.2
      rwa [show x' = x from Subtype.ext hx'] at h
    have hyV : (F y).val ∈ V.tagPiece ltV (e i).2.val := by
      obtain ⟨y', hy', h⟩ := hyQ.2
      rwa [show y' = y from Subtype.ext hy'] at h
    have key : p.1 = q.1 ↔ x = y := by
      constructor
      · intro h
        have := hinjU (e i).1.val (a₁ := ⟨x.val, hxQ.1⟩) (a₂ := ⟨y.val, hyQ.1⟩)
          ((hx1.trans h).trans hy1.symm)
        exact Subtype.ext (congrArg (fun z : U.tagPiece ltU (e i).1.val => z.val) this)
      · rintro rfl
        rw [← hx1, ← hy1]
    rw [key]
    constructor
    · rintro rfl
      rw [← hx2, ← hy2]
    · intro h
      have := hinjV (e i).2.val (a₁ := ⟨(F x).val, hxV⟩) (a₂ := ⟨(F y).val, hyV⟩)
        ((hx2.trans h).trans hy2.symm)
      exact F.injective (Subtype.ext (congrArg (fun z : V.tagPiece ltV (e i).2.val => z.val) this))
  · ext p
    constructor
    · rintro ⟨x, rfl⟩
      have hxU : x.val ∈ ⋃ t : Fin NU, U.tagPiece ltU t.val := by rw [hcovU]; exact x.property
      have hxV : (F x).val ∈ ⋃ s : Fin NV, V.tagPiece ltV s.val := by
        rw [hcovV]; exact (F x).property
      obtain ⟨t, ht⟩ := mem_iUnion.mp hxU
      obtain ⟨s', hs⟩ := mem_iUnion.mp hxV
      refine mem_iUnion.mpr ⟨e.symm (t, s'), x, ⟨?_, x, rfl, ?_⟩, rfl, rfl⟩
      · rw [Equiv.apply_symm_apply]; exact ht
      · rw [Equiv.apply_symm_apply]; exact hs
    · intro hp
      obtain ⟨i, x, -, h1, h2⟩ := mem_iUnion.mp hp
      exact ⟨x, Prod.ext h1 h2⟩

end Canonical

end IntegrationTCVF.Section3

/-!
# Remark 3.9 · `F†` is a local bijection off a set of small dimension

For a morphism `F : (U, f) → (V, g)` of `RV[k]`, a bijection with a definable graph, the
correspondence `F† = {(f(u), g(F(u)))}` is a *local bijection* at `(f(x), g(F(x)))` for every `x`
outside a definable set of `RV`-dimension less than `k` (`rvCorrespondence_isLocalBijectionAt`):
near that point `F†` is the graph of a homeomorphism between open sets (`IsLocalBijectionAt`), in
particular a local function in both directions (`IsLocalBijectionAt.isLocalFunctionAt`,
`IsLocalBijectionAt.isLocalFunctionAt_swap`).

The paper derives this from a decomposition of `F†` into finitely many definable bijections that
are differentiable on their domains of full dimension. The proof here follows the same idea, with
continuity in place of differentiability.

* **Generic continuity, nowhere density and the box locus** (`exists_continuousOn`,
  `interior_diff_nonempty`, `boxLocus`, `exists_localFunction_of_mem_interior`) are in module
  `GenericContinuity`.
* **Shrinking** (`exists_open_subset_boxLocus`): cut `U` into the first paper's lexicographic tag
  pieces, on which `f` is injective, so that `F†` is the union of the graphs of the piece maps
  `u ↦ g(F(x))`, `f(x) = u` (`corrPieceMap`). Every nonempty open set contains a nonempty open set
  on which each piece map is defined and continuous everywhere or nowhere and any two of them agree
  everywhere or nowhere; it lies in the box locus.
* So the labels off the interior of the box locus form a definable set with empty interior, whose
  preimage under `f` has `RV`-dimension less than `k` (`exists_small_set_mem_interior_boxLocus`).
  The same holds for `F†` transposed, the correspondence of `U` relabelled by `g ∘ F`
  (`relabelBy`), and continuous local functions in both directions restrict to a homeomorphism
  between open sets (`isLocalBijectionAt_of_mem_interior`).
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 FirstOrder Set Filter Topology

set_option backward.isDefEq.respectTransparency false

section General

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]

/-- The order of `RV` (first paper, `rvLinearOrder`). -/
@[instance_reducible]
local instance lbRVOrder : LinearOrder (RV0 O) := rvLinearOrder O hO.out

local instance lbRVOrderTopology : OrderTopology (RV0 O) := ⟨rfl⟩

local instance lbResidueOrderTopology : OrderTopology (Residue O) := ⟨rfl⟩

/-! ### Shrinking open sets -/

/-- Finitely many properties that can each be achieved on a nonempty open subset of any
nonempty open set (keeping a property `Q` that passes to subsets) hold together on a nonempty
open subset. -/
theorem exists_open_forall_finset {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (Q : Set X → Prop) (R : ι → Set X → Prop) (hQ : ∀ ⦃W W'⦄, W' ⊆ W → Q W → Q W')
    (hR : ∀ i ⦃W W'⦄, W' ⊆ W → R i W → R i W')
    (step : ∀ i ∈ s, ∀ W, IsOpen W → W.Nonempty → Q W →
      ∃ W' ⊆ W, IsOpen W' ∧ W'.Nonempty ∧ R i W')
    {W : Set X} (hWo : IsOpen W) (hWne : W.Nonempty) (hQW : Q W) :
    ∃ W' ⊆ W, IsOpen W' ∧ W'.Nonempty ∧ ∀ i ∈ s, R i W' := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨W, subset_rfl, hWo, hWne, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert a s ha ih =>
    obtain ⟨W₁, hW₁, hW₁o, hW₁ne, hR₁⟩ :=
      ih fun i hi => step i (Finset.mem_insert_of_mem hi)
    obtain ⟨W₂, hW₂, hW₂o, hW₂ne, hR₂⟩ :=
      step a (Finset.mem_insert_self a s) W₁ hW₁o hW₁ne (hQ hW₁ hQW)
    refine ⟨W₂, hW₂.trans hW₁, hW₂o, hW₂ne, fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hR₂
    · exact hR i hW₂ (hR₁ i hi)

/-! ### The correspondence of a map, piece by piece -/

section Pieces

variable {J : Language} [J.Structure K] [J.Structure (Residue O)] {E : Type*}
  {P : E → RV0 O → RV0 O} {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}

local notation "M₀" => canonicalStructure (L := J) O hO.out P

variable (laws : OrdinaryRVProjectionLaws (canonicalStructure (L := J) O hO.out P))
  (sat : RVCountableSaturation S)
  (tsmooth : TorsorGenericSmoothness O (canonicalStructure (L := J) O hO.out P))
  (T : RVValueSection O)
  (separate : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)),
    isRVSet (canonicalStructure (L := J) O hO.out P) S D →
    SeparatedSets (fun _ => True) (fun _ => True)
      {w : (I → O.ValueGroupˣ) × (I → Residue O) | (fun i => T.join (w.1 i) (w.2 i)) ∈ D})

include laws sat tsmooth separate in
/-- **Every nonempty open set contains a nonempty open subset of the box locus of `F†`.** Cut
`U` into the lexicographic tag pieces, on which `f` is injective, and shrink: first so that each
piece map is either defined and continuous everywhere or nowhere (generic continuity, and nowhere
density of the frontier of its domain), then so that any two piece maps agree everywhere or
nowhere (their agreement set is relatively closed). Over the result, `F†` near each of its points
is the graph of one piece map. -/
theorem exists_open_subset_boxLocus {k : ℕ} (U V : RVObject M₀ S k) (F : U.carrier → V.carrier)
    (hF : SortedDefinableOver M₀ S.carrier
      (rvGraph (X := CanonicalSort O) fun x : U.carrier => (F x).val))
    {W : Set (Fin k → RV0 O)} (hWo : IsOpen W) (hWne : W.Nonempty) :
    ∃ W' ⊆ W, IsOpen W' ∧ W'.Nonempty ∧ W' ⊆ boxLocus (rvCorrespondence U V F) := by
  classical
  -- the lexicographic tag pieces of `U`
  let lt (x y : Fin U.arity → RV0 O) := toLex x < toLex y
  have hlt := canonical_lex_definable (J := J) O hO.out P S (n := U.arity)
  obtain ⟨N, -, hcov⟩ := U.tag_partition lt (fun D hD hanti hne => sat D hD hanti hne)
  let Q (i : Fin N) : Set (Fin U.arity → RV0 O) := U.tagPiece lt i.val
  have hQ (i : Fin N) : isRVSet M₀ S (Q i) := U.tagPiece_definable lt hlt i.val
  have hinj (i : Fin N) : ∀ x y : U.carrier, x.val ∈ Q i → y.val ∈ Q i →
      U.label x = U.label y → x = y := by
    intro x y hx hy h
    have := U.tagPiece_injective lt (fun a b => lt_trans a b) (fun _ => lt_irrefl _)
      (fun a b ne => lt_or_gt_of_ne (fun he => ne (toLex.injective he))) i.val
      (a₁ := ⟨x.val, hx⟩) (a₂ := ⟨y.val, hy⟩) h
    exact Subtype.ext (congrArg (fun a : U.tagPiece lt i.val => (a : Fin U.arity → RV0 O)) this)
  let ψ (i : Fin N) := corrPieceMap U V F (Q i)
  let D (i : Fin N) := corrPieceDom U (Q i)
  have hgraph (i : Fin N) := isRVSet_corrPiece_graph U V F hF (hQ i) (hinj i)
  have hDdef (i : Fin N) : isRVSet M₀ S (D i) := isRVSet_corrPieceDom U V F hF (hQ i)
  have hDnz (i : Fin N) : ∀ u ∈ D i, ∀ j, u j ≠ 0 := by
    rintro _ ⟨x, -, rfl⟩ j
    exact label_ne_zero U x j
  have hψnz (i : Fin N) : ∀ u ∈ D i, ∀ j, ψ i u j ≠ 0 := by
    rintro _ ⟨x, hx, rfl⟩ j
    change corrPieceMap U V F (Q i) (U.label x) j ≠ 0
    rw [corrPieceMap_spec U V F (hinj i) x hx]
    exact label_ne_zero V (F x) j
  have hcorr (u v : Fin k → RV0 O) :
      (u, v) ∈ rvCorrespondence U V F ↔ ∃ i, u ∈ D i ∧ v = ψ i u := by
    constructor
    · rintro ⟨x, hx⟩
      have hxU : x.val ∈ ⋃ i : Fin N, U.tagPiece lt i.val := by rw [hcov]; exact x.property
      obtain ⟨i, hi⟩ := mem_iUnion.mp hxU
      have h1 : (U.label x : Fin k → RV0 O) = u := congrArg Prod.fst hx
      have h2 : (V.label (F x) : Fin k → RV0 O) = v := congrArg Prod.snd hx
      subst h1 h2
      exact ⟨i, ⟨x, hi, rfl⟩, (corrPieceMap_spec U V F (hinj i) x hi).symm⟩
    · rintro ⟨i, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, Prod.ext rfl (corrPieceMap_spec U V F (hinj i) x hx).symm⟩
  -- each piece map is defined and continuous everywhere or nowhere
  let R₁ (i : Fin N) (W : Set (Fin k → RV0 O)) : Prop :=
    W ∩ D i = ∅ ∨ (W ⊆ D i ∧ ContinuousOn (ψ i) W)
  have step₁ (i : Fin N) (W : Set (Fin k → RV0 O)) (hWo : IsOpen W) (hWne : W.Nonempty) :
      ∃ W' ⊆ W, IsOpen W' ∧ W'.Nonempty ∧ R₁ i W' := by
    by_cases hint : (W ∩ interior (D i)).Nonempty
    · obtain ⟨W', hW'sub, hW'o, hW'ne, hc⟩ := exists_continuousOn tsmooth laws T separate (ψ i)
        (hgraph i) (hDnz i) (hψnz i) (hWo.inter isOpen_interior) hint
        (fun x hx => interior_subset hx.2)
      exact ⟨W', fun x hx => (hW'sub hx).1, hW'o, hW'ne,
        Or.inr ⟨fun x hx => interior_subset (hW'sub hx).2, hc⟩⟩
    · obtain ⟨x₀, hx₀⟩ := hWne
      obtain ⟨a, b, hab, hbox⟩ := (mem_interior_iff_box W x₀).mp (by rwa [hWo.interior_eq])
      have hZ : isRVSet M₀ allParams (D i \ interior (D i)) :=
        isRVSet_all (isRVSet_inter (hDdef i) (isRVSet_compl (isRVSet_interior (hDdef i))))
      have hZi : interior (D i \ interior (D i)) = ∅ :=
        eq_empty_of_forall_notMem fun x hx => (interior_subset hx).2 (interior_mono sdiff_subset hx)
      have hne := interior_diff_nonempty laws (isRVSet_box (J := J) (P := P) a b) hZ
        (isOpen_box a b) ⟨x₀, hab⟩ hZi
      refine ⟨_, fun z hz => hbox z (interior_subset hz).1, isOpen_interior, hne, Or.inl ?_⟩
      refine eq_empty_of_forall_notMem fun z ⟨hz, hzD⟩ => hint ⟨z, hbox z (interior_subset hz).1, ?_⟩
      by_contra hzi
      exact (interior_subset hz).2 ⟨hzD, hzi⟩
  -- any two piece maps agree everywhere or nowhere
  let R₂ (ij : Fin N × Fin N) (W : Set (Fin k → RV0 O)) : Prop :=
    W ∩ D ij.1 = ∅ ∨ W ∩ D ij.2 = ∅ ∨ (∀ x ∈ W, ψ ij.1 x = ψ ij.2 x) ∨
      (∀ x ∈ W, ψ ij.1 x ≠ ψ ij.2 x)
  have step₂ (ij : Fin N × Fin N) (W : Set (Fin k → RV0 O)) (hWo : IsOpen W)
      (hWne : W.Nonempty) (hR : ∀ i, R₁ i W) :
      ∃ W' ⊆ W, IsOpen W' ∧ W'.Nonempty ∧ R₂ ij W' := by
    rcases hR ij.1 with hi | ⟨-, hic⟩
    · exact ⟨W, subset_rfl, hWo, hWne, Or.inl hi⟩
    rcases hR ij.2 with hj | ⟨-, hjc⟩
    · exact ⟨W, subset_rfl, hWo, hWne, Or.inr (Or.inl hj)⟩
    by_cases hE : (interior {x | x ∈ W ∧ ψ ij.1 x = ψ ij.2 x}).Nonempty
    · exact ⟨_, fun x hx => (interior_subset hx).1, isOpen_interior, hE,
        Or.inr (Or.inr (Or.inl fun x hx => (interior_subset hx).2))⟩
    refine ⟨W ∩ (fun x => (ψ ij.1 x, ψ ij.2 x)) ⁻¹' (Set.diagonal (Fin k → RV0 O))ᶜ,
      inter_subset_left, (hic.prodMk hjc).isOpen_inter_preimage hWo isClosed_diagonal.isOpen_compl,
      ?_, Or.inr (Or.inr (Or.inr fun x hx => hx.2))⟩
    by_contra hne
    apply hE
    obtain ⟨x, hx⟩ := hWne
    have hsub : W ⊆ {x | x ∈ W ∧ ψ ij.1 x = ψ ij.2 x} := fun y hy =>
      ⟨hy, Classical.byContradiction fun hyne => hne ⟨y, hy, hyne⟩⟩
    exact ⟨x, interior_maximal hsub hWo hx⟩
  have hR₁mono (i : Fin N) ⦃W W' : Set (Fin k → RV0 O)⦄ (h : W' ⊆ W) (hR : R₁ i W) : R₁ i W' := by
    rcases hR with hR | ⟨hD, hc⟩
    · exact Or.inl (eq_empty_of_subset_empty fun x hx => hR ▸ ⟨h hx.1, hx.2⟩)
    · exact Or.inr ⟨h.trans hD, hc.mono h⟩
  have hR₂mono (ij : Fin N × Fin N) ⦃W W' : Set (Fin k → RV0 O)⦄ (h : W' ⊆ W)
      (hR : R₂ ij W) : R₂ ij W' := by
    rcases hR with hR | hR | hR | hR
    · exact Or.inl (eq_empty_of_subset_empty fun x hx => hR ▸ ⟨h hx.1, hx.2⟩)
    · exact Or.inr (Or.inl (eq_empty_of_subset_empty fun x hx => hR ▸ ⟨h hx.1, hx.2⟩))
    · exact Or.inr (Or.inr (Or.inl fun x hx => hR x (h hx)))
    · exact Or.inr (Or.inr (Or.inr fun x hx => hR x (h hx)))
  obtain ⟨W₁, hW₁, hW₁o, hW₁ne, hR₁⟩ := exists_open_forall_finset Finset.univ (fun _ => True) R₁
    (fun _ _ _ _ => trivial) hR₁mono (fun i _ W hWo hWne _ => step₁ i W hWo hWne) hWo hWne trivial
  obtain ⟨W₂, hW₂, hW₂o, hW₂ne, hR₂⟩ := exists_open_forall_finset Finset.univ
    (fun W => ∀ i, R₁ i W) R₂ (fun W W' h hR i => hR₁mono i h (hR i)) hR₂mono
    (fun ij _ W hWo hWne hR => step₂ ij W hWo hWne hR) hW₁o hW₁ne
    (fun i => hR₁ i (Finset.mem_univ i))
  have hP₁ (i : Fin N) : R₁ i W₂ := hR₁mono i hW₂ (hR₁ i (Finset.mem_univ i))
  have hP₂ (i j : Fin N) : R₂ (i, j) W₂ := hR₂ (i, j) (Finset.mem_univ _)
  refine ⟨W₂, hW₂.trans hW₁, hW₂o, hW₂ne, ?_⟩
  -- over `W₂`, `F†` is locally the graph of one piece map
  intro u hu v huv
  obtain ⟨i, hui, rfl⟩ := (hcorr u v).mp huv
  have hon (j : Fin N) {x : Fin k → RV0 O} (hx : x ∈ W₂) (hxj : x ∈ D j) :
      W₂ ⊆ D j ∧ ContinuousOn (ψ j) W₂ :=
    (hP₁ j).resolve_left fun h => (eq_empty_iff_forall_notMem.mp h) x ⟨hx, hxj⟩
  have hWi := hon i hu hui
  let Bd : Set (Fin N) := {j | W₂ ⊆ D j ∧ ∀ x ∈ W₂, ψ i x ≠ ψ j x}
  have hsep (j : Fin N) : ∃ Oj Oj' : Set (Fin k → RV0 O), IsOpen Oj ∧ IsOpen Oj' ∧
      ψ i u ∈ Oj ∧ ψ j u ∈ Oj' ∧ (j ∈ Bd → Disjoint Oj Oj') := by
    by_cases hj : j ∈ Bd
    · obtain ⟨Oj, Oj', h1, h2, h3, h4, h5⟩ := t2_separation (hj.2 u hu)
      exact ⟨Oj, Oj', h1, h2, h3, h4, fun _ => h5⟩
    · exact ⟨univ, univ, isOpen_univ, isOpen_univ, trivial, trivial, fun h => absurd h hj⟩
  choose Oo Oo' hOo hOo' hvO hψO hdisj using hsep
  obtain ⟨c₀, d₀, hv₀, hsub₀⟩ := (mem_interior_iff_box (⋂ j, Oo j) (ψ i u)).mp (by
    rw [(isOpen_iInter_of_finite hOo).interior_eq]
    exact mem_iInter.mpr hvO)
  refine ⟨c₀, d₀, hv₀, fun c d hvcd hle => ?_⟩
  have hnhds : W₂ ∩ ψ i ⁻¹' openBox c d ∩ ⋂ j, {x | j ∈ Bd → ψ j x ∈ Oo' j} ∈ 𝓝 u := by
    refine inter_mem (inter_mem (hW₂o.mem_nhds hu) ((hWi.2.continuousAt (hW₂o.mem_nhds hu)).preimage_mem_nhds
      ((isOpen_openBox c d).mem_nhds hvcd))) (iInter_mem.mpr fun j => ?_)
    by_cases hj : j ∈ Bd
    · exact mem_of_superset (((hj.1 hu |> hon j hu).2.continuousAt (hW₂o.mem_nhds hu)).preimage_mem_nhds
        ((hOo' j).mem_nhds (hψO j))) fun x hx _ => hx
    · exact univ_mem' fun x h => absurd h hj
  obtain ⟨a, b, hab, hsub⟩ := (mem_interior_iff_box _ u).mp (mem_interior_iff_mem_nhds.mpr hnhds)
  refine ⟨a, b, hab, fun u' hu' => ?_⟩
  obtain ⟨⟨hu'W, hu'cd⟩, hu'O⟩ := hsub u' hu'
  refine ⟨ψ i u', ⟨hu'cd, (hcorr u' _).mpr ⟨i, hWi.1 hu'W, rfl⟩⟩, fun v' ⟨hv'cd, hv'C⟩ => ?_⟩
  obtain ⟨j, hu'j, rfl⟩ := (hcorr u' v').mp hv'C
  have hWj := hon j hu'W hu'j
  rcases hP₂ i j with h | h | h | h
  · exact absurd h (nonempty_iff_ne_empty.mp ⟨u', hu'W, hWi.1 hu'W⟩)
  · exact absurd h (nonempty_iff_ne_empty.mp ⟨u', hu'W, hu'j⟩)
  · exact (h u' hu'W).symm
  · exfalso
    have hjB : j ∈ Bd := ⟨hWj.1, h⟩
    exact Set.disjoint_left.mp (hdisj j hjB)
      (mem_iInter.mp (hsub₀ _ (openBox_subset hle hv'cd)) j) (mem_iInter.mp hu'O j hjB)

end Pieces

/-! ### Remark 3.9 -/

section Main

variable {J : Language} [J.Structure K] [J.Structure (Residue O)] {E : Type*}
  {P : E → RV0 O → RV0 O} {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}

local notation "M₀" => canonicalStructure (L := J) O hO.out P

/-- The object `U` with the label `g ∘ F` of a bijection `F : U → V` with a definable graph. -/
@[expose]
def relabelBy {k : ℕ} (U V : RVObject M₀ S k) (F : U.carrier ≃ V.carrier)
    (hF : SortedDefinableOver M₀ S.carrier
      (rvGraph (X := CanonicalSort O) fun x : U.carrier => (F x).val)) : RVObject M₀ S k where
  arity := U.arity
  carrier := U.carrier
  definable := U.definable
  label x := V.label (F x)
  graph := by
    have hE : isRVSet M₀ S {w : Fin U.arity ⊕ Fin V.arity → RV0 O | ∃ x : U.carrier,
        x.val = w ∘ Sum.inl ∧ (F x).val = w ∘ Sum.inr} := hF
    have hLV : isRVSet M₀ S {w : Fin V.arity ⊕ Fin k → RV0 O | ∃ y : V.carrier,
        y.val = w ∘ Sum.inl ∧ V.label y = w ∘ Sum.inr} := V.graph
    have h := isRVSet_project (M := M₀) (S := S) (J := Fin V.arity) (isRVSet_inter
      (isRVSet_precomp (M := M₀) (S := S)
        (Sum.elim (fun i => Sum.inl (Sum.inl i)) Sum.inr : Fin U.arity ⊕ Fin V.arity →
          (Fin U.arity ⊕ Fin k) ⊕ Fin V.arity) hE)
      (isRVSet_precomp (M := M₀) (S := S)
        (Sum.elim Sum.inr (fun j => Sum.inl (Sum.inr j)) : Fin V.arity ⊕ Fin k →
          (Fin U.arity ⊕ Fin k) ⊕ Fin V.arity) hLV))
    change isRVSet M₀ S {w : Fin U.arity ⊕ Fin k → RV0 O | ∃ x : U.carrier,
      x.val = w ∘ Sum.inl ∧ V.label (F x) = w ∘ Sum.inr}
    convert h using 1
    ext w
    constructor
    · rintro ⟨x, hx, hl⟩
      exact ⟨(F x).val, ⟨x, hx, rfl⟩, ⟨F x, rfl, hl⟩⟩
    · rintro ⟨y, ⟨x, hx, hxy⟩, ⟨y', hy', hl⟩⟩
      have he : F x = y' := Subtype.ext (hxy.trans hy'.symm)
      exact ⟨x, hx, he ▸ hl⟩
  nonzero x j := V.nonzero (F x) j
  finiteFibers y := (V.finiteFibers y).preimage (f := F) F.injective.injOn

theorem rvCorrespondence_relabelBy {k : ℕ} (U V : RVObject M₀ S k) (F : U.carrier ≃ V.carrier)
    (hF : SortedDefinableOver M₀ S.carrier
      (rvGraph (X := CanonicalSort O) fun x : U.carrier => (F x).val)) :
    rvCorrespondence (relabelBy U V F hF) U (fun x => x) =
      Prod.swap ⁻¹' rvCorrespondence U V F := by
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x, rfl⟩
  · rintro ⟨x, hx⟩
    refine ⟨x, ?_⟩
    rw [← Prod.swap_swap p, ← hx]
    rfl

variable (laws : OrdinaryRVProjectionLaws (canonicalStructure (L := J) O hO.out P))
  (sat : RVCountableSaturation S)
  (tsmooth : TorsorGenericSmoothness O (canonicalStructure (L := J) O hO.out P))
  (T : RVValueSection O)
  (separate : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)),
    isRVSet (canonicalStructure (L := J) O hO.out P) S D →
    SeparatedSets (fun _ => True) (fun _ => True)
      {w : (I → O.ValueGroupˣ) × (I → Residue O) | (fun i => T.join (w.1 i) (w.2 i)) ∈ D})

include laws sat tsmooth separate in
/-- The labels over which `F†` is not a local function on boxes form a set with empty
interior. -/
theorem interior_range_diff_boxLocus {k : ℕ} (U V : RVObject M₀ S k) (F : U.carrier → V.carrier)
    (hF : SortedDefinableOver M₀ S.carrier
      (rvGraph (X := CanonicalSort O) fun x : U.carrier => (F x).val)) :
    interior ((range fun x : U.carrier => (U.label x : Fin k → RV0 O)) \
      interior (boxLocus (rvCorrespondence U V F))) = ∅ := by
  refine eq_empty_of_forall_notMem fun u hu => ?_
  obtain ⟨W', hW', hW'o, ⟨y, hy⟩, hW'L⟩ := exists_open_subset_boxLocus laws sat tsmooth T
    separate U V F hF isOpen_interior ⟨u, hu⟩
  exact (interior_subset (hW' hy)).2 (interior_maximal hW'L hW'o hy)

include laws sat tsmooth separate in
/-- **`F†` is a local function on boxes near `(f(x), g(F(x)))` for `x` off a definable set of
`RV`-dimension less than `k`.** -/
theorem exists_small_set_mem_interior_boxLocus {k : ℕ} (U V : RVObject M₀ S k)
    (F : U.carrier → V.carrier)
    (hF : SortedDefinableOver M₀ S.carrier
      (rvGraph (X := CanonicalSort O) fun x : U.carrier => (F x).val)) :
    ∃ B : Set (Fin U.arity → RV0 O), isRVSet M₀ S B ∧ RVDimLT O B k ∧
      ∀ x : U.carrier, x.val ∉ B →
        (U.label x : Fin k → RV0 O) ∈ interior (boxLocus (rvCorrespondence U V F)) := by
  have hR : isRVSet M₀ S (range fun y : U.carrier => (U.label y : Fin k → RV0 O)) :=
    definable_range_of_rvGraph U.label U.graph
  have hX := isRVSet_inter hR (isRVSet_compl (isRVSet_interior
    (isRVSet_boxLocus (isRVSet_rvCorrespondence U V F hF))))
  refine ⟨_, isRVSet_label_preimage U hX, rvDimLT_label_preimage laws sat U hX
    (interior_range_diff_boxLocus laws sat tsmooth T separate U V F hF), fun x hx => ?_⟩
  by_contra h
  exact hx ⟨x.property, ⟨x, rfl⟩, h⟩

include laws sat tsmooth separate in
/-- **Remark 3.9: `F†` is a local bijection outside a definable set of `RV`-dimension less than
`k`**, for a morphism `F : (U, f) → (V, g)` of `RV[k]`, a bijection with a definable graph: near
`(f(x), g(F(x)))` it is the graph of a homeomorphism between open sets. -/
theorem rvCorrespondence_isLocalBijectionAt {k : ℕ} (U V : RVObject M₀ S k)
    (F : U.carrier ≃ V.carrier)
    (hF : SortedDefinableOver M₀ S.carrier
      (rvGraph (X := CanonicalSort O) fun x : U.carrier => (F x).val)) :
    ∃ B : Set (Fin U.arity → RV0 O), isRVSet M₀ S B ∧ RVDimLT O B k ∧
      ∀ x : U.carrier, x.val ∉ B →
        IsLocalBijectionAt (rvCorrespondence U V F) (U.label x) (V.label (F x)) := by
  have hid : SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O)
      fun x : (relabelBy U V F hF).carrier => ((fun y => y : (relabelBy U V F hF).carrier →
        U.carrier) x).val) := by
    have h := isRVSet_inter (isRVSet_precomp (M := M₀) (S := S)
      (Sum.inl : Fin U.arity → Fin U.arity ⊕ Fin U.arity) U.definable)
      (isRVSet_eq_comp (S' := S) (Sum.inl : Fin U.arity → Fin U.arity ⊕ Fin U.arity) Sum.inr)
    change isRVSet M₀ S {w : Fin U.arity ⊕ Fin U.arity → RV0 O | ∃ x : U.carrier,
      x.val = w ∘ Sum.inl ∧ x.val = w ∘ Sum.inr}
    convert h using 1
    ext w
    constructor
    · rintro ⟨x, h1, h2⟩
      exact ⟨show w ∘ Sum.inl ∈ U.carrier from h1 ▸ x.property, h1.symm.trans h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨_, h1⟩, rfl, h2⟩
  obtain ⟨B₁, hB₁, hB₁k, h₁⟩ :=
    exists_small_set_mem_interior_boxLocus laws sat tsmooth T separate U V F hF
  obtain ⟨B₂, hB₂, hB₂k, h₂⟩ := exists_small_set_mem_interior_boxLocus laws sat tsmooth T
    separate (relabelBy U V F hF) U (fun y => y) hid
  refine ⟨B₁ ∪ B₂, SortedDefinableOver.union hB₁ hB₂, rvDimLT_union laws hB₁ hB₂ hB₁k hB₂k,
    fun x hx => ?_⟩
  have hu := h₁ x fun h => hx (Or.inl h)
  have hv := h₂ x fun h => hx (Or.inr h)
  rw [rvCorrespondence_relabelBy] at hv
  exact isLocalBijectionAt_of_mem_interior hu hv ⟨x, rfl⟩

end Main

end General

/-! ### With the inputs of the first paper, in one universe -/

section Induced

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {J : Language.{u, u}} [J.Structure K] [J.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}

local notation "M₀" => canonicalStructure (L := J) O hO.out P

/-- **Remark 3.9 from the first paper's inputs**: when the structure lives in one universe, as in
the first paper, the generic smoothness of maps of residue torsors follows from the induced
structure on the residue field and its o-minimal generic smoothness
(`torsorGenericSmoothness_of_induced`), so `F†` is a local bijection outside a definable set of
`RV`-dimension less than `k`. -/
theorem rvCorrespondence_isLocalBijectionAt_of_induced
    (laws : OrdinaryRVProjectionLaws M₀) (sat : RVCountableSaturation S)
    (induced : HasInducedResidueDefinability O M₀)
    (smooth : HasOMinimalGenericSmoothness J (Residue O)) (T : RVValueSection O)
    (separate : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)), isRVSet M₀ S D →
      SeparatedSets (fun _ => True) (fun _ => True)
        {w : (I → O.ValueGroupˣ) × (I → Residue O) | (fun i => T.join (w.1 i) (w.2 i)) ∈ D})
    {k : ℕ} (U V : RVObject M₀ S k) (F : U.carrier ≃ V.carrier)
    (hF : SortedDefinableOver M₀ S.carrier
      (rvGraph (X := CanonicalSort O) fun x : U.carrier => (F x).val)) :
    ∃ B : Set (Fin U.arity → RV0 O), isRVSet M₀ S B ∧ RVDimLT O B k ∧
      ∀ x : U.carrier, x.val ∉ B →
        IsLocalBijectionAt (rvCorrespondence U V F) (U.label x) (V.label (F x)) :=
  rvCorrespondence_isLocalBijectionAt laws sat (torsorGenericSmoothness_of_induced induced smooth)
    T separate U V F hF

end Induced

end IntegrationTCVF.Section3
