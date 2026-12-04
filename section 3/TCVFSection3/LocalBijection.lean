module

public import TCVFSection3.Surjectivity
public import TCVFSection3.Restriction
public import TCVFSection3.Scaling
public import TCVFSection3.MonomialSigns
public import TCVFSection3.CurveDerivatives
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

* **Generic continuity** (`exists_continuousOn`): a map with a definable graph and nonzero values
  is continuous on a nonempty open subset of any nonempty open subset of its domain. Over a box on
  which the values of the coordinates are constant, the map takes finitely many value classes
  (`finite_valueClasses`, from the orthogonality of the residue field and the value group, the
  hypothesis `separate` of Lemma 3.16); one of them has nonempty interior, by the finite-union law
  of `RV`-dimension (`interior_biUnion_eq_empty`); there the map is a map of residue torsors,
  continuous on a nonempty open set by the first paper's generic smoothness of such maps
  (`TorsorGenericSmoothness`, `exists_continuousOn_torsor`). `TorsorGenericSmoothness` follows from
  the first paper's `HasInducedResidueDefinability` and the o-minimal generic smoothness of the
  residue field (`torsorGenericSmoothness_of_induced`).
* **Nowhere density** (`interior_diff_nonempty`): a definable set with empty interior is nowhere
  dense, by the finite-union law.
* **The box locus** (`boxLocus`, `IsBoxLocalFunction`): the points `u` such that at each
  `(u, v) ∈ C` there is a box `B₀ ∋ v` such that every smaller box `B ∋ v` has a box `A ∋ u` over
  each point of which `C` has exactly one point in `B`. It is definable (`isRVSet_boxLocus`), and on
  its interior `C` is the graph of a continuous local function
  (`exists_localFunction_of_mem_interior`).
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

/-! ### Residue charts -/

section Charts

/-- The residue chart `r ↦ s r` is continuous at a tuple of nonzero residues. -/
theorem continuousAt_torChart {n : ℕ} {s : Fin n → RV0 O} (hs : ∀ j, s j ≠ 0)
    {r : Fin n → Residue O} (hr : ∀ j, r j ≠ 0) : ContinuousAt (torChart O s) r := by
  refine continuousAt_pi.mpr fun j => ?_
  have h1 : ContinuousAt (fun r : Fin n → Residue O => residueRV O (r j)) r :=
    ContinuousAt.comp (g := residueRV O) (f := fun r : Fin n → Residue O => r j)
      (continuousAt_residueRV (hr j)) (continuous_apply j).continuousAt
  exact (continuous_rv_mul (hs j)).continuousAt.comp (f := fun r : Fin n → Residue O =>
    residueRV O (r j)) h1

/-- On the residue tuples of a fixed sign pattern, the chart of a positive tuple is an open
embedding. -/
private theorem torChart_isOpenEmbedding {n : ℕ} {t : Fin n → RV0 O} (ht : ∀ i, 0 < t i)
    (b : Fin n → Bool) :
    IsOpenEmbedding (fun w : (∀ i, nonzeroSignRegion (X := Residue O) (b i)) =>
      torChart O t fun i => (w i).val) :=
  IsOpenEmbedding.piMap fun i =>
    (positive_scale_isOpenEmbedding O (t i) (ht i)).comp (residueRV_signed_isOpenEmbedding O (b i))

omit hO in
/-- A nonzero coordinate of a point of `tor(β)` has a nonzero residue coordinate. -/
theorem torCoord_ne_zero {m : ℕ} {β : Fin m → O.ValueGroup} {s : Fin m → RV0 O}
    (hs : IsTorChart β s) {y : Fin m → RV0 O} (hy : y ∈ torsorSet O β) {j : Fin m}
    (hyj : y j ≠ 0) : torCoord O s y j ≠ 0 := by
  intro h
  have e := congrFun (torChart_torCoord hs hy) j
  simp only [torChart, h, residueRV_zero] at e
  exact hyj (e.symm.trans (mul_zero (M₀ := RV0 O) _))

/-- An open box is open. -/
theorem isOpen_box {n : ℕ} (a b : Fin n → RV0 O) :
    IsOpen {x : Fin n → RV0 O | ∀ i, a i < x i ∧ x i < b i} := by
  have h : {x : Fin n → RV0 O | ∀ i, a i < x i ∧ x i < b i} =
      Set.pi univ fun i => Ioo (a i) (b i) := by
    ext x
    simp [Set.mem_pi]
  rw [h]
  exact isOpen_set_pi finite_univ fun i _ => isOpen_Ioo

end Charts

/-! ### Generic continuity -/

section Generic

variable {J : Language} [J.Structure K] [J.Structure (Residue O)] {E : Type*}
  {P : E → RV0 O → RV0 O} {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}

local notation "M₀" => canonicalStructure (L := J) O hO.out P

/-- The substructure of all parameters. -/
abbrev allParams : SortedSubstructure M₀ := ⟨fun _ => Set.univ, fun _ _ _ => mem_univ _⟩

local notation "𝔸" => allParams (J := J) (P := P)

/-- An open box is definable with parameters. -/
theorem isRVSet_box {n : ℕ} (a b : Fin n → RV0 O) :
    isRVSet M₀ 𝔸 {x : Fin n → RV0 O | ∀ i, a i < x i ∧ x i < b i} := by
  have hD : isRVSet M₀ 𝔸 (⋂ i : Fin n,
      ({w : Fin n ⊕ (Fin n ⊕ Fin n) → RV0 O | w (.inr (.inl i)) = a i} ∩
        {w | w (.inr (.inr i)) = b i}) ∩
      ({w | w (.inr (.inl i)) < w (.inl i)} ∩ {w | w (.inl i) < w (.inr (.inr i))})) :=
    isRVSet_iInter fun i => isRVSet_inter
      (isRVSet_inter (isRVSet_eq_param _ _ (mem_univ _)) (isRVSet_eq_param _ _ (mem_univ _)))
      (isRVSet_inter (isRVSet_lt _ _) (isRVSet_lt _ _))
  convert isRVSet_project (M := M₀) (S := 𝔸) hD using 1
  ext x
  simp only [mem_iInter, mem_inter_iff, mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr]
  constructor
  · intro h
    exact ⟨Sum.elim a b, fun i => ⟨⟨rfl, rfl⟩, h i⟩⟩
  · rintro ⟨y, hy⟩ i
    obtain ⟨⟨ha, hb⟩, h1, h2⟩ := hy i
    rw [ha] at h1
    rw [hb] at h2
    exact ⟨h1, h2⟩

/-- Equality of the unsigned value of a coordinate with that of a parameter is definable. -/
theorem isRVSet_unsignedValue_eq_param {I : Type} (i : I) (c : RV0 O) :
    isRVSet M₀ 𝔸 {x : I → RV0 O | unsignedValue O (x i) = unsignedValue O c} := by
  have h := isRVSet_project (M := M₀) (S := 𝔸) (J := Unit)
    (isRVSet_inter (isRVSet_eq_param (S := 𝔸) (I := I ⊕ Unit) (.inr ()) c (mem_univ _))
      (isRVSet_unsignedValue_eq (S := 𝔸) (.inl i) (.inr ())))
  convert h using 1
  ext x
  simp only [mem_ofPred_eq, mem_inter_iff, Sum.elim_inl, Sum.elim_inr]
  constructor
  · intro hx
    exact ⟨fun _ => c, rfl, hx⟩
  · rintro ⟨y, hy, hx⟩
    rw [hx, hy]

/-- The torsor `tor(|vrv(c)|)` is definable with parameters. -/
theorem isRVSet_torsorSet {n : ℕ} (c : Fin n → RV0 O) :
    isRVSet M₀ 𝔸 (torsorSet O fun i => unsignedValue O (c i)) := by
  have hu (i : Fin n) : isRVSet M₀ 𝔸 ({x : Fin n → RV0 O | x i = 0} ∪
      {x | unsignedValue O (x i) = unsignedValue O (c i)}) :=
    SortedDefinableOver.union (isRVSet_eq_param (S := 𝔸) i 0 (mem_univ _))
      (isRVSet_unsignedValue_eq_param (J := J) (P := P) i (c i))
  convert isRVSet_iInter hu using 1
  ext x
  simp [torsorSet]

/-- The coordinate graphs of a map with a definable graph, over a definable part of its domain. -/
theorem isRVSet_coordGraph {S' : SortedSubstructure M₀} {n m : ℕ} {Dom W : Set (Fin n → RV0 O)}
    {ψ : (Fin n → RV0 O) → Fin m → RV0 O}
    (hgraph : isRVSet M₀ S'
      {w : Fin n ⊕ Fin m → RV0 O | w ∘ Sum.inl ∈ Dom ∧ w ∘ Sum.inr = ψ (w ∘ Sum.inl)})
    (hW : isRVSet M₀ S' W) (hWD : W ⊆ Dom) (j : Fin m) :
    isRVSet M₀ S' {w : Option (Fin n) → RV0 O | w ∘ some ∈ W ∧ w none = ψ (w ∘ some) j} := by
  let p : Fin n ⊕ Fin m → Option (Fin n) ⊕ Fin m := Sum.elim (fun i => .inl (some i)) .inr
  have hD := isRVSet_inter (isRVSet_precomp (M := M₀) (S := S') p hgraph)
    (isRVSet_eq (S := S') (I := Option (Fin n) ⊕ Fin m) (.inl none) (.inr j))
  have h := isRVSet_inter (isRVSet_project (M := M₀) (S := S') hD)
    (isRVSet_precomp (M := M₀) (S := S') some hW)
  convert h using 1
  ext w
  simp only [mem_ofPred_eq, mem_inter_iff]
  constructor
  · rintro ⟨hwW, hw⟩
    refine ⟨⟨ψ (w ∘ some), ⟨hWD hwW, rfl⟩, hw⟩, hwW⟩
  · rintro ⟨⟨y, ⟨-, hy⟩, hw⟩, hwW⟩
    refine ⟨hwW, hw.trans ?_⟩
    exact congrFun hy j

variable (tsmooth : TorsorGenericSmoothness O (canonicalStructure (L := J) O hO.out P))

include tsmooth in
/-- **Generic continuity in one torsor**, from the first paper's generic smoothness of maps of
residue torsors: a map with definable coordinate graphs from an open set of `tor(α)` with nonzero
coordinates to the nonzero part of `tor(β)` is continuous on a nonempty open subset. -/
theorem exists_continuousOn_torsor {n m : ℕ} {W : Set (Fin n → RV0 O)}
    (hWdef : isRVSet M₀ 𝔸 W) (hWo : IsOpen W) {x₀ : Fin n → RV0 O} (hx₀ : x₀ ∈ W)
    (hWα : ∀ x ∈ W, ∀ i, x i ≠ 0 ∧ unsignedValue O (x i) = unsignedValue O (x₀ i))
    {β : Fin m → O.ValueGroup} {s : Fin m → RV0 O} (hs : IsTorChart β s)
    (ψ : (Fin n → RV0 O) → Fin m → RV0 O)
    (hψ : ∀ x ∈ W, ∀ j, ψ x j ≠ 0 ∧ unsignedValue O (ψ x j) = β j)
    (hψdef : ∀ j, isRVSet M₀ 𝔸
      {w : Option (Fin n) → RV0 O | w ∘ some ∈ W ∧ w none = ψ (w ∘ some) j}) :
    ∃ W' ⊆ W, IsOpen W' ∧ W'.Nonempty ∧ ContinuousOn ψ W' := by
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
  obtain ⟨U, hUsub, hUopen, hUdim, ⟨Jt⟩⟩ := tsmooth α β f hf hgraph t s ht hpos hs 0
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
  have hr₁ (i : Fin n) : torCoord O t x₁ i ≠ 0 :=
    torCoord_ne_zero ht (hWtor _ hx₁W) (hWα _ hx₁W i).1
  choose b hb using fun i => exists_nonzeroSignRegion_of_ne_zero (hr₁ i)
  let g := fun w : (∀ i, nonzeroSignRegion (X := Residue O) (b i)) =>
    torChart O t fun i => (w i).val
  have hg : IsOpenEmbedding g := torChart_isOpenEmbedding hpos b
  let incl := fun w : (∀ i, nonzeroSignRegion (X := Residue O) (b i)) => fun i => (w i).val
  have hincl : Continuous incl :=
    continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)
  have hgc : torCoord O t ∘ g = incl :=
    funext fun w => torCoord_torChart (fun i => (hpos i).ne') _
  let w₁ : ∀ i, nonzeroSignRegion (X := Residue O) (b i) := fun i => ⟨_, hb i⟩
  let V := g ⁻¹' W ∩ incl ⁻¹' (torCoord O t '' U)
  have hVo : IsOpen V := (hWo.preimage hg.continuous).inter (hUopen.preimage hincl)
  refine ⟨g '' V, ?_, hg.isOpenMap V hVo, ⟨g w₁, w₁, ⟨?_, ?_⟩, rfl⟩, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact hw.1
  · change torChart O t (torCoord O t x₁) ∈ W
    rw [torChart_torCoord ht (hWtor _ hx₁W)]
    exact hx₁W
  · exact ⟨x₁, hx₁U, rfl⟩
  rintro _ ⟨w, hw, rfl⟩
  refine ContinuousAt.continuousWithinAt ?_
  have hcoord : ContinuousAt (torCoord O t) (g w) := by
    unfold ContinuousAt
    rw [← hg.map_nhds_eq, tendsto_map'_iff, hgc, show torCoord O t (g w) = incl w from
      congrFun hgc w]
    exact hincl.continuousAt
  have hconj : ContinuousAt (torConj O t s f) (torCoord O t (g w)) := by
    have hc := Jt.continuous [] (by simp)
    rw [Jt.base] at hc
    rw [show torCoord O t (g w) = incl w from congrFun hgc w]
    exact hc.continuousAt (hUopen.mem_nhds hw.2)
  have hfg : f (g w) = ψ (g w) := by simp only [f, show g w ∈ W from hw.1, ite_true]
  have hval (j : Fin m) : torConj O t s f (torCoord O t (g w)) j ≠ 0 := by
    change torCoord O s (f (torChart O t (torCoord O t (g w)))) j ≠ 0
    rw [torChart_torCoord ht (hWtor _ hw.1), hfg]
    exact torCoord_ne_zero hs (fun j => Or.inr (hψ _ hw.1 j).2) (hψ _ hw.1 j).1
  have hcomp := ContinuousAt.comp (f := torConj O t s f ∘ torCoord O t) (x := g w)
    (continuousAt_torChart (fun j => (hs j).1) hval) (hconj.comp hcoord)
  refine hcomp.congr ?_
  filter_upwards [(hg.isOpenMap V hVo).mem_nhds ⟨w, hw, rfl⟩] with y hy
  obtain ⟨w', hw', rfl⟩ := hy
  change torChart O s (torCoord O s (f (torChart O t (torCoord O t (g w'))))) = ψ (g w')
  rw [torChart_torCoord ht (hWtor _ hw'.1)]
  simp only [f, show g w' ∈ W from hw'.1, ite_true]
  exact torChart_torCoord hs fun j => Or.inr (hψ _ hw'.1 j).2

variable (laws : OrdinaryRVProjectionLaws (canonicalStructure (L := J) O hO.out P))

include laws in
/-- **A finite union of definable sets with empty interior has empty interior**, by the
finite-union law of `RV`-dimension. -/
theorem interior_biUnion_eq_empty {S' : SortedSubstructure M₀} {ι : Type*} (s : Finset ι)
    {n : ℕ} (Z : ι → Set (Fin n → RV0 O)) (hZ : ∀ i ∈ s, isRVSet M₀ S' (Z i))
    (hZi : ∀ i ∈ s, interior (Z i) = ∅) : interior (⋃ i ∈ s, Z i) = ∅ := by
  classical
  suffices h : isRVSet M₀ S' (⋃ i ∈ s, Z i) ∧ RVDimLT O (⋃ i ∈ s, Z i) n from
    dimensionWithBot_lt_arity_iff.mp h.2
  induction s using Finset.induction_on with
  | empty =>
    have he : (⋃ i ∈ (∅ : Finset ι), Z i) = ∅ := by simp
    rw [he]
    have h0 : isRVSet M₀ S' (⋃ e : Empty, (e.elim : Set (Fin n → RV0 O))) :=
      isRVSet_iUnion fun e => e.elim
    rw [iUnion_of_empty] at h0
    exact ⟨h0, rvDimLT_empty O n⟩
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    obtain ⟨h1, h2⟩ := ih (fun i hi => hZ i (Finset.mem_insert_of_mem hi))
      (fun i hi => hZi i (Finset.mem_insert_of_mem hi))
    have hZa := hZ a (Finset.mem_insert_self a s)
    exact ⟨SortedDefinableOver.union hZa h1, rvDimLT_union laws hZa h1
      (dimensionWithBot_lt_arity_iff.mpr (hZi a (Finset.mem_insert_self a s))) h2⟩

include laws in
/-- **Nowhere density**: removing a definable set with empty interior from a nonempty definable
open set leaves a set with nonempty interior. -/
theorem interior_diff_nonempty {S' : SortedSubstructure M₀} {n : ℕ}
    {W Z : Set (Fin n → RV0 O)} (hW : isRVSet M₀ S' W) (hZ : isRVSet M₀ S' Z) (hWo : IsOpen W)
    (hWne : W.Nonempty) (hZi : interior Z = ∅) : (interior (W \ Z)).Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty] at h
  have hU := rvDimLT_union laws (X := W \ Z) (isRVSet_inter hW (isRVSet_compl hZ)) hZ
    (dimensionWithBot_lt_arity_iff.mpr h) (dimensionWithBot_lt_arity_iff.mpr hZi)
  have hUi : interior (W \ Z ∪ Z) = ∅ := dimensionWithBot_lt_arity_iff.mp hU
  obtain ⟨x, hx⟩ := hWne
  have hx' : x ∈ interior (W \ Z ∪ Z) := interior_maximal (fun y hy => by
    by_cases hyZ : y ∈ Z
    · exact Or.inr hyZ
    · exact Or.inl ⟨hy, hyZ⟩) hWo hx
  rw [hUi] at hx'
  exact hx'

variable (T : RVValueSection O)
  (separate : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)),
    isRVSet (canonicalStructure (L := J) O hO.out P) S D →
    SeparatedSets (fun _ => True) (fun _ => True)
      {w : (I → O.ValueGroupˣ) × (I → Residue O) | (fun i => T.join (w.1 i) (w.2 i)) ∈ D})

include separate in
/-- **A definable map takes finitely many value classes over one value class**, by the
orthogonality of the residue field and the value group. -/
theorem finite_valueClasses {n m : ℕ} {Dom : Set (Fin n → RV0 O)}
    (ψ : (Fin n → RV0 O) → Fin m → RV0 O)
    (hgraph : isRVSet M₀ S
      {w : Fin n ⊕ Fin m → RV0 O | w ∘ Sum.inl ∈ Dom ∧ w ∘ Sum.inr = ψ (w ∘ Sum.inl)})
    (hnz : ∀ u ∈ Dom, ∀ j, ψ u j ≠ 0) (α : Fin n → O.ValueGroupˣ) :
    {β : Fin m → O.ValueGroupˣ | ∃ u ∈ Dom, (∀ i, RVValueSection.valueCoordinate (u i) = α i) ∧
      ∀ j, RVValueSection.valueCoordinate (ψ u j) = β j}.Finite := by
  classical
  have hpre := (separate _ hgraph).preimage
    (left' := fun _ : Set (Fin m → O.ValueGroupˣ) => True)
    (right' := fun _ : Set (Fin n ⊕ Fin m → Residue O) => True)
    (fun β => Sum.elim α β) id (fun _ => trivial) (fun _ => trivial)
  refine (hpre.finite_fst_of_functional ?_).subset ?_
  · rintro β β' r ⟨h1, h2⟩ ⟨-, h2'⟩
    funext j
    have e := (congrFun h2 j).trans (congrFun h2' j).symm
    have hne : T.join (β j) (r (Sum.inr j)) ≠ 0 := fun h0 =>
      hnz _ h1 j ((congrFun h2 j).symm.trans h0)
    have hr : r (Sum.inr j) ≠ 0 := fun h0 => hne (by rw [h0]; exact T.join_zero _)
    calc β j = RVValueSection.valueCoordinate (T.join (β j) (r (Sum.inr j))) :=
          (T.valueCoordinate_join _ hr).symm
      _ = RVValueSection.valueCoordinate (T.join (β' j) (r (Sum.inr j))) := congrArg _ e
      _ = β' j := T.valueCoordinate_join _ hr
  · rintro β ⟨u, hu, hα, hβ⟩
    refine ⟨(β, Sum.elim (fun i => T.residueCoordinate (u i))
      fun j => T.residueCoordinate (ψ u j)), ?_, rfl⟩
    have hw : (fun i => T.join (Sum.elim α β i) (Sum.elim (fun i => T.residueCoordinate (u i))
        (fun j => T.residueCoordinate (ψ u j)) i)) = Sum.elim u (ψ u) := by
      funext i
      cases i with
      | inl i =>
        simp only [Sum.elim_inl]
        rw [← hα i]
        exact T.join_coordinates _
      | inr j =>
        simp only [Sum.elim_inr]
        rw [← hβ j]
        exact T.join_coordinates _
    change (fun i => T.join (Sum.elim α β i) (Sum.elim (fun i => T.residueCoordinate (u i))
        (fun j => T.residueCoordinate (ψ u j)) i)) ∈
      {w : Fin n ⊕ Fin m → RV0 O | w ∘ Sum.inl ∈ Dom ∧ w ∘ Sum.inr = ψ (w ∘ Sum.inl)}
    rw [hw]
    exact ⟨hu, rfl⟩

include laws tsmooth separate in
/-- **Generic continuity**: a map with a definable graph and nonzero values on a definable set of
tuples with nonzero coordinates is continuous on a nonempty open subset of any nonempty open
subset of its domain. -/
theorem exists_continuousOn {n m : ℕ} {Dom : Set (Fin n → RV0 O)}
    (ψ : (Fin n → RV0 O) → Fin m → RV0 O)
    (hgraph : isRVSet M₀ S
      {w : Fin n ⊕ Fin m → RV0 O | w ∘ Sum.inl ∈ Dom ∧ w ∘ Sum.inr = ψ (w ∘ Sum.inl)})
    (hDnz : ∀ u ∈ Dom, ∀ i, u i ≠ 0) (hnz : ∀ u ∈ Dom, ∀ j, ψ u j ≠ 0)
    {W : Set (Fin n → RV0 O)} (hWo : IsOpen W) (hWne : W.Nonempty) (hWD : W ⊆ Dom) :
    ∃ W' ⊆ W, IsOpen W' ∧ W'.Nonempty ∧ ContinuousOn ψ W' := by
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
  -- continuity on a box in the interior of one value class
  obtain ⟨a₂, b₂, hab₂, hbox₂⟩ := (mem_interior_iff_box _ x₁).mp hx₁
  have hB₂Z : ∀ x, (∀ i, a₂ i < x i ∧ x i < b₂ i) → x ∈ Z β := fun x hx => hbox₂ x hx
  obtain ⟨W', hW'B₂, hW'o, hW'ne, hW'c⟩ := exists_continuousOn_torsor tsmooth
    (isRVSet_box (J := J) (P := P) a₂ b₂) (isOpen_box a₂ b₂) (x₀ := x₁) hab₂
    (fun x hx i => ⟨hDnz x (hBD (hB₂Z x hx).1) i,
      ((hBsub (hB₂Z x hx).1).2 i).trans ((hBsub (hB₂Z x₁ hab₂).1).2 i).symm⟩)
    (β := fun j => (β j : O.ValueGroup)) (s := fun j => T.representative (β j))
    (fun j => ⟨T.representative_ne_zero _, T.unsignedValue_representative _⟩) ψ
    (fun x hx j => ⟨hnz x (hBD (hB₂Z x hx).1) j,
      ((hB₂Z x hx).2 j).trans (T.unsignedValue_representative _)⟩)
    (fun j => isRVSet_coordGraph (isRVSet_all hgraph) (isRVSet_box (J := J) (P := P) a₂ b₂)
      (fun x hx => hBD (hB₂Z x hx).1) j)
  exact ⟨W', fun x hx => (hBsub (hB₂Z x (hW'B₂ hx)).1).1, hW'o, hW'ne, hW'c⟩

end Generic

/-! ### Local functions on boxes -/

section Locus

/-- The open box `(a, b)` of `RV^n`. -/
@[expose]
def openBox {n : ℕ} (a b : Fin n → RV0 O) : Set (Fin n → RV0 O) :=
  {x | ∀ i, a i < x i ∧ x i < b i}

/-- **`C` is a local function at `(u, v)` on boxes**: there is a box `B₀ ∋ v` such that for every
box `B ∋ v` inside `B₀` there is a box `A ∋ u` over each point of which `C` has exactly one point
in `B`. -/
@[expose]
def IsBoxLocalFunction {n m : ℕ} (C : Set ((Fin n → RV0 O) × (Fin m → RV0 O)))
    (u : Fin n → RV0 O) (v : Fin m → RV0 O) : Prop :=
  ∃ c₀ d₀ : Fin m → RV0 O, v ∈ openBox c₀ d₀ ∧ ∀ c d : Fin m → RV0 O, v ∈ openBox c d →
    (∀ j, c₀ j ≤ c j ∧ d j ≤ d₀ j) → ∃ a b : Fin n → RV0 O, u ∈ openBox a b ∧
      ∀ u' ∈ openBox a b, ∃! v', v' ∈ openBox c d ∧ (u', v') ∈ C

/-- The points over which `C` is a local function on boxes at each of its points. -/
@[expose]
def boxLocus {n m : ℕ} (C : Set ((Fin n → RV0 O) × (Fin m → RV0 O))) : Set (Fin n → RV0 O) :=
  {u | ∀ v, (u, v) ∈ C → IsBoxLocalFunction C u v}

theorem openBox_subset {m : ℕ} {c₀ d₀ c d : Fin m → RV0 O} (h : ∀ j, c₀ j ≤ c j ∧ d j ≤ d₀ j) :
    openBox c d ⊆ openBox c₀ d₀ := fun _ hy j =>
  ⟨lt_of_le_of_lt (h j).1 (hy j).1, lt_of_lt_of_le (hy j).2 (h j).2⟩

/-- Every neighbourhood of a point contains a box around it inside a given box around it, with
bounds between those of the given box. -/
theorem exists_openBox_le {m : ℕ} {v : Fin m → RV0 O} {N : Set (Fin m → RV0 O)} (hN : N ∈ 𝓝 v)
    {c₀ d₀ : Fin m → RV0 O} (hv : v ∈ openBox c₀ d₀) :
    ∃ c d, v ∈ openBox c d ∧ openBox c d ⊆ N ∧ ∀ j, c₀ j ≤ c j ∧ d j ≤ d₀ j := by
  obtain ⟨c, d, hcd, hsub⟩ := (mem_interior_iff_box N v).mp (mem_interior_iff_mem_nhds.mpr hN)
  refine ⟨fun j => max (c j) (c₀ j), fun j => min (d j) (d₀ j), fun j =>
    ⟨max_lt (hcd j).1 (hv j).1, lt_min (hcd j).2 (hv j).2⟩, fun y hy => hsub y fun j =>
    ⟨lt_of_le_of_lt (le_max_left _ _) (hy j).1, lt_of_lt_of_le (hy j).2 (min_le_left _ _)⟩,
    fun j => ⟨le_max_right _ _, min_le_right _ _⟩⟩

theorem isOpen_openBox {n : ℕ} (a b : Fin n → RV0 O) : IsOpen (openBox a b) := isOpen_box a b

/-- **On the interior of the box locus, `C` is the graph of a continuous local function.** -/
theorem exists_localFunction_of_mem_interior {n m : ℕ}
    {C : Set ((Fin n → RV0 O) × (Fin m → RV0 O))} {u : Fin n → RV0 O} {v : Fin m → RV0 O}
    (hu : u ∈ interior (boxLocus C)) (huv : (u, v) ∈ C) :
    ∃ (U₀ : Set (Fin n → RV0 O)) (V₀ : Set (Fin m → RV0 O)) (φ : (Fin n → RV0 O) → Fin m → RV0 O),
      IsOpen U₀ ∧ IsOpen V₀ ∧ u ∈ U₀ ∧ v ∈ V₀ ∧ MapsTo φ U₀ V₀ ∧ ContinuousOn φ U₀ ∧
        ∀ x ∈ U₀, ∀ y ∈ V₀, (x, y) ∈ C ↔ y = φ x := by
  classical
  obtain ⟨c₀, d₀, hv, hsmall⟩ := interior_subset hu v huv
  obtain ⟨a, b, hab, hfun⟩ := hsmall c₀ d₀ hv fun j => ⟨le_rfl, le_rfl⟩
  let φ : (Fin n → RV0 O) → Fin m → RV0 O := fun x =>
    if h : ∃ y, y ∈ openBox c₀ d₀ ∧ (x, y) ∈ C then h.choose else v
  have hφ (x) (hx : x ∈ openBox a b) : φ x ∈ openBox c₀ d₀ ∧ (x, φ x) ∈ C := by
    have h : ∃ y, y ∈ openBox c₀ d₀ ∧ (x, y) ∈ C := (hfun x hx).exists
    simp only [φ, h, dite_true]
    exact h.choose_spec
  have hφu (x) (hx : x ∈ openBox a b) (y) (hy : y ∈ openBox c₀ d₀) (hC : (x, y) ∈ C) : y = φ x :=
    (hfun x hx).unique ⟨hy, hC⟩ (hφ x hx)
  refine ⟨openBox a b ∩ interior (boxLocus C), openBox c₀ d₀, φ, (isOpen_openBox a b).inter
    isOpen_interior, isOpen_openBox c₀ d₀, ⟨hab, hu⟩, hv, fun x hx => (hφ x hx.1).1, ?_,
    fun x hx y hy => ⟨fun hC => hφu x hx.1 y hy hC, fun h => h ▸ (hφ x hx.1).2⟩⟩
  intro x hx
  refine ContinuousAt.continuousWithinAt ?_
  -- the point `(x, φ x)` is also a local function point
  obtain ⟨c₁, d₁, hv₁, hsmall₁⟩ := interior_subset hx.2 (φ x) (hφ x hx.1).2
  intro N hN
  obtain ⟨c, d, hvcd, hcdN, hle⟩ := exists_openBox_le (inter_mem hN
    ((isOpen_openBox c₀ d₀).mem_nhds (hφ x hx.1).1)) hv₁
  obtain ⟨a', b', hab', hfun'⟩ := hsmall₁ c d hvcd hle
  rw [Filter.mem_map]
  filter_upwards [(isOpen_openBox a' b').mem_nhds hab', (isOpen_openBox a b).mem_nhds hx.1]
    with y hy hy'
  obtain ⟨z, ⟨hzB, hzC⟩, -⟩ := hfun' y hy
  have hz := hφu y hy' z (hcdN hzB).2 hzC
  change φ y ∈ N
  rw [← hz]
  exact (hcdN hzB).1

/-- **`C` is a local bijection at `(u, v)`**: near `(u, v)` it is the graph of a homeomorphism
between open neighbourhoods `A` of `u` and `B` of `v`. -/
@[expose]
def IsLocalBijectionAt {n : ℕ} (C : Set ((Fin n → RV0 O) × (Fin n → RV0 O)))
    (u v : Fin n → RV0 O) : Prop :=
  ∃ (A B : Set (Fin n → RV0 O)) (φ ψ : (Fin n → RV0 O) → Fin n → RV0 O),
    IsOpen A ∧ IsOpen B ∧ u ∈ A ∧ v ∈ B ∧ MapsTo φ A B ∧ MapsTo ψ B A ∧ InvOn ψ φ A B ∧
      ContinuousOn φ A ∧ ContinuousOn ψ B ∧ ∀ x ∈ A, ∀ y ∈ B, (x, y) ∈ C ↔ y = φ x

/-- A local bijection is a local function. -/
theorem IsLocalBijectionAt.isLocalFunctionAt {n : ℕ} {C : Set ((Fin n → RV0 O) × (Fin n → RV0 O))}
    {u v : Fin n → RV0 O} (h : IsLocalBijectionAt C u v) : ∃ φ, IsLocalFunctionAt O C u v φ := by
  obtain ⟨A, B, φ, -, hA, hB, hu, hv, hφ, -, -, -, -, hC⟩ := h
  exact ⟨φ, A, B, hA, hB, hu, hv, hφ, hC⟩

/-- The transpose of a local bijection is a local function. -/
theorem IsLocalBijectionAt.isLocalFunctionAt_swap {n : ℕ}
    {C : Set ((Fin n → RV0 O) × (Fin n → RV0 O))} {u v : Fin n → RV0 O}
    (h : IsLocalBijectionAt C u v) : ∃ ψ, IsLocalFunctionAt O (Prod.swap ⁻¹' C) v u ψ := by
  obtain ⟨A, B, φ, ψ, hA, hB, hu, hv, hφ, hψ, hinv, -, -, hC⟩ := h
  refine ⟨ψ, B, A, hB, hA, hv, hu, hψ, fun y hy x hx => ?_⟩
  change (x, y) ∈ C ↔ x = ψ y
  rw [hC x hx y hy]
  constructor
  · rintro rfl
    exact (hinv.1 hx).symm
  · rintro rfl
    exact (hinv.2 hy).symm

/-- **A point of the box locus of `C` whose image is in the box locus of the transpose is a local
bijection point.** The two local functions are continuous, so they restrict to mutually inverse
maps between open sets. -/
theorem isLocalBijectionAt_of_mem_interior {n : ℕ}
    {C : Set ((Fin n → RV0 O) × (Fin n → RV0 O))} {u v : Fin n → RV0 O}
    (hu : u ∈ interior (boxLocus C)) (hv : v ∈ interior (boxLocus (Prod.swap ⁻¹' C)))
    (huv : (u, v) ∈ C) : IsLocalBijectionAt C u v := by
  obtain ⟨U₀, V₀, φ, hU₀, hV₀, hu₀, hv₀, hφ, hφc, hφC⟩ := exists_localFunction_of_mem_interior hu huv
  obtain ⟨V₁, U₁, ψ, hV₁, hU₁, hv₁, hu₁, hψ, hψc, hψC⟩ :=
    exists_localFunction_of_mem_interior (C := Prod.swap ⁻¹' C) hv huv
  have hφu : v = φ u := (hφC u hu₀ v hv₀).mp huv
  have hψv : u = ψ v := (hψC v hv₁ u hu₁).mp huv
  have k₁ (x) (hx : x ∈ U₀ ∩ U₁ ∩ φ ⁻¹' V₁) : ψ (φ x) = x :=
    ((hψC (φ x) hx.2 x hx.1.2).mp ((hφC x hx.1.1 (φ x) (hφ hx.1.1)).mpr rfl)).symm
  have k₂ (y) (hy : y ∈ V₀ ∩ V₁ ∩ ψ ⁻¹' (U₀ ∩ U₁)) : φ (ψ y) = y :=
    ((hφC (ψ y) hy.2.1 y hy.1.1).mp ((hψC y hy.1.2 (ψ y) (hψ hy.1.2)).mpr rfl)).symm
  refine ⟨U₀ ∩ U₁ ∩ φ ⁻¹' V₁, V₀ ∩ V₁ ∩ ψ ⁻¹' (U₀ ∩ U₁), φ, ψ,
    (hφc.mono inter_subset_left).isOpen_inter_preimage (hU₀.inter hU₁) hV₁,
    (hψc.mono inter_subset_right).isOpen_inter_preimage (hV₀.inter hV₁) (hU₀.inter hU₁),
    ⟨⟨hu₀, hu₁⟩, show φ u ∈ V₁ from hφu ▸ hv₁⟩,
    ⟨⟨hv₀, hv₁⟩, show ψ v ∈ U₀ ∩ U₁ from hψv ▸ ⟨hu₀, hu₁⟩⟩, fun x hx => ?_, fun y hy => ?_,
    ⟨k₁, k₂⟩, hφc.mono fun x hx => hx.1.1, hψc.mono fun y hy => hy.1.2,
    fun x hx y hy => hφC x hx.1.1 y hy.1.1⟩
  · refine ⟨⟨hφ hx.1.1, hx.2⟩, ?_⟩
    change ψ (φ x) ∈ U₀ ∩ U₁
    rw [k₁ x hx]
    exact hx.1
  · refine ⟨hy.2, ?_⟩
    change φ (ψ y) ∈ V₁
    rw [k₂ y hy]
    exact hy.1.2

end Locus

/-! ### Definability of the box locus -/

section LocusDefinable

variable {J : Language} [J.Structure K] [J.Structure (Residue O)] {E : Type*}
  {P : E → RV0 O → RV0 O} {S' : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}

local notation "M₀" => canonicalStructure (L := J) O hO.out P

theorem isRVSet_comp_two {X Y I : Type} {Q : (X → RV0 O) → (Y → RV0 O) → Prop}
    (h : isRVSet M₀ S' {w : X ⊕ Y → RV0 O | Q (w ∘ Sum.inl) (w ∘ Sum.inr)}) (p : X → I)
    (q : Y → I) : isRVSet M₀ S' {w : I → RV0 O | Q (w ∘ p) (w ∘ q)} :=
  isRVSet_precomp (Sum.elim p q) h

theorem isRVSet_exists_two {X Y : Type} [Finite Y] {Q : (X → RV0 O) → (Y → RV0 O) → Prop}
    (h : isRVSet M₀ S' {w : X ⊕ Y → RV0 O | Q (w ∘ Sum.inl) (w ∘ Sum.inr)}) :
    isRVSet M₀ S' {x : X → RV0 O | ∃ y, Q x y} :=
  isRVSet_project h

theorem isRVSet_forall_two {X Y : Type} [Finite Y] {Q : (X → RV0 O) → (Y → RV0 O) → Prop}
    (h : isRVSet M₀ S' {w : X ⊕ Y → RV0 O | Q (w ∘ Sum.inl) (w ∘ Sum.inr)}) :
    isRVSet M₀ S' {x : X → RV0 O | ∀ y, Q x y} :=
  isRVSet_forall h

theorem isRVSet_imp {I : Type} {A B : (I → RV0 O) → Prop} (hA : isRVSet M₀ S' {w | A w})
    (hB : isRVSet M₀ S' {w | B w}) : isRVSet M₀ S' {w | A w → B w} := by
  have h : isRVSet M₀ S' ({w | A w}ᶜ ∪ {w | B w}) :=
    SortedDefinableOver.union (isRVSet_compl hA) hB
  convert h using 1
  ext w
  simp only [mem_union, mem_compl_iff, mem_ofPred_eq]
  exact imp_iff_not_or

theorem isRVSet_openBox_comp {I : Type} {n : ℕ} (x a b : Fin n → I) :
    isRVSet M₀ S' {w : I → RV0 O | w ∘ x ∈ openBox (w ∘ a) (w ∘ b)} := by
  have h := isRVSet_iInter fun i : Fin n =>
    isRVSet_inter (isRVSet_lt (S := S') (a i) (x i)) (isRVSet_lt (S := S') (x i) (b i))
  convert h using 1
  ext w
  simp only [openBox, Function.comp_apply, mem_ofPred_eq, mem_iInter, mem_inter_iff]

theorem isRVSet_le_comp {I : Type} {m : ℕ} (p q : Fin m → I) :
    isRVSet M₀ S' {w : I → RV0 O | ∀ j, w (p j) ≤ w (q j)} := by
  have h := isRVSet_iInter fun j : Fin m => isRVSet_compl (isRVSet_lt (S := S') (q j) (p j))
  convert h using 1
  ext w
  simp only [mem_ofPred_eq, mem_iInter, mem_compl_iff]
  exact forall_congr' fun j => not_lt.symm

theorem isRVSet_eq_comp {I : Type} {m : ℕ} (p q : Fin m → I) :
    isRVSet M₀ S' {w : I → RV0 O | w ∘ p = w ∘ q} := by
  have h := isRVSet_iInter fun j : Fin m => isRVSet_eq (S := S') (p j) (q j)
  convert h using 1
  ext w
  simp only [mem_ofPred_eq, mem_iInter, funext_iff, Function.comp_apply]

theorem isRVSet_corr_comp {I : Type} {n m : ℕ} {C : Set ((Fin n → RV0 O) × (Fin m → RV0 O))}
    (hC : isRVSet M₀ S' {w : Fin n ⊕ Fin m → RV0 O | (w ∘ Sum.inl, w ∘ Sum.inr) ∈ C})
    (p : Fin n → I) (q : Fin m → I) : isRVSet M₀ S' {w : I → RV0 O | (w ∘ p, w ∘ q) ∈ C} :=
  isRVSet_comp_two (Q := fun x y => (x, y) ∈ C) hC p q

/-- **The box locus of a definable correspondence is definable.** -/
theorem isRVSet_boxLocus {n m : ℕ} {C : Set ((Fin n → RV0 O) × (Fin m → RV0 O))}
    (hC : isRVSet M₀ S' {w : Fin n ⊕ Fin m → RV0 O | (w ∘ Sum.inl, w ∘ Sum.inr) ∈ C}) :
    isRVSet M₀ S' (boxLocus C) := by
  -- `Inner u' cd`: over `u'` there is exactly one point of `C` in the box `cd`
  let Inner : (Fin n → RV0 O) → (Fin m ⊕ Fin m → RV0 O) → Prop := fun u' cd =>
    ∃! v', v' ∈ openBox (cd ∘ Sum.inl) (cd ∘ Sum.inr) ∧ (u', v') ∈ C
  have hE := isRVSet_exists_two (S' := S')
    (Q := fun (x : Fin n ⊕ (Fin m ⊕ Fin m) → RV0 O) (v' : Fin m → RV0 O) =>
      v' ∈ openBox (x ∘ Sum.inr ∘ Sum.inl) (x ∘ Sum.inr ∘ Sum.inr) ∧ (x ∘ Sum.inl, v') ∈ C)
    (isRVSet_inter (isRVSet_openBox_comp Sum.inr (Sum.inl ∘ Sum.inr ∘ Sum.inl)
      (Sum.inl ∘ Sum.inr ∘ Sum.inr)) (isRVSet_corr_comp hC (Sum.inl ∘ Sum.inl) Sum.inr))
  have hU := isRVSet_forall_two (S' := S')
    (Q := fun (x : Fin n ⊕ (Fin m ⊕ Fin m) → RV0 O) (vv : Fin m ⊕ Fin m → RV0 O) =>
      (vv ∘ Sum.inl ∈ openBox (x ∘ Sum.inr ∘ Sum.inl) (x ∘ Sum.inr ∘ Sum.inr) ∧
        vv ∘ Sum.inr ∈ openBox (x ∘ Sum.inr ∘ Sum.inl) (x ∘ Sum.inr ∘ Sum.inr)) ∧
      ((x ∘ Sum.inl, vv ∘ Sum.inl) ∈ C ∧ (x ∘ Sum.inl, vv ∘ Sum.inr) ∈ C) →
        vv ∘ Sum.inl = vv ∘ Sum.inr)
    (isRVSet_imp (isRVSet_inter
      (isRVSet_inter (isRVSet_openBox_comp (Sum.inr ∘ Sum.inl) (Sum.inl ∘ Sum.inr ∘ Sum.inl)
        (Sum.inl ∘ Sum.inr ∘ Sum.inr)) (isRVSet_openBox_comp (Sum.inr ∘ Sum.inr)
        (Sum.inl ∘ Sum.inr ∘ Sum.inl) (Sum.inl ∘ Sum.inr ∘ Sum.inr)))
      (isRVSet_inter (isRVSet_corr_comp hC (Sum.inl ∘ Sum.inl) (Sum.inr ∘ Sum.inl))
        (isRVSet_corr_comp hC (Sum.inl ∘ Sum.inl) (Sum.inr ∘ Sum.inr))))
      (isRVSet_eq_comp (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inr)))
  have hInner : isRVSet M₀ S' {w : Fin n ⊕ (Fin m ⊕ Fin m) → RV0 O |
      Inner (w ∘ Sum.inl) (w ∘ Sum.inr)} := by
    convert isRVSet_inter hE hU using 1
    ext w
    simp only [Inner, mem_ofPred_eq, mem_inter_iff]
    constructor
    · rintro ⟨v', hv', huniq⟩
      refine ⟨⟨v', hv'⟩, fun vv ⟨⟨h1, h2⟩, h3, h4⟩ => ?_⟩
      exact (huniq _ ⟨h1, h3⟩).trans (huniq _ ⟨h2, h4⟩).symm
    · rintro ⟨⟨v', hv'⟩, huniq⟩
      refine ⟨v', hv', fun y hy => ?_⟩
      exact huniq (Sum.elim y v') ⟨⟨hy.1, hv'.1⟩, hy.2, hv'.2⟩
  -- `Apred u cd`: a box around `u` over each point of which `Inner` holds
  let Apred : (Fin n → RV0 O) → (Fin m ⊕ Fin m → RV0 O) → Prop := fun u cd =>
    ∃ ab : Fin n ⊕ Fin n → RV0 O, u ∈ openBox (ab ∘ Sum.inl) (ab ∘ Sum.inr) ∧
      ∀ u' ∈ openBox (ab ∘ Sum.inl) (ab ∘ Sum.inr), Inner u' cd
  have hAll := isRVSet_forall_two (S' := S')
    (Q := fun (x : (Fin n ⊕ (Fin m ⊕ Fin m)) ⊕ (Fin n ⊕ Fin n) → RV0 O) (u' : Fin n → RV0 O) =>
      u' ∈ openBox (x ∘ Sum.inr ∘ Sum.inl) (x ∘ Sum.inr ∘ Sum.inr) →
        Inner u' (x ∘ Sum.inl ∘ Sum.inr))
    (isRVSet_imp (isRVSet_openBox_comp Sum.inr (Sum.inl ∘ Sum.inr ∘ Sum.inl)
      (Sum.inl ∘ Sum.inr ∘ Sum.inr))
      (isRVSet_comp_two (Q := Inner) hInner Sum.inr (Sum.inl ∘ Sum.inl ∘ Sum.inr)))
  have hA : isRVSet M₀ S' {w : Fin n ⊕ (Fin m ⊕ Fin m) → RV0 O |
      Apred (w ∘ Sum.inl) (w ∘ Sum.inr)} :=
    isRVSet_exists_two (S' := S')
      (Q := fun (x : Fin n ⊕ (Fin m ⊕ Fin m) → RV0 O) (ab : Fin n ⊕ Fin n → RV0 O) =>
        x ∘ Sum.inl ∈ openBox (ab ∘ Sum.inl) (ab ∘ Sum.inr) ∧
          ∀ u' ∈ openBox (ab ∘ Sum.inl) (ab ∘ Sum.inr), Inner u' (x ∘ Sum.inr))
      (isRVSet_inter (isRVSet_openBox_comp (Sum.inl ∘ Sum.inl) (Sum.inr ∘ Sum.inl)
        (Sum.inr ∘ Sum.inr)) hAll)
  -- `Bpred u v`: a box around `v` all of whose smaller boxes have `Apred`
  let Bpred : (Fin n → RV0 O) → (Fin m → RV0 O) → Prop := fun u v =>
    ∃ e : Fin m ⊕ Fin m → RV0 O, v ∈ openBox (e ∘ Sum.inl) (e ∘ Sum.inr) ∧
      ∀ cd : Fin m ⊕ Fin m → RV0 O, (v ∈ openBox (cd ∘ Sum.inl) (cd ∘ Sum.inr) ∧
        (∀ j, e (Sum.inl j) ≤ cd (Sum.inl j)) ∧ ∀ j, cd (Sum.inr j) ≤ e (Sum.inr j)) →
        Apred u cd
  have hAllB := isRVSet_forall_two (S' := S')
    (Q := fun (z : (Fin n ⊕ Fin m) ⊕ (Fin m ⊕ Fin m) → RV0 O) (cd : Fin m ⊕ Fin m → RV0 O) =>
      (z ∘ Sum.inl ∘ Sum.inr ∈ openBox (cd ∘ Sum.inl) (cd ∘ Sum.inr) ∧
        (∀ j, z (Sum.inr (Sum.inl j)) ≤ cd (Sum.inl j)) ∧
          ∀ j, cd (Sum.inr j) ≤ z (Sum.inr (Sum.inr j))) →
        Apred (z ∘ Sum.inl ∘ Sum.inl) cd)
    (isRVSet_imp (isRVSet_inter (isRVSet_openBox_comp (Sum.inl ∘ Sum.inl ∘ Sum.inr)
      (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inr)) (isRVSet_inter
        (isRVSet_le_comp (fun j => Sum.inl (Sum.inr (Sum.inl j))) (fun j => Sum.inr (Sum.inl j)))
        (isRVSet_le_comp (fun j => Sum.inr (Sum.inr j)) (fun j => Sum.inl (Sum.inr (Sum.inr j))))))
      (isRVSet_comp_two (Q := Apred) hA (Sum.inl ∘ Sum.inl ∘ Sum.inl) Sum.inr))
  have hB : isRVSet M₀ S' {w : Fin n ⊕ Fin m → RV0 O | Bpred (w ∘ Sum.inl) (w ∘ Sum.inr)} :=
    isRVSet_exists_two (S' := S')
      (Q := fun (x : Fin n ⊕ Fin m → RV0 O) (e : Fin m ⊕ Fin m → RV0 O) =>
        x ∘ Sum.inr ∈ openBox (e ∘ Sum.inl) (e ∘ Sum.inr) ∧
          ∀ cd : Fin m ⊕ Fin m → RV0 O, (x ∘ Sum.inr ∈ openBox (cd ∘ Sum.inl) (cd ∘ Sum.inr) ∧
            (∀ j, e (Sum.inl j) ≤ cd (Sum.inl j)) ∧ ∀ j, cd (Sum.inr j) ≤ e (Sum.inr j)) →
            Apred (x ∘ Sum.inl) cd)
      (isRVSet_inter (isRVSet_openBox_comp (Sum.inl ∘ Sum.inr) (Sum.inr ∘ Sum.inl)
        (Sum.inr ∘ Sum.inr)) hAllB)
  have hL := isRVSet_forall_two (S' := S')
    (Q := fun (u : Fin n → RV0 O) (v : Fin m → RV0 O) => (u, v) ∈ C → Bpred u v)
    (isRVSet_imp hC hB)
  convert hL using 1
  ext u
  simp only [boxLocus, mem_ofPred_eq]
  refine forall_congr' fun v => imp_congr_right fun _ => ?_
  constructor
  · rintro ⟨c₀, d₀, hv, h⟩
    refine ⟨Sum.elim c₀ d₀, hv, fun cd ⟨hvcd, h1, h2⟩ => ?_⟩
    obtain ⟨a, b, hu, hab⟩ := h (cd ∘ Sum.inl) (cd ∘ Sum.inr) hvcd fun j => ⟨h1 j, h2 j⟩
    exact ⟨Sum.elim a b, hu, hab⟩
  · rintro ⟨e, hv, h⟩
    refine ⟨e ∘ Sum.inl, e ∘ Sum.inr, hv, fun c d hvcd hle => ?_⟩
    obtain ⟨ab, hu, hab⟩ := h (Sum.elim c d) ⟨hvcd, fun j => (hle j).1, fun j => (hle j).2⟩
    exact ⟨ab ∘ Sum.inl, ab ∘ Sum.inr, hu, hab⟩

end LocusDefinable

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
