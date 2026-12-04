module

public import TCVFSection3.SetObjects

/-!
# Restricting morphisms of `μΓRV` to definable subsets

An isomorphism `F : (U, f, ω) → (V, g, σ)` of `μΓRV[k]` restricts to an isomorphism from the
restriction of `U` to a definable subset `A` onto the restriction of `V` to `F(A)`
(`MuGammaRVObject.isomorphic_restrict`). The Jacobian at a point of `A` is the Jacobian of `F`: the
correspondence of the restriction is a local function there with the same local function. This
holds outside a definable set of `RV`-dimension less than `k`: `A` is cut into the first paper's
lexicographic tag pieces, on which `f` is injective; on such a piece `P` the map
`u ↦ g(F(x))`, `f(x) = u`, is continuous off a definable set of smaller dimension, and at a point
off that set and off the label boundary of `P` every point of `F†` near `(f(x), g(F(x)))` comes
from `P`.

The continuity is the literature hypothesis `RVGenericContinuity`: definable functions on sets in
`RV` are continuous off a definable set of smaller dimension. It holds because the theory of `RV`
is weakly o-minimal (Macpherson–Marker–Steinhorn, *Weakly o-minimal structures and real closed
fields*, Trans. Amer. Math. Soc. 352 (2000)), as the first paper's dimension laws
`OrdinaryRVProjectionLaws` do.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5 FirstOrder Set
open Filter Topology

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- A set in `X^n` has dimension at most `n`. -/
theorem projectionDimensionWithBot_le_arity {X : Type*} [TopologicalSpace X] {n : ℕ}
    (D : Set (Fin n → X)) : projectionDimensionWithBot D ≤ n := by
  rcases D.eq_empty_or_nonempty with rfl | hne
  · simp
  · rw [projectionDimensionWithBot, dimensionWithBot_of_nonempty hne]
    exact WithBot.coe_le_coe.mpr
      (projectionDimension_le_iff.mpr fun m _ hm => absurd hm (not_lt.mpr (Nat.lt_succ_iff.mp m.isLt)))

section Canonical

variable {L : Language} [L.Structure K] [L.Structure (Residue O)] {E : Type*}
  {P : E → RV0 O → RV0 O} {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

variable (S) in
/-- **Generic continuity of definable functions on `RV`** (Macpherson–Marker–Steinhorn, for
weakly o-minimal theories): a function on a definable set `X ⊆ RV^n` with values in `RV^m` whose
graph is definable is continuous on `X` at every point off a definable subset of `X` of smaller
dimension. -/
@[expose]
def RVGenericContinuity : Prop :=
  ∀ {n m : ℕ} (X : Set (Fin n → RV0 O)) (ψ : (Fin n → RV0 O) → Fin m → RV0 O),
    isRVSet M₀ S X →
    isRVSet M₀ S {w : Fin n ⊕ Fin m → RV0 O | w ∘ Sum.inl ∈ X ∧ w ∘ Sum.inr = ψ (w ∘ Sum.inl)} →
    ∃ Y ⊆ X, isRVSet M₀ S Y ∧ projectionDimensionWithBot Y < projectionDimensionWithBot X ∧
      ∀ u ∈ X \ Y, ContinuousWithinAt ψ X u

/-! ### Dimension bounds -/

theorem rvDimLT_union (laws : OrdinaryRVProjectionLaws M₀) {n k : ℕ}
    {X Y : Set (Fin n → RV0 O)} (hX : isRVSet M₀ S X) (hY : isRVSet M₀ S Y)
    (hXk : RVDimLT O X k) (hYk : RVDimLT O Y k) : RVDimLT O (X ∪ Y) k := by
  have h := rvDimLT_iUnion laws ![X, Y] (Fin.forall_fin_two.mpr ⟨hX, hY⟩)
    (Fin.forall_fin_two.mpr ⟨hXk, hYk⟩)
  have hU : (⋃ i, ![X, Y] i) = X ∪ Y := by ext; simp [Fin.exists_fin_two]
  rwa [hU] at h

/-! ### Definability -/

/-- The part `{(f(u), g(F(u))) : u ∈ Q}` of `F†` over a definable set `Q` is definable, for a map `F`
with a definable graph. -/
theorem isRVSet_rvCorrespondence_on {k : ℕ} (U V : RVObject M₀ S k) (F : U.carrier → V.carrier)
    (hF : SortedDefinableOver M₀ S.carrier
      (rvGraph (X := CanonicalSort O) fun x : U.carrier => (F x).val))
    {Q : Set (Fin U.arity → RV0 O)} (hQ : isRVSet M₀ S Q) :
    isRVSet M₀ S {w : Fin k ⊕ Fin k → RV0 O | ∃ x : U.carrier, x.val ∈ Q ∧
      (U.label x : Fin k → RV0 O) = w ∘ Sum.inl ∧ (V.label (F x) : Fin k → RV0 O) = w ∘ Sum.inr} := by
  have hE : isRVSet M₀ S {w : Fin U.arity ⊕ Fin V.arity → RV0 O | ∃ x : U.carrier,
      x.val = w ∘ Sum.inl ∧ (F x).val = w ∘ Sum.inr} := hF
  have hLU : isRVSet M₀ S {w : Fin U.arity ⊕ Fin k → RV0 O | ∃ x : U.carrier,
      x.val = w ∘ Sum.inl ∧ U.label x = w ∘ Sum.inr} := U.graph
  have hLV : isRVSet M₀ S {w : Fin V.arity ⊕ Fin k → RV0 O | ∃ y : V.carrier,
      y.val = w ∘ Sum.inl ∧ V.label y = w ∘ Sum.inr} := V.graph
  -- coordinates `(a, b)`, then `(x, y)` with `y = F(x)`, `a = f(x)`, `b = g(y)`
  let pE : Fin U.arity ⊕ Fin V.arity → (Fin k ⊕ Fin k) ⊕ (Fin U.arity ⊕ Fin V.arity) :=
    Sum.elim (fun i => Sum.inr (Sum.inl i)) (fun i => Sum.inr (Sum.inr i))
  let pU : Fin U.arity ⊕ Fin k → (Fin k ⊕ Fin k) ⊕ (Fin U.arity ⊕ Fin V.arity) :=
    Sum.elim (fun i => Sum.inr (Sum.inl i)) (fun i => Sum.inl (Sum.inl i))
  let pV : Fin V.arity ⊕ Fin k → (Fin k ⊕ Fin k) ⊕ (Fin U.arity ⊕ Fin V.arity) :=
    Sum.elim (fun i => Sum.inr (Sum.inr i)) (fun i => Sum.inl (Sum.inr i))
  let pQ : Fin U.arity → (Fin k ⊕ Fin k) ⊕ (Fin U.arity ⊕ Fin V.arity) :=
    fun i => Sum.inr (Sum.inl i)
  have h := isRVSet_project (M := M₀) (S := S)
    (isRVSet_inter (isRVSet_inter (isRVSet_inter (isRVSet_precomp (M := M₀) (S := S) pE hE)
      (isRVSet_precomp (M := M₀) (S := S) pU hLU)) (isRVSet_precomp (M := M₀) (S := S) pV hLV))
      (isRVSet_precomp (M := M₀) (S := S) pQ hQ))
  convert h using 1
  ext w
  constructor
  · rintro ⟨x, hxQ, ha, hb⟩
    exact ⟨Sum.elim x.val (F x).val, ⟨⟨⟨x, rfl, rfl⟩, ⟨x, rfl, ha⟩⟩, ⟨F x, rfl, hb⟩⟩, hxQ⟩
  · rintro ⟨xy, ⟨⟨⟨x, hx, hxy⟩, ⟨x', hx', hxa⟩⟩, ⟨y, hy, hyb⟩⟩, hQx⟩
    have hxx : x' = x := Subtype.ext (hx'.trans hx.symm)
    have hyy : y = F x := Subtype.ext (hy.trans hxy.symm)
    subst hxx hyy
    refine ⟨x', ?_, hxa, hyb⟩
    have : x'.val = xy ∘ Sum.inl := hx
    rw [this]
    exact hQx

/-- The labels of the points of `Q`. -/
@[expose]
def corrPieceDom {k : ℕ} (U : RVObject M₀ S k) (Q : Set (Fin U.arity → RV0 O)) :
    Set (Fin k → RV0 O) :=
  {u | ∃ x : U.carrier, x.val ∈ Q ∧ (U.label x : Fin k → RV0 O) = u}

/-- The map induced on labels by `F` on a subset `Q` of `U` on which `f` is injective:
`u ↦ g(F(x))` for `x ∈ Q` with `f(x) = u`, and `0` off the labels of `Q`. -/
@[expose]
def corrPieceMap {k : ℕ} (U V : RVObject M₀ S k) (F : U.carrier → V.carrier)
    (Q : Set (Fin U.arity → RV0 O)) (u : Fin k → RV0 O) : Fin k → RV0 O := by
  classical
  exact if h : ∃ x : U.carrier, x.val ∈ Q ∧ (U.label x : Fin k → RV0 O) = u then
    V.label (F h.choose) else 0

theorem corrPieceMap_spec {k : ℕ} (U V : RVObject M₀ S k) (F : U.carrier → V.carrier)
    {Q : Set (Fin U.arity → RV0 O)}
    (hinj : ∀ x y : U.carrier, x.val ∈ Q → y.val ∈ Q → U.label x = U.label y → x = y)
    (x : U.carrier) (hx : x.val ∈ Q) :
    corrPieceMap U V F Q (U.label x) = V.label (F x) := by
  classical
  have h : ∃ y : U.carrier, y.val ∈ Q ∧ (U.label y : Fin k → RV0 O) = U.label x := ⟨x, hx, rfl⟩
  rw [corrPieceMap, dite_eq_left h]
  rw [hinj _ _ h.choose_spec.1 hx h.choose_spec.2]

theorem isRVSet_corrPiece_graph {k : ℕ} (U V : RVObject M₀ S k) (F : U.carrier → V.carrier)
    (hF : SortedDefinableOver M₀ S.carrier
      (rvGraph (X := CanonicalSort O) fun x : U.carrier => (F x).val))
    {Q : Set (Fin U.arity → RV0 O)} (hQ : isRVSet M₀ S Q)
    (hinj : ∀ x y : U.carrier, x.val ∈ Q → y.val ∈ Q → U.label x = U.label y → x = y) :
    isRVSet M₀ S {w : Fin k ⊕ Fin k → RV0 O | w ∘ Sum.inl ∈ corrPieceDom U Q ∧
      w ∘ Sum.inr = corrPieceMap U V F Q (w ∘ Sum.inl)} := by
  convert isRVSet_rvCorrespondence_on U V F hF hQ using 1
  ext w
  constructor
  · rintro ⟨⟨x, hxQ, hl⟩, hr⟩
    refine ⟨x, hxQ, hl, ?_⟩
    rw [hr, ← hl, corrPieceMap_spec U V F hinj x hxQ]
  · rintro ⟨x, hxQ, hl, hr⟩
    refine ⟨⟨x, hxQ, hl⟩, ?_⟩
    rw [← hl, corrPieceMap_spec U V F hinj x hxQ, hr]

theorem isRVSet_corrPieceDom {k : ℕ} (U V : RVObject M₀ S k) (F : U.carrier → V.carrier)
    (hF : SortedDefinableOver M₀ S.carrier
      (rvGraph (X := CanonicalSort O) fun x : U.carrier => (F x).val))
    {Q : Set (Fin U.arity → RV0 O)} (hQ : isRVSet M₀ S Q) :
    isRVSet M₀ S (corrPieceDom U Q) := by
  convert isRVSet_project (M := M₀) (S := S) (isRVSet_rvCorrespondence_on U V F hF hQ) using 1
  ext u
  constructor
  · rintro ⟨x, hxQ, rfl⟩
    exact ⟨V.label (F x), x, hxQ, rfl, rfl⟩
  · rintro ⟨y, x, hxQ, hl, -⟩
    exact ⟨x, hxQ, hl⟩

variable {k : ℕ} {U V : MuGammaRVObject (canonicalStructure (L := L) O hO.out P) S k}

/-- The image `F(A)` of a definable subset. -/
@[expose]
def homImage (F : FormedSet.GammaHom M₀ S U.data V.data) (A : Set (Fin U.arity → RV0 O)) :
    Set (Fin V.arity → RV0 O) :=
  {y | ∃ x : U.carrier, x.val ∈ A ∧ (F.toEquiv x).val = y}

theorem homImage_subset (F : FormedSet.GammaHom M₀ S U.data V.data)
    (A : Set (Fin U.arity → RV0 O)) : homImage F A ⊆ V.carrier := by
  rintro _ ⟨x, -, rfl⟩
  exact (F.toEquiv x).property

theorem isRVSet_homImage (F : FormedSet.GammaHom M₀ S U.data V.data)
    {A : Set (Fin U.arity → RV0 O)} (hA : isRVSet M₀ S A) : isRVSet M₀ S (homImage F A) := by
  have hFg : isRVSet M₀ S {w : Fin U.arity ⊕ Fin V.arity → RV0 O | ∃ x : U.carrier,
      x.val = w ∘ Sum.inl ∧ (F.toEquiv x).val = w ∘ Sum.inr} := F.definable
  have hD := isRVSet_inter (isRVSet_precomp (M := M₀) (S := S)
      (Sum.swap : Fin U.arity ⊕ Fin V.arity → Fin V.arity ⊕ Fin U.arity) hFg)
    (isRVSet_precomp (M := M₀) (S := S) (Sum.inr : Fin U.arity → Fin V.arity ⊕ Fin U.arity) hA)
  have h := isRVSet_project (M := M₀) (S := S) hD
  convert h using 1
  ext y
  constructor
  · rintro ⟨x, hxA, rfl⟩
    exact ⟨x.val, ⟨x, rfl, rfl⟩, hxA⟩
  · rintro ⟨z, ⟨x, hx, hFx⟩, hzA⟩
    refine ⟨x, ?_, hFx⟩
    have : x.val = z := hx
    rw [this]
    exact hzA

/-! ### The restricted morphism -/

/-- **Restriction of isomorphisms.** An isomorphism `F` of `μΓRV[k]` from `U` onto `V`
restricts to an isomorphism from `U` restricted to a definable `A` onto `V` restricted to
`F(A)`. -/
theorem MuGammaRVObject.isomorphic_restrict (laws : OrdinaryRVProjectionLaws M₀)
    (sat : RVCountableSaturation S) (cont : RVGenericContinuity S)
    (F : FormedSet.GammaHom M₀ S U.data V.data) (A : Set (Fin U.arity → RV0 O))
    (hA : isRVSet M₀ S A) (hAU : A ⊆ U.carrier) :
    (U.restrict A hA hAU).Isomorphic
      (V.restrict (homImage F A) (isRVSet_homImage F hA) (homImage_subset F A)) := by
  classical
  -- the bijection `A ≃ F(A)`
  let Fe : U.carrier ≃ V.carrier := F.toEquiv
  have hFe : ∀ y : V.carrier, y.val ∈ homImage F A → (Fe.symm y).val ∈ A := by
    rintro y ⟨x, hxA, hx⟩
    have e : Fe.symm y = x := by
      rw [Equiv.symm_apply_eq]
      exact Subtype.ext hx.symm
    rw [e]
    exact hxA
  let G : A ≃ homImage F A :=
    { toFun := fun x => ⟨(Fe ⟨x.val, hAU x.property⟩).val, ⟨_, x.property, rfl⟩⟩
      invFun := fun y => ⟨(Fe.symm ⟨y.val, homImage_subset F A y.property⟩).val,
        hFe _ y.property⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun y => Subtype.ext (by simp) }
  have hG : SortedDefinableOver M₀ S.carrier
      (rvGraph (X := CanonicalSort O) fun x : A => (G x).val) := by
    have hFg : isRVSet M₀ S {w : Fin U.arity ⊕ Fin V.arity → RV0 O | ∃ x : U.carrier,
        x.val = w ∘ Sum.inl ∧ (Fe x).val = w ∘ Sum.inr} := F.definable
    have h := isRVSet_inter hFg (isRVSet_precomp (M := M₀) (S := S) Sum.inl hA)
    unfold isRVSet at h
    convert h using 1
    ext a
    change (∃ x : A, x.val = a .rv ∘ Sum.inl ∧ (G x).val = a .rv ∘ Sum.inr) ↔
      (∃ x : U.carrier, x.val = a .rv ∘ Sum.inl ∧ (Fe x).val = a .rv ∘ Sum.inr) ∧
        a .rv ∘ Sum.inl ∈ A
    constructor
    · rintro ⟨x, hx, hGx⟩
      exact ⟨⟨⟨x.val, hAU x.property⟩, hx, hGx⟩, hx ▸ x.property⟩
    · rintro ⟨⟨x, hx, hFx⟩, hA'⟩
      refine ⟨⟨a .rv ∘ Sum.inl, hA'⟩, rfl, ?_⟩
      have e : (⟨a .rv ∘ Sum.inl, hAU hA'⟩ : U.carrier) = x := Subtype.ext hx.symm
      change (Fe ⟨a .rv ∘ Sum.inl, hAU hA'⟩).val = _
      rw [e]
      exact hFx
  -- the lexicographic tag pieces of `A`, on which the label is injective
  obtain ⟨B0, hB0, hdim0, hgen⟩ := F.generic
  let _ := rvLinearOrder O hO.out
  let lt (x y : Fin U.arity → RV0 O) := toLex x < toLex y
  have hlt := canonical_lex_definable (J := L) O hO.out P S (n := U.arity)
  obtain ⟨N, -, cover⟩ :=
    U.toRVObject.tag_partition lt (fun D hD hanti hne => sat D hD hanti hne)
  let Q (i : Fin N) : Set (Fin U.arity → RV0 O) := U.toRVObject.tagPiece lt i.val ∩ A
  have hQ (i : Fin N) : isRVSet M₀ S (Q i) :=
    isRVSet_inter (U.toRVObject.tagPiece_definable lt hlt i.val) hA
  have hQU (i : Fin N) : Q i ⊆ U.carrier := fun _ hx => hAU hx.2
  have hinj (i : Fin N) : ∀ z z' : U.carrier, z.val ∈ Q i → z'.val ∈ Q i →
      U.label z = U.label z' → z = z' := by
    intro z z' hz hz' h
    have := U.toRVObject.tagPiece_injective lt (fun a b => lt_trans a b) (fun _ => lt_irrefl _)
      (fun a b ne => lt_or_gt_of_ne (fun he => ne (toLex.injective he))) i.val
      (a₁ := ⟨z.val, hz.1⟩) (a₂ := ⟨z'.val, hz'.1⟩) h
    have h2 : z.val = z'.val :=
      congrArg (fun a : U.toRVObject.tagPiece lt i.val => (a : Fin U.arity → RV0 O)) this
    exact Subtype.ext h2
  -- the map induced on labels is continuous off a small set
  have hcont (i : Fin N) := cont (corrPieceDom U.toRVObject (Q i))
    (corrPieceMap U.toRVObject V.toRVObject F.toEquiv (Q i))
    (isRVSet_corrPieceDom U.toRVObject V.toRVObject F.toEquiv F.definable (hQ i))
    (isRVSet_corrPiece_graph U.toRVObject V.toRVObject F.toEquiv F.definable (hQ i) (hinj i))
  choose Y hYsub hY hYdim hYcont using hcont
  have hYk (i : Fin N) : RVDimLT O (Y i) k :=
    lt_of_lt_of_le (hYdim i) (projectionDimensionWithBot_le_arity _)
  -- the exceptional set
  let Pre (i : Fin N) : Set (Fin U.arity → RV0 O) :=
    {x | ∃ h : x ∈ U.carrier, U.label ⟨x, h⟩ ∈ Y i}
  let LB (i : Fin N) : Set (Fin U.arity → RV0 O) :=
    labelBoundary (restrictRVObject U.toRVObject (Q i) (hQ i) (hQU i))
  have hPre (i : Fin N) : isRVSet M₀ S (Pre i) := isRVSet_label_preimage U.toRVObject (hY i)
  have hLB (i : Fin N) : isRVSet M₀ S (LB i) := isRVSet_labelBoundary _
  have hBad : isRVSet M₀ S (⋃ i, (Pre i ∪ LB i)) :=
    isRVSet_iUnion fun i => SortedDefinableOver.union (hPre i) (hLB i)
  have hBadk : RVDimLT O (⋃ i, (Pre i ∪ LB i)) k :=
    rvDimLT_iUnion laws _ (fun i => SortedDefinableOver.union (hPre i) (hLB i)) fun i =>
      rvDimLT_union laws (hPre i) (hLB i)
        (rvDimLT_label_preimage_small laws sat U.toRVObject (hY i) (hYk i))
        (rvDimLT_labelBoundary laws sat _)
  refine ⟨⟨G, hG, ⟨B0 ∪ ⋃ i, (Pre i ∪ LB i), SortedDefinableOver.union hB0 hBad,
    rvDimLT_union laws hB0 hBad hdim0 hBadk, fun x hx => ?_⟩,
    fun x => F.everywhere ⟨x.val, hAU x.property⟩⟩⟩
  have hx0 : x.val ∉ B0 := fun h => hx (Or.inl h)
  let x' : U.carrier := ⟨x.val, hAU x.property⟩
  obtain ⟨J, hJ, hform⟩ := hgen x' hx0
  refine ⟨J, ?_, hform⟩
  obtain ⟨φ, Dm, ⟨U0, V0, hU0, hV0, hu0, hv0, hmaps, hiff⟩, hpart, hdet⟩ := hJ
  obtain ⟨i, hi⟩ : ∃ i : Fin N, x.val ∈ U.toRVObject.tagPiece lt i.val := by
    have : x.val ∈ ⋃ i : Fin N, U.toRVObject.tagPiece lt i.val := cover ▸ x'.property
    exact mem_iUnion.mp this
  have hxQ : x.val ∈ Q i := ⟨hi, x.property⟩
  have hnotPre : U.label x' ∉ Y i :=
    fun h => hx (Or.inr (mem_iUnion.mpr ⟨i, Or.inl ⟨x'.property, h⟩⟩))
  have hnotLB : x.val ∉ LB i := fun h => hx (Or.inr (mem_iUnion.mpr ⟨i, Or.inr h⟩))
  have hrange : (range fun y : Q i => U.label ⟨y.val, hQU i y.property⟩) =
      corrPieceDom U.toRVObject (Q i) := by
    ext u
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨⟨y.val, hQU i y.property⟩, y.property, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z.val, hz⟩, rfl⟩
  have hint : U.label x' ∈ interior (corrPieceDom U.toRVObject (Q i)) := by
    have := label_mem_interior (restrictRVObject U.toRVObject (Q i) (hQ i) (hQU i))
      ⟨x.val, hxQ⟩ hnotLB
    rw [← hrange]
    exact this
  have hmemD : U.label x' ∈ corrPieceDom U.toRVObject (Q i) := ⟨x', hxQ, rfl⟩
  have hcat :
      ContinuousAt (corrPieceMap U.toRVObject V.toRVObject F.toEquiv (Q i)) (U.label x') :=
    (hYcont i (U.label x') ⟨hmemD, hnotPre⟩).continuousAt (mem_interior_iff_mem_nhds.mp hint)
  have hψx :
      corrPieceMap U.toRVObject V.toRVObject F.toEquiv (Q i) (U.label x') = V.label (F.toEquiv x') :=
    corrPieceMap_spec U.toRVObject V.toRVObject F.toEquiv (hinj i) x' hxQ
  have hpre : corrPieceMap U.toRVObject V.toRVObject F.toEquiv (Q i) ⁻¹' V0 ∩
      interior (corrPieceDom U.toRVObject (Q i)) ∈ 𝓝 (U.label x') :=
    Filter.inter_mem (hcat.preimage_mem_nhds (hV0.mem_nhds (hψx ▸ hv0)))
      (isOpen_interior.mem_nhds hint)
  obtain ⟨Nb, hNsub, hNopen, hxN⟩ := mem_nhds_iff.mp hpre
  refine ⟨φ, Dm, ⟨U0 ∩ Nb, V0, hU0.inter hNopen, hV0, ⟨hu0, hxN⟩, hv0,
    hmaps.mono_left inter_subset_left, fun u hu v hv => ?_⟩, hpart, hdet⟩
  constructor
  · rintro ⟨z, hz⟩
    exact (hiff u hu.1 v hv).mp ⟨⟨z.val, hAU z.property⟩, hz⟩
  · intro hvφ
    obtain ⟨hψV, hintN⟩ := hNsub hu.2
    obtain ⟨z, hzQ, hzu⟩ := interior_subset hintN
    have hψz := corrPieceMap_spec U.toRVObject V.toRVObject F.toEquiv (hinj i) z hzQ
    rw [hzu] at hψz
    have hC : (u, corrPieceMap U.toRVObject V.toRVObject F.toEquiv (Q i) u) ∈
        U.data.correspondence V.data F.toEquiv :=
      ⟨z, Prod.ext hzu hψz.symm⟩
    have h1 := (hiff u hu.1 _ hψV).mp hC
    exact ⟨⟨z.val, hzQ.2⟩, Prod.ext hzu (hψz.symm.trans (h1.trans hvφ.symm))⟩

end Canonical

end IntegrationTCVF.Section3
