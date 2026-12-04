module

public import TCVFSection3.SetObjects

/-!
# Restricting morphisms of `μΓRV` to definable subsets: the pieces

The ingredients of the restriction of an isomorphism `F : (U, f, ω) → (V, g, σ)` of `μΓRV[k]` to
a definable subset `A` of `U` (`MuGammaRVObject.isomorphic_restrict`, module `GenericContinuity`):
the finite union law of `RV`-dimension for two sets (`rvDimLT_union`); the part of `F†` over a
definable set (`isRVSet_rvCorrespondence_on`); on a definable set `Q` on which `f` is injective,
the domain `f(Q)` and the map `u ↦ g(F(x))`, `f(x) = u`, with definable graph (`corrPieceDom`,
`corrPieceMap`, `isRVSet_corrPiece_graph`); and the image `F(A)` (`homImage`).
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5 FirstOrder Set
open Filter Topology

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]

section Canonical

variable {L : Language} [L.Structure K] [L.Structure (Residue O)] {E : Type*}
  {P : E → RV0 O → RV0 O} {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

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

end Canonical

end IntegrationTCVF.Section3
