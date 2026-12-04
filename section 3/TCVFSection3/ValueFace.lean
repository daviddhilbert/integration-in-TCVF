module

public import TCVFSection3.LambdaDoublyBounded
public import TCVFSection3.FaceRetraction
public import TCVFSection3.ExchangeGamma

/-!
# Remark 3.27, the value side · `K₊ μΓ^db[*] → K₊ μΓ[*]` is injective

Being doubly bounded is invariant under the isomorphisms of `μΓ`: an isomorphism is a bijection
whose graph is definable on each pair of pieces, and each coordinate of its values is then a
definable function of the doubly bounded coordinates of its arguments, hence doubly bounded by the
paper's lemma that the definable images of doubly bounded sets are doubly bounded, in the sort `Γ`
(`signed_bounded_of_graph`; `ValueFormedSet.isDB_of_equiv`). A cut of an object is doubly bounded
exactly when both parts are, and a product exactly when both factors are or one is empty
(`ValueFormedSet.prod_isDB_iff`). So the doubly bounded objects form a face of `μΓ`
(`muGamma_faceData`) and the inclusion `K₊ μΓ^db[*] → K₊ μΓ[*]` is injective
(`muGammaDB_inclusion_injective`).
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
open GeneralizedEuler.Section5 GeneralizedEuler.Section4.ValueObject FirstOrder Set
open GeneralizedEuler.Section4.Polyhedral

variable {K F : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}

/-! ### Doubly bounded tagged families -/

section Families

/-- A tagged family is doubly bounded: the coordinates of its points have `|·| ≤ γ` for some `γ`. -/
@[expose]
def ValueFormedSet.IsDB {k : ℕ} (U : ValueFormedSet (O := O) k) : Prop :=
  ∃ γ : Additive O.ValueGroupˣ, ∀ (p : U.points) i, |Additive.ofMul (p.2.val i).2| ≤ γ

/-- The point of a product with the given components. -/
@[expose]
def ValueFormedSet.pairPoint {k l : ℕ} {U : ValueFormedSet (O := O) k}
    {V : ValueFormedSet (O := O) l} (p : U.points) (q : V.points) : (U.prod V).points :=
  ⟨finProdFinEquiv (p.1, q.1), ⟨Sum.elim p.2.val q.2.val ∘ finSumFinEquiv.symm, by
    refine ⟨?_, ?_⟩
    · rw [Equiv.symm_apply_apply]
      convert p.2.property using 1
      funext i
      simp
    · rw [Equiv.symm_apply_apply]
      convert q.2.property using 1
      funext i
      simp⟩⟩

/-- The first component of a point of a product. -/
@[expose]
def ValueFormedSet.fstPoint {k l : ℕ} {U : ValueFormedSet (O := O) k}
    {V : ValueFormedSet (O := O) l} (x : (U.prod V).points) : U.points :=
  ⟨(finProdFinEquiv.symm x.1).1, ⟨x.2.val ∘ finSumFinEquiv ∘ Sum.inl, x.2.property.1⟩⟩

/-- The second component of a point of a product. -/
@[expose]
def ValueFormedSet.sndPoint {k l : ℕ} {U : ValueFormedSet (O := O) k}
    {V : ValueFormedSet (O := O) l} (x : (U.prod V).points) : V.points :=
  ⟨(finProdFinEquiv.symm x.1).2, ⟨x.2.val ∘ finSumFinEquiv ∘ Sum.inr, x.2.property.2⟩⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem ValueFormedSet.isEmpty_prod_iff {k l : ℕ} (U : ValueFormedSet (O := O) k)
    (V : ValueFormedSet (O := O) l) :
    IsEmpty (U.prod V).points ↔ IsEmpty U.points ∨ IsEmpty V.points := by
  constructor
  · intro h
    by_contra hc
    simp only [not_or, not_isEmpty_iff] at hc
    obtain ⟨⟨p⟩, ⟨q⟩⟩ := hc
    exact h.false (pairPoint p q)
  · rintro (h | h)
    · exact ⟨fun x => h.false (fstPoint x)⟩
    · exact ⟨fun x => h.false (sndPoint x)⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **A product is doubly bounded exactly when both factors are or one of them is empty.** -/
theorem ValueFormedSet.prod_isDB_iff {k l : ℕ} (U : ValueFormedSet (O := O) k)
    (V : ValueFormedSet (O := O) l) :
    (U.prod V).IsDB ↔ (U.IsDB ∧ V.IsDB) ∨ IsEmpty U.points ∨ IsEmpty V.points := by
  constructor
  · rintro ⟨γ, hγ⟩
    by_cases hU : IsEmpty U.points
    · exact Or.inr (Or.inl hU)
    by_cases hV : IsEmpty V.points
    · exact Or.inr (Or.inr hV)
    obtain ⟨p₀⟩ := not_isEmpty_iff.mp hU
    obtain ⟨q₀⟩ := not_isEmpty_iff.mp hV
    refine Or.inl ⟨⟨γ, fun p i => ?_⟩, ⟨γ, fun q i => ?_⟩⟩
    · have := hγ (pairPoint p q₀) (finSumFinEquiv (Sum.inl i))
      simpa [pairPoint] using this
    · have := hγ (pairPoint p₀ q) (finSumFinEquiv (Sum.inr i))
      simpa [pairPoint] using this
  · rintro (⟨⟨γ, hγ⟩, ⟨δ, hδ⟩⟩ | h | h)
    · refine ⟨max γ δ, fun x m => ?_⟩
      obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective m
      rcases j with i | i
      · exact (hγ (fstPoint x) i).trans (le_max_left _ _)
      · exact (hδ (sndPoint x) i).trans (le_max_right _ _)
    · exact ⟨0, fun x => (h.false (fstPoint x)).elim⟩
    · exact ⟨0, fun x => (h.false (sndPoint x)).elim⟩

end Families

/-! ### Invariance under isomorphisms -/

section Invariance

variable [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Module F (Additive O.ValueGroupˣ)]
  [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] [Nontrivial O.ValueGroupˣ]
  {JG JS : Language} [JG.Structure O.ValueGroupˣ] [JS.Structure (SignedValueGroup O)]
  {Gm : Submodule F (Additive O.ValueGroupˣ)} {A : Set (SignedValueGroup O)}

attribute [local instance] lambdaRingAdditiveStructure lambdaHomSignedStructure

variable (interpret : SignedInterpretation (J := JG) (H := JS) (Gm : Set (Additive O.ValueGroupˣ)) A)
  (semi : ∀ {k} (D : Set (Fin k → Additive O.ValueGroupˣ)),
    (Gm : Set (Additive O.ValueGroupˣ)).Definable JG D → SemilinearOver Gm D)

/-- The graph of a map of tagged families on a pair of pieces. -/
@[expose]
def ValueFormedSet.pieceGraph {k : ℕ} {U V : ValueFormedSet (O := O) k} (e : U.points → V.points)
    (i : Fin U.tags) (j : Fin V.tags) : Set (Fin k ⊕ Fin k → SignedValueGroup O) :=
  {v | ∃ x : U.piece i, x.val = v ∘ Sum.inl ∧ ∃ y : V.piece j, y.val = v ∘ Sum.inr ∧
    e ⟨i, x⟩ = ⟨j, y⟩}

omit [LinearOrder K] [IsStrictOrderedRing K] [Nontrivial O.ValueGroupˣ] in
/-- The graphs of the inverse are those of the bijection with the two blocks exchanged. -/
theorem ValueFormedSet.definable_pieceGraph_symm {k : ℕ} {U V : ValueFormedSet (O := O) k}
    (e : U.points ≃ V.points) (hdef : ∀ i j, A.Definable JS (ValueFormedSet.pieceGraph e i j))
    (j : Fin V.tags) (i : Fin U.tags) :
    A.Definable JS (ValueFormedSet.pieceGraph e.symm j i) := by
  convert (hdef i j).preimage_comp Sum.swap using 1
  ext v
  constructor
  · rintro ⟨y, hy, x, hx, h⟩
    exact ⟨x, hx, y, hy, (e.symm_apply_eq.mp h).symm⟩
  · rintro ⟨x, hx, y, hy, h⟩
    exact ⟨y, hy, x, hx, e.symm_apply_eq.mpr h.symm⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
include interpret semi in
/-- **The image of a doubly bounded tagged family under a bijection with definable graphs is doubly
bounded**: each coordinate of the image is a definable function of the coordinates of the point. -/
theorem ValueFormedSet.isDB_of_equiv {k : ℕ} {U V : ValueFormedSet (O := O) k}
    (e : U.points ≃ V.points) (hdef : ∀ i j, A.Definable JS (ValueFormedSet.pieceGraph e i j))
    (hU : U.IsDB) : V.IsDB := by
  classical
  obtain ⟨γ, hγ⟩ := hU
  let g (m : Fin k) : Fin (k + 1) → Fin k ⊕ Fin k :=
    Fin.snoc (α := fun _ => Fin k ⊕ Fin k) Sum.inl (Sum.inr m)
  have hinit (w : Fin k ⊕ Fin k → SignedValueGroup O) (m : Fin k) :
      Fin.init (w ∘ g m) = w ∘ Sum.inl := by
    funext j
    simp [g, Fin.init, Fin.snoc_castSucc]
  have hlast (w : Fin k ⊕ Fin k → SignedValueGroup O) (m : Fin k) :
      (w ∘ g m) (Fin.last k) = w (Sum.inr m) := by
    simp [g, Fin.snoc_last]
  have hb (i : Fin U.tags) (j : Fin V.tags) (m : Fin k) : ∃ b : Additive O.ValueGroupˣ,
      ∀ (x : U.piece i) (y : V.piece j), e ⟨i, x⟩ = ⟨j, y⟩ → |Additive.ofMul (y.val m).2| ≤ b := by
    have hfun : ∀ v ∈ (fun w : Fin k ⊕ Fin k → SignedValueGroup O => w ∘ g m) ''
          ValueFormedSet.pieceGraph e i j, ∀ v' ∈ (fun w : Fin k ⊕ Fin k → SignedValueGroup O =>
          w ∘ g m) '' ValueFormedSet.pieceGraph e i j,
        Fin.init v = Fin.init v' → v (Fin.last k) = v' (Fin.last k) := by
      rintro v ⟨w, ⟨x, hx, y, hy, hxy⟩, rfl⟩ v' ⟨w', ⟨x', hx', y', hy', hxy'⟩, rfl⟩ hvv
      dsimp only at hvv ⊢
      rw [hinit, hinit] at hvv
      have hxx : x = x' := Subtype.ext (hx.trans (hvv.trans hx'.symm))
      subst hxx
      have hyy : y = y' := by
        have h := hxy.symm.trans hxy'
        rw [Sigma.mk.inj_iff] at h
        exact eq_of_heq h.2
      subst hyy
      rw [hlast, hlast]
      exact (congrFun hy m).symm.trans (congrFun hy' m)
    have hbd : ∀ v ∈ (fun w : Fin k ⊕ Fin k → SignedValueGroup O => w ∘ g m) ''
        ValueFormedSet.pieceGraph e i j, ∀ l, |Additive.ofMul (v (Fin.castSucc l)).2| ≤ γ := by
      rintro v ⟨w, ⟨x, hx, -⟩, rfl⟩ l
      dsimp only
      have := hγ ⟨i, x⟩ l
      rw [hx] at this
      have h' : (w ∘ g m) (Fin.castSucc l) = w (Sum.inl l) := by
        simp [g, Fin.snoc_castSucc]
      rwa [h']
    obtain ⟨b, hb⟩ := signed_bounded_of_graph (F := F) interpret semi
      ((hdef i j).image_comp (g m)) hfun hbd
    refine ⟨b, fun x y hxy => ?_⟩
    have hw : (Sum.elim x.val y.val) ∈ ValueFormedSet.pieceGraph e i j :=
      ⟨x, rfl, y, rfl, hxy⟩
    have := hb (Sum.elim x.val y.val ∘ g m) ⟨_, hw, rfl⟩
    rwa [hlast, Sum.elim_inr] at this
  choose b hb using hb
  refine ⟨∑ i, ∑ j, ∑ m, |b i j m|, fun q m => ?_⟩
  obtain ⟨⟨i, x⟩, hp⟩ : ∃ p, e p = q := e.surjective q
  obtain ⟨j, y⟩ := q
  calc |Additive.ofMul (y.val m).2| ≤ b i j m := hb i j m x y hp
    _ ≤ |b i j m| := le_abs_self _
    _ ≤ ∑ m', |b i j m'| := Finset.single_le_sum (f := fun m' => |b i j m'|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ m)
    _ ≤ ∑ j', ∑ m', |b i j' m'| := Finset.single_le_sum (f := fun j' => ∑ m', |b i j' m'|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    _ ≤ ∑ i', ∑ j', ∑ m', |b i' j' m'| := Finset.single_le_sum
        (f := fun i' => ∑ j', ∑ m', |b i' j' m'|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (Finset.mem_univ i)

omit [LinearOrder K] [IsStrictOrderedRing K] in
include interpret semi in
/-- **Being doubly bounded is invariant under the morphisms of `μΓ`.** -/
theorem ValueFormedSet.isDB_iff_of_hom {k : ℕ} {U V : ValueFormedSet (O := O) k}
    (φ : ValueFormedSet.Hom (J := JS) A F U V) : U.IsDB ↔ V.IsDB :=
  ⟨ValueFormedSet.isDB_of_equiv interpret semi φ.toEquiv φ.definable,
    ValueFormedSet.isDB_of_equiv interpret semi φ.toEquiv.symm
      (ValueFormedSet.definable_pieceGraph_symm φ.toEquiv φ.definable)⟩

omit [LinearOrder K] [IsStrictOrderedRing K] [IsStrictOrderedRing F]
  [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] [Nontrivial O.ValueGroupˣ] in
theorem MuValueObject.isDoublyBounded_iff {k : ℕ} (U : MuValueObject (J := JS) A k) :
    U.IsDoublyBounded ↔ U.data.IsDB :=
  ⟨fun ⟨γ, h⟩ => ⟨γ, fun p i => h p.1 p.2 i⟩, fun ⟨γ, h⟩ => ⟨γ, fun t x i => h ⟨t, x⟩ i⟩⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
include interpret semi in
theorem MuValueObject.isDoublyBounded_iff_of_isomorphic {k : ℕ}
    {U V : MuValueObject (J := JS) A k} (h : U.Isomorphic F V) :
    U.IsDoublyBounded ↔ V.IsDoublyBounded := by
  obtain ⟨φ⟩ := h
  rw [U.isDoublyBounded_iff, V.isDoublyBounded_iff]
  exact ValueFormedSet.isDB_iff_of_hom interpret semi φ

omit [LinearOrder K] [IsStrictOrderedRing K] [IsStrictOrderedRing F]
  [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] [Nontrivial O.ValueGroupˣ] in
theorem MuValueObject.isEmpty_iff_of_isomorphic {k : ℕ} {U V : MuValueObject (J := JS) A k}
    (h : U.Isomorphic F V) : IsEmpty U.data.points ↔ IsEmpty V.data.points := by
  obtain ⟨φ⟩ := h
  exact φ.toEquiv.isEmpty_congr

omit [LinearOrder K] [IsStrictOrderedRing K] [IsStrictOrderedRing F]
  [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] [Nontrivial O.ValueGroupˣ] in
/-- The points of an object are those of two complementary restrictions. -/
theorem MuValueObject.isEmpty_iff_restrict {k : ℕ} (U : MuValueObject (J := JS) A k)
    (B C : Fin U.tags → Set (Fin k → SignedValueGroup O)) (hB : ∀ t, A.Definable JS (B t))
    (hC : ∀ t, A.Definable JS (C t)) (hBU : ∀ t, B t ⊆ U.piece t) (hCU : ∀ t, C t ⊆ U.piece t)
    (hunion : ∀ t, B t ∪ C t = U.piece t) :
    IsEmpty U.data.points ↔
      IsEmpty (U.restrict B hB hBU).data.points ∧ IsEmpty (U.restrict C hC hCU).data.points := by
  constructor
  · intro h
    exact ⟨⟨fun p => h.false ⟨p.1, ⟨p.2.val, hBU p.1 p.2.property⟩⟩⟩,
      ⟨fun p => h.false ⟨p.1, ⟨p.2.val, hCU p.1 p.2.property⟩⟩⟩⟩
  · rintro ⟨hB', hC'⟩
    refine ⟨fun p => ?_⟩
    have hp : p.2.val ∈ B p.1 ∪ C p.1 := (hunion p.1).symm ▸ p.2.property
    rcases hp with hp | hp
    · exact hB'.false ⟨p.1, ⟨p.2.val, hp⟩⟩
    · exact hC'.false ⟨p.1, ⟨p.2.val, hp⟩⟩

variable (A F) in
omit [LinearOrder K] [IsStrictOrderedRing K] [IsStrictOrderedRing F]
  [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] [Nontrivial O.ValueGroupˣ] in
/-- Emptiness is compatible with the relations of `μΓ`. -/
theorem muGamma_emptyData : (muGamma (J := JS) A F).EmptyData where
  empty_iso h := MuValueObject.isEmpty_iff_of_isomorphic h
  unit_nonempty := by
    rintro U ⟨p, -, -⟩ h
    exact h.false p
  empty_cut := by
    rintro k U V W ⟨B, C, hB, hC, hBU, hCU, -, hunion, hV, hW⟩
    change IsEmpty U.data.points ↔ IsEmpty V.data.points ∧ IsEmpty W.data.points
    rw [← MuValueObject.isEmpty_iff_of_isomorphic hV, ← MuValueObject.isEmpty_iff_of_isomorphic hW]
    exact U.isEmpty_iff_restrict B C hB hC hBU hCU hunion
  empty_prod := by
    rintro k l U V W ⟨φ⟩
    change IsEmpty W.data.points ↔ IsEmpty U.data.points ∨ IsEmpty V.data.points
    rw [← φ.toEquiv.isEmpty_congr]
    exact ValueFormedSet.isEmpty_prod_iff U.data V.data

variable (A F) in
omit [LinearOrder K] [IsStrictOrderedRing K] in
include interpret semi in
/-- **The doubly bounded objects form a face of `μΓ`.** -/
theorem muGamma_faceData :
    (muGamma (J := JS) A F).FaceData fun U => MuValueObject.IsDoublyBounded U where
  iso_iff h := MuValueObject.isDoublyBounded_iff_of_isomorphic interpret semi h
  of_empty h := ⟨0, fun t x => (h.false ⟨t, x⟩).elim⟩
  of_unit _ := ⟨0, fun _ _ i => i.elim0⟩
  cut_iff := by
    rintro k U V W ⟨B, C, hB, hC, hBU, hCU, -, hunion, hV, hW⟩
    have hr (B : Fin U.tags → Set (Fin k → SignedValueGroup O)) (hB : ∀ t, A.Definable JS (B t))
        (hBU : ∀ t, B t ⊆ U.piece t) (hU : U.IsDoublyBounded) :
        (U.restrict B hB hBU).IsDoublyBounded :=
      let ⟨γ, h⟩ := hU
      ⟨γ, fun t x i => h t ⟨x.val, hBU t x.property⟩ i⟩
    have hV' := MuValueObject.isDoublyBounded_iff_of_isomorphic interpret semi hV
    have hW' := MuValueObject.isDoublyBounded_iff_of_isomorphic interpret semi hW
    constructor
    · intro hU
      exact ⟨hV'.mp (hr B hB hBU hU), hW'.mp (hr C hC hCU hU)⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨γ, hγ⟩ := hV'.mpr h1
      obtain ⟨δ, hδ⟩ := hW'.mpr h2
      refine ⟨max γ δ, fun t x i => ?_⟩
      have hx : x.val ∈ B t ∪ C t := (hunion t).symm ▸ x.property
      rcases hx with hx | hx
      · exact (hγ t ⟨x.val, hx⟩ i).trans (le_max_left _ _)
      · exact (hδ t ⟨x.val, hx⟩ i).trans (le_max_right _ _)
  prod_iff := by
    rintro k l U V W ⟨φ⟩
    change W.IsDoublyBounded ↔ (U.IsDoublyBounded ∧ V.IsDoublyBounded) ∨
      IsEmpty U.data.points ∨ IsEmpty V.data.points
    rw [W.isDoublyBounded_iff, U.isDoublyBounded_iff, V.isDoublyBounded_iff,
      ← ValueFormedSet.isDB_iff_of_hom interpret semi φ]
    exact ValueFormedSet.prod_isDB_iff U.data V.data
  toEmptyData := muGamma_emptyData (A := A) (F := F)

variable (hmul : A.Definable JS {v : Fin 3 → SignedValueGroup O | v 2 = v 0 * v 1})

omit [LinearOrder K] [IsStrictOrderedRing K]
  [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] [Nontrivial O.ValueGroupˣ] in
include hmul in
/-- The classes of `μΓ^db` are closed under products. -/
theorem muGammaDB_exists_mul {k l : ℕ}
    (U : ((muGamma (J := JS) A F).full fun U => MuValueObject.IsDoublyBounded U).Obj k)
    (V : ((muGamma (J := JS) A F).full fun U => MuValueObject.IsDoublyBounded U).Obj l) :
    ∃ W : ((muGamma (J := JS) A F).full fun U => MuValueObject.IsDoublyBounded U).Obj (k + l),
      ((muGamma (J := JS) A F).full fun U => MuValueObject.IsDoublyBounded U).cls U *
        ((muGamma (J := JS) A F).full fun U => MuValueObject.IsDoublyBounded U).cls V =
      ((muGamma (J := JS) A F).full fun U => MuValueObject.IsDoublyBounded U).cls W := by
  have hW : (U.1.prod hmul V.1).IsDoublyBounded :=
    (MuValueObject.isDoublyBounded_iff _).mpr ((ValueFormedSet.prod_isDB_iff U.1.data V.1.data).mpr
      (Or.inl ⟨(MuValueObject.isDoublyBounded_iff _).mp U.2,
        (MuValueObject.isDoublyBounded_iff _).mp V.2⟩))
  exact ⟨⟨U.1.prod hmul V.1, hW⟩, (GradedScissors.cls_eq_mul (C := (muGamma (J := JS) A F).full
    fun U => MuValueObject.IsDoublyBounded U) (U := U) (V := V) (W := ⟨U.1.prod hmul V.1, hW⟩)
    (MuValueObject.isomorphic_refl F (U.1.prod hmul V.1))).symm⟩

variable (A F) in
/-- The unit of `μΓ^db`: the point with the volume form `1`. -/
@[expose]
def muGammaDBOne : ((muGamma (J := JS) A F).full fun U => MuValueObject.IsDoublyBounded U).Obj 0 :=
  ⟨MuValueObject.point 1 (gdef_one hmul), ⟨0, fun _ _ i => i.elim0⟩⟩

omit [LinearOrder K] [IsStrictOrderedRing K] [IsStrictOrderedRing F]
  [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] [Nontrivial O.ValueGroupˣ] in
theorem muGammaDBOne_cls :
    ((muGamma (J := JS) A F).full fun U => MuValueObject.IsDoublyBounded U).cls
      (muGammaDBOne (A := A) (F := F) hmul) = 1 :=
  GradedScissors.cls_eq_one (C := (muGamma (J := JS) A F).full
    fun U => MuValueObject.IsDoublyBounded U)
    ⟨⟨(0 : Fin 1), ⟨Fin.elim0, mem_univ _⟩⟩, fun _ => Sigma.subtype_ext
      (Subsingleton.elim (α := Fin 1) _ _) (funext fun i => i.elim0), rfl⟩

omit [LinearOrder K] [IsStrictOrderedRing K]
  [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] [Nontrivial O.ValueGroupˣ] in
include hmul in
/-- `K₊ μΓ^db[*]` has no zero divisors and no nonzero elements with sum `0`. -/
theorem muGammaDB_faceHyp :
    FaceHyp ((muGamma (J := JS) A F).full fun U => MuValueObject.IsDoublyBounded U).Semiring :=
  GradedScissors.faceHyp (muGamma_emptyData (A := A) (F := F)) (muGammaDB_exists_mul hmul)
    (muGammaDBOne (A := A) (F := F) hmul) (muGammaDBOne_cls hmul)

variable (A F) in
omit [LinearOrder K] [IsStrictOrderedRing K] in
include interpret semi hmul in
/-- **Remark 3.27, the value side: the inclusion `K₊ μΓ^db[*] → K₊ μΓ[*]` is injective.** -/
theorem muGammaDB_inclusion_injective :
    Function.Injective (GradedScissors.fullInclusion (muGamma (J := JS) A F)
      fun U => MuValueObject.IsDoublyBounded U) :=
  GradedScissors.fullInclusion_injective (muGamma_faceData (A := A) (F := F) interpret semi)
    (muGammaDB_exists_mul hmul) (muGammaDBOne (A := A) (F := F) hmul) (muGammaDBOne_cls hmul)

end Invariance

end IntegrationTCVF.Section3
