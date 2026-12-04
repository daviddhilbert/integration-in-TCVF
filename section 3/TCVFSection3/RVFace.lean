module

public import TCVFSection3.DoublyBounded
public import TCVFSection3.ValueFace

/-!
# Remark 3.27, the `RV` side · `K₊ μΓRV^db[*] → K₊ μΓRV[*]` is injective

The paper's lemma that the definable images of doubly bounded sets are doubly bounded, for the
objects of `μΓRV`, in the form needed here: **a definable volume form on a doubly bounded object is
bounded** (`MuGammaRVObject.form_bounded`). For an object `(V, id, ω)` with the identity label
(`ofSet_form_bounded`), Lemma 3.17 for the graph of `ω` gives pieces `ρ : V' → V` with
`σ(vrv(z)) = ω(ρ(t)) · jcb_Γ ρ(t) · vrv(ε)` on a doubly bounded value set `I`
(`FiberedPiece.valueLabels_bounded`); `σ` is bounded on `I` (`MuValueObject.form_bounded`) and so are
the values of `t` and `ρ(t)` (`MonomialOn.values_bounded`), hence `ω`. A general object is cut into
pieces with injective labels (`exists_injective_pieces`), each isomorphic to the image of its label.

Applied to the volume form `vrv(g(F(x))_j)` on `U` (`MuGammaRVObject.withLabelForm`), for a bijection
`F : (U, f) → (V, g)` with a definable graph, it shows that **being doubly bounded is invariant
under isomorphisms** (`MuGammaRVObject.isDoublyBounded_of_equiv`). So the doubly bounded objects form
a face of `μΓRV` (`muGammaRV_faceData`) and the inclusion `K₊ μΓRV^db[*] → K₊ μΓRV[*]` is injective
(`muGammaRVdb_inclusion_injective`).
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
open GeneralizedEuler.Section5 GeneralizedEuler.Section4.ValueObject FirstOrder Set
open GeneralizedEuler.Section4.Polyhedral

set_option backward.isDefEq.respectTransparency false

variable {K F : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]

/-! ### Bounded volume forms -/

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- The value of `jcb_Γ` in `|Γ|`: `Σ |β_i| - Σ |α_i|`. -/
theorem ofMul_valueJacobian_snd {n : ℕ} (α β : Fin n → SignedValueGroup O) :
    Additive.ofMul (valueJacobian O α β).2 =
      ∑ i, Additive.ofMul (β i).2 - ∑ i, Additive.ofMul (α i).2 := by
  unfold valueJacobian
  rw [Prod.snd_mul, Prod.snd_inv, Prod.snd_prod, Prod.snd_prod, ofMul_mul, ofMul_inv, ofMul_prod,
    ofMul_prod]
  abel

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem abs_sub_sub_le {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (a b c d : Γ) : |a - (b - c) - d| ≤ |a| + (|b| + |c|) + |d| :=
  (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add le_rfl (abs_sub _ _))) le_rfl)

section Bounded

variable [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [Module F (Additive (PositiveRV O))] [Module F (Additive O.ValueGroupˣ)]
  [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] [Nontrivial O.ValueGroupˣ]
  {J JG JS JH : Language} [J.Structure K] [J.Structure (Residue O)] [JG.Structure O.ValueGroupˣ]
  [JS.Structure (SignedValueGroup O)] [JH.Structure (Residue O)] {P : F → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}
  {v : Additive (PositiveRV O) →ₗ[F] Additive O.ValueGroupˣ}
  (hv : ∀ x, v x = Additive.ofMul (positiveValueMap O x.toMul))
  {s : Additive O.ValueGroupˣ →ₗ[F] Additive (PositiveRV O)} (hs : v.comp s = LinearMap.id)
  (powers : ∀ e (x : Additive (PositiveRV O)), positiveRVToRV0 O (e • x).toMul =
    P e (positiveRVToRV0 O x.toMul))
  {G : Submodule F (Additive O.ValueGroupˣ)} {A : Set (SignedValueGroup O)}
  (reps : ∀ γ : G, positiveRVToRV0 O (s γ.val).toMul ∈ S.carrier .rv)

attribute [local instance] lambdaRingAdditiveStructure lambdaHomSignedStructure

variable (interpret : SignedInterpretation (J := JG) (H := JS) (G : Set (Additive O.ValueGroupˣ)) A)
  (semi : ∀ {k} (D : Set (Fin k → Additive O.ValueGroupˣ)),
    (G : Set (Additive O.ValueGroupˣ)).Definable JG D → SemilinearOver G D)
  (laws : OrdinaryRVProjectionLaws (canonicalStructure (L := J) O hO.out P))
  (sat : RVCountableSaturation S)
  (B : Set (Residue O)) (g : F → PositiveField K →* PositiveField K)
  (agrees : ∀ e, AgreesWithFieldPower O (g e) (P e))
  (units : ∀ e (x : PositiveField K), O.valuation (x : K) = 1 → O.valuation (g e x : K) = 1)
  (clamp : ∀ e t, ¬ IsPositiveRV O t → P e t = 0)
  (primitives : RVCoordinateDefinability (L := J) (JG := JG) (JH := JH) hO.out
    (G : Set (Additive O.ValueGroupˣ)) B (fun e γ => (e • Additive.ofMul γ).toMul) P)
  (base : ∀ t : S.carrier .rv,
    ((linearValueSection v hv s hs).encode t.val).1 ∈ (G : Set (Additive O.ValueGroupˣ)) ∧
    ((linearValueSection v hv s hs).encode t.val).2 ∈ B)
  (qe : ∀ {n} (φ : SortedFormula J F (FullRVVariables S (Fin n))),
    ∃ q : SortedFormula J F (FullRVVariables S (Fin n)), q.IsQF ∧
      ∀ x, q.realize (canonicalStructure (L := J) O hO.out P) x ↔
        φ.realize (canonicalStructure (L := J) O hO.out P) x)
  (gsat : ∀ m (Δ : Set (JG[[(G : Set (Additive O.ValueGroupˣ))]].Formula (Fin m))),
    (∀ t : Finset (JG[[(G : Set (Additive O.ValueGroupˣ))]].Formula (Fin m)), (↑t : Set _) ⊆ Δ →
      ∃ x : Fin m → Additive O.ValueGroupˣ, ∀ φ ∈ t, φ.Realize x) →
    ∃ x : Fin m → Additive O.ValueGroupˣ, ∀ φ ∈ Δ, φ.Realize x)
  (pull : ∀ {r} {D : Set (Fin r → Additive O.ValueGroupˣ)},
    (G : Set (Additive O.ValueGroupˣ)).Definable JG D →
      isRVSet (canonicalStructure (L := J) O hO.out P) S (positiveSharp O v D))
  (neg : rv O (-1) ∈ S.carrier .rv)

local notation "M₀" => canonicalStructure (L := J) O hO.out P
local notation "lab" => signedLabel O hO.out

include hv hs powers interpret semi B g agrees units clamp primitives base reps qe gsat pull neg in
/-- **A definable volume form on a doubly bounded set with the identity label is bounded.** -/
theorem ofSet_form_bounded {n : ℕ} (V : Set (Fin n → RV0 O)) (hnz : ∀ x ∈ V, ∀ i, x i ≠ 0)
    (ω : (Fin n → RV0 O) → SignedValueGroup O)
    (hω : isRVSet M₀ S {w : Fin n ⊕ Fin 1 → RV0 O |
      w ∘ Sum.inl ∈ V ∧ signedValue O hO.out (w (.inr 0)) = ω (w ∘ Sum.inl)})
    {γ : Additive O.ValueGroupˣ} (hb : ∀ y ∈ V, ∀ i, |labelValue O (y i)| ≤ γ) :
    ∃ β : Additive O.ValueGroupˣ, ∀ y ∈ V, |Additive.ofMul (ω y).2| ≤ β := by
  classical
  have hA : isRVSet M₀ S (mixedValuePullback O hO.out (formGraph V ω)) := by
    rw [mixedValuePullback_formGraph]
    exact hω
  obtain ⟨N, p, hmono, -, hcover⟩ := lemma_3_17_monomial v hv s hs P S B g agrees units clamp
    powers primitives base reps qe gsat pull neg (formGraph V ω) hA (fun q hq => hnz q.1 hq.1)
  rw [formGraph_projection] at hcover
  have himg (i : Fin N) : (p i).map '' (p i).domain ⊆ V := fun y hy => by
    have h' : y ∈ ⋃ i, (p i).map '' (p i).domain := mem_iUnion.mpr ⟨i, hy⟩
    rw [hcover] at h'
    exact h'
  have reflect : ∀ {k} {D : Set (Fin k → SignedValueGroup O)}, isRVSet M₀ S (sharp M₀ lab D) →
      A.Definable JS D := fun hd =>
    definable_of_isRVSet_sharp hv hs powers interpret B g agrees units clamp primitives base qe hd
  have hpiece (i : Fin N) : ∃ β : Additive O.ValueGroupˣ, ∀ t ∈ (p i).domain,
      |Additive.ofMul (ω ((p i).map t)).2| ≤ β := by
    have hnzD : ∀ t ∈ (p i).domain, ∀ j, t j ≠ 0 := fun t ht j => ((hmono i).1 t ht j).ne_zero
    obtain ⟨ε, hεS, hε⟩ := exists_base_sign neg (one_ne_zero (α := Residue O))
    have hε0 : ε ≠ 0 :=
      (signedValue_eq_coe_iff.mp (hε.trans (signedValue_residueRV_of_ne_zero one_ne_zero))).1
    have htr := isRVSet_transportedForm (p i).map_definable hω hnz hnzD (himg i) hεS hε0
    have hI : A.Definable JS (p i).valueLabels := reflect ((p i).isRVSet_sharp_valueLabels hnzD)
    have hσ := reflect ((p i).isRVSet_sharp_valueFormGraph hv powers (hmono i) (himg i) ε htr)
    obtain ⟨βI, hβI⟩ := FiberedPiece.valueLabels_bounded hv powers (hmono i) (himg i) hb
    obtain ⟨bσ, hbσ⟩ := (MuValueObject.single (p i).valueLabels hI ((p i).valueForm ε) hσ).form_bounded
      (F := F) interpret semi ⟨βI, fun _ x j => hβI x.val x.property j⟩
    obtain ⟨βt, hβt⟩ := (hmono i).values_bounded hv powers
      (fun t ht j => hb _ (himg i ⟨t, ht, rfl⟩) j)
    refine ⟨bσ + (∑ _ : Fin n, γ + ∑ _ : Fin n, βt) + |Additive.ofMul (lab ε).2|,
      fun t ht => ?_⟩
    let δ : (p i).valueLabels := ⟨lab ∘ (p i).zpart t, t, ht, rfl⟩
    have hδ : (p i).valueForm ε δ = transportedForm (p i).map ω ε t :=
      (p i).valueForm_eq hv powers (hmono i) (himg i) ε δ ht rfl
    have hσb : |Additive.ofMul ((p i).valueForm ε δ).2| ≤ bσ := hbσ (⟨0, Nat.zero_lt_one⟩ : Fin 1) δ
    have key : Additive.ofMul (ω ((p i).map t)).2 = Additive.ofMul ((p i).valueForm ε δ).2 -
        (∑ j, labelValue O ((p i).map t j) - ∑ j, labelValue O (t j)) -
          Additive.ofMul (lab ε).2 := by
      rw [hδ]
      unfold transportedForm
      rw [Prod.snd_mul, Prod.snd_mul, ofMul_mul, ofMul_mul, ofMul_valueJacobian_snd]
      unfold labelValue
      abel
    have hρ : |∑ j, labelValue O ((p i).map t j)| ≤ ∑ _ : Fin n, γ :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun j _ => hb _ (himg i ⟨t, ht, rfl⟩) j)
    have ht' : |∑ j, labelValue O (t j)| ≤ ∑ _ : Fin n, βt :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hβt t ht j)
    rw [key]
    exact (abs_sub_sub_le _ _ _ _).trans (add_le_add (add_le_add hσb (add_le_add hρ ht')) le_rfl)
  choose β hβ using hpiece
  refine ⟨∑ i, |β i|, fun y hy => ?_⟩
  rw [← hcover] at hy
  obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.mp hy
  calc |Additive.ofMul (ω ((p i).map t)).2| ≤ β i := hβ i t ht
    _ ≤ |β i| := le_abs_self _
    _ ≤ ∑ i', |β i'| := Finset.single_le_sum (f := fun i' => |β i'|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ i)

omit [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] [Nontrivial O.ValueGroupˣ]
  [Module F (Additive (PositiveRV O))] [Module F (Additive O.ValueGroupˣ)] in
/-- The volume form `vrv(g(F(x))_j)` on `U`, for a bijection `F : U → V` with a definable graph, is
definable. -/
theorem isRVSet_labelForm {k : ℕ} (U V : MuGammaRVObject M₀ S k) (e : U.carrier ≃ V.carrier)
    (he : SortedDefinableOver M₀ S.carrier
      (rvGraph (X := CanonicalSort O) fun x : U.carrier => (e x).val)) (j : Fin k) :
    isRVSet M₀ S {w : Fin U.arity ⊕ Fin 1 → RV0 O | ∃ x : U.carrier, x.val = w ∘ Sum.inl ∧
      signedValue O hO.out (w (.inr 0)) = (lab (V.label (e x) j) : SignedValueGroup O)} := by
  have hE : isRVSet M₀ S {w : Fin U.arity ⊕ Fin V.arity → RV0 O | ∃ x : U.carrier,
      x.val = w ∘ Sum.inl ∧ (e x).val = w ∘ Sum.inr} := he
  have hL : isRVSet M₀ S {w : Fin V.arity ⊕ Fin k → RV0 O | ∃ y : V.carrier,
      y.val = w ∘ Sum.inl ∧ V.label y = w ∘ Sum.inr} := V.graph
  -- coordinates `(x, s)`, then `(y, l)` with `y = F(x)` and `l = g(y)`
  let pE : Fin U.arity ⊕ Fin V.arity → (Fin U.arity ⊕ Fin 1) ⊕ (Fin V.arity ⊕ Fin k) :=
    Sum.elim (fun i => Sum.inl (Sum.inl i)) (fun i => Sum.inr (Sum.inl i))
  let pL : Fin V.arity ⊕ Fin k → (Fin U.arity ⊕ Fin 1) ⊕ (Fin V.arity ⊕ Fin k) :=
    Sum.elim (fun i => Sum.inr (Sum.inl i)) (fun i => Sum.inr (Sum.inr i))
  have h := isRVSet_project (M := M₀) (S := S)
    (isRVSet_inter (isRVSet_inter (isRVSet_precomp (M := M₀) (S := S) pE hE)
      (isRVSet_precomp (M := M₀) (S := S) pL hL))
      (isRVSet_signedValue_eq (S := S) (I := (Fin U.arity ⊕ Fin 1) ⊕ (Fin V.arity ⊕ Fin k))
        (.inl (.inr 0)) (.inr (.inr j))))
  convert h using 1
  ext w
  constructor
  · rintro ⟨x, hx, hs⟩
    refine ⟨Sum.elim (e x).val (V.label (e x)), ⟨⟨x, hx, rfl⟩, ⟨e x, rfl, rfl⟩⟩, ?_⟩
    change signedValue O hO.out (w (.inr 0)) = signedValue O hO.out (V.label (e x) j)
    rw [hs, signedLabel_coe O hO.out (label_ne_zero V.toRVObject (e x) j)]
  · rintro ⟨yl, ⟨⟨x, hx, hxy⟩, ⟨y, hy, hyl⟩⟩, hs⟩
    have hyx : y = e x := Subtype.ext (hy.trans hxy.symm)
    subst hyx
    refine ⟨x, hx, ?_⟩
    change signedValue O hO.out (w (.inr 0)) = signedValue O hO.out (yl (.inr j)) at hs
    rw [hs, show yl (.inr j) = V.label (e x) j from (congrFun hyl j).symm,
      signedLabel_coe O hO.out (label_ne_zero V.toRVObject (e x) j)]

/-- `U` with the volume form `vrv(g(F(x))_j)`, for a bijection `F : (U, f) → (V, g)` with a
definable graph. -/
@[expose]
def MuGammaRVObject.withLabelForm {k : ℕ} (U V : MuGammaRVObject M₀ S k)
    (e : U.carrier ≃ V.carrier)
    (he : SortedDefinableOver M₀ S.carrier
      (rvGraph (X := CanonicalSort O) fun x : U.carrier => (e x).val)) (j : Fin k) :
    MuGammaRVObject M₀ S k where
  toRVObject := U.toRVObject
  form x := lab (V.label (e x) j)
  form_graph := isRVSet_labelForm U V e he j

include hv hs powers interpret semi laws sat B g agrees units clamp primitives base reps qe gsat
  pull neg in
/-- **A definable volume form on a doubly bounded object of `μΓRV` is bounded**: the object is cut
into pieces with injective labels, each isomorphic to the image of its label. -/
theorem MuGammaRVObject.form_bounded {k : ℕ} (W : MuGammaRVObject M₀ S k)
    (hW : W.IsDoublyBounded) :
    ∃ β : Additive O.ValueGroupˣ, ∀ x, |Additive.ofMul (W.form x).2| ≤ β := by
  classical
  obtain ⟨γ, hγ⟩ := hW
  obtain ⟨Nq, Q, hQ, hQW, hinj, hcov, -⟩ := exists_injective_pieces laws sat W
  have hpiece (i : Fin Nq) : ∃ β : Additive O.ValueGroupˣ, ∀ x : W.carrier, x.val ∈ Q i →
      |Additive.ofMul (W.form x).2| ≤ β := by
    obtain ⟨β, hβ⟩ := ofSet_form_bounded (hv := hv) (hs := hs) (powers := powers) (reps := reps)
      (interpret := interpret) (semi := semi) (B := B) (g := g) (agrees := agrees) (units := units)
      (clamp := clamp) (primitives := primitives) (base := base) (qe := qe) (gsat := gsat)
      (pull := pull) (neg := neg)
      (range fun x : (W.restrict (Q i) (hQ i) (hQW i)).carrier =>
        ((W.restrict (Q i) (hQ i) (hQW i)).label x : Fin k → RV0 O))
      (by rintro _ ⟨x, rfl⟩ j; exact label_ne_zero (W.restrict (Q i) (hQ i) (hQW i)).toRVObject x j)
      _ ((W.restrict (Q i) (hQ i) (hQW i)).isRVSet_imageForm (hinj i)) (γ := γ)
      (by rintro _ ⟨x, rfl⟩ j; exact hγ ⟨x.val, hQW i x.property⟩ j)
    refine ⟨β, fun x hx => ?_⟩
    have h := hβ _ ⟨⟨x.val, hx⟩, rfl⟩
    rwa [(W.restrict (Q i) (hQ i) (hQW i)).imageForm_label (hinj i)] at h
  choose β hβ using hpiece
  refine ⟨∑ i, |β i|, fun x => ?_⟩
  have hx : x.val ∈ ⋃ i, Q i := by
    rw [hcov]
    exact x.property
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  calc |Additive.ofMul (W.form x).2| ≤ β i := hβ i x hi
    _ ≤ |β i| := le_abs_self _
    _ ≤ ∑ i', |β i'| := Finset.single_le_sum (f := fun i' => |β i'|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ i)

include hv hs powers interpret semi laws sat B g agrees units clamp primitives base reps qe gsat
  pull neg in
/-- **The image of a doubly bounded object under a bijection with a definable graph is doubly
bounded**: the values `vrv(g(F(x))_j)` form a definable volume form on `U`. -/
theorem MuGammaRVObject.isDoublyBounded_of_equiv {k : ℕ} {U V : MuGammaRVObject M₀ S k}
    (e : U.carrier ≃ V.carrier)
    (he : SortedDefinableOver M₀ S.carrier
      (rvGraph (X := CanonicalSort O) fun x : U.carrier => (e x).val))
    (hU : U.IsDoublyBounded) : V.IsDoublyBounded := by
  classical
  have hb (j : Fin k) : ∃ β : Additive O.ValueGroupˣ, ∀ x : U.carrier,
      |labelValue O (V.label (e x) j)| ≤ β :=
    (U.withLabelForm V e he j).form_bounded hv hs powers reps interpret semi laws sat B g agrees
      units clamp primitives base qe gsat pull neg hU
  choose β hβ using hb
  refine ⟨∑ j, |β j|, fun y j => ?_⟩
  have h := hβ j (e.symm y)
  rw [Equiv.apply_symm_apply] at h
  calc |Additive.ofMul (lab (V.label y j)).2| ≤ β j := h
    _ ≤ |β j| := le_abs_self _
    _ ≤ ∑ j', |β j'| := Finset.single_le_sum (f := fun j' => |β j'|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ j)

/-! ### The face of doubly bounded objects -/

omit [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] [Nontrivial O.ValueGroupˣ]
  [Module F (Additive (PositiveRV O))] [Module F (Additive O.ValueGroupˣ)] in
/-- A point of a product with the given components. -/
theorem MuGammaRVObject.exists_prod_point {k l : ℕ} {U : MuGammaRVObject M₀ S k}
    {V : MuGammaRVObject M₀ S l} (x : U.carrier) (y : V.carrier) :
    ∃ w : (U.prod V).carrier, (⟨w.val ∘ finSumFinEquiv ∘ Sum.inl, w.property.1⟩ : U.carrier) = x ∧
      (⟨w.val ∘ finSumFinEquiv ∘ Sum.inr, w.property.2⟩ : V.carrier) = y := by
  have h1 : (Sum.elim x.val y.val ∘ finSumFinEquiv.symm) ∘ finSumFinEquiv ∘ Sum.inl = x.val := by
    funext i
    simp
  have h2 : (Sum.elim x.val y.val ∘ finSumFinEquiv.symm) ∘ finSumFinEquiv ∘ Sum.inr = y.val := by
    funext i
    simp
  refine ⟨⟨Sum.elim x.val y.val ∘ finSumFinEquiv.symm, ⟨?_, ?_⟩⟩, Subtype.ext h1, Subtype.ext h2⟩
  · rw [h1]
    exact x.property
  · rw [h2]
    exact y.property

omit [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] [Nontrivial O.ValueGroupˣ]
  [Module F (Additive (PositiveRV O))] [Module F (Additive O.ValueGroupˣ)] in
theorem MuGammaRVObject.prod_carrier_eq_empty_iff {k l : ℕ} (U : MuGammaRVObject M₀ S k)
    (V : MuGammaRVObject M₀ S l) :
    (U.prod V).carrier = ∅ ↔ U.carrier = ∅ ∨ V.carrier = ∅ := by
  simp only [← Set.isEmpty_coe_sort]
  constructor
  · intro h
    by_contra hc
    simp only [not_or, not_isEmpty_iff] at hc
    obtain ⟨⟨x⟩, ⟨y⟩⟩ := hc
    obtain ⟨w, -⟩ := MuGammaRVObject.exists_prod_point x y
    exact h.false w
  · rintro (h | h)
    · exact ⟨fun w => h.false ⟨_, w.property.1⟩⟩
    · exact ⟨fun w => h.false ⟨_, w.property.2⟩⟩

omit [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] [Nontrivial O.ValueGroupˣ]
  [Module F (Additive (PositiveRV O))] [Module F (Additive O.ValueGroupˣ)] in
/-- **A product is doubly bounded exactly when both factors are or one of them is empty.** -/
theorem MuGammaRVObject.prod_isDoublyBounded_iff {k l : ℕ} (U : MuGammaRVObject M₀ S k)
    (V : MuGammaRVObject M₀ S l) :
    (U.prod V).IsDoublyBounded ↔
      (U.IsDoublyBounded ∧ V.IsDoublyBounded) ∨ U.carrier = ∅ ∨ V.carrier = ∅ := by
  constructor
  · rintro ⟨γ, hγ⟩
    by_cases hU : U.carrier = ∅
    · exact Or.inr (Or.inl hU)
    by_cases hV : V.carrier = ∅
    · exact Or.inr (Or.inr hV)
    obtain ⟨x₀, hx₀⟩ := Set.nonempty_iff_ne_empty.mpr hU
    obtain ⟨y₀, hy₀⟩ := Set.nonempty_iff_ne_empty.mpr hV
    refine Or.inl ⟨⟨γ, fun x a => ?_⟩, ⟨γ, fun y a => ?_⟩⟩
    · obtain ⟨w, hw, -⟩ := MuGammaRVObject.exists_prod_point x ⟨y₀, hy₀⟩
      have h := hγ w (finSumFinEquiv (.inl a))
      rwa [prod_label_inl, hw] at h
    · obtain ⟨w, -, hw⟩ := MuGammaRVObject.exists_prod_point ⟨x₀, hx₀⟩ y
      have h := hγ w (finSumFinEquiv (.inr a))
      rwa [prod_label_inr, hw] at h
  · rintro (⟨hU, hV⟩ | h | h)
    · exact MuGammaRVObject.prod_isDoublyBounded hU hV
    · refine ⟨0, fun w => ?_⟩
      have := w.property.1
      rw [h] at this
      exact this.elim
    · refine ⟨0, fun w => ?_⟩
      have := w.property.2
      rw [h] at this
      exact this.elim

omit [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] [Nontrivial O.ValueGroupˣ]
  [Module F (Additive (PositiveRV O))] [Module F (Additive O.ValueGroupˣ)] in
theorem MuGammaRVObject.carrier_eq_empty_iff_of_isomorphic {k : ℕ}
    {U V : MuGammaRVObject M₀ S k} (h : U.Isomorphic V) : U.carrier = ∅ ↔ V.carrier = ∅ := by
  obtain ⟨φ⟩ := h
  rw [← Set.isEmpty_coe_sort, ← Set.isEmpty_coe_sort]
  exact φ.toEquiv.isEmpty_congr

include hv hs powers interpret semi laws sat B g agrees units clamp primitives base reps qe gsat
  pull neg in
/-- **Being doubly bounded is invariant under the isomorphisms of `μΓRV`.** -/
theorem MuGammaRVObject.isDoublyBounded_iff_of_isomorphic {k : ℕ}
    {U V : MuGammaRVObject M₀ S k} (h : U.Isomorphic V) :
    U.IsDoublyBounded ↔ V.IsDoublyBounded := by
  obtain ⟨φ⟩ := h
  exact ⟨MuGammaRVObject.isDoublyBounded_of_equiv hv hs powers reps interpret semi laws sat B g
      agrees units clamp primitives base qe gsat pull neg φ.toEquiv φ.definable,
    MuGammaRVObject.isDoublyBounded_of_equiv hv hs powers reps interpret semi laws sat B g
      agrees units clamp primitives base qe gsat pull neg φ.toEquiv.symm
      (definable_rvGraph_inverse φ.toEquiv φ.definable)⟩

omit [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] [Nontrivial O.ValueGroupˣ]
  [Module F (Additive (PositiveRV O))] [Module F (Additive O.ValueGroupˣ)] in
/-- Emptiness is compatible with the relations of `μΓRV`. -/
theorem muGammaRV_emptyData : (muGammaRV M₀ S).EmptyData where
  empty_iso h := MuGammaRVObject.carrier_eq_empty_iff_of_isomorphic h
  unit_nonempty := by
    rintro U ⟨x, hx, -⟩ h
    change U.carrier = ∅ at h
    rw [h] at hx
    exact Set.singleton_ne_empty x hx.symm
  empty_cut := by
    rintro k U V W ⟨A₁, B₁, hA, hB, hAU, hBU, -, hunion, hV, hW⟩
    change U.carrier = ∅ ↔ V.carrier = ∅ ∧ W.carrier = ∅
    rw [← MuGammaRVObject.carrier_eq_empty_iff_of_isomorphic hV,
      ← MuGammaRVObject.carrier_eq_empty_iff_of_isomorphic hW]
    change U.carrier = ∅ ↔ A₁ = ∅ ∧ B₁ = ∅
    rw [← hunion, Set.union_empty_iff]
  empty_prod := by
    rintro k l U V W ⟨φ⟩
    change W.carrier = ∅ ↔ U.carrier = ∅ ∨ V.carrier = ∅
    rw [← MuGammaRVObject.carrier_eq_empty_iff_of_isomorphic
      (show (U.prod V).Isomorphic W from ⟨φ⟩)]
    exact MuGammaRVObject.prod_carrier_eq_empty_iff U V

include hv hs powers interpret semi laws sat B g agrees units clamp primitives base reps qe gsat
  pull neg in
/-- **The doubly bounded objects form a face of `μΓRV`.** -/
theorem muGammaRV_faceData :
    (muGammaRV M₀ S).FaceData fun U => MuGammaRVObject.IsDoublyBounded U where
  iso_iff h := MuGammaRVObject.isDoublyBounded_iff_of_isomorphic hv hs powers reps interpret semi
    laws sat B g agrees units clamp primitives base qe gsat pull neg h
  of_empty := by
    intro k U h
    exact ⟨0, fun x _ =>
      (Set.eq_empty_iff_forall_notMem.mp (show U.carrier = ∅ from h) x.val x.property).elim⟩
  of_unit _ := MuGammaRVObject.isDoublyBounded_of_degree_zero _
  cut_iff := by
    rintro k U V W ⟨A₁, B₁, hA, hB, hAU, hBU, -, hunion, hV, hW⟩
    have hV' := MuGammaRVObject.isDoublyBounded_iff_of_isomorphic hv hs powers reps interpret semi
      laws sat B g agrees units clamp primitives base qe gsat pull neg hV
    have hW' := MuGammaRVObject.isDoublyBounded_iff_of_isomorphic hv hs powers reps interpret semi
      laws sat B g agrees units clamp primitives base qe gsat pull neg hW
    constructor
    · intro hU
      exact ⟨hV'.mp (MuGammaRVObject.restrict_isDoublyBounded hU A₁ hA hAU),
        hW'.mp (MuGammaRVObject.restrict_isDoublyBounded hU B₁ hB hBU)⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨γ, hγ⟩ := hV'.mpr h1
      obtain ⟨δ, hδ⟩ := hW'.mpr h2
      refine ⟨max γ δ, fun x j => ?_⟩
      have hx : x.val ∈ A₁ ∪ B₁ := by
        rw [hunion]
        exact x.property
      rcases hx with hx | hx
      · exact (hγ ⟨x.val, hx⟩ j).trans (le_max_left _ _)
      · exact (hδ ⟨x.val, hx⟩ j).trans (le_max_right _ _)
  prod_iff := by
    rintro k l U V W ⟨φ⟩
    change W.IsDoublyBounded ↔ (U.IsDoublyBounded ∧ V.IsDoublyBounded) ∨ U.carrier = ∅ ∨
      V.carrier = ∅
    rw [← MuGammaRVObject.isDoublyBounded_iff_of_isomorphic hv hs powers reps interpret semi laws
      sat B g agrees units clamp primitives base qe gsat pull neg
      (show (U.prod V).Isomorphic W from ⟨φ⟩)]
    exact MuGammaRVObject.prod_isDoublyBounded_iff U V
  toEmptyData := muGammaRV_emptyData

include hv hs powers interpret semi laws sat B g agrees units clamp primitives base reps qe gsat
  pull neg in
/-- **Remark 3.27, the `RV` side: the inclusion `K₊ μΓRV^db[*] → K₊ μΓRV[*]` is injective.** -/
theorem muGammaRVdb_inclusion_injective :
    Function.Injective (GradedScissors.fullInclusion (muGammaRV M₀ S)
      fun U => MuGammaRVObject.IsDoublyBounded U) :=
  GradedScissors.fullInclusion_injective (muGammaRV_faceData hv hs powers reps interpret semi laws
      sat B g agrees units clamp primitives base qe gsat pull neg)
    (fun U V => ⟨⟨U.1.prod V.1, MuGammaRVObject.prod_isDoublyBounded U.2 V.2⟩,
      (GradedScissors.cls_eq_mul (C := (muGammaRV M₀ S).full
        fun U => MuGammaRVObject.IsDoublyBounded U) (U := U) (V := V)
        (W := ⟨U.1.prod V.1, MuGammaRVObject.prod_isDoublyBounded U.2 V.2⟩)
        (MuGammaRVObject.isomorphic_refl laws sat (U.1.prod V.1))).symm⟩)
    ⟨onePoint, MuGammaRVObject.isDoublyBounded_of_degree_zero _⟩
    (GradedScissors.cls_eq_one (C := (muGammaRV M₀ S).full
      fun U => MuGammaRVObject.IsDoublyBounded U)
      (U := ⟨onePoint, MuGammaRVObject.isDoublyBounded_of_degree_zero _⟩) onePoint_isUnit)

end Bounded

end IntegrationTCVF.Section3
