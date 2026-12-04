module

public import TCVFSection3.TensorMap
public import TCVFSection3.MonomialPieces
import all Section2.RVSplitCoordinates
import all Section4.SignedShears
import all Section4.TaggedMatchGraph

/-!
# Proposition 3.19 · `μΓD` is surjective

An object `(U, f, ω)` of `μΓRV[n]` is cut by the first paper's lexicographic tags into pieces with
injective labels (`exists_injective_pieces`), and a piece with an injective label is isomorphic to
the image of its label with the identity label and the transported volume form
(`isomorphic_ofSet_imageForm`). For a set `V ⊆ RV^n` with the identity label and a volume form
`ω`, Lemma 3.17 applied to the graph of `ω` gives finitely many pieces; on each piece the
injection `ρ` is a monomial map (`lemma_3_17_monomial`) whose normalized Jacobian is the constant
matrix of its exponents, and `ω_f = ω Π vrv` depends only on the value coordinates. So the piece
is isomorphic to `U' × I^♯` with the volume form `σ ∘ vrv` on `I^♯`, where `σ(γ) = ω_f / Π γ`,
up to the constant sign of the Jacobian, which is put into `σ`. This is the class
`[(U', 1)] · [(I, σ)^♯] = μΓD([(U', 1)] ⊗ [(I, σ)])`.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
open GeneralizedEuler.Section5 GeneralizedEuler.Section4.Polyhedral ValueObject FirstOrder Set
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false

variable {K F : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]

/-! ### Pieces with injective labels -/

section Labels

variable {J : Language} [J.Structure K] [J.Structure (Residue O)] {E : Type*}
  {P : E → RV0 O → RV0 O} {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}
  (laws : OrdinaryRVProjectionLaws (canonicalStructure (L := J) O hO.out P))
  (sat : RVCountableSaturation S)

include laws sat in
/-- A definable cut of an object of `μΓRV[k]` cuts its class. -/
theorem cls_rv_cut {k : ℕ} (U : MuGammaRVObject (canonicalStructure (L := J) O hO.out P) S k)
    {A B : Set (Fin U.arity → RV0 O)}
    (hA : isRVSet (canonicalStructure (L := J) O hO.out P) S A)
    (hB : isRVSet (canonicalStructure (L := J) O hO.out P) S B) (hAU : A ⊆ U.carrier)
    (hBU : B ⊆ U.carrier) (hAB : Disjoint A B) (hcover : A ∪ B = U.carrier) :
    (muGammaRV (canonicalStructure (L := J) O hO.out P) S).cls U =
      (muGammaRV (canonicalStructure (L := J) O hO.out P) S).cls (U.restrict A hA hAU) +
        (muGammaRV (canonicalStructure (L := J) O hO.out P) S).cls (U.restrict B hB hBU) :=
  GradedScissors.cls_eq_add (C := muGammaRV (canonicalStructure (L := J) O hO.out P) S)
    ⟨A, B, hA, hB, hAU, hBU, hAB, hcover, MuGammaRVObject.isomorphic_refl laws sat _,
      MuGammaRVObject.isomorphic_refl laws sat _⟩

include laws sat in
/-- A definable finite partition of an object of `μΓRV[k]` cuts its class. -/
theorem cls_rv_partition {k : ℕ} : ∀ (n : ℕ)
    (U : MuGammaRVObject (canonicalStructure (L := J) O hO.out P) S k)
    (Q : Fin n → Set (Fin U.arity → RV0 O))
    (hQ : ∀ i, isRVSet (canonicalStructure (L := J) O hO.out P) S (Q i))
    (_ : Pairwise fun i j => Disjoint (Q i) (Q j)) (hcover : ⋃ i, Q i = U.carrier),
    (muGammaRV (canonicalStructure (L := J) O hO.out P) S).cls U =
      ∑ i, (muGammaRV (canonicalStructure (L := J) O hO.out P) S).cls
        (U.restrict (Q i) (hQ i) (hcover ▸ subset_iUnion Q i))
  | 0, U, Q, hQ, _, hcover => by
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    apply GradedScissors.cls_eq_zero (C := muGammaRV (canonicalStructure (L := J) O hO.out P) S)
    change U.carrier = ∅
    rw [← hcover]
    exact iUnion_of_empty Q
  | n + 1, U, Q, hQ, hdisj, hcover => by
    let B := ⋃ i : Fin n, Q i.succ
    have hB : isRVSet (canonicalStructure (L := J) O hO.out P) S B :=
      isRVSet_iUnion fun i => hQ i.succ
    have hsplit : Q 0 ∪ B = U.carrier := by
      rw [← hcover]
      ext x
      simp only [mem_union, mem_iUnion, B]
      constructor
      · rintro (h | ⟨i, h⟩)
        exacts [⟨0, h⟩, ⟨i.succ, h⟩]
      · rintro ⟨i, h⟩
        revert h
        refine Fin.cases (fun h => Or.inl h) (fun i h => Or.inr ⟨i, h⟩) i
    have hAU : Q 0 ⊆ U.carrier := by
      rw [← hcover]
      exact subset_iUnion Q 0
    have hBU : B ⊆ U.carrier := by
      rw [← hsplit]
      exact subset_union_right
    have hdisjB : Disjoint (Q 0) B := by
      rw [Set.disjoint_iUnion_right]
      intro i
      exact hdisj (Fin.succ_ne_zero i).symm
    rw [cls_rv_cut laws sat U (hQ 0) hB hAU hBU hdisjB hsplit, Fin.sum_univ_succ]
    congr 1
    exact cls_rv_partition n (U.restrict B hB hBU) (fun i => Q i.succ) (fun i => hQ i.succ)
      (fun i j hij => hdisj fun h => hij (Fin.succ_injective _ h)) rfl

include laws sat in
/-- **An object of `μΓRV[k]` is a sum of objects with injective labels**, the pieces of the first
paper's lexicographic tags, which cover its set. -/
theorem exists_injective_pieces {k : ℕ}
    (W : MuGammaRVObject (canonicalStructure (L := J) O hO.out P) S k) :
    ∃ (N : ℕ) (Q : Fin N → Set (Fin W.arity → RV0 O))
      (hQ : ∀ i, isRVSet (canonicalStructure (L := J) O hO.out P) S (Q i))
      (hQW : ∀ i, Q i ⊆ W.carrier),
      (∀ i, Function.Injective fun x : (W.restrict (Q i) (hQ i) (hQW i)).carrier =>
        ((W.restrict (Q i) (hQ i) (hQW i)).label x : Fin k → RV0 O)) ∧
      ⋃ i, Q i = W.carrier ∧
      (muGammaRV (canonicalStructure (L := J) O hO.out P) S).cls W =
        ∑ i, (muGammaRV (canonicalStructure (L := J) O hO.out P) S).cls
          (W.restrict (Q i) (hQ i) (hQW i)) := by
  let _ := rvLinearOrder O hO.out
  let lt (x y : Fin W.arity → RV0 O) := toLex x < toLex y
  have hlt := canonical_lex_definable (J := J) O hO.out P S (n := W.arity)
  obtain ⟨N, hdisjT, hcoverT⟩ := W.tag_partition lt (fun D hD hanti hne => sat D hD hanti hne)
  have hT (t : Fin N) : isRVSet (canonicalStructure (L := J) O hO.out P) S
      (W.tagPiece lt t.val) := W.tagPiece_definable lt hlt t.val
  have hTW (t : Fin N) : W.tagPiece lt t.val ⊆ W.carrier := by
    rw [← hcoverT]
    exact subset_iUnion (fun t : Fin N => W.tagPiece lt t.val) t
  refine ⟨N, fun t => W.tagPiece lt t.val, hT, hTW, fun t => ?_, hcoverT,
    cls_rv_partition laws sat N W _ hT hdisjT hcoverT⟩
  exact W.tagPiece_injective lt (fun a b => lt_trans a b) (fun _ => lt_irrefl _)
    (fun a b ne => lt_or_gt_of_ne (fun he => ne (toLex.injective he))) t.val

/-- The volume form transported to the image of the label. -/
@[expose]
def MuGammaRVObject.imageForm {k : ℕ}
    (W : MuGammaRVObject (canonicalStructure (L := J) O hO.out P) S k) (y : Fin k → RV0 O) :
    SignedValueGroup O := by
  classical
  exact if h : ∃ x : W.carrier, (W.label x : Fin k → RV0 O) = y then W.form h.choose else 1

theorem MuGammaRVObject.imageForm_label {k : ℕ}
    (W : MuGammaRVObject (canonicalStructure (L := J) O hO.out P) S k)
    (hinj : Function.Injective fun x : W.carrier => (W.label x : Fin k → RV0 O)) (x : W.carrier) :
    W.imageForm (W.label x) = W.form x := by
  classical
  have h : ∃ x' : W.carrier, (W.label x' : Fin k → RV0 O) = W.label x := ⟨x, rfl⟩
  unfold MuGammaRVObject.imageForm
  simp only [h, ↓reduceDIte]
  exact congrArg W.form (hinj h.choose_spec)

theorem MuGammaRVObject.isRVSet_imageForm {k : ℕ}
    (W : MuGammaRVObject (canonicalStructure (L := J) O hO.out P) S k)
    (hinj : Function.Injective fun x : W.carrier => (W.label x : Fin k → RV0 O)) :
    isRVSet (canonicalStructure (L := J) O hO.out P) S
      {w : Fin k ⊕ Fin 1 → RV0 O | w ∘ Sum.inl ∈ range (fun x : W.carrier =>
        (W.label x : Fin k → RV0 O)) ∧ signedValue O hO.out (w (.inr 0)) = W.imageForm (w ∘ Sum.inl)} := by
  have hL : isRVSet (canonicalStructure (L := J) O hO.out P) S
      {w : Fin W.arity ⊕ Fin k → RV0 O | ∃ x : W.carrier, x.val = w ∘ Sum.inl ∧
        W.label x = w ∘ Sum.inr} := W.graph
  have hF : isRVSet (canonicalStructure (L := J) O hO.out P) S
      {w : Fin W.arity ⊕ Fin 1 → RV0 O | ∃ x : W.carrier, x.val = w ∘ Sum.inl ∧
        signedValue O hO.out (w (.inr 0)) = W.form x} := W.form_graph
  -- coordinates `(y, s)` followed by the point `x`
  let pL : Fin W.arity ⊕ Fin k → (Fin k ⊕ Fin 1) ⊕ Fin W.arity :=
    Sum.elim Sum.inr (fun i => Sum.inl (Sum.inl i))
  let pF : Fin W.arity ⊕ Fin 1 → (Fin k ⊕ Fin 1) ⊕ Fin W.arity :=
    Sum.elim Sum.inr (fun i => Sum.inl (Sum.inr i))
  have h := isRVSet_project (M := canonicalStructure (L := J) O hO.out P) (S := S)
    (isRVSet_inter (isRVSet_precomp (M := canonicalStructure (L := J) O hO.out P) (S := S) pL hL)
      (isRVSet_precomp (M := canonicalStructure (L := J) O hO.out P) (S := S) pF hF))
  convert h using 1
  ext w
  constructor
  · rintro ⟨⟨x, hx⟩, hs⟩
    refine ⟨x.val, ⟨x, rfl, ?_⟩, ⟨x, rfl, ?_⟩⟩
    · funext i
      exact congrFun hx i
    · change signedValue O hO.out (w (.inr 0)) = _
      rw [hs, ← hx, W.imageForm_label hinj]
  · rintro ⟨y, ⟨x, hx, hxl⟩, ⟨x', hx', hxf⟩⟩
    have hxx : x' = x := Subtype.ext (hx'.trans hx.symm)
    subst hxx
    have hl : (W.label x' : Fin k → RV0 O) = w ∘ Sum.inl := by
      funext i
      exact congrFun hxl i
    refine ⟨⟨x', hl⟩, ?_⟩
    change signedValue O hO.out (w (.inr 0)) = _ at hxf
    rw [hxf, ← hl, W.imageForm_label hinj]

include laws sat in
/-- **An object with an injective label is isomorphic to the image of its label**, with the
identity label and the transported volume form. -/
theorem isomorphic_ofSet_imageForm {k : ℕ}
    (W : MuGammaRVObject (canonicalStructure (L := J) O hO.out P) S k)
    (hinj : Function.Injective fun x : W.carrier => (W.label x : Fin k → RV0 O)) :
    W.Isomorphic (MuGammaRVObject.ofSet (range fun x : W.carrier => (W.label x : Fin k → RV0 O))
      (definable_range_of_rvGraph W.label W.graph)
      (by rintro _ ⟨x, rfl⟩ i; exact label_ne_zero W.toRVObject x i)
      W.imageForm (W.isRVSet_imageForm hinj)) := by
  let Fe : W.carrier ≃ range (fun x : W.carrier => (W.label x : Fin k → RV0 O)) :=
    Equiv.ofInjective _ hinj
  refine MuGammaRVObject.isomorphic_of_graph laws sat _ _ Fe W.graph id (fun x => rfl)
    (fun _ => 1) (fun _ => 1) (fun x _ => ?_) (fun x _ => ?_) (fun x => ?_)
  · have h := hasNormalizedPartials_perm O (label_ne_zero W.toRVObject x) (1 : Equiv.Perm (Fin k))
    have hid : (fun y : Fin k → RV0 O => y ∘ ⇑(1 : Equiv.Perm (Fin k))) = id := rfl
    rw [hid, Matrix.permMatrix_one] at h
    exact h
  · rw [Matrix.det_one, residueRV_one, map_one, map_one]
    rfl
  · change W.form x = W.imageForm (W.label x) * valueJacobian O
      (fun i => signedLabel O hO.out (W.label x i))
      (fun i => signedLabel O hO.out (W.label x i)) * signElement O 1
    rw [valueJacobian_self, map_one, mul_one, mul_one, W.imageForm_label hinj]

end Labels

/-! ### Images of definable maps -/

section Images

variable {J : Language} [J.Structure K] [J.Structure (Residue O)] {E : Type*}
  {P : E → RV0 O → RV0 O} {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}

/-- The image of a definable set under a map with a definable graph is definable. -/
theorem isRVSet_image_of_graph {n k : ℕ} {D : Set (Fin n → RV0 O)}
    {ρ : (Fin n → RV0 O) → Fin k → RV0 O}
    (h : isRVSet (canonicalStructure (L := J) O hO.out P) S
      {w : Fin n ⊕ Fin k → RV0 O | w ∘ Sum.inl ∈ D ∧ w ∘ Sum.inr = ρ (w ∘ Sum.inl)}) :
    isRVSet (canonicalStructure (L := J) O hO.out P) S (ρ '' D) := by
  have h2 := isRVSet_project (M := canonicalStructure (L := J) O hO.out P) (S := S)
    (isRVSet_precomp (M := canonicalStructure (L := J) O hO.out P) (S := S)
      (Sum.swap : Fin n ⊕ Fin k → Fin k ⊕ Fin n) h)
  convert h2 using 1
  ext y
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ht, rfl⟩
  · rintro ⟨t, ht, hy⟩
    exact ⟨t, ht, hy.symm⟩

end Images

/-! ### Surjectivity -/

section Surjective

variable [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [Module F (Additive (PositiveRV O))] [Module F (Additive O.ValueGroupˣ)]
  [IsStrictOrderedModule F (Additive O.ValueGroupˣ)]
  [DenselyOrdered O.ValueGroupˣ] [Nontrivial O.ValueGroupˣ]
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

local instance surjAdditiveStructure : JG.Structure (Additive O.ValueGroupˣ) :=
  inferInstanceAs (JG.Structure O.ValueGroupˣ)

local instance surjSignedStructure : JS.Structure (SignTypeˣ × Additive O.ValueGroupˣ) :=
  inferInstanceAs (JS.Structure (SignedValueGroup O))

variable (interpret : SignedInterpretation (J := JG) (H := JS) (G : Set (Additive O.ValueGroupˣ)) A)
  (defSharp : ∀ {k} {D : Set (Fin k → SignedValueGroup O)}, A.Definable JS D →
    isRVSet (canonicalStructure (L := J) O hO.out P) S
      (sharp (canonicalStructure (L := J) O hO.out P) (signedLabel O hO.out) D))
  (witness : ∀ {n} (D : Set (Fin n → RV0 O)),
    isRVSet (canonicalStructure (L := J) O hO.out P) S D → D.Nonempty →
    ∃ x ∈ D, ∀ i, x i ∈ S.carrier .rv)
  (lang : ValueLanguage (J := JG) G)
  (semi : ∀ {k} (D : Set (Fin k → Additive O.ValueGroupˣ)),
    (G : Set (Additive O.ValueGroupˣ)).Definable JG D → SemilinearOver G D)
  (affine : HasSignedAffinePartitions (JG := JG) (JS := JS) G A)
  (laws : OrdinaryRVProjectionLaws (canonicalStructure (L := J) O hO.out P))
  (sat : RVCountableSaturation S)
  (pd : PowerDerivatives O P)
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
  (neg : rv O (-1) ∈ S.carrier .rv) (hres : ResidueFieldQE O J)
  (trace : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)),
    isRVSet (canonicalStructure (L := J) O hO.out P) S D →
      (residueRV O ⁻¹' S.carrier .rv).Definable J (residueTrace O D))
  (cells : HasCellDecomposition J (residueRV O ⁻¹' S.carrier .rv))
  (smooth : HasOMinimalGenericSmoothness J (Residue O))
  (T : RVValueSection O)
  (separate : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)),
    isRVSet (canonicalStructure (L := J) O hO.out P) S D →
    SeparatedSets (fun _ => True) (fun _ => True)
      {w : (I → O.ValueGroupˣ) × (I → Residue O) | (fun i => T.join (w.1 i) (w.2 i)) ∈ D})
  (hmul : A.Definable JS {v : Fin 3 → SignedValueGroup O | v 2 = v 0 * v 1})

include hv hs powers interpret primitives g agrees units clamp base qe in
omit [LinearOrder F] [IsStrictOrderedRing F] [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] [DenselyOrdered O.ValueGroupˣ] [Nontrivial O.ValueGroupˣ] in
/-- The first paper's reflection of definability: a set in `Γ^k` is definable in `Γ` when its
pullback is definable. -/
theorem definable_of_isRVSet_sharp {k : ℕ} {D : Set (Fin k → SignedValueGroup O)}
    (hd : isRVSet (canonicalStructure (L := J) O hO.out P) S
      (sharp (canonicalStructure (L := J) O hO.out P) (signedLabel O hO.out) D)) :
    A.Definable JS D := by
  let T' := linearValueSection v hv s hs
  have hsec (e : F) (γ : O.ValueGroupˣ) :
      P e (T'.representative γ) = T'.representative ((e • Additive.ofMul γ).toMul) :=
    (powers e _).symm.trans (congrArg (fun x : Additive (PositiveRV O) =>
      positiveRVToRV0 O x.toMul) (s.map_smul e _).symm)
  exact signed_value_reflection O hO.out P S T' (G : Set (Additive O.ValueGroupˣ)) B A
    @interpret _ primitives g agrees clamp units hsec D qe base hd

omit [LinearOrder F] [IsStrictOrderedRing F] [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] [DenselyOrdered O.ValueGroupˣ] [Nontrivial O.ValueGroupˣ] in
/-- The base condition of the lift `K₊ μΓ[*] → K₊ μΓRV[*]`, from that of Lemma 3.17. -/
theorem base_valueCoordinate (t : S.carrier .rv)
    (h : ((linearValueSection v hv s hs).encode t.val).1 ∈ (G : Set (Additive O.ValueGroupˣ))) :
    Additive.ofMul (RVValueSection.valueCoordinate t.val) ∈ G :=
  h

/-- A set in `Γ^k` with one tag and a volume form, an object of `μΓ[k]`. -/
@[expose]
def MuValueObject.single {k : ℕ} (I : Set (Fin k → SignedValueGroup O)) (hI : A.Definable JS I)
    (σ : I → SignedValueGroup O)
    (hσ : A.Definable JS {v : Fin (k + 1) → SignedValueGroup O |
      ∃ x : I, x.val = Fin.init v ∧ v (Fin.last k) = σ x}) : MuValueObject (J := JS) A k where
  tags := 1
  piece _ := I
  isDefinable _ := hI
  form _ := σ
  form_definable _ := hσ

include hv hs powers interpret primitives g agrees units clamp base qe gsat pull neg reps laws sat
  pd witness lang semi affine hres trace cells smooth separate in
/-- **The class of an object with the identity label is in the image of `μΓD`.** -/
theorem cls_ofSet_mem_range {n : ℕ} (V : Set (Fin n → RV0 O))
    (hV : isRVSet (canonicalStructure (L := J) O hO.out P) S V) (hnz : ∀ x ∈ V, ∀ i, x i ≠ 0)
    (ω : (Fin n → RV0 O) → SignedValueGroup O)
    (hω : isRVSet (canonicalStructure (L := J) O hO.out P) S {w : Fin n ⊕ Fin 1 → RV0 O |
      w ∘ Sum.inl ∈ V ∧ signedValue O hO.out (w (.inr 0)) = ω (w ∘ Sum.inl)}) :
    letI := finiteValueCommSemiring F hmul
    letI := residueAlgebra interpret defSharp witness laws sat
      (fun t => base_valueCoordinate hv hs t (base t).1) neg hres trace cells smooth T separate hmul
    letI := valueAlgebra (A := A) (JS := JS) (F := F) hmul
    letI := rvAlgebra interpret defSharp witness laws sat
      (fun t => base_valueCoordinate hv hs t (base t).1) neg hres trace cells smooth T separate hmul
    (muGammaRV (canonicalStructure (L := J) O hO.out P) S).cls
        (MuGammaRVObject.ofSet V hV hnz ω hω) ∈
      (muGammaD hv hs powers reps interpret defSharp witness lang semi affine laws sat pd
        (fun t => base_valueCoordinate hv hs t (base t).1) neg hres trace cells smooth T separate
        hmul).range := by
  let := finiteValueCommSemiring F hmul
  let := residueAlgebra interpret defSharp witness laws sat
    (fun t => base_valueCoordinate hv hs t (base t).1) neg hres trace cells smooth T separate hmul
  let := valueAlgebra (A := A) (JS := JS) (F := F) hmul
  let := rvAlgebra interpret defSharp witness laws sat
    (fun t => base_valueCoordinate hv hs t (base t).1) neg hres trace cells smooth T separate hmul
  have hA : isRVSet (canonicalStructure (L := J) O hO.out P) S
      (mixedValuePullback O hO.out (formGraph V ω)) := by
    rw [mixedValuePullback_formGraph]
    exact hω
  obtain ⟨N, p, hmono, hdisj, hcover⟩ := lemma_3_17_monomial v hv s hs P S B g agrees units clamp
    powers primitives base reps qe gsat pull neg (formGraph V ω) hA (fun q hq => hnz q.1 hq.1)
  rw [formGraph_projection] at hcover
  have himg (i : Fin N) : (p i).map '' (p i).domain ⊆ V := fun y hy => by
    have h' : y ∈ ⋃ i, (p i).map '' (p i).domain := mem_iUnion.mpr ⟨i, hy⟩
    rw [hcover] at h'
    exact h'
  have hB (i : Fin N) : isRVSet (canonicalStructure (L := J) O hO.out P) S
      ((p i).map '' (p i).domain) := isRVSet_image_of_graph (p i).map_definable
  rw [cls_ofSet_iUnion laws sat N hV hnz ω hω (fun i => (p i).map '' (p i).domain) hB himg hdisj
    hcover]
  refine Subalgebra.sum_mem _ fun i _ => ?_
  obtain ⟨I, hI, σ, hσ, -, h⟩ := (p i).cls_eq_mul hv powers defSharp
    (definable_of_isRVSet_sharp hv hs powers interpret B g agrees units clamp primitives base qe)
    laws sat pd neg hnz hω (hmono i) (himg i) (hB i) _ _
  rw [h]
  have hres' : MuGammaRVObject.IsResidue (MuGammaRVObject.ofSet (p i).residueSet
      (p i).residueSet_definable
      (fun x hx j => ne_zero_of_positiveResidue ((p i).residueSet_pos x hx j)) (fun _ => 1)
      (isRVSet_unitForm (p i).residueSet_definable)) := by
    refine (rvObject_isResidue_iff _ _ _ _).mpr
      ((Set.finite_singleton (fun _ => (1 : SignedValueGroup O))).subset ?_)
    rintro _ ⟨x, rfl⟩
    exact funext fun j => signedLabel_of_positiveResidue ((p i).residueSet_pos _ x.property j)
  refine ⟨(muGammaRES (canonicalStructure (L := J) O hO.out P) S).cls ⟨_, hres'⟩ ⊗ₜ
    (muGamma (J := JS) A F).cls (MuValueObject.single I hI σ hσ),
    (muGammaD_tmul hv hs powers reps interpret defSharp witness lang semi affine laws sat pd _ neg
      hres trace cells smooth T separate hmul _ _).trans ?_⟩
  erw [GradedScissors.fullInclusion_cls]
  rw [muGammaToRV_cls]
  unfold gammaValue
  congr 1
  exact Fin.sum_univ_one _

include hv hs powers interpret primitives g agrees units clamp base qe gsat pull neg reps laws sat
  pd witness lang semi affine hres trace cells smooth separate in
/-- **Proposition 3.19, surjectivity: `μΓD` is surjective.** Every element of `K₊ μΓRV[*]` is a
sum of classes; an object is a sum of pieces with injective labels, each isomorphic to an object
with the identity label, and the class of such an object is a sum of the products
`[(U', 1)] · [(I, σ)^♯]` of the pieces of Lemma 3.17. -/
theorem muGammaD_surjective :
    letI := finiteValueCommSemiring F hmul
    letI := residueAlgebra interpret defSharp witness laws sat
      (fun t => base_valueCoordinate hv hs t (base t).1) neg hres trace cells smooth T separate hmul
    letI := valueAlgebra (A := A) (JS := JS) (F := F) hmul
    letI := rvAlgebra interpret defSharp witness laws sat
      (fun t => base_valueCoordinate hv hs t (base t).1) neg hres trace cells smooth T separate hmul
    Function.Surjective (muGammaD hv hs powers reps interpret defSharp witness lang semi affine
      laws sat pd (fun t => base_valueCoordinate hv hs t (base t).1) neg hres trace cells smooth T
      separate hmul) := by
  let := finiteValueCommSemiring F hmul
  let := residueAlgebra interpret defSharp witness laws sat
    (fun t => base_valueCoordinate hv hs t (base t).1) neg hres trace cells smooth T separate hmul
  let := valueAlgebra (A := A) (JS := JS) (F := F) hmul
  let := rvAlgebra interpret defSharp witness laws sat
    (fun t => base_valueCoordinate hv hs t (base t).1) neg hres trace cells smooth T separate hmul
  have hcls : ∀ {k : ℕ} (W : MuGammaRVObject (canonicalStructure (L := J) O hO.out P) S k),
      (muGammaRV (canonicalStructure (L := J) O hO.out P) S).cls W ∈
        (muGammaD hv hs powers reps interpret defSharp witness lang semi affine laws sat pd
          (fun t => base_valueCoordinate hv hs t (base t).1) neg hres trace cells smooth T separate
          hmul).range := by
    intro k W
    obtain ⟨Nq, Q, hQ, hQW, hinj, -, hW⟩ := exists_injective_pieces laws sat W
    rw [hW]
    refine Subalgebra.sum_mem _ fun i _ => ?_
    rw [GradedScissors.cls_eq_of_iso (C := muGammaRV (canonicalStructure (L := J) O hO.out P) S)
      (isomorphic_ofSet_imageForm laws sat _ (hinj i))]
    exact cls_ofSet_mem_range hv hs powers reps interpret defSharp witness lang semi affine laws sat
      pd B g agrees units clamp primitives base qe gsat pull neg hres trace cells smooth T separate
      hmul _ _ _ _ _
  intro x
  obtain ⟨N, gs, rfl⟩ := GradedScissors.exists_sum_cls
    (muGammaRV (canonicalStructure (L := J) O hO.out P) S)
    (fun U V => ⟨U.prod V, (cls_prod laws sat U V).symm⟩) onePoint
    (cls_point_eq_one one_mem_base _ signedLabel_one) x
  exact (AlgHom.mem_range _).mp (Subalgebra.sum_mem _ fun i _ => hcls (gs i).2)

end Surjective

end IntegrationTCVF.Section3
