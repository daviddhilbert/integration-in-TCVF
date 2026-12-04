module

public import TCVFSection3.ExchangeGamma
public import TCVFSection3.SetObjects
public import TCVFSection3.ValueLifts
public import TCVFSection3.SignAdaptedPartitions
import all Section4.ValuePullback
import all Section4.PiecewiseValueLift

/-!
# Definability of the Jacobian identity in `Γ`

For a definable bijection `g : D → C` between sets in `Γ^k` and definable volume forms `ω` on `D`
and `σ` on `C`, the set of points `α ∈ D` at which `ω(α) = σ(g α) jcb_Γ g(α) c` holds, for a
definable constant `c`, is definable (`definable_jacobian_identity`). With `c = ±1` this splits
`D` according to the sign in the identity of Definition 3.14. The proof only uses that the
multiplication of `Γ` is definable (`hmul`), through the definable functions `x ↦ x y`, `x ↦ x⁻¹`
and finite products.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 FirstOrder Set

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  {J : Language} [J.Structure (SignedValueGroup O)] {A : Set (SignedValueGroup O)}
  (hmul : A.Definable J {v : Fin 3 → SignedValueGroup O | v 2 = v 0 * v 1})

include hmul

omit [LinearOrder K] [IsStrictOrderedRing K]

/-- The product of two definable functions into `Γ` is definable. -/
theorem definableFun_mul {I : Type*} {f g : (I → SignedValueGroup O) → SignedValueGroup O}
    (hf : A.DefinableFun J f) (hg : A.DefinableFun J g) :
    A.DefinableFun J (fun v => f v * g v) := by
  have hm : A.DefinableFun J (fun x : Fin 2 → SignedValueGroup O => x 0 * x 1) := by
    unfold Set.DefinableFun
    convert gdef_mul hmul (some 0 : Option (Fin 2)) (some 1) none using 1
    ext w
    exact eq_comm
  have hmap : A.DefinableMap J (fun v => ![f v, g v]) := by
    intro i
    fin_cases i
    · exact hf
    · exact hg
  exact hm.comp hmap

/-- The constant `1` is a definable function. -/
theorem definableFun_one {I : Type*} :
    A.DefinableFun J (fun _ : I → SignedValueGroup O => (1 : SignedValueGroup O)) := by
  unfold Set.DefinableFun
  convert (gdef_one hmul).preimage_comp (fun _ : Fin 1 => (none : Option I)) using 1
  ext w
  exact eq_comm

/-- The inverse of a definable function into `Γ` is definable. -/
theorem definableFun_inv {I : Type*} {f : (I → SignedValueGroup O) → SignedValueGroup O}
    (hf : A.DefinableFun J f) : A.DefinableFun J (fun v => (f v)⁻¹) := by
  have hi : A.DefinableFun J (fun x : Fin 1 → SignedValueGroup O => (x 0)⁻¹) := by
    unfold Set.DefinableFun
    have h := Definable.exists_of_finite (β := Fin 1)
      (((gdef_one hmul).preimage_comp
        (fun _ : Fin 1 => (Sum.inr 0 : Option (Fin 1) ⊕ Fin 1))).inter
        (gdef_mul hmul (Sum.inl (some 0) : Option (Fin 1) ⊕ Fin 1) (Sum.inl none) (Sum.inr 0)))
    convert h using 1
    ext w
    change (w (some 0))⁻¹ = w none ↔
      ∃ u : Fin 1 → SignedValueGroup O, u 0 = 1 ∧ u 0 = w (some 0) * w none
    constructor
    · intro h
      exact ⟨fun _ => 1, rfl, by rw [← h, mul_inv_cancel]⟩
    · rintro ⟨u, hu, hu'⟩
      rw [hu] at hu'
      exact (eq_inv_of_mul_eq_one_right hu'.symm).symm
  exact hi.comp (g := fun v _ => f v) fun _ => hf

/-- A finite product of definable functions into `Γ` is definable. -/
theorem definableFun_finsetProd {I κ : Type*} (s : Finset κ)
    (f : κ → (I → SignedValueGroup O) → SignedValueGroup O)
    (hf : ∀ c, A.DefinableFun J (f c)) : A.DefinableFun J (fun v => ∏ c ∈ s, f c v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using definableFun_one hmul
  | insert c s hc ih =>
    simp only [Finset.prod_insert hc]
    exact definableFun_mul hmul (hf c) ih

/-- The points at which the Jacobian identity `ω(α) = σ(g α) jcb_Γ g(α) c` holds form a
definable set. -/
theorem definable_jacobian_identity {k : ℕ} {D C : Set (Fin k → SignedValueGroup O)} (e : D ≃ C)
    (he : A.Definable J {w : Fin k ⊕ Fin k → SignedValueGroup O |
      ∃ x : D, x.val = w ∘ Sum.inl ∧ (e x).val = w ∘ Sum.inr})
    (ω : D → SignedValueGroup O)
    (hω : A.Definable J {v : Fin (k + 1) → SignedValueGroup O |
      ∃ x : D, x.val = Fin.init v ∧ v (Fin.last k) = ω x})
    (σ : C → SignedValueGroup O)
    (hσ : A.Definable J {v : Fin (k + 1) → SignedValueGroup O |
      ∃ x : C, x.val = Fin.init v ∧ v (Fin.last k) = σ x})
    {c : SignedValueGroup O} (hc : A.Definable J {v : Fin 1 → SignedValueGroup O | v 0 = c}) :
    A.Definable J {α | ∃ x : D, x.val = α ∧
      ω x = σ (e x) * valueJacobian O x.val (e x).val * c} := by
  classical
  let I := Fin k ⊕ (Fin k ⊕ Fin 3)
  let iα : Fin k → I := Sum.inl
  let iβ : Fin k → I := fun i => Sum.inr (Sum.inl i)
  let g1 : I := Sum.inr (Sum.inr 0)
  let g2 : I := Sum.inr (Sum.inr 1)
  let g3 : I := Sum.inr (Sum.inr 2)
  have Q1 := he.preimage_comp (Sum.elim iα iβ)
  have Q2 := hω.preimage_comp (Fin.lastCases g1 iα)
  have Q3 := hσ.preimage_comp (Fin.lastCases g2 iβ)
  have Q4 := hc.preimage_comp (fun _ : Fin 1 => g3)
  have hprodα : A.DefinableFun J (fun w : I → SignedValueGroup O => ∏ i, w (iα i)) :=
    definableFun_finsetProd hmul Finset.univ _ fun i => Set.DefinableFun.proj J
  have hprodβ : A.DefinableFun J (fun w : I → SignedValueGroup O => ∏ i, w (iβ i)) :=
    definableFun_finsetProd hmul Finset.univ _ fun i => Set.DefinableFun.proj J
  have Q5 := (Set.DefinableFun.proj (A := A) J (i := g1)).ofPred_eq
    (definableFun_mul hmul (definableFun_mul hmul (Set.DefinableFun.proj J (i := g2))
      (definableFun_mul hmul (definableFun_inv hmul hprodα) hprodβ))
      (Set.DefinableFun.proj J (i := g3)))
  have h := Definable.exists_of_finite (β := Fin k ⊕ Fin 3)
    ((((Q1.inter Q2).inter Q3).inter Q4).inter Q5)
  convert h using 1
  ext α
  simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage]
  constructor
  · rintro ⟨x, rfl, hx⟩
    refine ⟨Sum.elim (e x).val ![ω x, σ (e x), c], ⟨⟨⟨⟨⟨x, rfl, rfl⟩, ⟨x, ?_, ?_⟩⟩,
      ⟨e x, ?_, ?_⟩⟩, rfl⟩, ?_⟩⟩
    · funext i
      simp [iα, Fin.init]
    · simp [g1]
    · funext i
      simp [iβ, Fin.init]
    · simp [g2]
    · change ω x = σ (e x) * ((∏ i, x.val i)⁻¹ * ∏ i, (e x).val i) * c
      rw [hx, valueJacobian]
  · rintro ⟨u, ⟨⟨⟨⟨x, hx1, hx2⟩, ⟨y, hy1, hy2⟩⟩, ⟨z, hz1, hz2⟩⟩, h4⟩, h5⟩
    have hxα : x.val = α := hx1.trans (funext fun i => rfl)
    have e1 : Fin.init (Sum.elim α u ∘ fun i => Fin.lastCases g1 iα i) = α := by
      funext i
      simp [Fin.init, iα]
    have e2 : Fin.init (Sum.elim α u ∘ fun i => Fin.lastCases g2 iβ i) =
        fun i => u (Sum.inl i) := by
      funext i
      simp [Fin.init, iβ]
    have hβ : (e x).val = fun i => u (Sum.inl i) := hx2.trans (funext fun i => rfl)
    have hyx : y = x := Subtype.ext (hy1.trans (e1.trans hxα.symm))
    have hzx : z = e x := Subtype.ext (hz1.trans (e2.trans hβ.symm))
    subst hyx hzx
    refine ⟨y, hxα, ?_⟩
    have h1 : ω y = u (Sum.inr 0) := by
      rw [← hy2]
      simp [g1]
    have h2 : σ (e y) = u (Sum.inr 1) := by
      rw [← hz2]
      simp [g2]
    have h3 : c = u (Sum.inr 2) := h4.symm
    rw [h1, h2, h3, valueJacobian, hxα, hβ]
    exact h5

end IntegrationTCVF.Section3

/-!
# Lifting isomorphisms of `μΓ` to `μΓRV`

Remark 3.18 sends an object `(I, ω)` of `μΓ[k]` to `(I^♯, id, ω^♯)`, `ω^♯ = ω ∘ vrv`. This
module proves that an isomorphism `g : (D, ω) → (C, σ)` between definable sets in `Γ^k` with
volume forms lifts to an isomorphism `(D^♯, ω^♯) → (C^♯, σ^♯)` of `μΓRV[k]`
(`sharp_isomorphic_of_value_iso`).

By Lemma 2.29 (the first paper's Lemma 4.12) `g` is piecewise affine; the partition is refined so
that on each piece the sign in the identity `ω = σ ∘ g · jcb_Γ g · sgn(det M)` of Definition 3.14
is the sign of the determinant of the piece's matrix `M` at every point
(`exists_adapted_partition`). The lift is then the monomial map of the first paper on each piece
(`piecewise_lift_explicit`); its normalized Jacobian is `det ι(M)` (Miller's theorem on the
derivative of power functions, `PowerDerivatives`), of sign `sgn(det M)`, so the identity of
Definition 3.10 holds at every point of `D^♯`.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5
open GeneralizedEuler.Section4.Polyhedral ValueObject FirstOrder Set

set_option backward.isDefEq.respectTransparency false

variable {K F : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]

/-! ### Signs of residues and normalized derivatives -/

section Helpers

/-- Multiplying by a positive residue keeps the signed value. -/
theorem signedLabel_mul_residueRV {t : RV0 O} (ht : t ≠ 0) {s : Residue O} (hs : 0 < s) :
    signedLabel O hO.out (t * residueRV O s) = signedLabel O hO.out t := by
  have hs0 : residueRV O s ≠ 0 := residueRV_ne_zero hs.ne'
  rw [signedLabel_mul O hO.out ht hs0]
  have : signedLabel O hO.out (residueRV O s) = 1 := by
    apply WithZero.coe_injective
    rw [signedLabel_coe O hO.out hs0, signedValue_residueRV_of_pos hs, map_one]
  rw [this, mul_one]

/-- Normalized partial derivatives depend only on the value at the point and on the values along
the chart curves through positive residues. -/
theorem hasNormalizedPartials_congr_pos {m n : ℕ} {φ ψ : (Fin n → RV0 O) → Fin m → RV0 O}
    {u : Fin n → RV0 O} {D : Matrix (Fin m) (Fin n) (Residue O)}
    (hψ : HasNormalizedPartials O ψ u D) (hu : φ u = ψ u)
    (hchart : ∀ j s, 0 < s → φ (normalizedChart O u (Function.update 1 j s)) =
      ψ (normalizedChart O u (Function.update 1 j s))) :
    HasNormalizedPartials O φ u D := by
  intro i j
  refine hasOrderDerivativeAt_one_congr_pos (fun s hs => ?_) (hψ i j)
  simp only [hchart j s hs, hu]

omit hO in
theorem signUnit_cases : ∀ a : SignTypeˣ, a = 1 ∨ a = -1 := by decide

/-- The unit of `ℤ` with the sign of a unit of `SignType`. -/
@[expose]
def signTypeUnitToInt (u : SignTypeˣ) : ℤˣ := if (u : SignType) = 1 then 1 else -1

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem signElement_signTypeUnitToInt (u : SignTypeˣ) :
    signElement O (signTypeUnitToInt u) = ((u, 1) : SignedValueGroup O) := by
  rcases signUnit_cases u with rfl | rfl
  · simp [signTypeUnitToInt, signElement]
  · simp [signTypeUnitToInt, signElement]

/-- `vrv` of a nonzero residue is its sign. -/
theorem signedValue_residueRV_of_ne_zero {d : Residue O} (hd : d ≠ 0) :
    signedValue O hO.out (residueRV O d) =
      (signElement O (signTypeUnitToInt (if 0 < d then 1 else -1)) : WithZero _) := by
  rcases lt_or_gt_of_ne hd with h | h
  · have hneg : signedValue O hO.out (rv O (-1)) = (signElement O (-1) : WithZero _) := by
      have := signedValue_residueRV_units O hO.out (-1)
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
        residueRV_neg_one] at this
      exact this
    have hd' : d = -(-d) := (neg_neg d).symm
    have hnd : ¬ (0 < d) := not_lt.mpr h.le
    simp only [hnd, ↓reduceIte]
    rw [hd', residueRV_neg, map_mul, hneg,
      signedValue_residueRV_of_pos (neg_pos.mpr h), ← WithZero.coe_mul, ← map_mul, mul_one]
    simp [signTypeUnitToInt]
  · simp only [h, ↓reduceIte]
    rw [signedValue_residueRV_of_pos h]
    simp [signTypeUnitToInt]

end Helpers

/-! ### Pullbacks of sets in `Γ^k` with volume forms -/

section Canonical

variable [Field F] {J JS : Language} [J.Structure K] [J.Structure (Residue O)]
  [JS.Structure (SignedValueGroup O)] {P : F → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)} {A : Set (SignedValueGroup O)}

local notation "M₀" => canonicalStructure (L := J) O hO.out P
local notation "lab" => signedLabel O hO.out

omit [Field F] in
/-- The volume form `ω ∘ vrv` on the pullback of a set in `Γ^k`. -/
@[expose]
def sharpForm {k : ℕ} {D : Set (Fin k → SignedValueGroup O)} (ω : D → SignedValueGroup O)
    (t : Fin k → RV0 O) : SignedValueGroup O := by
  classical
  exact if h : lab ∘ t ∈ D then ω ⟨_, h⟩ else 1

omit [Field F] in
theorem sharpForm_of_mem {k : ℕ} {D : Set (Fin k → SignedValueGroup O)}
    (ω : D → SignedValueGroup O) {t : Fin k → RV0 O} (h : lab ∘ t ∈ D) :
    sharpForm ω t = ω ⟨_, h⟩ := by
  classical
  simp [sharpForm, h]

omit [Field F] in
theorem sharp_nonzero {k : ℕ} {D : Set (Fin k → SignedValueGroup O)} :
    ∀ x ∈ sharp M₀ lab D, ∀ i, x i ≠ 0 := fun _ hx i => hx.1 i

omit [Field F] in
/-- `vrv(t) = c` for an element `c` of the signed value group exactly when `t ≠ 0` and its signed
value is `c`. -/
theorem signedValue_eq_coe_iff {t : RV0 O} {c : SignedValueGroup O} :
    signedValue O hO.out t = c ↔ t ≠ 0 ∧ lab t = c := by
  constructor
  · intro h
    have ht : t ≠ 0 := by
      rintro rfl
      rw [map_zero] at h
      exact WithZero.zero_ne_coe h
    exact ⟨ht, WithZero.coe_injective ((signedLabel_coe O hO.out ht).trans h)⟩
  · rintro ⟨ht, h⟩
    rw [← signedLabel_coe O hO.out ht, h]

omit [Field F] in
/-- The graph of the volume form `ω ∘ vrv` is definable when the graph of `ω` is. -/
theorem isRVSet_sharpForm
    (defSharp : ∀ {k} {D : Set (Fin k → SignedValueGroup O)}, A.Definable JS D →
      isRVSet M₀ S (sharp M₀ lab D))
    {k : ℕ} {D : Set (Fin k → SignedValueGroup O)} (ω : D → SignedValueGroup O)
    (hω : A.Definable JS {v : Fin (k + 1) → SignedValueGroup O |
      ∃ x : D, x.val = Fin.init v ∧ v (Fin.last k) = ω x}) :
    isRVSet M₀ S {w : Fin k ⊕ Fin 1 → RV0 O | w ∘ Sum.inl ∈ sharp M₀ lab D ∧
      signedValue O hO.out (w (.inr 0)) = sharpForm ω (w ∘ Sum.inl)} := by
  classical
  have h := isRVSet_precomp (M := M₀) (S := S)
    (finSumFinEquiv.symm : Fin (k + 1) → Fin k ⊕ Fin 1) (defSharp hω)
  convert h using 1
  ext w
  have hinit : Fin.init (lab ∘ (w ∘ finSumFinEquiv.symm)) = lab ∘ (w ∘ Sum.inl) := by
    funext i
    simp [Fin.init]
  have hlast : (w ∘ finSumFinEquiv.symm) (Fin.last k) = w (.inr 0) := by
    simp
  simp only [mem_ofPred_eq]
  change (w ∘ Sum.inl ∈ sharp M₀ lab D ∧ _) ↔
    (∀ j, (w ∘ finSumFinEquiv.symm) j ≠
      (canonicalStructure (L := J) O hO.out P).funMap .rvZero (fun i => i.elim0)) ∧
      lab ∘ (w ∘ finSumFinEquiv.symm) ∈ _
  rw [signedValue_eq_coe_iff]
  constructor
  · rintro ⟨hD, hne, hlab⟩
    refine ⟨fun j => ?_, ⟨_, hD.2⟩, hinit.symm, ?_⟩
    · refine Fin.lastCases ?_ (fun i => ?_) j
      · rw [hlast]
        exact hne
      · simpa using hD.1 i
    · change lab ((w ∘ finSumFinEquiv.symm) (Fin.last k)) = _
      rw [hlast, hlab, sharpForm_of_mem ω hD.2]
  · rintro ⟨hne, x, hx, hval⟩
    have hmem : lab ∘ (w ∘ Sum.inl) ∈ D := by
      rw [← hinit, ← hx]
      exact x.property
    have hxeq : x = ⟨_, hmem⟩ := Subtype.ext (hx.trans hinit)
    refine ⟨⟨fun i => by simpa using hne (Fin.castSucc i), hmem⟩, ?_, ?_⟩
    · have := hne (Fin.last k)
      rw [hlast] at this
      exact this
    · change lab ((w ∘ finSumFinEquiv.symm) (Fin.last k)) = _ at hval
      rw [hlast] at hval
      rw [hval, sharpForm_of_mem ω hmem, hxeq]

end Canonical

/-! ### The lift of an isomorphism of `μΓ` -/

section Lift

variable [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [Module F (Additive (PositiveRV O))] [Module F (Additive O.ValueGroupˣ)]
  [IsStrictOrderedModule F (Additive O.ValueGroupˣ)]
  [DenselyOrdered O.ValueGroupˣ] [Nontrivial O.ValueGroupˣ]
  {J JG JS : Language} [J.Structure K] [J.Structure (Residue O)] [JG.Structure O.ValueGroupˣ]
  [JS.Structure (SignedValueGroup O)] {P : F → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}
  {v : Additive (PositiveRV O) →ₗ[F] Additive O.ValueGroupˣ}
  (hv : ∀ x, v x = Additive.ofMul (positiveValueMap O x.toMul))
  {s : Additive O.ValueGroupˣ →ₗ[F] Additive (PositiveRV O)} (hs : v.comp s = LinearMap.id)
  (powers : ∀ e (x : Additive (PositiveRV O)), positiveRVToRV0 O (e • x).toMul =
    P e (positiveRVToRV0 O x.toMul))
  {G : Submodule F (Additive O.ValueGroupˣ)} {A : Set (SignedValueGroup O)}
  (reps : ∀ γ : G, positiveRVToRV0 O (s γ.val).toMul ∈ S.carrier .rv)

local instance gammaLiftAdditiveStructure : JG.Structure (Additive O.ValueGroupˣ) :=
  inferInstanceAs (JG.Structure O.ValueGroupˣ)

local instance gammaLiftSignedStructure : JS.Structure (SignTypeˣ × Additive O.ValueGroupˣ) :=
  inferInstanceAs (JS.Structure (SignedValueGroup O))


variable (interpret : SignedInterpretation (J := JG) (H := JS) (G : Set (Additive O.ValueGroupˣ)) A)
  (defSharp : ∀ {k} {D : Set (Fin k → SignedValueGroup O)}, A.Definable JS D →
    isRVSet (canonicalStructure (L := J) O hO.out P) S (sharp (canonicalStructure (L := J) O hO.out P) (signedLabel O hO.out) D))
  (witness : ∀ {n} (D : Set (Fin n → RV0 O)), isRVSet (canonicalStructure (L := J) O hO.out P) S D → D.Nonempty →
    ∃ x ∈ D, ∀ i, x i ∈ S.carrier .rv)
  (lang : ValueLanguage (J := JG) G)
  (semi : ∀ {k} (D : Set (Fin k → Additive O.ValueGroupˣ)),
    (G : Set (Additive O.ValueGroupˣ)).Definable JG D → SemilinearOver G D)
  (affine : HasSignedAffinePartitions (JG := JG) (JS := JS) G A)
  (hmul : A.Definable JS {v : Fin 3 → SignedValueGroup O | v 2 = v 0 * v 1})
  (laws : OrdinaryRVProjectionLaws (canonicalStructure (L := J) O hO.out P)) (sat : RVCountableSaturation S)
  (pd : PowerDerivatives O P)

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- A unit of `SignType` with the sign of a nonzero element. -/
theorem ite_pos_eq_of_sign {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {u : SignTypeˣ} {d : R} (hd : d ≠ 0) (h : (u : SignType) = SignType.sign d) :
    (if 0 < d then (1 : SignTypeˣ) else -1) = u := by
  rcases lt_or_gt_of_ne hd with hlt | hlt
  · rw [sign_neg hlt] at h
    have hnd : ¬ (0 < d) := not_lt.mpr hlt.le
    simp only [hnd, ↓reduceIte]
    rcases signUnit_cases u with rfl | rfl
    · exact absurd h (by decide)
    · rfl
  · rw [sign_pos hlt] at h
    simp only [hlt, ↓reduceIte]
    rcases signUnit_cases u with rfl | rfl
    · rfl
    · exact absurd h (by decide)

include hv hs powers reps interpret defSharp witness lang semi affine hmul laws sat pd in
/-- Remark 3.18: an isomorphism `g : (D, ω) → (C, σ)` between definable sets in `Γ^k` with volume
forms (Definition 3.14, on a single piece) lifts to an isomorphism `(D^♯, ω^♯) ≅ (C^♯, σ^♯)` of
`μΓRV[k]`. -/
theorem sharp_isomorphic_of_value_iso {k : ℕ} {D C : Set (Fin k → SignedValueGroup O)}
    (hD : A.Definable JS D) (hC : A.Definable JS C) (e : D ≃ C)
    (he : A.Definable JS {w : Fin k ⊕ Fin k → SignedValueGroup O |
      ∃ x : D, x.val = w ∘ Sum.inl ∧ (e x).val = w ∘ Sum.inr})
    (ω : D → SignedValueGroup O)
    (hω : A.Definable JS {v : Fin (k + 1) → SignedValueGroup O |
      ∃ x : D, x.val = Fin.init v ∧ v (Fin.last k) = ω x})
    (σ : C → SignedValueGroup O)
    (hσ : A.Definable JS {v : Fin (k + 1) → SignedValueGroup O |
      ∃ x : C, x.val = Fin.init v ∧ v (Fin.last k) = σ x})
    (hall : ∀ x : D, (ω x).2 = (σ (e x)).2 * (valueJacobian O x.val (e x).val).2)
    {N : Set (Fin k → SignedValueGroup O)} (hNdef : A.Definable JS N) (hN : GammaDimLT O N k)
    (generic : ∀ x : D, x.val ∉ N → ∃ (M : Matrix (Fin k) (Fin k) F)
      (U : Set (Fin k → SignedValueGroup O)),
      @IsOpen _ (@Pi.topologicalSpace (Fin k) _ fun _ => gammaTopology O) U ∧ x.val ∈ U ∧
      ∃ δ : Fin k → Additive O.ValueGroupˣ, (∀ y : D, y.val ∈ U → (∀ j, (y.val j).1 = (x.val j).1) →
        ∀ r, Additive.ofMul ((e y).val r).2 =
          actRows M (fun j => Additive.ofMul (y.val j).2) r + δ r) ∧
      ∃ u : SignTypeˣ, (u : SignType) = SignType.sign M.det ∧
        ω x = σ (e x) * valueJacobian O x.val (e x).val * (u, 1)) :
    (MuGammaRVObject.ofSet (sharp (canonicalStructure (L := J) O hO.out P) (signedLabel O hO.out) D) (defSharp hD) sharp_nonzero (sharpForm ω)
      (isRVSet_sharpForm defSharp ω hω)).Isomorphic
    (MuGammaRVObject.ofSet (sharp (canonicalStructure (L := J) O hO.out P) (signedLabel O hO.out) C) (defSharp hC) sharp_nonzero (sharpForm σ)
      (isRVSet_sharpForm defSharp σ hσ)) := by
  classical
  let jac (x : D) : SignedValueGroup O := σ (e x) * valueJacobian O x.val (e x).val
  let ε : D → SignTypeˣ := fun x => if ω x = jac x * 1 then 1 else -1
  have hneg1 : (signElement O (-1) : SignedValueGroup O) = ((-1 : SignTypeˣ), 1) := by
    have h : signTypeUnitToInt (-1) = -1 := by
      unfold signTypeUnitToInt
      decide
    rw [← h]
    exact signElement_signTypeUnitToInt (O := O) (-1)
  have hεform (x : D) : ω x = jac x * ((ε x : SignTypeˣ), (1 : O.ValueGroupˣ)) := by
    by_cases h : ω x = jac x * 1
    · simp only [ε, h, ↓reduceIte]
      rfl
    · simp only [ε, h, ↓reduceIte]
      have h2 : ((jac x)⁻¹ * ω x).2 = 1 := by
        simp only [jac, Prod.snd_mul, Prod.snd_inv, hall x]
        group
      have h1 : ((jac x)⁻¹ * ω x).1 ≠ 1 := by
        intro h1
        apply h
        rw [mul_one]
        have : (jac x)⁻¹ * ω x = 1 := Prod.ext h1 h2
        exact (inv_mul_eq_one.mp this).symm
      have hfst : ((jac x)⁻¹ * ω x).1 = -1 := (signUnit_cases _).resolve_left h1
      calc ω x = jac x * ((jac x)⁻¹ * ω x) := (mul_inv_cancel_left _ _).symm
        _ = jac x * ((-1 : SignTypeˣ), (1 : O.ValueGroupˣ)) := by
          congr 1
          exact Prod.ext hfst h2
  have hε (u : SignTypeˣ) : A.Definable JS {α | ∃ x : D, x.val = α ∧ ε x = u} := by
    rcases signUnit_cases u with rfl | rfl
    · convert definable_jacobian_identity hmul e he ω hω σ hσ (gdef_one hmul) using 1
      ext α
      refine exists_congr fun x => and_congr_right fun _ => ?_
      by_cases h : ω x = jac x * 1
      · have h1 : ε x = 1 := by simp only [ε, h, ↓reduceIte]
        exact ⟨fun _ => h, fun _ => h1⟩
      · have h1 : ε x = -1 := by simp only [ε, h, ↓reduceIte]
        rw [h1]
        exact ⟨fun h' => absurd h' (by decide), fun h' => absurd h' h⟩
    · convert definable_jacobian_identity hmul e he ω hω σ hσ (gdef_neg_one hmul) using 1
      ext α
      refine exists_congr fun x => and_congr_right fun _ => ?_
      rw [hneg1]
      constructor
      · intro hx
        have := hεform x
        rw [hx] at this
        exact this
      · intro hx
        by_contra hne
        have h1 : ε x = 1 := (signUnit_cases _).resolve_right hne
        have := (hεform x).symm.trans hx
        rw [h1] at this
        have h2 := congrArg Prod.fst (mul_left_cancel this)
        have h3 : (1 : SignTypeˣ) = -1 := h2
        exact absurd h3 (by decide)
  have generic' : GenericLinearSigns F e ε N := by
    intro x hx
    obtain ⟨M, U, hU, hxU, δ, hlaw, u, hu, hωu⟩ := generic x hx
    refine ⟨M, U, hU, hxU, δ, hlaw, ?_⟩
    have h := (hεform x).symm.trans hωu
    have hεu : ε x = u := congrArg Prod.fst (mul_left_cancel h)
    rw [hεu, hu]
  obtain ⟨p⟩ := affine D C hD hC e he
  obtain ⟨q, hq⟩ := exists_adapted_partition interpret lang semi e p ε hε hNdef hN generic'
  obtain ⟨f, hf, hlab, cc, dd, hcc, hdd, hform⟩ := piecewise_lift_explicit O hO.out P S v hv
    powers s hs G A reps interpret @defSharp @witness e q
  let Φ (α : Fin k → SignedValueGroup O) (t : Fin k → RV0 O) : Fin k → RV0 O :=
    if h : ∃ r, α ∈ signInsert (q.inputSign r) '' q.domain r then
      scaledMonomial O P (cc h.choose) (q.matrix h.choose).val (dd h.choose) t else t
  let φ : (Fin k → RV0 O) → Fin k → RV0 O := fun t => Φ ((signedLabel O hO.out) ∘ t) t
  have hpiece (x : sharp (canonicalStructure (L := J) O hO.out P) (signedLabel O hO.out) D) : ∃ r, (signedLabel O hO.out) ∘ x.val ∈ signInsert (q.inputSign r) '' q.domain r :=
    mem_iUnion.mp (q.cover.symm.subset x.property.2)
  have hΦ (x : sharp (canonicalStructure (L := J) O hO.out P) (signedLabel O hO.out) D) (t : Fin k → RV0 O) :
      Φ ((signedLabel O hO.out) ∘ x.val) t = scaledMonomial O P (cc (hpiece x).choose)
        (q.matrix (hpiece x).choose).val (dd (hpiece x).choose) t := by
    simp only [Φ, hpiece x, ↓reduceDIte]
  let xD (x : sharp (canonicalStructure (L := J) O hO.out P) (signedLabel O hO.out) D) : D := ⟨(signedLabel O hO.out) ∘ x.val, x.property.2⟩
  have hsigns (x : sharp (canonicalStructure (L := J) O hO.out P) (signedLabel O hO.out) D) (j : Fin k) :
      ((signedLabel O hO.out) (x.val j)).1 = q.inputSign (hpiece x).choose j := by
    obtain ⟨y, _, hy⟩ := (hpiece x).choose_spec
    exact (congrArg Prod.fst (congrFun hy j)).symm
  have hεx (x : sharp (canonicalStructure (L := J) O hO.out P) (signedLabel O hO.out) D) :
      (ε (xD x) : SignType) = SignType.sign (q.matrix (hpiece x).choose).val.det := by
    obtain ⟨y, hy, hyeq⟩ := (hpiece x).choose_spec
    exact hq _ y hy (xD x) hyeq
  have hdet0 (x : sharp (canonicalStructure (L := J) O hO.out P) (signedLabel O hO.out) D) : (q.matrix (hpiece x).choose).val.det ≠ 0 :=
    Matrix.det_ne_zero_of_left_inverse (q.matrix _).inv_val
  refine MuGammaRVObject.isomorphic_of_graph laws sat _ _ f hf φ ?_
    (fun x => ((q.matrix (hpiece x).choose).val).map pd.embed)
    (fun x => signTypeUnitToInt (ε (xD x))) ?_ ?_ ?_
  · intro x
    change (f x).val = Φ ((signedLabel O hO.out) ∘ x.val) x.val
    rw [hΦ x]
    exact hform _ x (hpiece x).choose_spec
  · intro x _
    have hu (j : Fin k) : IsPositiveRV O (x.val j * dd (hpiece x).choose j) :=
      hdd _ x.val (fun i => x.property.1 i) (hsigns x) j
    refine hasNormalizedPartials_congr_pos
      (hasNormalizedPartials_scaledMonomial powers pd (hcc _) _ _ hu) (hΦ x x.val)
      (fun j r hr => ?_)
    have hlab' : (signedLabel O hO.out) ∘ normalizedChart O x.val (Function.update 1 j r) = (signedLabel O hO.out) ∘ x.val := by
      funext l
      simp only [Function.comp_apply, normalizedChart]
      by_cases hl : l = j
      · subst hl
        rw [Function.update_self, signedLabel_mul_residueRV (x.property.1 l) hr]
      · rw [Function.update_of_ne hl, Pi.one_apply,
          signedLabel_mul_residueRV (x.property.1 l) one_pos]
    change Φ ((signedLabel O hO.out) ∘ normalizedChart O x.val (Function.update 1 j r)) _ = _
    rw [hlab', hΦ x]
  · intro x _
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det,
      signedValue_residueRV_of_ne_zero ((map_ne_zero pd.embed).mpr (hdet0 x)),
      ite_pos_eq_of_sign ((map_ne_zero pd.embed).mpr (hdet0 x))
        ((hεx x).trans (sign_embed pd.embed pd.strictMono _).symm)]
  · intro x
    have hfx : (signedLabel O hO.out) ∘ (f x).val = (e (xD x)).val := hlab x
    have hσx : sharpForm σ (f x).val = σ (e (xD x)) := by
      rw [sharpForm_of_mem σ ((hfx ▸ (e (xD x)).property))]
      exact congrArg σ (Subtype.ext hfx)
    change sharpForm ω x.val = sharpForm σ (f x).val *
      valueJacobian O (fun i => (signedLabel O hO.out) (x.val i)) (fun i => (signedLabel O hO.out) ((f x).val i)) *
        signElement O (signTypeUnitToInt (ε (xD x)))
    rw [sharpForm_of_mem ω x.property.2, hσx, signElement_signTypeUnitToInt]
    have key := hεform (xD x)
    simp only [jac] at key
    rw [← hfx] at key
    exact key

end Lift

end IntegrationTCVF.Section3
