module

public import TCVFSection3.SharpWeights
public import TCVFSection3.NegOneTrivial
public import TCVFSection3.Remark312
public import TCVFSection3.ResidueCommutative
import all Section4.NormalRectangles
import all Section4.ResidueWeights
import all Section4.RectangleClasses
import all Section4.SignedRectangleFactors
import all Section4.DefinableResidueMatrices
import all Section4.CanonicalChartMaps
import all Section4.ValuePullback

/-!
# The weight of a residue object

Let `Y = (V, id, ω)` be an object of `μΓRV[k]` with the identity label whose points all have the
signed values of a tuple `c` over the base, and whose volume form is a constant `φ`. Then
`c⁻¹ V` is a set of positive residues, and `Y` is covered by one weighted rectangle without value
coordinates: its residue factor is `(c⁻¹ V, 1)`, its value factor is the point of `Γ^0` with the
volume form `σ₀ = φ Π vrv(c)`, and its chart is the multiplication by `c` (`scaledCover`). In
`K₊ μΓRES[*]` the class of `Y` is `[(c⁻¹ V, 1)] · [t₀]` for a point `t₀` over the base with
`vrv(t₀) = σ₀` (`cls_res_scaled`), so the weight of `Y` is the image of its class as soon as the
target exchanges the residue point `[t₀]` with the value point `[σ₀]` (`balPoint`, an instance of
the balance of the tensor product over `K₊ μΓ^c[*]`).

A residue object is cut into such pieces, up to isomorphism: into pieces with constant volume form
and constant signed values of the label (Lemma 3.16, `exists_formLabel_partition`), then by the
first paper's lexicographic tags into pieces with injective labels, each isomorphic to the image of
its label (`isomorphic_ofSet_imageForm`). So the weight of every residue object is the image of
its class (`coverWeight_residue`), and the left inverse `coverLift` restricts to the identity of
`K₊ μΓRES[*]` (`coverLift_residue`).
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
open GeneralizedEuler.Section5 GeneralizedEuler.Section4.ValueObject
open GeneralizedEuler.Section4.NormalRectangle FirstOrder Set

set_option backward.isDefEq.respectTransparency false

variable {K F : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]

/-! ### Scaled sets of positive residues -/

section Scaled

variable [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Module F (Additive (PositiveRV O))]
  [Module F (Additive O.ValueGroupˣ)]
  {J JG JS : Language} [J.Structure K] [J.Structure (Residue O)] [JG.Structure O.ValueGroupˣ]
  [JS.Structure (SignedValueGroup O)] {P : F → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}
  {v : Additive (PositiveRV O) →ₗ[F] Additive O.ValueGroupˣ}
  {G : Submodule F (Additive O.ValueGroupˣ)} {A : Set (SignedValueGroup O)}

local instance rcAdditiveStructure : JG.Structure (Additive O.ValueGroupˣ) :=
  inferInstanceAs (JG.Structure O.ValueGroupˣ)

local instance rcSignedStructure : JS.Structure (SignTypeˣ × Additive O.ValueGroupˣ) :=
  inferInstanceAs (JS.Structure (SignedValueGroup O))

local notation "M₀" => canonicalStructure (L := J) O hO.out P
local notation "lab" => signedLabel O hO.out

variable (hv : ∀ x, v x = Additive.ofMul (positiveValueMap O x.toMul))

include hv in
omit [LinearOrder F] [IsStrictOrderedRing F] in
/-- A tuple of nonzero elements with the signed values `1` is the code of a tuple of units. -/
theorem exists_unitTuple_of_lab {k : ℕ} {t : Fin k → RV0 O} (ht0 : ∀ i, t i ≠ 0)
    (ht : ∀ i, lab (t i) = 1) :
    ∃ u : Fin k → v.ker, unitTuple O v (Equiv.refl _) u = t := by
  have each (i : Fin k) : ∃ x : v.ker, positiveRVToRV0 O x.val.toMul = t i := by
    obtain ⟨x, hx⟩ := exists_positiveRV_of_positive O
      ((signedLabel_pos O hO.out (ht0 i)).mp (congrArg Prod.fst (ht i)))
    have value := (signedLabel_code O hO.out x).symm.trans (hx ▸ ht i)
    have hval := congrArg (fun p : SignedValueGroup O => Additive.ofMul p.2) value
    exact ⟨⟨Additive.ofMul x, (hv _).trans hval⟩, hx⟩
  choose x hx using each
  exact ⟨x, funext fun i => by simpa [unitTuple, codeTuple] using hx i⟩

include hv in
omit [LinearOrder F] [IsStrictOrderedRing F] in
/-- The coordinates of the code of a tuple of units have the signed value `1`. -/
theorem lab_unitTuple {k : ℕ} (u : Fin k → v.ker) (i : Fin k) :
    lab (unitTuple O v (Equiv.refl _) u i) = 1 := by
  change lab (positiveRVToRV0 O (u i).val.toMul) = 1
  have unit : v (u i).val = 0 := (u i).property
  rw [signedLabel_code, ← hv, unit]
  rfl

omit [LinearOrder F] [IsStrictOrderedRing F] hO in
theorem unitTuple_ne_zero {k : ℕ} (u : Fin k → v.ker) (i : Fin k) :
    unitTuple O v (Equiv.refl _) u i ≠ 0 :=
  (positiveRVToRV0_pos O _).ne_zero O

/-- The tuples of units `u` with `c u ∈ V`. -/
@[expose]
def scaledUnits {k : ℕ} (V : Set (Fin k → RV0 O)) (c : Fin k → RV0 O) : Set (Fin k → v.ker) :=
  {u | (fun i => c i * unitTuple O v (Equiv.refl _) u i) ∈ V}

include hv in
omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem mem_unitSet_scaledUnits {k : ℕ} {V : Set (Fin k → RV0 O)} {c : Fin k → RV0 O}
    {t : Fin k → RV0 O} :
    t ∈ unitSet O v (Equiv.refl _) (scaledUnits (v := v) V c) ↔
      ((∀ i, t i ≠ 0) ∧ ∀ i, lab (t i) = 1) ∧ (fun i => c i * t i) ∈ V := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨⟨unitTuple_ne_zero u, lab_unitTuple hv u⟩, hu⟩
  · rintro ⟨⟨ht0, ht⟩, hV⟩
    obtain ⟨u, rfl⟩ := exists_unitTuple_of_lab hv ht0 ht
    exact ⟨u, hV, rfl⟩

omit [LinearOrder F] [IsStrictOrderedRing F] [Field F] [Module F (Additive (PositiveRV O))]
  [Module F (Additive O.ValueGroupˣ)] in
/-- The graph of the multiplication by a tuple `c` over the base is definable. -/
theorem isRVSet_mapGraph_mul {k : ℕ} {c : Fin k → RV0 O} (hcS : ∀ i, c i ∈ S.carrier .rv)
    (hc0 : ∀ i, c i ≠ 0) :
    isRVSet M₀ S (mapGraph fun (t : Fin k → RV0 O) i => c i * t i) := by
  have h := isRVSet_mapGraph_scale (S := S) (fun _ => (1 : RV0 O)) c (fun _ => one_mem_base)
    hcS hc0
  have e : (fun (t : Fin k → RV0 O) i => c i / (fun _ => (1 : RV0 O)) i * t i) =
      fun t i => c i * t i := by
    funext t i
    rw [div_one (G := RV0 O)]
  rw [e] at h
  exact h

include hv in
omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem isRVSet_unitSet_scaledUnits {k : ℕ} {V : Set (Fin k → RV0 O)} (hV : isRVSet M₀ S V)
    {c : Fin k → RV0 O} (hcS : ∀ i, c i ∈ S.carrier .rv) :
    isRVSet M₀ S (unitSet O v (Equiv.refl _) (scaledUnits (v := v) V c)) := by
  have h := isRVSet_inter (isRVSet_iInter fun i : Fin k =>
    isRVSet_signedValue_eq_param (S := S) (I := Fin k) i 1 one_mem_base)
    (isRVSet_mul_preimage hV c hcS)
  convert h using 1
  ext t
  rw [mem_unitSet_scaledUnits hv]
  simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq, map_one]
  have e (i : Fin k) : signedValue O hO.out (t i) = 1 ↔ t i ≠ 0 ∧ lab (t i) = 1 := by
    rw [← WithZero.coe_one]
    exact signedValue_eq_coe_iff
  simp only [e]
  constructor
  · rintro ⟨⟨h0, h1⟩, hV'⟩
    exact ⟨fun i => ⟨h0 i, h1 i⟩, hV'⟩
  · rintro ⟨h, hV'⟩
    exact ⟨⟨fun i => (h i).1, fun i => (h i).2⟩, hV'⟩

end Scaled

/-! ### The rectangle of a scaled residue set -/

section PointProducts

variable {J : Language} [J.Structure K] [J.Structure (Residue O)] {E : Type*}
  {P : E → RV0 O → RV0 O} {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}
  (laws : OrdinaryRVProjectionLaws (canonicalStructure (L := J) O hO.out P))
  (sat : RVCountableSaturation S)

include laws sat in
/-- `(A, 1) × [t₀] ≅ (A, vrv(t₀))` for a set `A` of positive residues and a point `t₀` of the
base. -/
theorem posResObj_prod_point_isomorphic {k : ℕ} {A : Set (Fin k → RV0 O)}
    (hA : isRVSet (canonicalStructure (L := J) O hO.out P) S A)
    (hpos : ∀ x ∈ A, ∀ i, x i ∈ positiveResidues) {t₀ : RV0 O} (ht₀ : t₀ ∈ S.carrier .rv)
    (ht₀0 : t₀ ≠ 0) :
    (((posResObj A hA hpos (fun _ => 1) (isRVSet_unitForm hA)).1.prod
      (MuGammaRVObject.point t₀ ht₀ ht₀0)).relabel (finCongr (Nat.add_zero k))).Isomorphic
      (MuGammaRVObject.ofSet A hA (ne_zero_of_posSet hpos) (fun _ => signedLabel O hO.out t₀)
        (isRVSet_constForm hA ht₀ ht₀0)) := by
  let X := (posResObj A hA hpos (fun _ => 1) (isRVSet_unitForm hA)).1
  let τ : Fin X.arity ≃ Fin (X.arity + 0) := finCongr (Nat.add_zero X.arity).symm
  have hcoord (x : Fin (X.arity + 0) → RV0 O) : x ∘ finSumFinEquiv ∘ Sum.inl = x ∘ τ := by
    funext i
    simp only [Function.comp_apply]
    congr 1
  refine MuGammaRVObject.isomorphic_of_reindex laws sat _ _ τ (fun x => ?_) 1
    (fun x => ?_) (fun x => ?_)
  · have e := congrArg (· ∈ X.carrier) (hcoord x)
    exact ⟨fun h => e.mp h.1, fun h => ⟨e.mpr h, mem_univ _⟩⟩
  · funext i
    change (x.val ∘ τ) i = Sum.elim (fun j => x.val (finSumFinEquiv (Sum.inl j)))
      (fun j : Fin 0 => j.elim0)
      (finSumFinEquiv.symm ((finCongr (Nat.add_zero k)).symm ((1 : Equiv.Perm (Fin k)) i)))
    rw [Equiv.Perm.one_apply, finSumFinEquiv_symm_add_zero, Sum.elim_inl]
    exact congrFun (hcoord x.val).symm i
  · change 1 * signedLabel O hO.out t₀ =
      signedLabel O hO.out t₀ * signElement O (Equiv.Perm.sign 1)
    rw [Equiv.Perm.sign_one, map_one, mul_one, one_mul]

end PointProducts

section ScaledCover

variable [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Module F (Additive (PositiveRV O))]
  [Module F (Additive O.ValueGroupˣ)]
  {J JG JS : Language} [J.Structure K] [J.Structure (Residue O)] [JG.Structure O.ValueGroupˣ]
  [JS.Structure (SignedValueGroup O)] {P : F → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}
  {v : Additive (PositiveRV O) →ₗ[F] Additive O.ValueGroupˣ}
  {G : Submodule F (Additive O.ValueGroupˣ)} {A : Set (SignedValueGroup O)}

local instance rsAdditiveStructure : JG.Structure (Additive O.ValueGroupˣ) :=
  inferInstanceAs (JG.Structure O.ValueGroupˣ)

local instance rsSignedStructure : JS.Structure (SignTypeˣ × Additive O.ValueGroupˣ) :=
  inferInstanceAs (JS.Structure (SignedValueGroup O))

local notation "M₀" => canonicalStructure (L := J) O hO.out P
local notation "lab" => signedLabel O hO.out

variable (hv : ∀ x, v x = Additive.ofMul (positiveValueMap O x.toMul))
  (powers : ∀ e (x : Additive (PositiveRV O)), positiveRVToRV0 O (e • x).toMul =
    P e (positiveRVToRV0 O x.toMul))
  (pull : ∀ {r} {D : Set (Fin r → Additive O.ValueGroupˣ)},
    (G : Set (Additive O.ValueGroupˣ)).Definable JG D →
      isRVSet (canonicalStructure (L := J) O hO.out P) S (positiveSharp O v D))
  {k : ℕ} {V : Set (Fin k → RV0 O)} (hV : isRVSet (canonicalStructure (L := J) O hO.out P) S V)
  (hnzV : ∀ x ∈ V, ∀ i, x i ≠ 0) (ω : (Fin k → RV0 O) → SignedValueGroup O)
  (hω : isRVSet (canonicalStructure (L := J) O hO.out P) S {w : Fin k ⊕ Fin 1 → RV0 O |
    w ∘ Sum.inl ∈ V ∧ signedValue O hO.out (w (.inr 0)) = ω (w ∘ Sum.inl)})
  {c : Fin k → RV0 O} (hcS : ∀ i, c i ∈ S.carrier .rv) (hc0 : ∀ i, c i ≠ 0)
  (hlab : ∀ y ∈ V, ∀ i, signedLabel O hO.out (y i) = signedLabel O hO.out (c i))
  {σ₀ : SignedValueGroup O} (hσ₀ : A.Definable JS {w : Fin 1 → SignedValueGroup O | w 0 = σ₀})
  {φ : SignedValueGroup O} (hφ : ∀ y ∈ V, ω y = φ)
  (hσφ : σ₀ = φ * ∏ i, signedLabel O hO.out (c i))

/-- **The weighted rectangle of a scaled residue set**: the residue factor `(c⁻¹ V, 1)`, no value
coordinates, and the constant volume form `σ₀`. -/
@[expose]
def scaledRect : WRect (S := S) (v := v) (G := G) (JG := JG) (JS := JS) (A := A) k where
  rect := ⟨k, 0, rfl, scaledUnits (v := v) V c, univ,
    isRVSet_unitSet_scaledUnits hv hV hcS, Set.definable_univ⟩
  form _ := σ₀
  form_def := by
    convert hσ₀ using 1
    ext w
    constructor
    · rintro ⟨x, -, hw⟩
      exact hw
    · intro hw
      exact ⟨⟨Fin.elim0, Fin.elim0, mem_univ _, funext fun i => i.elim0⟩,
        funext fun i => i.elim0, hw⟩

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem scaledRect_canon_symm (i : Fin k) :
    (scaledRect (S := S) (G := G) (JG := JG) hv hV hcS hσ₀).canon.symm i = Sum.inl i := by
  rw [Equiv.symm_apply_eq]
  apply Fin.ext
  simp only [WRect.canon, scaledRect, Equiv.trans_apply, finCongr_apply, Fin.val_cast]
  rfl

include hv in
omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem mem_scaledRect_points {p : Fin k ⊕ Fin 0 → RV0 O} :
    p ∈ (scaledRect (S := S) (G := G) (JG := JG) hv hV hcS hσ₀).rect.points ↔
      ((∀ i, p (.inl i) ≠ 0) ∧ ∀ i, lab (p (.inl i)) = 1) ∧
        (fun i => c i * p (.inl i)) ∈ V := by
  change p ∘ Sum.inl ∈ unitSet O v (Equiv.refl _) (scaledUnits (v := v) V c) ∧
    p ∘ Sum.inr ∈ positiveSharp O v (univ : Set (Fin 0 → Additive O.ValueGroupˣ)) ↔ _
  rw [mem_unitSet_scaledUnits hv]
  constructor
  · rintro ⟨h, -⟩
    exact h
  · intro h
    exact ⟨h, Fin.elim0, mem_univ _, funext fun i => i.elim0⟩

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem scaledRect_pos (p : (scaledRect (S := S) (G := G) (JG := JG) hv hV hcS hσ₀).rect.points) (i : Fin k) :
    IsPositiveRV O (p.val (.inl i)) :=
  unitSet_positive O v (Equiv.refl _) _ _ p.property.1 i

/-- **The chart of a scaled residue set**: the multiplication by `c`. -/
@[expose]
def scaledChart :
    WChart (scaledRect (S := S) (G := G) (JG := JG) hv hV hcS hσ₀)
      (MuGammaRVObject.ofSet V hV hnzV ω hω) where
  toFun p := ⟨fun i => c i * p.val (.inl i),
    ((mem_scaledRect_points (JG := JG) hv hV hcS hσ₀).mp p.property).2⟩
  injective p q hpq := by
    have h1 : (fun i => c i * p.val (.inl i)) = fun i => c i * q.val (.inl i) :=
      congrArg Subtype.val hpq
    exact Subtype.ext (funext fun (j : Fin k ⊕ Fin 0) => by
      rcases j with j | j
      · have e := congrArg (fun z => (c j)⁻¹ * z) (congrFun h1 j)
        rwa [← mul_assoc (G := RV0 O), ← mul_assoc (G := RV0 O),
          inv_mul_cancel₀ (G₀ := RV0 O) (hc0 j), one_mul, one_mul] at e
      · exact j.elim0)
  graph := by
    have h := isRVSet_inter (isRVSet_precomp (M := M₀) (S := S)
      (Sum.inl : Fin k ⊕ Fin 0 → (Fin k ⊕ Fin 0) ⊕ Fin k)
      ((scaledRect (S := S) (G := G) (JG := JG) hv hV hcS hσ₀).rect.points_definable pull))
      (isRVSet_precomp (M := M₀) (S := S)
        (Sum.map Sum.inl id : Fin k ⊕ Fin k → (Fin k ⊕ Fin 0) ⊕ Fin k)
        (isRVSet_mapGraph_mul hcS hc0))
    refine (congrArg (isRVSet M₀ S) (Set.ext fun w => ?_)).mpr h
    constructor
    · rintro ⟨p, hp, hF⟩
      refine ⟨?_, ?_⟩
      · change w ∘ Sum.inl ∈ (scaledRect (S := S) (G := G) (JG := JG) hv hV hcS hσ₀).rect.points
        rw [← hp]
        exact p.property
      · change w ∘ Sum.inr = fun i => c i * (w ∘ Sum.inl) (.inl i)
        rw [← hF, ← hp]
        rfl
    · rintro ⟨h1, h2⟩
      exact ⟨⟨w ∘ Sum.inl, h1⟩, rfl, h2.symm⟩
  c := c
  c_ne := hc0
  M := 1
  det_ne := by simp
  label p := by
    have hpc : p.val ∘ (scaledRect (S := S) (G := G) (JG := JG) hv hV hcS hσ₀).canon.symm =
        fun i => p.val (.inl i) :=
      funext fun i => congrArg p.val (scaledRect_canon_symm (JG := JG) hv hV hcS hσ₀ i)
    change (fun i => c i * p.val (.inl i)) = _
    rw [hpc]
    funext i
    rw [scaledMonomial_one, Finset.prod_eq_single i (fun j _ hj => ?_)
      (fun h => absurd (Finset.mem_univ i) h)]
    · rw [Matrix.one_apply_eq, power_one_of_pos P powers (scaledRect_pos (JG := JG) hv hV hcS hσ₀ p i)]
    · rw [Matrix.one_apply_ne (Ne.symm hj), power_zero_of_pos P powers
        (scaledRect_pos (JG := JG) hv hV hcS hσ₀ p j)]
  form p := by
    obtain ⟨⟨h0, h1⟩, hpV⟩ := (mem_scaledRect_points (JG := JG) hv hV hcS hσ₀).mp p.property
    have hpc : (fun i => lab (p.val ((scaledRect (S := S) (G := G) (JG := JG) hv hV hcS hσ₀).canon.symm i))) =
        fun _ => 1 :=
      funext fun i => by rw [scaledRect_canon_symm (JG := JG) hv hV hcS hσ₀ i]; exact h1 i
    show σ₀ = ω (fun i => c i * p.val (.inl i)) *
      valueJacobian O (fun i => lab (p.val
        ((scaledRect (S := S) (G := G) (JG := JG) hv hV hcS hσ₀).canon.symm i)))
        (fun i => lab (c i * p.val (.inl i))) * signElement O (detSign (1 : Matrix (Fin k) (Fin k) F))
    have hcl : (fun i => lab (c i * p.val (.inl i))) = fun i => lab (c i) :=
      funext fun i => by rw [signedLabel_mul O hO.out (hc0 i) (h0 i), h1 i, mul_one]
    rw [hpc, hcl, detSign_one, map_one, mul_one, hφ _ hpV, hσφ]
    unfold valueJacobian
    simp


theorem lab_inv {t : RV0 O} (ht : t ≠ 0) : lab t⁻¹ = (lab t)⁻¹ := by
  have h := signedLabel_mul O hO.out ht (inv_ne_zero (G₀ := RV0 O) ht)
  rw [mul_inv_cancel₀ (G₀ := RV0 O) ht, signedLabel_one] at h
  exact eq_inv_of_mul_eq_one_right h.symm

/-- **The cover of `(V, ω)` by the rectangle of the scaled residue set.** -/
@[expose]
def scaledCover :
    WCover (v := v) (G := G) (JG := JG) (JS := JS) (A := A)
      (MuGammaRVObject.ofSet V hV hnzV ω hω) (MuGammaRVObject.ofSet V hV hnzV ω hω).carrier :=
  ⟨1, fun _ => scaledRect (S := S) (G := G) (JG := JG) hv hV hcS hσ₀,
    fun _ => scaledChart hv powers pull hV hnzV ω hω hcS hc0 hσ₀ hφ hσφ,
    fun i j h => (h (Subsingleton.elim i j)).elim, by
      rw [iUnion_const]
      ext y
      constructor
      · rintro ⟨p, rfl⟩
        exact ((mem_scaledRect_points (JG := JG) hv hV hcS hσ₀).mp p.property).2
      · intro hy
        let t : Fin k → RV0 O := fun i => y i * (c i)⁻¹
        have ht0 (i : Fin k) : t i ≠ 0 :=
          mul_ne_zero (hnzV y hy i) (inv_ne_zero (G₀ := RV0 O) (hc0 i))
        have ht1 (i : Fin k) : lab (t i) = 1 := by
          change lab (y i * (c i)⁻¹) = 1
          rw [signedLabel_mul O hO.out (hnzV y hy i) (inv_ne_zero (G₀ := RV0 O) (hc0 i)),
            lab_inv (hc0 i), hlab y hy i, mul_inv_cancel]
        have hct : (fun i => c i * t i) = y := funext fun i => by
          change c i * (y i * (c i)⁻¹) = y i
          rw [mul_comm (G := RV0 O), mul_assoc (G := RV0 O), inv_mul_cancel₀ (G₀ := RV0 O) (hc0 i),
            mul_one]
        have hp : (Sum.elim t (Fin.elim0 : Fin 0 → RV0 O)) ∈
            (scaledRect (S := S) (G := G) (JG := JG) hv hV hcS hσ₀).rect.points :=
          (mem_scaledRect_points (JG := JG) hv hV hcS hσ₀).mpr ⟨⟨ht0, ht1⟩, hct ▸ hy⟩
        exact ⟨⟨_, hp⟩, hct⟩⟩

variable (laws : OrdinaryRVProjectionLaws (canonicalStructure (L := J) O hO.out P))
  (sat : RVCountableSaturation S)
  {s : Additive O.ValueGroupˣ →ₗ[F] Additive (PositiveRV O)} (hs : v.comp s = LinearMap.id)

include hlab in
omit [LinearOrder F] [IsStrictOrderedRing F] [Field F] [Module F (Additive (PositiveRV O))]
  [Module F (Additive O.ValueGroupˣ)] in
theorem ofSet_isResidue_of_lab : (MuGammaRVObject.ofSet V hV hnzV ω hω).IsResidue :=
  (rvObject_isResidue_iff _ _ _ _).mpr ((Set.finite_singleton (lab ∘ c)).subset (by
    rintro _ ⟨x, rfl⟩
    exact funext fun i => hlab x.val x.property i))

/-- The residue factor of the scaled residue set with the constant volume form `vrv(t₀)`. -/
@[expose]
def scaledConst {t₀ : RV0 O} (ht₀ : t₀ ∈ S.carrier .rv) (ht₀0 : t₀ ≠ 0) :
    MuGammaRVObject M₀ S k :=
  MuGammaRVObject.ofSet (unitSet O v (Equiv.refl _) (scaledUnits (v := v) V c))
    (isRVSet_unitSet_scaledUnits hv hV hcS)
    (fun _ ht i => ((mem_unitSet_scaledUnits hv).mp ht).1.1 i) (fun _ => lab t₀)
    (isRVSet_constForm (isRVSet_unitSet_scaledUnits hv hV hcS) ht₀ ht₀0)

include laws sat in
omit [LinearOrder F] [IsStrictOrderedRing F] in
/-- `(c⁻¹ V, 1) × [t₀] ≅ (c⁻¹ V, vrv(t₀))`. -/
theorem scaled_prod_point_isomorphic {t₀ : RV0 O} (ht₀ : t₀ ∈ S.carrier .rv) (ht₀0 : t₀ ≠ 0) :
    ((((scaledRect (S := S) (G := G) (JG := JG) hv hV hcS hσ₀).unitObj hv hs).1.prod
      (MuGammaRVObject.point t₀ ht₀ ht₀0)).relabel (finCongr (Nat.add_zero k))).Isomorphic
      (scaledConst hv hV hcS ht₀ ht₀0) :=
  posResObj_prod_point_isomorphic laws sat _ _ ht₀ ht₀0

include laws sat hc0 hlab hφ hσφ in
omit [LinearOrder F] [IsStrictOrderedRing F] in
/-- `(c⁻¹ V, vrv(t₀)) ≅ (V, ω)` by the multiplication by `c`, when `vrv(t₀) = φ Π vrv(c)`. -/
theorem scaledConst_isomorphic {t₀ : RV0 O} (ht₀ : t₀ ∈ S.carrier .rv) (ht₀0 : t₀ ≠ 0)
    (hσt : lab t₀ = σ₀) :
    (scaledConst hv hV hcS ht₀ ht₀0).Isomorphic (MuGammaRVObject.ofSet V hV hnzV ω hω) := by
  have hmap (t : Fin k → RV0 O) : t ∈ unitSet O v (Equiv.refl _) (scaledUnits (v := v) V c) ↔
      (fun i => c i * t i) ∈ V := by
    rw [mem_unitSet_scaledUnits hv]
    constructor
    · exact fun h => h.2
    · intro h
      have ht0 (i : Fin k) : t i ≠ 0 := right_ne_zero_of_mul (hnzV _ h i)
      refine ⟨⟨ht0, fun i => ?_⟩, h⟩
      have e := hlab _ h i
      change lab (c i * t i) = lab (c i) at e
      rw [signedLabel_mul O hO.out (hc0 i) (ht0 i)] at e
      exact mul_eq_left.mp e
  refine isomorphic_of_scale laws sat _ hV _ hnzV (fun _ => lab t₀) (scaledConst hv hV hcS ht₀ ht₀0).form_graph
    (fun x => ω x.val) (MuGammaRVObject.ofSet V hV hnzV ω hω).form_graph c hc0
    (isRVSet_mapGraph_mul hcS hc0) hmap (fun x => ?_)
  obtain ⟨⟨h0, h1⟩, hxV⟩ := (mem_unitSet_scaledUnits hv).mp x.property
  have h0' : ∀ i : Fin k, x.val i ≠ 0 := h0
  have h1' : ∀ i : Fin k, lab (x.val i) = 1 := h1
  have e1 : ω (fun i => c i * x.val i) = φ := hφ _ hxV
  have e2 : valueJacobian O (fun i => lab (x.val i)) (fun i => lab (c i * x.val i)) =
      ∏ i, lab (c i) := by
    have hcl : (fun i => lab (c i * x.val i)) = fun i => lab (c i) :=
      funext fun i => by rw [signedLabel_mul O hO.out (hc0 i) (h0' i), h1' i, mul_one]
    rw [hcl, show (fun i => lab (x.val i)) = fun _ => 1 from funext h1']
    unfold valueJacobian
    simp
  change lab t₀ = ω (fun i => c i * x.val i) * valueJacobian O (fun i => lab (x.val i))
    (fun i => lab (c i * x.val i))
  rw [e2, e1, hσt, hσφ]

include laws sat hc0 hlab hφ hσφ in
omit [LinearOrder F] [IsStrictOrderedRing F] in
/-- **`[(V, ω)] = [(c⁻¹ V, 1)] · [t₀]` in `K₊ μΓRES[*]`**, for a point `t₀` over the base with
`vrv(t₀) = σ₀ = φ Π vrv(c)`. -/
theorem cls_res_scaled {t₀ : RV0 O} (ht₀ : t₀ ∈ S.carrier .rv) (ht₀0 : t₀ ≠ 0)
    (hσt : lab t₀ = σ₀) :
    (muGammaRES M₀ S).cls (⟨MuGammaRVObject.ofSet V hV hnzV ω hω,
        ofSet_isResidue_of_lab hV hnzV ω hω hlab⟩ : (muGammaRES M₀ S).Obj k) =
      (muGammaRES M₀ S).cls ((scaledRect (S := S) (G := G) (JG := JG) hv hV hcS hσ₀).unitObj hv hs) *
        (muGammaRES M₀ S).cls (⟨MuGammaRVObject.point t₀ ht₀ ht₀0,
          MuGammaRVObject.point_isResidue t₀ ht₀ ht₀0⟩ : (muGammaRES M₀ S).Obj 0) := by
  have hU := ((scaledRect (S := S) (G := G) (JG := JG) hv hV hcS hσ₀).unitObj hv hs).2
  have hpt := MuGammaRVObject.point_isResidue (S := S) t₀ ht₀ ht₀0
  have hprod := MuGammaRVObject.prod_isResidue hU hpt
  have hconst : (scaledConst hv hV hcS ht₀ ht₀0).IsResidue :=
    (rvObject_isResidue_iff _ _ _ _).mpr ((Set.finite_singleton (fun _ : Fin k => (1 : SignedValueGroup O))).subset (by
      rintro _ ⟨x, rfl⟩
      exact funext fun i => ((mem_unitSet_scaledUnits hv).mp x.property).1.2 i))
  refine Eq.trans ?_ (cls_res_prod laws sat _ _ hU hpt)
  refine Eq.trans ?_ (cls_res_relabel_cast laws sat (Nat.add_zero k) _ hprod hprod)
  refine ((GradedScissors.cls_eq_of_iso (C := muGammaRES M₀ S)
    (U := ⟨_, hprod⟩) (V := ⟨_, hconst⟩)
    (scaled_prod_point_isomorphic hv hV hcS hσ₀ laws sat hs ht₀ ht₀0)).trans ?_).symm
  exact GradedScissors.cls_eq_of_iso (C := muGammaRES M₀ S)
    (U := ⟨_, hconst⟩) (V := ⟨_, ofSet_isResidue_of_lab hV hnzV ω hω hlab⟩)
    (scaledConst_isomorphic hv hV hnzV ω hω hcS hc0 hlab hφ hσφ laws sat ht₀ ht₀0 hσt)

end ScaledCover

/-! ### The weight of a residue object -/

section ResidueWeight

variable [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Module F (Additive (PositiveRV O))]
  [Module F (Additive O.ValueGroupˣ)] [IsStrictOrderedModule F (Additive O.ValueGroupˣ)]
  [DenselyOrdered O.ValueGroupˣ] [Nontrivial O.ValueGroupˣ]
  {J JG JS : Language} [J.Structure K] [J.Structure (Residue O)] [JG.Structure O.ValueGroupˣ]
  [JS.Structure (SignedValueGroup O)] {P : F → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}
  {v : Additive (PositiveRV O) →ₗ[F] Additive O.ValueGroupˣ}
  {G : Submodule F (Additive O.ValueGroupˣ)} {A : Set (SignedValueGroup O)}

local instance rwAdditiveStructure : JG.Structure (Additive O.ValueGroupˣ) :=
  inferInstanceAs (JG.Structure O.ValueGroupˣ)

local instance rwSignedStructure : JS.Structure (SignTypeˣ × Additive O.ValueGroupˣ) :=
  inferInstanceAs (JS.Structure (SignedValueGroup O))

variable (interpret : SignedInterpretation (J := JG) (H := JS) (G : Set (Additive O.ValueGroupˣ)) A)
  (affine : HasSignedAffinePartitions (JG := JG) (JS := JS) G A)
  (hmul : A.Definable JS {v : Fin 3 → SignedValueGroup O | v 2 = v 0 * v 1})
  (laws : OrdinaryRVProjectionLaws (canonicalStructure (L := J) O hO.out P))
  (sat : RVCountableSaturation S) (neg : rv O (-1) ∈ S.carrier .rv) (hres : ResidueFieldQE O J)
  (trace : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)),
    isRVSet (canonicalStructure (L := J) O hO.out P) S D →
      (residueRV O ⁻¹' S.carrier .rv).Definable J (residueTrace O D))
  (cells : HasCellDecomposition J (residueRV O ⁻¹' S.carrier .rv))
  (smooth : HasOMinimalGenericSmoothness J (Residue O))
  (Tsec : RVValueSection O)
  (separate : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)),
    isRVSet (canonicalStructure (L := J) O hO.out P) S D →
    SeparatedSets (fun _ => True) (fun _ => True)
      {w : (I → O.ValueGroupˣ) × (I → Residue O) | (fun i => Tsec.join (w.1 i) (w.2 i)) ∈ D})
  (witness : ∀ {n} (D : Set (Fin n → RV0 O)),
    isRVSet (canonicalStructure (L := J) O hO.out P) S D → D.Nonempty →
    ∃ x ∈ D, ∀ i, x i ∈ S.carrier .rv)
  (omin : IsOMinimal (K := Residue O) J)
  (constRank : HasConstantRankFibers J (Residue O))
  {Tg : Type*} [Semiring Tg]
  (res : (muGammaRES (canonicalStructure (L := J) O hO.out P) S).Semiring →+* Tg)
  (val : (muGamma (J := JS) A F).Semiring →+* Tg)
  (balNeg : res ((muGammaRES (canonicalStructure (L := J) O hO.out P) S).cls
      ⟨minusOnePoint neg, MuGammaRVObject.minusOnePoint_isResidue neg⟩) =
    val ((muGamma (J := JS) A F).cls (minusOnePointGamma hmul)))
  (avoid : RealizesAffineAvoidance G
    (fun _ D => (G : Set (Additive O.ValueGroupˣ)).Definable JG D))
  (lang : ValueLanguage (J := JG) G)
  (hv : ∀ x, v x = Additive.ofMul (positiveValueMap O x.toMul))
  {s : Additive O.ValueGroupˣ →ₗ[F] Additive (PositiveRV O)} (hs : v.comp s = LinearMap.id)
  (pull : ∀ {r} {D : Set (Fin r → Additive O.ValueGroupˣ)},
    (G : Set (Additive O.ValueGroupˣ)).Definable JG D →
      isRVSet (canonicalStructure (L := J) O hO.out P) S (positiveSharp O v D))
  (g : F → PositiveField K →* PositiveField K) (agrees : ∀ e, AgreesWithFieldPower O (g e) (P e))
  (units : ∀ e (x : PositiveField K), O.valuation (x : K) = 1 → O.valuation (g e x : K) = 1)
  (clamp : ∀ e t, ¬ IsPositiveRV O t → P e t = 0)
  (powers : ∀ e (x : Additive (PositiveRV O)), positiveRVToRV0 O (e • x).toMul =
    P e (positiveRVToRV0 O x.toMul))
  (base : ∀ t : S.carrier .rv, ((linearValueSection v hv s hs).encode t.val).1 ∈ G)
  (qe : ∀ {N : Type} [Finite N] (φ : SortedFormula J F (FullRVVariables S N)),
    ∃ q : SortedFormula J F (FullRVVariables S N), q.IsQF ∧ ∀ x,
      q.realize (canonicalStructure (L := J) O hO.out P) x ↔
        φ.realize (canonicalStructure (L := J) O hO.out P) x)
  (pd : PowerDerivatives O P)
  {JH : Language} [JH.Structure (Residue O)] (B : Set (Residue O))
  (prim : RVCoordinateDefinability (L := J) (JG := JG) (JH := JH) hO.out
    (G : Set (Additive O.ValueGroupˣ)) B (fun e γ => (e • Additive.ofMul γ).toMul) P)
  (baseRes : ∀ t : S.carrier .rv, ((linearValueSection v hv s hs).encode t.val).2 ∈ B)
  (rep : ∀ γ : G, positiveRVToRV0 O (s γ.val).toMul ∈ S.carrier .rv)
  (balPt : ∀ l, res ((muGammaRES (canonicalStructure (L := J) O hO.out P) S).cls
    (unitsObj hv hs l)) = val ((muGamma (J := JS) A F).cls (onesObj hmul l)))
  (reflect : ∀ {k} {D : Set (Fin k → SignedValueGroup O)},
    isRVSet (canonicalStructure (L := J) O hO.out P) S
      (sharp (canonicalStructure (L := J) O hO.out P) (signedLabel O hO.out) D) →
    A.Definable JS D)
  (decomp : ∀ {n : ℕ} (V : Set (Fin n → RV0 O)) (ω : (Fin n → RV0 O) → SignedValueGroup O),
    isRVSet (canonicalStructure (L := J) O hO.out P) S {w : Fin n ⊕ Fin 1 → RV0 O |
      w ∘ Sum.inl ∈ V ∧ signedValue O hO.out (w (.inr 0)) = ω (w ∘ Sum.inl)} →
    (∀ x ∈ V, ∀ i, x i ≠ 0) → HasFiberedDecompositionWith S (formGraph V ω) (MonomialOn S))
  (hcomm : ∀ a b, res a * val b = val b * res a)
  (balPoint : ∀ (t : RV0 O) (ht : t ∈ S.carrier .rv) (ht0 : t ≠ 0)
    (hc : A.Definable JS {w : Fin 1 → SignedValueGroup O | w 0 = signedLabel O hO.out t}),
    res ((muGammaRES (canonicalStructure (L := J) O hO.out P) S).cls
        ⟨MuGammaRVObject.point t ht ht0, MuGammaRVObject.point_isResidue t ht ht0⟩) =
      val ((muGamma (J := JS) A F).cls (MuValueObject.point (signedLabel O hO.out t) hc)))

local notation "M₀" => canonicalStructure (L := J) O hO.out P
local notation "lab" => signedLabel O hO.out

omit [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] [DenselyOrdered O.ValueGroupˣ]
  [Nontrivial O.ValueGroupˣ] in
/-- The value factor of the rectangle of a scaled residue set is the point of `Γ^0` with the
volume form `σ₀`. -/
theorem scaledRect_valueObj_isomorphic {k : ℕ} {V : Set (Fin k → RV0 O)} (hV : isRVSet M₀ S V)
    {c : Fin k → RV0 O} (hcS : ∀ i, c i ∈ S.carrier .rv) {σ₀ : SignedValueGroup O}
    (hσ₀ : A.Definable JS {w : Fin 1 → SignedValueGroup O | w 0 = σ₀}) :
    ((scaledRect (S := S) (G := G) (JG := JG) hv hV hcS hσ₀).valueObj interpret).Isomorphic F
      (MuValueObject.point σ₀ hσ₀) :=
  MuValueObject.isomorphic_of_tagMap _ _ id (fun _ x _ => mem_univ x)
    (fun t' _ _ => ⟨t', rfl, Fin.elim0, mem_univ _, funext fun i => i.elim0⟩)
    (fun _ _ _ _ _ h => h) (fun _ _ => rfl)

omit [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] [DenselyOrdered O.ValueGroupˣ]
  [Nontrivial O.ValueGroupˣ] [IsStrictOrderedRing F] [LinearOrder F] [Field F]
  [Module F (Additive (PositiveRV O))] [Module F (Additive O.ValueGroupˣ)] in
include reflect in
/-- The signed value of a point over the base is a definable point of `Γ`. -/
theorem gdef_signedLabel_base {t : RV0 O} (ht : t ∈ S.carrier .rv) (ht0 : t ≠ 0) :
    A.Definable JS {w : Fin 1 → SignedValueGroup O | w 0 = lab t} := by
  refine reflect ?_
  have h := isRVSet_signedValue_eq_param (S := S) (I := Fin 1) 0 t ht
  convert h using 1
  ext x
  change ((∀ j, x j ≠ 0) ∧ lab (x 0) = lab t) ↔ signedValue O hO.out (x 0) = signedValue O hO.out t
  rw [← signedLabel_coe O hO.out ht0, signedValue_eq_coe_iff]
  constructor
  · rintro ⟨hx0, hx⟩
    exact ⟨hx0 0, hx⟩
  · rintro ⟨hx0, hx⟩
    exact ⟨fun j => by rw [Fin.fin_one_eq_zero j]; exact hx0, hx⟩

include interpret affine hmul laws sat neg hres trace cells smooth separate witness omin constRank
  balNeg avoid lang hv hs pull g agrees units clamp powers base qe pd prim baseRes rep balPt reflect
  decomp balPoint in
/-- **The weight of a scaled residue set with a constant volume form is the image of its class.** -/
theorem coverWeight_scaled {k : ℕ} {V : Set (Fin k → RV0 O)} (hV : isRVSet M₀ S V)
    (hnzV : ∀ x ∈ V, ∀ i, x i ≠ 0) (ω : (Fin k → RV0 O) → SignedValueGroup O)
    (hω : isRVSet M₀ S {w : Fin k ⊕ Fin 1 → RV0 O |
      w ∘ Sum.inl ∈ V ∧ signedValue O hO.out (w (.inr 0)) = ω (w ∘ Sum.inl)})
    {c : Fin k → RV0 O} (hcS : ∀ i, c i ∈ S.carrier .rv) (hc0 : ∀ i, c i ≠ 0)
    (hlab : ∀ y ∈ V, ∀ i, lab (y i) = lab (c i)) {φ : SignedValueGroup O}
    (hφ : ∀ y ∈ V, ω y = φ) {t₀ : RV0 O} (ht₀ : t₀ ∈ S.carrier .rv) (ht₀0 : t₀ ≠ 0)
    (hσt : lab t₀ = φ * ∏ i, lab (c i)) :
    coverWeight interpret sat neg res val hv hs powers reflect decomp
        (MuGammaRVObject.ofSet V hV hnzV ω hω) =
      res ((muGammaRES M₀ S).cls (⟨MuGammaRVObject.ofSet V hV hnzV ω hω,
        ofSet_isResidue_of_lab hV hnzV ω hω hlab⟩ : (muGammaRES M₀ S).Obj k)) := by
  have hσ₀ := gdef_signedLabel_base reflect ht₀ ht₀0
  let C := scaledCover (G := G) (JG := JG) hv powers pull hV hnzV ω hω hcS hc0 hlab hσ₀
    (fun y hy => hφ y hy) hσt
  have hsum : ∑ i, (C.rect i).tens interpret hv hs res val =
      (scaledRect (S := S) (G := G) (JG := JG) hv hV hcS hσ₀).tens interpret hv hs res val :=
    Fin.sum_univ_one (fun _ : Fin 1 =>
      (scaledRect (S := S) (G := G) (JG := JG) hv hV hcS hσ₀).tens interpret hv hs res val)
  rw [coverWeight_eq interpret affine hmul laws sat neg hres trace cells smooth Tsec separate
      witness omin constRank res val balNeg avoid lang hv hs pull g agrees units clamp powers base
      qe pd B prim baseRes rep balPt reflect decomp C, hsum,
    cls_res_scaled (G := G) (JG := JG) hv hV hnzV ω hω hcS hc0 hlab hσ₀ (fun y hy => hφ y hy) hσt
      laws sat hs ht₀ ht₀0 rfl, map_mul]
  unfold WRect.tens
  congr 1
  rw [balPoint t₀ ht₀ ht₀0 hσ₀]
  exact congrArg val (GradedScissors.cls_eq_of_iso (C := muGamma (J := JS) A F)
    (scaledRect_valueObj_isomorphic (G := G) (JG := JG) interpret hv hV hcS hσ₀))


include interpret affine hmul laws sat neg hres trace cells smooth separate witness omin constRank
  balNeg avoid lang hv hs pull g agrees units clamp powers base qe pd prim baseRes rep balPt reflect
  decomp in
/-- The identity `coverWeight X = res [X]` passes to isomorphic residue objects. -/
theorem coverWeight_res_of_iso {k : ℕ} {X Y : MuGammaRVObject M₀ S k} (hX : X.IsResidue)
    (hY : Y.IsResidue) (h : X.Isomorphic Y)
    (hYw : coverWeight interpret sat neg res val hv hs powers reflect decomp Y =
      res ((muGammaRES M₀ S).cls (⟨Y, hY⟩ : (muGammaRES M₀ S).Obj k))) :
    coverWeight interpret sat neg res val hv hs powers reflect decomp X =
      res ((muGammaRES M₀ S).cls (⟨X, hX⟩ : (muGammaRES M₀ S).Obj k)) := by
  rw [coverWeight_iso interpret affine hmul laws sat neg hres trace cells smooth Tsec separate
      witness omin constRank res val balNeg avoid lang hv hs pull g agrees units clamp powers base
      qe pd B prim baseRes rep balPt reflect decomp h, hYw,
    GradedScissors.cls_eq_of_iso (C := muGammaRES M₀ S) (U := ⟨X, hX⟩) (V := ⟨Y, hY⟩) h]

include interpret affine hmul laws sat neg hres trace cells smooth separate witness omin constRank
  balNeg avoid lang hv hs pull g agrees units clamp powers base qe pd prim baseRes rep balPt reflect
  decomp hcomm in
/-- The identity `coverWeight X = res [X]` holds for a residue object as soon as it holds for the
pieces of a definable finite partition. -/
theorem coverWeight_res_of_partition {k : ℕ} {X : MuGammaRVObject M₀ S k} (hX : X.IsResidue)
    (n : ℕ) (Q : Fin n → Set (Fin X.arity → RV0 O)) (hQ : ∀ i, isRVSet M₀ S (Q i))
    (hdisj : Pairwise fun i j => Disjoint (Q i) (Q j)) (hcover : ⋃ i, Q i = X.carrier)
    (hgood : ∀ i, coverWeight interpret sat neg res val hv hs powers reflect decomp
        (X.restrict (Q i) (hQ i) (hcover ▸ subset_iUnion Q i)) =
      res ((muGammaRES M₀ S).cls (resRestrict X hX (Q i) (hQ i) (hcover ▸ subset_iUnion Q i)))) :
    coverWeight interpret sat neg res val hv hs powers reflect decomp X =
      res ((muGammaRES M₀ S).cls (⟨X, hX⟩ : (muGammaRES M₀ S).Obj k)) := by
  rw [← coverLift_cls interpret affine hmul laws sat neg hres trace cells smooth Tsec separate
      witness omin constRank res val balNeg avoid lang hv hs pull g agrees units clamp powers base
      qe pd B prim baseRes rep balPt reflect decomp hcomm X,
    cls_rv_partition laws sat n X Q hQ hdisj hcover, map_sum,
    cls_res_partition laws sat n X hX Q hQ hdisj hcover, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coverLift_cls]
  exact hgood i

include interpret affine hmul laws sat neg hres trace cells smooth separate witness omin constRank
  balNeg avoid lang hv hs pull g agrees units clamp powers base qe pd prim baseRes rep balPt reflect
  decomp balPoint in
/-- **A residue object with an injective label, a constant volume form and constant signed values
of the label has the weight of its class.** It is isomorphic to the image of its label, a scaled
residue set over a point of the base. -/
theorem coverWeight_res_piece {k : ℕ} {Z : MuGammaRVObject M₀ S k} (hZ : Z.IsResidue)
    (hinj : Function.Injective fun x : Z.carrier => (Z.label x : Fin k → RV0 O))
    (hconst : ∀ x y : Z.carrier, Z.form x = Z.form y ∧
      (fun j => lab (Z.label x j)) = fun j => lab (Z.label y j)) :
    coverWeight interpret sat neg res val hv hs powers reflect decomp Z =
      res ((muGammaRES M₀ S).cls (⟨Z, hZ⟩ : (muGammaRES M₀ S).Obj k)) := by
  classical
  rcases Z.carrier.eq_empty_or_nonempty with hempty | ⟨x₀, hx₀⟩
  · rw [coverWeight_empty interpret affine hmul laws sat neg hres trace cells smooth Tsec separate
      witness omin constRank res val balNeg avoid lang hv hs pull g agrees units clamp powers base
      qe pd B prim baseRes rep balPt reflect decomp hempty,
      GradedScissors.cls_eq_zero (C := muGammaRES M₀ S) (U := ⟨Z, hZ⟩) hempty, map_zero]
  let Bl : Set (Fin k → RV0 O) := range fun x : Z.carrier => (Z.label x : Fin k → RV0 O)
  have hB : isRVSet M₀ S Bl := definable_range_of_rvGraph Z.label Z.graph
  have hnzB : ∀ y ∈ Bl, ∀ i, y i ≠ 0 := by
    rintro _ ⟨x, rfl⟩ i
    exact label_ne_zero Z.toRVObject x i
  -- a point of the image of the label over the base
  obtain ⟨c, ⟨x₂, rfl⟩, hcS⟩ := witness Bl hB ⟨_, ⟨x₀, hx₀⟩, rfl⟩
  have hc0 : ∀ i, (Z.label x₂ : Fin k → RV0 O) i ≠ 0 := label_ne_zero Z.toRVObject x₂
  have hlab : ∀ y ∈ Bl, ∀ i, lab (y i) = lab ((Z.label x₂ : Fin k → RV0 O) i) := by
    rintro _ ⟨x, rfl⟩ i
    exact congrFun (hconst x x₂).2 i
  have hφ : ∀ y ∈ Bl, Z.imageForm y = Z.form x₂ := by
    rintro _ ⟨x, rfl⟩
    rw [Z.imageForm_label hinj x]
    exact (hconst x x₂).1
  -- a point over the base with the signed value of the volume form
  have hG : isRVSet M₀ S {w : Fin Z.arity ⊕ Fin 1 → RV0 O | ∃ x : Z.carrier,
      x.val = w ∘ Sum.inl ∧ signedValue O hO.out (w (.inr 0)) = Z.form x} := Z.form_graph
  have hD := isRVSet_project (M := M₀) (S := S) (isRVSet_precomp (M := M₀) (S := S)
    (Sum.swap : Fin Z.arity ⊕ Fin 1 → Fin 1 ⊕ Fin Z.arity) hG)
  obtain ⟨s0, hs0⟩ := exists_signedValue_eq (O := O) (Z.form x₂)
  obtain ⟨w, ⟨y, x, -, hxw⟩, hw⟩ := witness _ hD ⟨fun _ => s0, x₂.val, x₂, rfl, hs0⟩
  change signedValue O hO.out (w 0) = (Z.form x : WithZero (SignedValueGroup O)) at hxw
  obtain ⟨hw0, hwl⟩ := signedValue_eq_coe_iff.mp hxw
  have hwφ : lab (w 0) = Z.form x₂ := hwl.trans (hconst x x₂).1
  let t₀ : RV0 O := w 0 * ∏ i, (Z.label x₂ : Fin k → RV0 O) i
  have ht₀ : t₀ ∈ S.carrier .rv :=
    mul_mem_base (hw 0) (Finset.prod_induction _ (· ∈ S.carrier .rv) (fun _ _ => mul_mem_base)
      one_mem_base fun i _ => hcS i)
  have ht₀0 : t₀ ≠ 0 :=
    mul_ne_zero hw0 (Finset.prod_ne_zero_iff.mpr fun i _ => hc0 i)
  have hσt : lab t₀ = Z.form x₂ * ∏ i, lab ((Z.label x₂ : Fin k → RV0 O) i) := by
    rw [signedLabel_mul O hO.out hw0 (Finset.prod_ne_zero_iff.mpr fun i _ => hc0 i),
      signedLabel_prod _ fun i _ => hc0 i, hwφ]
  refine coverWeight_res_of_iso interpret affine hmul laws sat neg hres trace cells smooth Tsec
    separate witness omin constRank res val balNeg avoid lang hv hs pull g agrees units clamp powers
    base qe pd B prim baseRes rep balPt reflect decomp hZ
    (ofSet_isResidue_of_lab hB hnzB Z.imageForm (Z.isRVSet_imageForm hinj) hlab)
    (isomorphic_ofSet_imageForm laws sat Z hinj) ?_
  exact coverWeight_scaled interpret affine hmul laws sat neg hres trace cells smooth Tsec separate
    witness omin constRank res val balNeg avoid lang hv hs pull g agrees units clamp powers base qe
    pd B prim baseRes rep balPt reflect decomp balPoint hB hnzB Z.imageForm
    (Z.isRVSet_imageForm hinj)
    hcS hc0 hlab hφ ht₀ ht₀0 hσt

include interpret affine hmul laws sat neg hres trace cells smooth separate witness omin constRank
  balNeg avoid lang hv hs pull g agrees units clamp powers base qe pd prim baseRes rep balPt reflect
  decomp hcomm balPoint in
/-- **The weight of a residue object is the image of its class in `K₊ μΓRES[*]`.** -/
theorem coverWeight_residue {k : ℕ} (X : MuGammaRVObject M₀ S k) (hX : X.IsResidue) :
    coverWeight interpret sat neg res val hv hs powers reflect decomp X =
      res ((muGammaRES M₀ S).cls (⟨X, hX⟩ : (muGammaRES M₀ S).Obj k)) := by
  obtain ⟨n, Q, hQ, hdisj, hcover, hconst⟩ := exists_formLabel_partition Tsec separate witness X hX
  refine coverWeight_res_of_partition interpret affine hmul laws sat neg hres trace cells smooth
    Tsec separate witness omin constRank res val balNeg avoid lang hv hs pull g agrees units clamp
    powers base qe pd B prim baseRes rep balPt reflect decomp hcomm hX n Q hQ hdisj hcover
    fun i => ?_
  let Xi := X.restrict (Q i) (hQ i) (hcover ▸ subset_iUnion Q i)
  have hXi : Xi.IsResidue := MuGammaRVObject.restrict_isResidue hX _ _ _
  let _ := rvLinearOrder O hO.out
  let lt (x y : Fin Xi.arity → RV0 O) := toLex x < toLex y
  have hlt := canonical_lex_definable (J := J) O hO.out P S (n := Xi.arity)
  obtain ⟨N, hdisjT, hcoverT⟩ := Xi.tag_partition lt (fun D hD hanti hne => sat D hD hanti hne)
  have hT (t : Fin N) : isRVSet M₀ S (Xi.tagPiece lt t.val) := Xi.tagPiece_definable lt hlt t.val
  refine coverWeight_res_of_partition interpret affine hmul laws sat neg hres trace cells smooth
    Tsec separate witness omin constRank res val balNeg avoid lang hv hs pull g agrees units clamp
    powers base qe pd B prim baseRes rep balPt reflect decomp hcomm hXi N _ hT hdisjT hcoverT
    fun t => ?_
  refine coverWeight_res_piece interpret affine hmul laws sat neg hres trace cells smooth Tsec
    separate witness omin constRank res val balNeg avoid lang hv hs pull g agrees units clamp powers
    base qe pd B prim baseRes rep balPt reflect decomp balPoint _ ?_ fun x y => ?_
  · exact Xi.tagPiece_injective lt (fun a b => lt_trans a b) (fun _ => lt_irrefl _)
      (fun a b ne => lt_or_gt_of_ne (fun he => ne (toLex.injective he))) t.val
  · have hx : x.val ∈ Q i := (hcoverT ▸ subset_iUnion _ t) x.property
    have hy : y.val ∈ Q i := (hcoverT ▸ subset_iUnion _ t) y.property
    exact hconst i ⟨x.val, _⟩ ⟨y.val, _⟩ hx hy

include interpret affine hmul laws sat neg hres trace cells smooth separate witness omin constRank
  balNeg avoid lang hv hs pull g agrees units clamp powers base qe pd prim baseRes rep balPt reflect
  decomp hcomm balPoint in
/-- **The left inverse is the identity on `K₊ μΓRES[*]`**: `coverLift` composed with the inclusion
`K₊ μΓRES[*] → K₊ μΓRV[*]` is the given homomorphism `res`. -/
theorem coverLift_residue :
    (coverLift interpret affine hmul laws sat neg hres trace cells smooth Tsec separate witness omin
      constRank res val balNeg avoid lang hv hs pull g agrees units clamp powers base qe pd B prim
      baseRes rep balPt reflect decomp hcomm).comp
        (GradedScissors.fullInclusion (muGammaRV M₀ S) (fun U => MuGammaRVObject.IsResidue U)) =
      res :=
  GradedScissors.semiringHom_ext _ fun U => by
    rw [RingHom.comp_apply, GradedScissors.fullInclusion_cls, coverLift_cls]
    exact coverWeight_residue interpret affine hmul laws sat neg hres trace cells smooth Tsec
      separate witness omin constRank res val balNeg avoid lang hv hs pull g agrees units clamp
      powers base qe pd B prim baseRes rep balPt reflect decomp hcomm balPoint U.1 U.2

end ResidueWeight

end IntegrationTCVF.Section3
