module

public import TCVFSection3.ResidueCommutative
public import TCVFSection3.GammaToRV
public import Section4.UnaryRemainders
public import Section4.ResidueBaseValues
import all Section4.ValuePullback

/-!
# Remark 3.18 · The restriction `K₊ μΓ^c[*] → K₊ μΓRES[*]`

For a finite object `(I, ω)` of `μΓ^c[k]` the pullback `I^♯` is a residue object, so the
homomorphism `K₊ μΓ[*] → K₊ μΓRV[*]` of Remark 3.18 restricts to `K₊ μΓ^c[*] → K₊ μΓRES[*]`.

Every point `α` of a finite definable set in `Γ^k` is definable (`definable_singleton_of_finite`:
a nonempty definable set has a point `vrv(t)` with `t` over the base, whose values are in the
value group of the base). So a finite object is the disjoint union of its points, and its image is
the sum of the classes of the *atoms* `({α}^♯, ω(α))` (`atomObject`). Two atoms `{α}`, `{β}` of
positive degree with `|ω(α) Π α| = |σ(β) Π β|` have the same class in `K₊ μΓRES[k]`
(`cls_atom_eq`): the coordinatewise multiplication by `b / a`, for points `a ∈ α^♯` and
`b ∈ β^♯` over the base, is an isomorphism onto `({β}^♯, ±σ(β))`, and the sign is absorbed since
`[-1]` acts as the identity in positive degree.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
open GeneralizedEuler.Section5 ValueObject FirstOrder Set

set_option backward.isDefEq.respectTransparency false

variable {K F : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]

/-! ### Definable points of finite definable sets in `Γ^k` -/

section Points

variable [Field F] [Module F (Additive O.ValueGroupˣ)]
  {J JG JS : Language} [J.Structure K] [J.Structure (Residue O)] [JG.Structure O.ValueGroupˣ]
  [JS.Structure (SignedValueGroup O)] {P : F → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}
  {G : Submodule F (Additive O.ValueGroupˣ)} {A : Set (SignedValueGroup O)}

local instance finiteRestrictionAdditiveStructure : JG.Structure (Additive O.ValueGroupˣ) :=
  inferInstanceAs (JG.Structure O.ValueGroupˣ)

local instance finiteRestrictionSignedStructure :
    JS.Structure (SignTypeˣ × Additive O.ValueGroupˣ) :=
  inferInstanceAs (JS.Structure (SignedValueGroup O))

variable (interpret : SignedInterpretation (J := JG) (H := JS) (G : Set (Additive O.ValueGroupˣ)) A)
  (defSharp : ∀ {k} {D : Set (Fin k → SignedValueGroup O)}, A.Definable JS D →
    isRVSet (canonicalStructure (L := J) O hO.out P) S
      (sharp (canonicalStructure (L := J) O hO.out P) (signedLabel O hO.out) D))
  (witness : ∀ {n} (D : Set (Fin n → RV0 O)),
    isRVSet (canonicalStructure (L := J) O hO.out P) S D → D.Nonempty →
    ∃ x ∈ D, ∀ i, x i ∈ S.carrier .rv)
  (base : ∀ t : S.carrier .rv, Additive.ofMul (RVValueSection.valueCoordinate t.val) ∈ G)

include interpret defSharp witness base in
/-- A nonempty definable set in `Γ^k` has a definable point (the first paper's proof of its
Lemma 4.15 for finite sets). -/
theorem exists_definable_point {k : ℕ} {D : Set (Fin k → SignedValueGroup O)}
    (hD : A.Definable JS D) (hne : D.Nonempty) :
    ∃ x ∈ D, A.Definable JS ({x} : Set (Fin k → SignedValueGroup O)) := by
  obtain ⟨a, ha⟩ := hne
  choose t nt ht using fun i => signedLabel_rep O hO.out (a i)
  have eq : signedLabel O hO.out ∘ t = a := funext ht
  obtain ⟨y, ⟨ny, hy⟩, old⟩ := witness _ (defSharp hD) ⟨t, nt, eq ▸ ha⟩
  refine ⟨_, hy, old_signed_tuple_definable G A interpret _ (fun i => ?_)⟩
  have vEq : (signedLabel O hO.out (y i)).2 = RVValueSection.valueCoordinate (y i) := by
    apply Units.ext
    rw [RVValueSection.coe_valueCoordinate (ny i), unsignedValue_of_signedLabel O hO.out _ (ny i)]
  exact vEq.symm ▸ base ⟨y i, old i⟩

include interpret defSharp witness base in
/-- Every point of a finite definable set in `Γ^k` is definable. -/
theorem definable_singleton_of_finite {k : ℕ} {D : Set (Fin k → SignedValueGroup O)}
    (hD : A.Definable JS D) (fin : D.Finite) {α : Fin k → SignedValueGroup O} (hα : α ∈ D) :
    A.Definable JS ({α} : Set (Fin k → SignedValueGroup O)) := by
  induction hn : D.ncard using Nat.strong_induction_on generalizing D with
  | h n ih =>
    obtain ⟨x, hx, hxdef⟩ := exists_definable_point interpret defSharp witness base hD ⟨α, hα⟩
    by_cases hax : α = x
    · exact hax ▸ hxdef
    · exact ih _ (hn ▸ Set.ncard_sdiff_singleton_lt_of_mem hx fin) (Set.Definable.sdiff hD hxdef)
        (fin.sdiff) ⟨hα, hax⟩ rfl

end Points

/-! ### Coordinatewise scaling -/

section Scaling

variable {J : Language} [J.Structure K] [J.Structure (Residue O)] {E : Type*}
  {P : E → RV0 O → RV0 O} {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}

/-- Coordinatewise multiplication by nonzero elements has the identity matrix as normalized
partial derivatives. -/
theorem hasNormalizedPartials_scale {n : ℕ} (c : Fin n → RV0 O) (hc : ∀ i, c i ≠ 0)
    {u : Fin n → RV0 O} (hu : ∀ i, u i ≠ 0) :
    HasNormalizedPartials O (fun t i => c i * t i) u 1 := by
  intro i j
  have key : (fun s : Residue O => rvResidue O ((fun (t : Fin n → RV0 O) i => c i * t i)
      (normalizedChart O u (Function.update 1 j s)) i / (fun (t : Fin n → RV0 O) i => c i * t i) u i)) =
      fun s => Function.update (1 : Fin n → Residue O) j s i := by
    funext s
    simp only [normalizedChart]
    rw [← mul_assoc (G := RV0 O), rv_mul_div_cancel_left O (mul_ne_zero (hc i) (hu i)),
      rvResidue_residueRV]
  rw [key]
  by_cases h : i = j
  · subst h
    simp only [Function.update_self, Matrix.one_apply_eq]
    exact hasOrderDerivativeAt_of_hasOrderDerivAt (hasOrderDerivAt_id' (1 : Residue O))
  · simp only [Function.update_of_ne h, Pi.one_apply, Matrix.one_apply_ne h]
    exact hasOrderDerivativeAt_of_hasOrderDerivAt (hasOrderDerivAt_const (1 : Residue O) 1)

/-- The graph of the coordinatewise multiplication by `b / a`, for `a`, `b` over the base, is
definable. -/
theorem isRVSet_mapGraph_scale {n : ℕ} (a b : Fin n → RV0 O) (ha : ∀ i, a i ∈ S.carrier .rv)
    (hb : ∀ i, b i ∈ S.carrier .rv) (hb0 : ∀ i, b i ≠ 0) :
    isRVSet (canonicalStructure (L := J) O hO.out P) S
      (mapGraph fun (t : Fin n → RV0 O) i => b i / a i * t i) := by
  have hdiag : isRVSet (canonicalStructure (L := J) O hO.out P) S
      {u : Fin n ⊕ Fin n → RV0 O | ∀ j, u (Sum.inr j) = u (Sum.inl j)} := by
    have := isRVSet_iInter (S := S) fun j : Fin n => isRVSet_eq (S := S) (Sum.inr j : Fin n ⊕ Fin n)
      (Sum.inl j)
    convert this using 1
    ext u
    simp only [mem_ofPred_eq, mem_iInter]
  have h := isRVSet_div_preimage hdiag (Sum.elim a b) (fun l => by cases l <;> simp [ha, hb])
  convert h using 1
  ext w
  simp only [mapGraph, mem_ofPred_eq, funext_iff, Function.comp_apply, Sum.elim_inl, Sum.elim_inr]
  refine forall_congr' fun j => ?_
  have e : b j / a j * w (Sum.inl j) = w (Sum.inl j) / a j * b j := by
    rw [div_mul_eq_mul_div (α := RV0 O), mul_comm (G := RV0 O) (b j),
      mul_div_right_comm (α := RV0 O)]
  rw [e, div_eq_iff (G₀ := RV0 O) (hb0 j)]

variable (laws : OrdinaryRVProjectionLaws (canonicalStructure (L := J) O hO.out P))
  (sat : RVCountableSaturation S)

/-- The bijection `t ↦ (c_i t_i)_i` between sets of `RV^n`, for nonzero `c_i`. -/
@[expose]
def scaleEquiv {n : ℕ} {A B : Set (Fin n → RV0 O)} (c : Fin n → RV0 O) (hc0 : ∀ i, c i ≠ 0)
    (hmap : ∀ t, t ∈ A ↔ (fun i => c i * t i) ∈ B) : A ≃ B where
  toFun t := ⟨fun i => c i * t.val i, (hmap t.val).mp t.property⟩
  invFun u := ⟨fun i => (c i)⁻¹ * u.val i, (hmap _).mpr (by
    convert u.property using 1
    exact funext fun i => mul_inv_cancel_left₀ (G₀ := RV0 O) (hc0 i) _)⟩
  left_inv t := Subtype.ext (funext fun i => inv_mul_cancel_left₀ (G₀ := RV0 O) (hc0 i) _)
  right_inv u := Subtype.ext (funext fun i => mul_inv_cancel_left₀ (G₀ := RV0 O) (hc0 i) _)

/-- The graph of a coordinatewise multiplication between definable sets is definable. -/
theorem definable_scaleEquiv {n : ℕ} {A B : Set (Fin n → RV0 O)}
    (hA : isRVSet (canonicalStructure (L := J) O hO.out P) S A)
    (c : Fin n → RV0 O) (hc0 : ∀ i, c i ≠ 0)
    (hgraph : isRVSet (canonicalStructure (L := J) O hO.out P) S
      (mapGraph fun (t : Fin n → RV0 O) i => c i * t i))
    (hmap : ∀ t, t ∈ A ↔ (fun i => c i * t i) ∈ B) :
    SortedDefinableOver (canonicalStructure (L := J) O hO.out P) S.carrier
      (rvGraph (X := CanonicalSort O) fun x : A =>
        ((scaleEquiv c hc0 hmap x).val : Fin n → RV0 O)) := by
  have h := isRVSet_inter (isRVSet_precomp (M := canonicalStructure (L := J) O hO.out P)
    (S := S) Sum.inl hA) hgraph
  unfold isRVSet at h
  convert h using 1
  ext a
  constructor
  · rintro ⟨x, hx, hFx⟩
    refine ⟨show a .rv ∘ Sum.inl ∈ A from hx ▸ x.property, ?_⟩
    show a .rv ∘ Sum.inr = fun i => c i * (a .rv ∘ Sum.inl) i
    rw [← hFx, ← hx]
    rfl
  · rintro ⟨h1, h2⟩
    exact ⟨⟨_, h1⟩, rfl, (show a .rv ∘ Sum.inr = _ from h2).symm⟩

include laws sat in
/-- A coordinatewise multiplication `c` between objects with the identity labels, under which the
volume forms satisfy the identity of Definition 3.10 with the sign `+`, is an isomorphism. -/
theorem isomorphic_of_scale {n : ℕ} {A B : Set (Fin n → RV0 O)}
    (hA : isRVSet (canonicalStructure (L := J) O hO.out P) S A)
    (hB : isRVSet (canonicalStructure (L := J) O hO.out P) S B)
    (hnzA : ∀ x ∈ A, ∀ i, x i ≠ 0) (hnzB : ∀ x ∈ B, ∀ i, x i ≠ 0)
    (ω : A → SignedValueGroup O)
    (hω : SortedDefinableOver (canonicalStructure (L := J) O hO.out P) S.carrier (gammaGraph ω))
    (σ : B → SignedValueGroup O)
    (hσ : SortedDefinableOver (canonicalStructure (L := J) O hO.out P) S.carrier (gammaGraph σ))
    (c : Fin n → RV0 O) (hc0 : ∀ i, c i ≠ 0)
    (hgraph : isRVSet (canonicalStructure (L := J) O hO.out P) S
      (mapGraph fun (t : Fin n → RV0 O) i => c i * t i))
    (hmap : ∀ t, t ∈ A ↔ (fun i => c i * t i) ∈ B)
    (hform : ∀ x : A, ω x = σ ⟨fun i => c i * x.val i, (hmap x.val).mp x.property⟩ *
      valueJacobian O (fun i => signedLabel O hO.out (x.val i))
        (fun i => signedLabel O hO.out (c i * x.val i))) :
    (⟨setRVObject A hA hnzA, ω, hω⟩ : MuGammaRVObject (canonicalStructure (L := J) O hO.out P) S n).Isomorphic
      (⟨setRVObject B hB hnzB, σ, hσ⟩ : MuGammaRVObject (canonicalStructure (L := J) O hO.out P) S n) := by
  let Fe : A ≃ B := scaleEquiv c hc0 hmap
  refine MuGammaRVObject.isomorphic_of_graph laws sat _ _ Fe
    (definable_scaleEquiv hA c hc0 hgraph hmap) (fun t i => c i * t i)
    (fun x => rfl) (fun _ => 1) (fun _ => 1)
    (fun x _ => hasNormalizedPartials_scale c hc0 (hnzA x.val x.property)) (fun x _ => ?_)
    (fun x => ?_)
  · rw [Matrix.det_one, residueRV_one, map_one, map_one]
    exact WithZero.coe_one.symm
  · change ω x = σ (Fe x) * _ * signElement O 1
    rw [map_one, mul_one]
    exact hform x

end Scaling

/-! ### Atoms -/

section Atoms

variable [Field F] {J JS : Language} [J.Structure K] [J.Structure (Residue O)]
  [JS.Structure (SignedValueGroup O)] {P : F → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)} {A : Set (SignedValueGroup O)}
  (defSharp : ∀ {k} {D : Set (Fin k → SignedValueGroup O)}, A.Definable JS D →
    isRVSet (canonicalStructure (L := J) O hO.out P) S
      (sharp (canonicalStructure (L := J) O hO.out P) (signedLabel O hO.out) D))

/-- The atom `({α}^♯, id, ω)` of `μΓRV[k]`, for a definable point `α` of `Γ^k`. -/
@[expose]
def atomObject {k : ℕ} {α : Fin k → SignedValueGroup O}
    (hα : A.Definable JS ({α} : Set (Fin k → SignedValueGroup O))) (ω : SignedValueGroup O)
    (hω : A.Definable JS {v : Fin (k + 1) → SignedValueGroup O |
      ∃ x : ({α} : Set (Fin k → SignedValueGroup O)), x.val = Fin.init v ∧
        v (Fin.last k) = (fun _ => ω) x}) :
    MuGammaRVObject (canonicalStructure (L := J) O hO.out P) S k :=
  sharpObject defSharp hα (fun _ => ω) hω

omit [Field F] in
theorem atomObject_isResidue {k : ℕ} {α : Fin k → SignedValueGroup O}
    (hα : A.Definable JS ({α} : Set (Fin k → SignedValueGroup O))) (ω : SignedValueGroup O)
    (hω : A.Definable JS {v : Fin (k + 1) → SignedValueGroup O |
      ∃ x : ({α} : Set (Fin k → SignedValueGroup O)), x.val = Fin.init v ∧
        v (Fin.last k) = (fun _ => ω) x}) :
    (atomObject defSharp hα ω hω).IsResidue :=
  (rvObject_isResidue_iff _ _ _ (atomObject defSharp hα ω hω).toRVObject).mpr
    ((Set.finite_singleton α).subset (by rintro _ ⟨x, rfl⟩; exact x.property.2))

omit [Field F] in
theorem atomObject_form {k : ℕ} {α : Fin k → SignedValueGroup O}
    (hα : A.Definable JS ({α} : Set (Fin k → SignedValueGroup O))) (ω : SignedValueGroup O)
    (hω : A.Definable JS {v : Fin (k + 1) → SignedValueGroup O |
      ∃ x : ({α} : Set (Fin k → SignedValueGroup O)), x.val = Fin.init v ∧
        v (Fin.last k) = (fun _ => ω) x})
    (x : (atomObject defSharp hα ω hω).carrier) : (atomObject defSharp hα ω hω).form x = ω :=
  (sharpObject_form defSharp hα (fun _ => ω) hω x).trans (sharpForm_of_mem _ x.property.2)

omit [Field F] in
/-- The signed values of a scaled tuple. -/
theorem signedLabel_scale {a b t : RV0 O} (ha : a ≠ 0) (hb : b ≠ 0) (ht : t ≠ 0) :
    signedLabel O hO.out (b / a * t) =
      signedLabel O hO.out b * (signedLabel O hO.out a)⁻¹ * signedLabel O hO.out t := by
  have hba : b / a ≠ 0 := div_ne_zero (G₀ := RV0 O) hb ha
  rw [signedLabel_mul O hO.out hba ht, div_eq_mul_inv (G := RV0 O),
    signedLabel_mul_inv O hO.out hb ha]

variable (laws : OrdinaryRVProjectionLaws (canonicalStructure (L := J) O hO.out P))
  (sat : RVCountableSaturation S)
  (witness : ∀ {n} (D : Set (Fin n → RV0 O)),
    isRVSet (canonicalStructure (L := J) O hO.out P) S D → D.Nonempty →
    ∃ x ∈ D, ∀ i, x i ∈ S.carrier .rv)

include defSharp witness in
omit [Field F] in
/-- The pullback of a definable point has a point over the base. -/
theorem exists_base_point_sharp {k : ℕ} {α : Fin k → SignedValueGroup O}
    (hα : A.Definable JS ({α} : Set (Fin k → SignedValueGroup O))) :
    ∃ a ∈ sharp (canonicalStructure (L := J) O hO.out P) (signedLabel O hO.out)
      ({α} : Set (Fin k → SignedValueGroup O)), ∀ i, a i ∈ S.carrier .rv := by
  choose t nt ht using fun i => signedLabel_rep O hO.out (α i)
  exact witness _ (defSharp hα) ⟨t, nt, funext ht⟩

include laws sat witness in
omit [Field F] in
/-- Two atoms with volume forms `ω`, `σ'` satisfying `ω = σ' · jcb_Γ` are isomorphic by a
coordinatewise multiplication. The target is any object on `{β}^♯` with the identity label and
the constant volume form `σ'`. -/
theorem atomObject_isomorphic {k : ℕ} {α β : Fin k → SignedValueGroup O}
    (hα : A.Definable JS ({α} : Set (Fin k → SignedValueGroup O)))
    (hβ : A.Definable JS ({β} : Set (Fin k → SignedValueGroup O))) (ω : SignedValueGroup O)
    (hω : A.Definable JS {v : Fin (k + 1) → SignedValueGroup O |
      ∃ x : ({α} : Set (Fin k → SignedValueGroup O)), x.val = Fin.init v ∧
        v (Fin.last k) = (fun _ => ω) x})
    (τ : sharp (canonicalStructure (L := J) O hO.out P) (signedLabel O hO.out)
      ({β} : Set (Fin k → SignedValueGroup O)) → SignedValueGroup O)
    (hτ : SortedDefinableOver (canonicalStructure (L := J) O hO.out P) S.carrier (gammaGraph τ))
    (σ' : SignedValueGroup O) (hτσ : ∀ y, τ y = σ') (h : ω = σ' * valueJacobian O α β) :
    (atomObject defSharp hα ω hω).Isomorphic
      (⟨setRVObject _ (defSharp hβ) sharp_nonzero, τ, hτ⟩ :
        MuGammaRVObject (canonicalStructure (L := J) O hO.out P) S k) := by
  obtain ⟨a, ⟨ha0, hal⟩, ha⟩ := exists_base_point_sharp defSharp witness hα
  obtain ⟨b, ⟨hb0, hbl⟩, hb⟩ := exists_base_point_sharp defSharp witness hβ
  have hal' (i : Fin k) : signedLabel O hO.out (a i) = α i := congrFun hal i
  have hbl' (i : Fin k) : signedLabel O hO.out (b i) = β i := congrFun hbl i
  have hc0 (i : Fin k) : b i / a i ≠ 0 := div_ne_zero (G₀ := RV0 O) (hb0 i) (ha0 i)
  have hmap (t : Fin k → RV0 O) :
      t ∈ sharp (canonicalStructure (L := J) O hO.out P) (signedLabel O hO.out)
          ({α} : Set (Fin k → SignedValueGroup O)) ↔
        (fun i => b i / a i * t i) ∈ sharp (canonicalStructure (L := J) O hO.out P)
          (signedLabel O hO.out) ({β} : Set (Fin k → SignedValueGroup O)) := by
    constructor
    · rintro ⟨ht0, htl⟩
      refine ⟨fun i => mul_ne_zero (hc0 i) (ht0 i), funext fun i => ?_⟩
      change signedLabel O hO.out (b i / a i * t i) = β i
      have htl' : signedLabel O hO.out (t i) = α i := congrFun htl i
      rw [signedLabel_scale (ha0 i) (hb0 i) (ht0 i), hal', hbl', htl', inv_mul_cancel_right]
    · rintro ⟨ht0, htl⟩
      have ht0' (i : Fin k) : t i ≠ 0 := right_ne_zero_of_mul (ht0 i)
      refine ⟨ht0', funext fun i => ?_⟩
      have e : β i * (α i)⁻¹ * signedLabel O hO.out (t i) = β i := by
        have h2 : signedLabel O hO.out (b i / a i * t i) = β i := congrFun htl i
        rwa [signedLabel_scale (ha0 i) (hb0 i) (ht0' i), hal', hbl'] at h2
      change signedLabel O hO.out (t i) = α i
      rw [eq_inv_mul_of_mul_eq e, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
  refine isomorphic_of_scale laws sat (defSharp hα) (defSharp hβ) sharp_nonzero sharp_nonzero
    (atomObject defSharp hα ω hω).form (atomObject defSharp hα ω hω).form_graph τ hτ
    (fun i => b i / a i) hc0 (isRVSet_mapGraph_scale a b ha hb hb0) hmap (fun x => ?_)
  rw [atomObject_form, hτσ, h]
  congr 1
  congr 1
  · funext i
    exact (congrFun x.property.2 i).symm
  · funext i
    have hy := (hmap x.val).mp x.property
    exact ((congrFun hy.2 i).trans rfl).symm

/-- In a commutative group, `ω p (σ q)⁻¹ = e` gives `ω = σ e (p⁻¹ q)`. -/
theorem form_eq_of_weight {Γ' : Type*} [CommGroup Γ'] {ω σ p q e : Γ'}
    (h : ω * p * (σ * q)⁻¹ = e) : ω = σ * e * (p⁻¹ * q) := by
  have h' : ω * p = e * (σ * q) := mul_inv_eq_iff_eq_mul.mp h
  calc ω = ω * p * p⁻¹ := (mul_inv_cancel_right ω p).symm
    _ = e * (σ * q) * p⁻¹ := by rw [h']
    _ = σ * e * (p⁻¹ * q) := by simp only [mul_comm, mul_left_comm, mul_assoc]

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- An element of the signed value group with value `1` is `±1`. -/
theorem eq_one_or_signElement_of_snd {s : SignedValueGroup O} (hs : s.2 = 1) :
    s = 1 ∨ s = signElement O (-1) := by
  rcases signUnit_cases s.1 with h | h
  · exact Or.inl (Prod.ext h hs)
  · exact Or.inr (Prod.ext (h.trans rfl) hs)

variable (neg : rv O (-1) ∈ S.carrier .rv) (hres : ResidueFieldQE O J)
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

include laws sat witness neg hres trace cells smooth separate in
omit [Field F] in
/-- **Atoms of positive degree with the same weight `|ω Π α|` have the same class** in
`K₊ μΓRES[k]`. -/
theorem cls_atom_eq {k : ℕ} (hk : 0 < k) {α β : Fin k → SignedValueGroup O}
    (hα : A.Definable JS ({α} : Set (Fin k → SignedValueGroup O)))
    (hβ : A.Definable JS ({β} : Set (Fin k → SignedValueGroup O))) (ω σ : SignedValueGroup O)
    (hω : A.Definable JS {v : Fin (k + 1) → SignedValueGroup O |
      ∃ x : ({α} : Set (Fin k → SignedValueGroup O)), x.val = Fin.init v ∧
        v (Fin.last k) = (fun _ => ω) x})
    (hσ : A.Definable JS {v : Fin (k + 1) → SignedValueGroup O |
      ∃ x : ({β} : Set (Fin k → SignedValueGroup O)), x.val = Fin.init v ∧
        v (Fin.last k) = (fun _ => σ) x})
    (habs : (ω * ∏ i, α i).2 = (σ * ∏ i, β i).2) :
    (muGammaRES (canonicalStructure (L := J) O hO.out P) S).cls
        (⟨atomObject defSharp hα ω hω, atomObject_isResidue defSharp hα ω hω⟩ :
          (muGammaRES (canonicalStructure (L := J) O hO.out P) S).Obj k) =
      (muGammaRES (canonicalStructure (L := J) O hO.out P) S).cls
        (⟨atomObject defSharp hβ σ hσ, atomObject_isResidue defSharp hβ σ hσ⟩ :
          (muGammaRES (canonicalStructure (L := J) O hO.out P) S).Obj k) := by
  have hs : (ω * (∏ i, α i) * (σ * ∏ i, β i)⁻¹).2 = 1 := by
    rw [Prod.snd_mul (ω * ∏ i, α i), Prod.snd_inv, habs, mul_inv_cancel]
  rcases eq_one_or_signElement_of_snd hs with h1 | h1
  · apply GradedScissors.cls_eq_of_iso (C := muGammaRES (canonicalStructure (L := J) O hO.out P) S)
    refine atomObject_isomorphic defSharp laws sat witness hα hβ ω hω _ _ σ
      (fun y => atomObject_form defSharp hβ σ hσ y) ?_
    have := form_eq_of_weight h1
    rw [this, mul_one]
    rfl
  · have iso := atomObject_isomorphic defSharp laws sat witness hα hβ ω hω
      ((atomObject defSharp hβ σ hσ).negForm neg).form
      ((atomObject defSharp hβ σ hσ).negForm neg).form_graph (σ * signElement O (-1))
      (fun y => by
        change (atomObject defSharp hβ σ hσ).form y * signElement O (-1) = _
        rw [atomObject_form])
      (by
        have := form_eq_of_weight h1
        rw [this]
        rfl)
    have e1 := GradedScissors.cls_eq_of_iso
      (C := muGammaRES (canonicalStructure (L := J) O hO.out P) S)
      (U := ⟨atomObject defSharp hα ω hω, atomObject_isResidue defSharp hα ω hω⟩)
      (V := ⟨(atomObject defSharp hβ σ hσ).negForm neg, atomObject_isResidue defSharp hβ σ hσ⟩)
      iso
    rw [e1]
    exact cls_res_negForm_pos laws sat neg hres trace cells smooth T separate witness hk _
      (atomObject_isResidue defSharp hβ σ hσ)

end Atoms

/-! ### The map on the objects of `μΓ^c` -/

section Map

variable [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Module F (Additive O.ValueGroupˣ)]
  {J JG JS : Language} [J.Structure K] [J.Structure (Residue O)] [JG.Structure O.ValueGroupˣ]
  [JS.Structure (SignedValueGroup O)] {P : F → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}
  {G : Submodule F (Additive O.ValueGroupˣ)} {A : Set (SignedValueGroup O)}
  (defSharp : ∀ {k} {D : Set (Fin k → SignedValueGroup O)}, A.Definable JS D →
    isRVSet (canonicalStructure (L := J) O hO.out P) S
      (sharp (canonicalStructure (L := J) O hO.out P) (signedLabel O hO.out) D))

local instance mapAdditiveStructure : JG.Structure (Additive O.ValueGroupˣ) :=
  inferInstanceAs (JG.Structure O.ValueGroupˣ)

local instance mapSignedStructure : JS.Structure (SignTypeˣ × Additive O.ValueGroupˣ) :=
  inferInstanceAs (JS.Structure (SignedValueGroup O))

/-- The class of the atom `({α}^♯, ω)` in `K₊ μΓRES[k]`, and `0` when `α` or the volume form is
not definable. -/
@[expose]
def atomOf {k : ℕ} (α : Fin k → SignedValueGroup O) (ω : SignedValueGroup O) :
    (muGammaRES (canonicalStructure (L := J) O hO.out P) S).Semiring := by
  classical
  exact if h : A.Definable JS ({α} : Set (Fin k → SignedValueGroup O)) ∧
      A.Definable JS {v : Fin (k + 1) → SignedValueGroup O |
        ∃ x : ({α} : Set (Fin k → SignedValueGroup O)), x.val = Fin.init v ∧
          v (Fin.last k) = (fun _ => ω) x} then
    (muGammaRES (canonicalStructure (L := J) O hO.out P) S).cls
      ⟨atomObject defSharp h.1 ω h.2, atomObject_isResidue defSharp h.1 ω h.2⟩
  else 0

omit [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Module F (Additive O.ValueGroupˣ)] in
theorem atomOf_eq {k : ℕ} {α : Fin k → SignedValueGroup O}
    (hα : A.Definable JS ({α} : Set (Fin k → SignedValueGroup O))) (ω : SignedValueGroup O)
    (hω : A.Definable JS {v : Fin (k + 1) → SignedValueGroup O |
      ∃ x : ({α} : Set (Fin k → SignedValueGroup O)), x.val = Fin.init v ∧
        v (Fin.last k) = (fun _ => ω) x}) :
    atomOf defSharp α ω = (muGammaRES (canonicalStructure (L := J) O hO.out P) S).cls
      ⟨atomObject defSharp hα ω hω, atomObject_isResidue defSharp hα ω hω⟩ := by
  unfold atomOf
  simp only [hα, hω, and_self, ↓reduceDIte]

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- The volume form at a point of an object of `μΓ` is definable on the singleton of the point. -/
theorem definable_formAt_singleton {k : ℕ} (U : MuValueObject (J := JS) A k) (p : U.data.points)
    (hα : A.Definable JS ({p.2.val} : Set (Fin k → SignedValueGroup O))) :
    A.Definable JS {v : Fin (k + 1) → SignedValueGroup O |
      ∃ x : ({p.2.val} : Set (Fin k → SignedValueGroup O)), x.val = Fin.init v ∧
        v (Fin.last k) = (fun _ => U.data.formAt p) x} := by
  have hpre : A.Definable JS ((fun v : Fin (k + 1) → SignedValueGroup O => v ∘ Fin.castSucc) ⁻¹'
      ({p.2.val} : Set (Fin k → SignedValueGroup O))) := hα.preimage_comp Fin.castSucc
  convert (U.form_definable p.1).inter hpre using 1
  ext v
  constructor
  · rintro ⟨x, hx, hv⟩
    have hxv : x.val = p.2.val := x.property
    refine ⟨⟨p.2, hxv.symm.trans hx, hv⟩, ?_⟩
    change Fin.init v = p.2.val
    exact hx.symm.trans hxv
  · rintro ⟨⟨x, hx, hv⟩, hpv⟩
    have hpv' : Fin.init v = p.2.val := hpv
    have hxp : x = p.2 := Subtype.ext (hx.trans hpv')
    refine ⟨⟨p.2.val, rfl⟩, hpv'.symm, ?_⟩
    rw [hv, hxp]
    rfl

/-- Remark 3.18: the image in `K₊ μΓRES[k]` of an object of `μΓ^c[k]`, the sum of the classes of
the atoms at its points. -/
@[expose]
def finiteValue {k : ℕ} (U : MuValueObject (J := JS) A k) :
    (muGammaRES (canonicalStructure (L := J) O hO.out P) S).Semiring :=
  ∑ᶠ p : U.data.points, atomOf defSharp p.2.val (U.data.formAt p)

omit [Field F] [LinearOrder F] [Module F (Additive O.ValueGroupˣ)] [JG.Structure O.ValueGroupˣ]
  [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem finite_points {k : ℕ} {U : MuValueObject (J := JS) A k} (hU : U.IsFinite) :
    Finite U.data.points := by
  have : ∀ t, Finite (U.piece t) := fun t => ((MuValueObject.isFinite_iff U).mp hU t).to_subtype
  change Finite (Σ t, U.piece t)
  infer_instance

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- A set of `Γ`-dimension less than `0` is empty. -/
theorem eq_empty_of_gammaDimLT_zero {n : ℕ} {D : Set (Fin n → SignedValueGroup O)}
    (h : GammaDimLT O D 0) : D = ∅ := by
  by_contra hne
  unfold GammaDimLT projectionDimensionWithBot at h
  simp [hne] at h

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- In degree `0` a morphism of `μΓ` preserves the volume forms. -/
theorem hom_formAt_zero {U V : ValueFormedSet (O := O) 0}
    (Fh : ValueFormedSet.Hom (J := JS) A F U V) (p : U.points) :
    U.formAt p = V.formAt (Fh.toEquiv p) := by
  obtain ⟨N, -, hNdim, hgen⟩ := Fh.generic
  have hp : p.2.val ∉ N p.1 := by
    rw [eq_empty_of_gammaDimLT_zero (hNdim p.1)]
    exact Set.notMem_empty _
  obtain ⟨D, s, -, hs, hform⟩ := hgen p hp
  have hs1 : s = 1 := Units.ext (by rw [hs, Matrix.det_isEmpty, sign_one]; rfl)
  rw [hform, hs1]
  simp [valueJacobian]

/-- `x (a⁻¹ b) a = x b` in a commutative group. -/
theorem mul_inv_mul_mul_cancel {Γ' : Type*} [CommGroup Γ'] (x a b : Γ') :
    x * (a⁻¹ * b) * a = x * b := by
  rw [mul_comm a⁻¹ b, mul_assoc, mul_assoc, inv_mul_cancel, mul_one]

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
omit [IsStrictOrderedRing F] in
/-- A morphism of `μΓ` preserves the weights `|ω(α) Π α|`. -/
theorem hom_weight {k : ℕ} {U V : ValueFormedSet (O := O) k}
    (Fh : ValueFormedSet.Hom (J := JS) A F U V) (p : U.points) :
    (U.formAt p * ∏ i, p.2.val i).2 =
      (V.formAt (Fh.toEquiv p) * ∏ i, (Fh.toEquiv p).2.val i).2 := by
  rw [Prod.snd_mul, Prod.snd_mul, Fh.everywhere p]
  simp only [valueJacobian, Prod.snd_mul, Prod.snd_inv]
  exact mul_inv_mul_mul_cancel _ _ _

variable (interpret : SignedInterpretation (J := JG) (H := JS) (G : Set (Additive O.ValueGroupˣ)) A)
  (laws : OrdinaryRVProjectionLaws (canonicalStructure (L := J) O hO.out P))
  (sat : RVCountableSaturation S)
  (witness : ∀ {n} (D : Set (Fin n → RV0 O)),
    isRVSet (canonicalStructure (L := J) O hO.out P) S D → D.Nonempty →
    ∃ x ∈ D, ∀ i, x i ∈ S.carrier .rv)
  (base : ∀ t : S.carrier .rv, Additive.ofMul (RVValueSection.valueCoordinate t.val) ∈ G)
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

include interpret laws sat witness base neg hres trace cells smooth separate in
/-- Isomorphic objects of `μΓ^c` have the same image. -/
theorem finiteValue_iso {k : ℕ} {U V : MuValueObject (J := JS) A k} (hU : U.IsFinite)
    (hV : V.IsFinite) (h : U.Isomorphic F V) : finiteValue defSharp U = finiteValue defSharp V := by
  obtain ⟨Fh⟩ := h
  unfold finiteValue
  refine (finsum_congr fun p => ?_).trans (finsum_comp_equiv Fh.toEquiv)
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    rw [hom_formAt_zero Fh p]
    congr 1
    exact Subsingleton.elim _ _
  have hα := definable_singleton_of_finite interpret defSharp witness base (U.isDefinable p.1)
    ((MuValueObject.isFinite_iff U).mp hU p.1) p.2.property
  have hβ := definable_singleton_of_finite interpret defSharp witness base
    (V.isDefinable (Fh.toEquiv p).1) ((MuValueObject.isFinite_iff V).mp hV _)
    (Fh.toEquiv p).2.property
  rw [atomOf_eq defSharp hα _ (definable_formAt_singleton U p hα),
    atomOf_eq defSharp hβ _ (definable_formAt_singleton V _ hβ)]
  exact cls_atom_eq defSharp laws sat witness neg hres trace cells smooth T separate hk hα hβ
    _ _ _ _ (hom_weight Fh p)

omit [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Module F (Additive O.ValueGroupˣ)] in
theorem finiteValue_empty {k : ℕ} {U : MuValueObject (J := JS) A k}
    (h : IsEmpty U.data.points) : finiteValue defSharp U = 0 :=
  finsum_of_isEmpty _

omit [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Module F (Additive O.ValueGroupˣ)] in
theorem finiteValue_unit {U : MuValueObject (J := JS) A 0}
    (h : ∃ p : U.data.points, (∀ q, q = p) ∧ U.data.formAt p = 1) :
    finiteValue defSharp U = 1 := by
  obtain ⟨p, hp, h1⟩ := h
  have hα : A.Definable JS ({p.2.val} : Set (Fin 0 → SignedValueGroup O)) := by
    convert (Set.definable_univ : A.Definable JS (univ : Set (Fin 0 → SignedValueGroup O)))
    exact Set.eq_univ_of_forall fun x => Subsingleton.elim x p.2.val
  unfold finiteValue
  rw [finsum_eq_single _ p (fun q hq => absurd (hp q) hq),
    atomOf_eq defSharp hα _ (definable_formAt_singleton U p hα)]
  apply GradedScissors.cls_eq_one (C := muGammaRES (canonicalStructure (L := J) O hO.out P) S)
  refine ⟨Fin.elim0, Set.eq_singleton_iff_unique_mem.mpr
    ⟨⟨fun i => i.elim0, Subsingleton.elim _ _⟩, fun x _ => funext fun i => Fin.elim0 (show Fin 0 from i)⟩,
    fun y => (atomObject_form defSharp hα _ (definable_formAt_singleton U p hα) y).trans h1⟩

omit [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Module F (Additive O.ValueGroupˣ)] in
/-- A cut of a finite object into two definable parts cuts its image. -/
theorem finiteValue_restrict_add {k : ℕ} (U : MuValueObject (J := JS) A k) (hU : U.IsFinite)
    (B C : Fin U.tags → Set (Fin k → SignedValueGroup O)) (hB : ∀ t, A.Definable JS (B t))
    (hC : ∀ t, A.Definable JS (C t)) (hBU : ∀ t, B t ⊆ U.piece t) (hCU : ∀ t, C t ⊆ U.piece t)
    (hdisj : ∀ t, Disjoint (B t) (C t)) (hcov : ∀ t, B t ∪ C t = U.piece t) :
    finiteValue defSharp U = finiteValue defSharp (U.restrict B hB hBU) +
      finiteValue defSharp (U.restrict C hC hCU) := by
  classical
  have hfU := finite_points hU
  have hfB := finite_points (U := U.restrict B hB hBU)
    ((MuValueObject.isFinite_iff _).mpr fun t => ((MuValueObject.isFinite_iff U).mp hU t).subset (hBU t))
  have hfC := finite_points (U := U.restrict C hC hCU)
    ((MuValueObject.isFinite_iff _).mpr fun t => ((MuValueObject.isFinite_iff U).mp hU t).subset (hCU t))
  let : Fintype U.data.points := Fintype.ofFinite _
  let : Fintype (U.restrict B hB hBU).data.points := Fintype.ofFinite _
  let : Fintype (U.restrict C hC hCU).data.points := Fintype.ofFinite _
  let fmap : (U.restrict B hB hBU).data.points ⊕ (U.restrict C hC hCU).data.points →
      U.data.points :=
    Sum.elim (fun q => ⟨q.1, ⟨q.2.val, hBU q.1 q.2.property⟩⟩)
      (fun q => ⟨q.1, ⟨q.2.val, hCU q.1 q.2.property⟩⟩)
  have hval (q) : ((fmap q).2 : Fin k → SignedValueGroup O) =
      Sum.elim (fun q : (U.restrict B hB hBU).data.points => (q.2 : Fin k → SignedValueGroup O))
        (fun q : (U.restrict C hC hCU).data.points => (q.2 : Fin k → SignedValueGroup O)) q := by
    cases q <;> rfl
  have hfst (q) : (fmap q).1 = Sum.elim (fun q : (U.restrict B hB hBU).data.points => q.1)
      (fun q : (U.restrict C hC hCU).data.points => q.1) q := by
    cases q <;> rfl
  have hf : Function.Bijective fmap := by
    constructor
    · intro q q' h
      have h1 := congrArg Sigma.fst h
      have h2 := congrArg (fun z : U.data.points => (z.2 : Fin k → SignedValueGroup O)) h
      rw [hfst, hfst] at h1
      rw [hval, hval] at h2
      rcases q with ⟨t, y⟩ | ⟨t, y⟩ <;> rcases q' with ⟨t', y'⟩ | ⟨t', y'⟩ <;>
        simp only [Sum.elim_inl, Sum.elim_inr] at h1 h2
      · exact congrArg Sum.inl (Sigma.subtype_ext h1 h2)
      · subst h1
        exact absurd (h2 ▸ y'.property) (Set.disjoint_left.mp (hdisj t) y.property)
      · subst h1
        exact absurd (h2 ▸ y'.property) (Set.disjoint_right.mp (hdisj t) y.property)
      · exact congrArg Sum.inr (Sigma.subtype_ext h1 h2)
    · rintro ⟨t, x⟩
      have hx0 : x.val ∈ B t ∪ C t := by
        rw [hcov t]
        exact x.property
      rcases hx0 with hx | hx
      · exact ⟨Sum.inl ⟨t, ⟨x.val, hx⟩⟩, rfl⟩
      · exact ⟨Sum.inr ⟨t, ⟨x.val, hx⟩⟩, rfl⟩
  unfold finiteValue
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  refine (Fintype.sum_bijective fmap hf (Sum.elim
    (fun i : (U.restrict B hB hBU).data.points =>
      atomOf defSharp i.2.val ((U.restrict B hB hBU).data.formAt i))
    (fun i : (U.restrict C hC hCU).data.points =>
      atomOf defSharp i.2.val ((U.restrict C hC hCU).data.formAt i))) _
    (fun q => by cases q <;> rfl)).symm.trans (Fintype.sum_sum_type _)

include laws sat in
omit [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Module F (Additive O.ValueGroupˣ)] in
/-- The product of two atoms is the atom at the concatenated point. -/
theorem atomOf_mul {k l : ℕ} {α : Fin k → SignedValueGroup O} {β : Fin l → SignedValueGroup O}
    (hα : A.Definable JS ({α} : Set (Fin k → SignedValueGroup O)))
    (hβ : A.Definable JS ({β} : Set (Fin l → SignedValueGroup O))) (ω σ : SignedValueGroup O)
    (hω : A.Definable JS {v : Fin (k + 1) → SignedValueGroup O |
      ∃ x : ({α} : Set (Fin k → SignedValueGroup O)), x.val = Fin.init v ∧
        v (Fin.last k) = (fun _ => ω) x})
    (hσ : A.Definable JS {v : Fin (l + 1) → SignedValueGroup O |
      ∃ x : ({β} : Set (Fin l → SignedValueGroup O)), x.val = Fin.init v ∧
        v (Fin.last l) = (fun _ => σ) x})
    (hαβ : A.Definable JS ({combine α β} : Set (Fin (k + l) → SignedValueGroup O)))
    (hωσ : A.Definable JS {v : Fin (k + l + 1) → SignedValueGroup O |
      ∃ x : ({combine α β} : Set (Fin (k + l) → SignedValueGroup O)), x.val = Fin.init v ∧
        v (Fin.last (k + l)) = (fun _ => ω * σ) x}) :
    atomOf defSharp α ω * atomOf defSharp β σ = atomOf defSharp (combine α β) (ω * σ) := by
  rw [atomOf_eq defSharp hα ω hω, atomOf_eq defSharp hβ σ hσ, atomOf_eq defSharp hαβ _ hωσ,
    ← cls_res_prod laws sat _ _ (atomObject_isResidue defSharp hα ω hω)
      (atomObject_isResidue defSharp hβ σ hσ)]
  apply GradedScissors.cls_eq_of_iso (C := muGammaRES (canonicalStructure (L := J) O hO.out P) S)
  have hsplit (j : Fin (k + l)) :
      (∃ i, j = finSumFinEquiv (Sum.inl i)) ∨ ∃ i, j = finSumFinEquiv (Sum.inr i) := by
    rcases h : finSumFinEquiv.symm j with i | i
    · exact Or.inl ⟨i, by rw [← h, Equiv.apply_symm_apply]⟩
    · exact Or.inr ⟨i, by rw [← h, Equiv.apply_symm_apply]⟩
  refine MuGammaRVObject.isomorphic_of_reindex laws sat _ _ (Equiv.refl _) (fun x => ?_) 1
    (fun x => ?_) (fun x => ?_)
  · constructor
    · rintro ⟨⟨hnz1, hd1⟩, ⟨hnz2, hd2⟩⟩
      refine ⟨fun j => ?_, ?_⟩
      · rcases hsplit j with ⟨i, rfl⟩ | ⟨i, rfl⟩
        · exact hnz1 i
        · exact hnz2 i
      · change signedLabel O hO.out ∘ x = combine α β
        rw [← combine_split (signedLabel O hO.out ∘ x)]
        exact congrArg₂ combine hd1 hd2
    · rintro ⟨hnz, hd⟩
      have hd' : signedLabel O hO.out ∘ x = combine α β := hd
      refine ⟨⟨fun i => hnz _, ?_⟩, ⟨fun i => hnz _, ?_⟩⟩
      · change (signedLabel O hO.out ∘ x) ∘ finSumFinEquiv ∘ Sum.inl = α
        rw [hd']
        exact combine_comp_inl α β
      · change (signedLabel O hO.out ∘ x) ∘ finSumFinEquiv ∘ Sum.inr = β
        rw [hd']
        exact combine_comp_inr α β
  · exact (sumElim_comp_finSumFinEquiv (α := RV0 O) (k := k) (l := l) x.val).symm
  · rw [Equiv.Perm.sign_one, map_one, mul_one]
    change (atomObject defSharp hα ω hω).form _ * (atomObject defSharp hβ σ hσ).form _ =
      (atomObject defSharp hαβ (ω * σ) hωσ).form _
    rw [atomObject_form, atomObject_form, atomObject_form]

variable (hmul : A.Definable JS {v : Fin 3 → SignedValueGroup O | v 2 = v 0 * v 1})

/-- The points of a product. -/
@[expose]
def valuePairPoint {k l : ℕ} (U : MuValueObject (J := JS) A k) (V : MuValueObject (J := JS) A l)
    (pq : U.data.points × V.data.points) : (U.prod hmul V).data.points :=
  ⟨finProdFinEquiv (pq.1.1, pq.2.1), ⟨combine pq.1.2.val pq.2.2.val, by
    change combine pq.1.2.val pq.2.2.val ∘ finSumFinEquiv ∘ Sum.inl ∈
        U.piece (finProdFinEquiv.symm (finProdFinEquiv (pq.1.1, pq.2.1))).1 ∧
      combine pq.1.2.val pq.2.2.val ∘ finSumFinEquiv ∘ Sum.inr ∈
        V.piece (finProdFinEquiv.symm (finProdFinEquiv (pq.1.1, pq.2.1))).2
    rw [Equiv.symm_apply_apply, combine_comp_inl, combine_comp_inr]
    exact ⟨pq.1.2.property, pq.2.2.property⟩⟩⟩

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem valuePairPoint_bijective {k l : ℕ} (U : MuValueObject (J := JS) A k)
    (V : MuValueObject (J := JS) A l) : Function.Bijective (valuePairPoint hmul U V) := by
  constructor
  · rintro ⟨⟨t1, x1⟩, ⟨s1, y1⟩⟩ ⟨⟨t2, x2⟩, ⟨s2, y2⟩⟩ h
    have h1 := finProdFinEquiv.injective (congrArg Sigma.fst h)
    have h2 : combine x1.val y1.val = combine x2.val y2.val :=
      congrArg (fun z : (U.prod hmul V).data.points => (z.2 : Fin (k + l) → SignedValueGroup O)) h
    simp only [Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    have hx : x1.val = x2.val := by
      rw [← combine_comp_inl x1.val y1.val, h2, combine_comp_inl]
    have hy : y1.val = y2.val := by
      rw [← combine_comp_inr x1.val y1.val, h2, combine_comp_inr]
    rw [Subtype.ext hx, Subtype.ext hy]
  · rintro ⟨t, w, hw⟩
    refine ⟨(⟨(finProdFinEquiv.symm t).1, ⟨w ∘ finSumFinEquiv ∘ Sum.inl, hw.1⟩⟩,
      ⟨(finProdFinEquiv.symm t).2, ⟨w ∘ finSumFinEquiv ∘ Sum.inr, hw.2⟩⟩), ?_⟩
    refine Sigma.subtype_ext ?_ ?_
    · change finProdFinEquiv ((finProdFinEquiv.symm t).1, (finProdFinEquiv.symm t).2) = t
      rw [Prod.mk.eta, Equiv.apply_symm_apply]
    · exact combine_split w

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem valuePairPoint_formAt {k l : ℕ} (U : MuValueObject (J := JS) A k)
    (V : MuValueObject (J := JS) A l) (pq : U.data.points × V.data.points) :
    (U.prod hmul V).data.formAt (valuePairPoint hmul U V pq) =
      U.data.formAt pq.1 * V.data.formAt pq.2 := by
  change U.form _ _ * V.form _ _ = U.form pq.1.1 pq.1.2 * V.form pq.2.1 pq.2.2
  congr 1
  · exact U.form_congr (congrArg Prod.fst (Equiv.symm_apply_apply finProdFinEquiv (pq.1.1, pq.2.1)))
      (combine_comp_inl _ _) _ _
  · exact V.form_congr (congrArg Prod.snd (Equiv.symm_apply_apply finProdFinEquiv (pq.1.1, pq.2.1)))
      (combine_comp_inr _ _) _ _

include laws sat interpret witness base in
omit [LinearOrder F] [IsStrictOrderedRing F] in
/-- The image of a product of finite objects is the product of the images. -/
theorem finiteValue_prod {k l : ℕ} (U : MuValueObject (J := JS) A k)
    (V : MuValueObject (J := JS) A l) (hU : U.IsFinite) (hV : V.IsFinite) :
    finiteValue defSharp (U.prod hmul V) = finiteValue defSharp U * finiteValue defSharp V := by
  classical
  have hUV := MuValueObject.isFinite_prod hmul hU hV
  have hfU := finite_points hU
  have hfV := finite_points hV
  have hfUV := finite_points hUV
  let : Fintype U.data.points := Fintype.ofFinite _
  let : Fintype V.data.points := Fintype.ofFinite _
  let : Fintype (U.prod hmul V).data.points := Fintype.ofFinite _
  unfold finiteValue
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine (Fintype.sum_bijective (valuePairPoint hmul U V) (valuePairPoint_bijective hmul U V) _ _
    fun pq => ?_).symm
  have hα := definable_singleton_of_finite interpret defSharp witness base (U.isDefinable pq.1.1)
    ((MuValueObject.isFinite_iff U).mp hU pq.1.1) pq.1.2.property
  have hβ := definable_singleton_of_finite interpret defSharp witness base (V.isDefinable pq.2.1)
    ((MuValueObject.isFinite_iff V).mp hV pq.2.1) pq.2.2.property
  have hαβ := definable_singleton_of_finite interpret defSharp witness base
    ((U.prod hmul V).isDefinable (valuePairPoint hmul U V pq).1)
    ((MuValueObject.isFinite_iff _).mp hUV _) (valuePairPoint hmul U V pq).2.property
  have hωσ := definable_formAt_singleton (U.prod hmul V) (valuePairPoint hmul U V pq) hαβ
  rw [valuePairPoint_formAt] at hωσ ⊢
  exact atomOf_mul defSharp laws sat hα hβ _ _ (definable_formAt_singleton U pq.1 hα)
    (definable_formAt_singleton V pq.2 hβ) hαβ hωσ

include interpret laws sat witness base neg hres trace cells smooth separate in
/-- **Remark 3.18: the restriction `K₊ μΓ^c[*] → K₊ μΓRES[*]`** of the homomorphism
`(I, ω) ↦ (I^♯, id, ω ∘ vrv)`: the image of a finite object is the sum of its atoms. -/
@[expose]
def muGammaFiniteToRES : (muGammaFinite (J := JS) A F).Semiring →+*
    (muGammaRES (canonicalStructure (L := J) O hO.out P) S).Semiring :=
  (muGammaFinite (J := JS) A F).semiringLift (fun U => finiteValue defSharp U.1)
    (fun {_} {U V} h => finiteValue_iso defSharp interpret laws sat witness base neg hres trace
      cells smooth T separate U.2 V.2 h)
    (fun h => finiteValue_empty defSharp h)
    (fun h => finiteValue_unit defSharp h)
    (fun {_} {U V W} h => by
      obtain ⟨B, C, hB, hC, hBU, hCU, hdisj, hcov, hV, hW⟩ := h
      have hBfin : (U.1.restrict B hB hBU).IsFinite := (MuValueObject.isFinite_iff _).mpr
        fun t => ((MuValueObject.isFinite_iff U.1).mp U.2 t).subset (hBU t)
      have hCfin : (U.1.restrict C hC hCU).IsFinite := (MuValueObject.isFinite_iff _).mpr
        fun t => ((MuValueObject.isFinite_iff U.1).mp U.2 t).subset (hCU t)
      rw [finiteValue_restrict_add defSharp U.1 U.2 B C hB hC hBU hCU hdisj hcov,
        finiteValue_iso defSharp interpret laws sat witness base neg hres trace cells smooth T
          separate hBfin V.2 hV,
        finiteValue_iso defSharp interpret laws sat witness base neg hres trace cells smooth T
          separate hCfin W.2 hW])
    (fun {_ _} {U V W} h => by
      have hUV : (U.1.prod hmul V.1).Isomorphic F W.1 := h
      rw [← finiteValue_iso defSharp interpret laws sat witness base neg hres trace cells smooth T
          separate (MuValueObject.isFinite_prod hmul U.2 V.2) W.2 hUV,
        finiteValue_prod defSharp interpret laws sat witness base hmul U.1 V.1 U.2 V.2])

theorem muGammaFiniteToRES_cls {k : ℕ} (U : (muGammaFinite (J := JS) A F).Obj k) :
    muGammaFiniteToRES defSharp interpret laws sat witness base neg hres trace cells smooth T
      separate hmul ((muGammaFinite (J := JS) A F).cls U) = finiteValue defSharp U.1 := by
  simp [muGammaFiniteToRES, GradedScissors.semiringLift, GradedScissors.cls]

end Map

end IntegrationTCVF.Section3
