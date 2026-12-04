module

public import TCVFSection3.Semirings
public import TCVFSection3.BlockSign
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# The exchange rule `[A][B] = [-1]^{kl}[B][A]` in `K₊ μΓ[*]`

The `Γ`-version of `Exchange`. An object of `μΓ[k]` is a finite tagged family of definable sets in
`Γ^k` with volume forms (`MuValueObject`); a morphism multiplies the volume form by `jcb_Γ` and by
the sign of the determinant of its linear part. Permuting the coordinates by `σ` has the permutation
matrix of `σ` as linear part, of determinant `sgn σ` (`MuValueObject.isomorphic_of_perm`), so the
exchange of the factors of `A × B` gives `[A][B] = [-1]^{kl}[B][A]` (`exchange_gamma`), where `[-1]`
is the point of degree `0` with the volume form `-1`.

The product volume form is definable when the group law of `Γ` is; this is the hypothesis `hmul`
(`Γ` carries the structure induced by the valued field, in which the group law is definable). The
points `1` and `-1` of `Γ` are then definable (`gdef_one`, `gdef_neg_one`), since the unsigned value
group has no torsion. The field of exponents `𝕂` is an ordered field.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 FirstOrder Set

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  {J : Language} [J.Structure (SignedValueGroup O)] {A : Set (SignedValueGroup O)}

/-! ### Definability in `Γ` -/

section Definability

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem gdef_eq {I : Type*} (i j : I) :
    A.Definable J {v : I → SignedValueGroup O | v i = v j} := by
  have h := (Set.Definable.diagonal J A).preimage_comp ![i, j]
  convert h using 1
  ext v
  exact Iff.rfl

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The graph of a volume form, in the coordinates `Fin k ⊕ Fin 1`. -/
theorem formSet_sum_iff {k : ℕ} {D : Set (Fin k → SignedValueGroup O)}
    (f : D → SignedValueGroup O) :
    A.Definable J {v : Fin (k + 1) → SignedValueGroup O |
        ∃ x : D, x.val = Fin.init v ∧ v (Fin.last k) = f x} ↔
      A.Definable J {w : Fin k ⊕ Fin 1 → SignedValueGroup O |
        ∃ x : D, x.val = w ∘ Sum.inl ∧ w (.inr 0) = f x} := by
  constructor
  · intro h
    convert h.preimage_comp (finSumFinEquiv.symm : Fin (k + 1) → Fin k ⊕ Fin 1) using 1
    ext w
    have h1 : Fin.init (w ∘ finSumFinEquiv.symm) = w ∘ Sum.inl := by
      funext i
      simp [Fin.init]
    have h2 : (w ∘ finSumFinEquiv.symm) (Fin.last k) = w (.inr 0) := by simp
    simp only [mem_preimage, mem_ofPred_eq, h1, h2]
  · intro h
    convert h.preimage_comp (finSumFinEquiv : Fin k ⊕ Fin 1 → Fin (k + 1)) using 1
    ext v
    have h1 : (v ∘ finSumFinEquiv) ∘ Sum.inl = Fin.init v := by
      funext i
      simp [Fin.init]
      rfl
    have h2 : (v ∘ finSumFinEquiv) (Sum.inr 0) = v (Fin.last k) := by
      simp
      rfl
    simp only [mem_preimage, mem_ofPred_eq, h1, h2]

theorem signUnit_eq_neg_one : ∀ a : SignTypeˣ, a ≠ 1 → a = -1 := by decide

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem signElement_neg_one_ne_one : signElement O (-1) ≠ 1 := by
  intro h
  have h1 : (signElement O (-1)).1 = 1 := congrArg Prod.fst h
  have h2 : (signElement O (-1)).1 = -1 := by simp [signElement]
  rw [h2] at h1
  exact absurd h1 (by decide)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem sq_eq_one_gamma {x : SignedValueGroup O} (h : x * x = 1) (h1 : x ≠ 1) :
    x = signElement O (-1) := by
  obtain ⟨a, b⟩ := x
  have hb : b * b = 1 := congrArg Prod.snd h
  have hb1 : b = 1 := by
    rcases lt_trichotomy b 1 with hl | hl | hl
    · exact absurd hb (ne_of_lt (mul_lt_one' hl hl))
    · exact hl
    · exact absurd hb (ne_of_gt (one_lt_mul' hl hl))
  subst hb1
  have ha : a ≠ 1 := fun ha => h1 (by rw [ha]; rfl)
  rw [signUnit_eq_neg_one a ha]
  rfl

variable (hmul : A.Definable J {v : Fin 3 → SignedValueGroup O | v 2 = v 0 * v 1})
include hmul

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem gdef_mul {I : Type*} (i j l : I) :
    A.Definable J {v : I → SignedValueGroup O | v l = v i * v j} := by
  convert hmul.preimage_comp ![i, j, l] using 1
  ext v
  exact Iff.rfl

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem gdef_one : A.Definable J {v : Fin 1 → SignedValueGroup O | v 0 = 1} := by
  convert gdef_mul hmul (0 : Fin 1) 0 0 using 1
  ext v
  change v 0 = 1 ↔ v 0 = v 0 * v 0
  constructor
  · intro h
    rw [h, one_mul]
  · intro h
    exact mul_eq_left.mp h.symm

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem gdef_neg_one :
    A.Definable J {v : Fin 1 → SignedValueGroup O | v 0 = signElement O (-1)} := by
  have hsq : A.Definable J {v : Fin 1 → SignedValueGroup O | v 0 * v 0 = 1} := by
    have h := Definable.exists_of_finite (β := Fin 1)
      (((gdef_one hmul).preimage_comp (fun _ : Fin 1 => (Sum.inr 0 : Fin 1 ⊕ Fin 1))).inter
        (gdef_mul hmul (Sum.inl 0 : Fin 1 ⊕ Fin 1) (Sum.inl 0) (Sum.inr 0)))
    convert h using 1
    ext v
    change v 0 * v 0 = 1 ↔ ∃ u : Fin 1 → SignedValueGroup O, u 0 = 1 ∧ u 0 = v 0 * v 0
    exact ⟨fun h => ⟨fun _ => 1, rfl, h.symm⟩, fun ⟨u, hu, hu'⟩ => hu' ▸ hu⟩
  convert hsq.inter (gdef_one hmul).compl using 1
  ext v
  change v 0 = signElement O (-1) ↔ v 0 * v 0 = 1 ∧ ¬ v 0 = 1
  constructor
  · intro h
    rw [h]
    exact ⟨signElement_mul_self O (-1), signElement_neg_one_ne_one⟩
  · rintro ⟨h, h1⟩
    exact sq_eq_one_gamma h h1

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem gdef_const_mul {c c' : SignedValueGroup O}
    (hc : A.Definable J {v : Fin 1 → SignedValueGroup O | v 0 = c})
    (hc' : A.Definable J {v : Fin 1 → SignedValueGroup O | v 0 = c'}) :
    A.Definable J {v : Fin 1 → SignedValueGroup O | v 0 = c * c'} := by
  have h := Definable.exists_of_finite (β := Fin 2)
    ((hc.preimage_comp (fun _ : Fin 1 => (Sum.inr 0 : Fin 1 ⊕ Fin 2))).inter
      ((hc'.preimage_comp (fun _ : Fin 1 => (Sum.inr 1 : Fin 1 ⊕ Fin 2))).inter
        (gdef_mul hmul (Sum.inr 0 : Fin 1 ⊕ Fin 2) (Sum.inr 1) (Sum.inl 0))))
  convert h using 1
  ext v
  change v 0 = c * c' ↔ ∃ u : Fin 2 → SignedValueGroup O, u 0 = c ∧ u 1 = c' ∧ v 0 = u 0 * u 1
  constructor
  · intro h
    exact ⟨![c, c'], rfl, rfl, h⟩
  · rintro ⟨u, h0, h1, h⟩
    rw [h, h0, h1]

end Definability

/-! ### Products and points -/

section Objects

variable (hmul : A.Definable J {v : Fin 3 → SignedValueGroup O | v 2 = v 0 * v 1})

include hmul in
omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The product volume form of two objects of `μΓ` is definable. -/
theorem definable_product_valueForm {k l : ℕ} (U : MuValueObject (J := J) A k)
    (V : MuValueObject (J := J) A l) (t : Fin (U.tags * V.tags)) :
    A.Definable J {w : Fin (k + l) ⊕ Fin 1 → SignedValueGroup O |
      ∃ x : {w : Fin (k + l) → SignedValueGroup O |
          w ∘ finSumFinEquiv ∘ Sum.inl ∈ U.piece (finProdFinEquiv.symm t).1 ∧
          w ∘ finSumFinEquiv ∘ Sum.inr ∈ V.piece (finProdFinEquiv.symm t).2},
        x.val = w ∘ Sum.inl ∧
        w (.inr 0) = U.form _ ⟨x.val ∘ finSumFinEquiv ∘ Sum.inl, x.property.1⟩ *
          V.form _ ⟨x.val ∘ finSumFinEquiv ∘ Sum.inr, x.property.2⟩} := by
  let I := (Fin (k + l) ⊕ Fin 1) ⊕ Fin 2
  let gU : Fin k ⊕ Fin 1 → I :=
    Sum.elim (fun i => .inl (.inl (finSumFinEquiv (.inl i)))) fun _ => .inr 0
  let gV : Fin l ⊕ Fin 1 → I :=
    Sum.elim (fun i => .inl (.inl (finSumFinEquiv (.inr i)))) fun _ => .inr 1
  have hU := (formSet_sum_iff (A := A) (J := J) (U.form (finProdFinEquiv.symm t).1)).mp
    (U.form_definable _)
  have hV := (formSet_sum_iff (A := A) (J := J) (V.form (finProdFinEquiv.symm t).2)).mp
    (V.form_definable _)
  have h := Definable.exists_of_finite (β := Fin 2)
    (((hU.preimage_comp gU).inter (hV.preimage_comp gV)).inter
      (gdef_mul hmul (I := I) (.inr 0) (.inr 1) (.inl (.inr 0))))
  convert h using 1
  ext w
  change (∃ x : {w : Fin (k + l) → SignedValueGroup O |
      w ∘ finSumFinEquiv ∘ Sum.inl ∈ U.piece (finProdFinEquiv.symm t).1 ∧
        w ∘ finSumFinEquiv ∘ Sum.inr ∈ V.piece (finProdFinEquiv.symm t).2},
      x.val = w ∘ Sum.inl ∧
      w (.inr 0) = U.form _ ⟨x.val ∘ finSumFinEquiv ∘ Sum.inl, x.property.1⟩ *
        V.form _ ⟨x.val ∘ finSumFinEquiv ∘ Sum.inr, x.property.2⟩) ↔
    ∃ u : Fin 2 → SignedValueGroup O,
      ((∃ x : U.piece (finProdFinEquiv.symm t).1, x.val = (Sum.elim w u ∘ gU) ∘ Sum.inl ∧
          (Sum.elim w u ∘ gU) (.inr 0) = U.form _ x) ∧
        (∃ x : V.piece (finProdFinEquiv.symm t).2, x.val = (Sum.elim w u ∘ gV) ∘ Sum.inl ∧
          (Sum.elim w u ∘ gV) (.inr 0) = V.form _ x)) ∧
      w (.inr 0) = u 0 * u 1
  constructor
  · rintro ⟨⟨x, hx1, hx2⟩, hx, hw⟩
    refine ⟨![U.form _ ⟨x ∘ finSumFinEquiv ∘ Sum.inl, hx1⟩,
      V.form _ ⟨x ∘ finSumFinEquiv ∘ Sum.inr, hx2⟩],
      ⟨⟨⟨_, hx1⟩, ?_, rfl⟩, ⟨⟨_, hx2⟩, ?_, rfl⟩⟩, hw⟩
    · funext i
      exact congrFun hx _
    · funext i
      exact congrFun hx _
  · rintro ⟨u, ⟨⟨xu, hxu, hu⟩, ⟨xv, hxv, hv⟩⟩, hw⟩
    have hmem : w ∘ Sum.inl ∘ finSumFinEquiv ∘ Sum.inl ∈ U.piece (finProdFinEquiv.symm t).1 ∧
        w ∘ Sum.inl ∘ finSumFinEquiv ∘ Sum.inr ∈ V.piece (finProdFinEquiv.symm t).2 := by
      constructor
      · rw [show w ∘ Sum.inl ∘ finSumFinEquiv ∘ Sum.inl = xu.val by rw [hxu]; rfl]
        exact xu.property
      · rw [show w ∘ Sum.inl ∘ finSumFinEquiv ∘ Sum.inr = xv.val by rw [hxv]; rfl]
        exact xv.property
    refine ⟨⟨w ∘ Sum.inl, hmem⟩, rfl, ?_⟩
    have exu : (⟨(w ∘ Sum.inl) ∘ finSumFinEquiv ∘ Sum.inl, hmem.1⟩ :
        U.piece (finProdFinEquiv.symm t).1) = xu := Subtype.ext (by rw [hxu]; rfl)
    have exv : (⟨(w ∘ Sum.inl) ∘ finSumFinEquiv ∘ Sum.inr, hmem.2⟩ :
        V.piece (finProdFinEquiv.symm t).2) = xv := Subtype.ext (by rw [hxv]; rfl)
    rw [exu, exv, ← hu, ← hv]
    exact hw

/-- The product `(I × I', ω ω')` of two objects of `μΓ`, an object of degree `k + l`; its pieces
are the products of the pieces, tagged by `finProdFinEquiv`. -/
@[expose]
def MuValueObject.prod {k l : ℕ} (U : MuValueObject (J := J) A k)
    (V : MuValueObject (J := J) A l) : MuValueObject (J := J) A (k + l) where
  tags := U.tags * V.tags
  piece t := {w | w ∘ finSumFinEquiv ∘ Sum.inl ∈ U.piece (finProdFinEquiv.symm t).1 ∧
    w ∘ finSumFinEquiv ∘ Sum.inr ∈ V.piece (finProdFinEquiv.symm t).2}
  isDefinable _ := (Set.Definable.preimage_comp _ (U.isDefinable _)).inter
    (Set.Definable.preimage_comp _ (V.isDefinable _))
  form _ x := U.form _ ⟨x.val ∘ finSumFinEquiv ∘ Sum.inl, x.property.1⟩ *
    V.form _ ⟨x.val ∘ finSumFinEquiv ∘ Sum.inr, x.property.2⟩
  form_definable t := (formSet_sum_iff _).mpr (definable_product_valueForm hmul U V t)

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The constant volume form `c` on a definable set is definable. -/
theorem definable_constValueForm {n : ℕ} {D : Set (Fin n → SignedValueGroup O)}
    (hD : A.Definable J D) (c : SignedValueGroup O)
    (hc : A.Definable J {v : Fin 1 → SignedValueGroup O | v 0 = c}) :
    A.Definable J {w : Fin (n + 1) → SignedValueGroup O |
      ∃ x : D, x.val = Fin.init w ∧ w (Fin.last n) = c} := by
  have h := (hD.preimage_comp Fin.castSucc).inter (hc.preimage_comp fun _ : Fin 1 => Fin.last n)
  convert h using 1
  ext w
  constructor
  · rintro ⟨x, hx, hw⟩
    exact ⟨show Fin.init w ∈ D from hx ▸ x.property, hw⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨Fin.init w, h1⟩, rfl, h2⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem definable_point_valueForm (c : SignedValueGroup O)
    (hc : A.Definable J {v : Fin 1 → SignedValueGroup O | v 0 = c}) :
    A.Definable J {v : Fin (0 + 1) → SignedValueGroup O |
      ∃ x : (univ : Set (Fin 0 → SignedValueGroup O)), x.val = Fin.init v ∧
        v (Fin.last 0) = c} :=
  definable_constValueForm definable_univ c hc

/-- The point of degree `0` with the volume form `c`. -/
@[expose]
def MuValueObject.point (c : SignedValueGroup O)
    (hc : A.Definable J {v : Fin 1 → SignedValueGroup O | v 0 = c}) :
    MuValueObject (J := J) A 0 where
  tags := 1
  piece _ := univ
  isDefinable _ := definable_univ
  form _ _ := c
  form_definable _ := definable_point_valueForm c hc

/-- An object of `μΓ[m]` with its coordinates moved by `e : Fin m ≃ Fin n`, an object of
`μΓ[n]`: a point `w` of `Γ^n` is in a piece when `w ∘ e` is. -/
@[expose]
def MuValueObject.relabel {m n : ℕ} (U : MuValueObject (J := J) A m) (e : Fin m ≃ Fin n) :
    MuValueObject (J := J) A n where
  tags := U.tags
  piece t := {w | w ∘ e ∈ U.piece t}
  isDefinable t := Set.Definable.preimage_comp _ (U.isDefinable t)
  form t x := U.form t ⟨x.val ∘ e, x.property⟩
  form_definable t := by
    refine (formSet_sum_iff _).mpr ?_
    have h := ((formSet_sum_iff (U.form t)).mp (U.form_definable t)).preimage_comp
      (Sum.map e id)
    convert h using 1
    ext w
    constructor
    · rintro ⟨x, hx, hw⟩
      refine ⟨⟨x.val ∘ e, x.property⟩, ?_, hw⟩
      change x.val ∘ e = (w ∘ Sum.map e id) ∘ Sum.inl
      rw [hx]
      rfl
    · rintro ⟨x, hx, hw⟩
      have hmem : w ∘ Sum.inl ∈ {w : Fin n → SignedValueGroup O | w ∘ e ∈ U.piece t} := by
        change (w ∘ Sum.inl) ∘ e ∈ U.piece t
        rw [show (w ∘ Sum.inl) ∘ e = x.val by rw [hx]; rfl]
        exact x.property
      refine ⟨⟨w ∘ Sum.inl, hmem⟩, rfl, ?_⟩
      rw [show (⟨(w ∘ Sum.inl) ∘ e, hmem⟩ : U.piece t) = x from Subtype.ext (by rw [hx]; rfl)]
      exact hw

end Objects

/-! ### Isomorphisms that reindex the coordinates -/

section Reindex

variable (𝕂 : Type*) [Field 𝕂] [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂]
  [Module 𝕂 (Additive O.ValueGroupˣ)]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem valueJacobian_perm {k : ℕ} (x : Fin k → SignedValueGroup O) (σ : Equiv.Perm (Fin k)) :
    valueJacobian O x (x ∘ σ) = 1 := by
  simp only [valueJacobian, Function.comp_apply, Equiv.prod_comp σ x, inv_mul_cancel]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem gammaDimLT_empty {n : ℕ} (k : ℕ) :
    GammaDimLT O (∅ : Set (Fin n → SignedValueGroup O)) k := by
  simp [GammaDimLT, projectionDimensionWithBot]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem signElement_eq_pair (s : ℤˣ) : signElement O s = ((signElement O s).1, 1) :=
  Prod.ext rfl (signElement_snd O s)

omit [LinearOrder K] [IsStrictOrderedRing K] [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂] in
theorem permMatrix_sum {k : ℕ} (σ : Equiv.Perm (Fin k)) (y : Fin k → Additive O.ValueGroupˣ)
    (i : Fin k) : ∑ j, (σ.permMatrix 𝕂) i j • y j = y (σ i) := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, ite_smul]

omit [LinearOrder K] [IsStrictOrderedRing K] [Module 𝕂 (Additive O.ValueGroupˣ)] in
theorem sign_det_permMatrix {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    (((signElement O (Equiv.Perm.sign σ)).1 : SignTypeˣ) : SignType) =
      SignType.sign (σ.permMatrix 𝕂).det := by
  rw [Matrix.det_permutation]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> simp [signElement]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- A map of points that sends the tag `t` to `f t` and permutes the coordinates by `σ` has a
definable graph on each pair of pieces. -/
theorem MuValueObject.definable_graph_of_perm {k : ℕ} (U V : MuValueObject (J := J) A k)
    (Φ : U.data.points → V.data.points) (f : Fin U.tags → Fin V.tags) (σ : Equiv.Perm (Fin k))
    (hΦ : ∀ p, (Φ p).1 = f p.1 ∧ (Φ p).2.val = p.2.val ∘ σ)
    (hmem : ∀ t x, x ∈ U.piece t → x ∘ σ ∈ V.piece (f t)) (i : Fin U.tags) (j : Fin V.tags) :
    A.Definable J {v : Fin k ⊕ Fin k → SignedValueGroup O |
      ∃ x : U.piece i, x.val = v ∘ Sum.inl ∧ ∃ y : V.piece j,
        y.val = v ∘ Sum.inr ∧ Φ ⟨i, x⟩ = ⟨j, y⟩} := by
  by_cases hij : f i = j
  · subst hij
    have h := (Set.Definable.preimage_comp Sum.inl (U.isDefinable i)).inter
      (definable_iInter_of_finite fun m : Fin k =>
        gdef_eq (A := A) (J := J) (Sum.inr m : Fin k ⊕ Fin k) (Sum.inl (σ m)))
    convert h using 1
    ext v
    constructor
    · rintro ⟨x, hx, y, hy, hF⟩
      have hval : x.val ∘ σ = y.val :=
        (hΦ ⟨i, x⟩).2.symm.trans (congrArg (fun q : V.data.points =>
          (q.2 : Fin k → SignedValueGroup O)) hF)
      refine ⟨?_, mem_iInter.mpr fun m => ?_⟩
      · change v ∘ Sum.inl ∈ U.piece i
        rw [← hx]
        exact x.property
      change v (Sum.inr m) = v (Sum.inl (σ m))
      have h1 := congrFun hy m
      have h2 := congrFun hx (σ m)
      rw [← hval] at h1
      exact h1.symm.trans h2
    · rintro ⟨hv, hm⟩
      have e : v ∘ Sum.inr = (v ∘ Sum.inl) ∘ σ := funext fun m => mem_iInter.mp hm m
      refine ⟨⟨v ∘ Sum.inl, hv⟩, rfl, ⟨v ∘ Sum.inr, e ▸ hmem i _ hv⟩, rfl,
        Sigma.subtype_ext (hΦ _).1 ((hΦ _).2.trans e.symm)⟩
  · convert definable_empty using 1
    ext v
    simp only [mem_empty_iff_false, iff_false]
    rintro ⟨x, -, y, -, hF⟩
    exact hij ((hΦ _).1.symm.trans (congrArg Sigma.fst hF))

/-- The bijection of points given by a bijection `τ` of the tags and a permutation `σ` of the
coordinates that maps the pieces onto the pieces. -/
@[expose]
def MuValueObject.permEquiv {k : ℕ} (U V : MuValueObject (J := J) A k)
    (τ : Fin U.tags ≃ Fin V.tags) (σ : Equiv.Perm (Fin k))
    (hmem : ∀ t (x : Fin k → SignedValueGroup O), x ∈ U.piece t ↔ x ∘ σ ∈ V.piece (τ t)) :
    U.data.points ≃ V.data.points where
  toFun p := ⟨τ p.1, ⟨p.2.val ∘ σ, (hmem p.1 p.2.val).mp p.2.property⟩⟩
  invFun q := ⟨τ.symm q.1, ⟨q.2.val ∘ σ.symm, (hmem _ _).mpr (by
    have e : (q.2.val ∘ σ.symm) ∘ σ = q.2.val := by
      funext i
      simp
    rw [e]
    exact (congrArg (fun t => q.2.val ∈ V.piece t) (τ.apply_symm_apply q.1)).mpr
      q.2.property)⟩⟩
  left_inv p := Sigma.subtype_ext (τ.symm_apply_apply p.1) (by funext i; simp)
  right_inv q := Sigma.subtype_ext (τ.apply_symm_apply q.1) (by funext i; simp)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem MuValueObject.definable_permEquiv {k : ℕ} (U V : MuValueObject (J := J) A k)
    (τ : Fin U.tags ≃ Fin V.tags) (σ : Equiv.Perm (Fin k))
    (hmem : ∀ t (x : Fin k → SignedValueGroup O), x ∈ U.piece t ↔ x ∘ σ ∈ V.piece (τ t))
    (i : Fin U.tags) (j : Fin V.tags) :
    A.Definable J {v : Fin k ⊕ Fin k → SignedValueGroup O |
      ∃ x : U.piece i, x.val = v ∘ Sum.inl ∧ ∃ y : V.piece j,
        y.val = v ∘ Sum.inr ∧ U.permEquiv V τ σ hmem ⟨i, x⟩ = ⟨j, y⟩} :=
  U.definable_graph_of_perm V _ τ σ (fun _ => ⟨rfl, rfl⟩) (fun t x hx => (hmem t x).mp hx) i j

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- A bijection of the tags together with a permutation `σ` of the coordinates that maps the
pieces onto the pieces and multiplies the volume forms by `sgn σ` is an isomorphism of `μΓ[k]`. -/
theorem MuValueObject.isomorphic_of_perm {k : ℕ} (U V : MuValueObject (J := J) A k)
    (τ : Fin U.tags ≃ Fin V.tags) (σ : Equiv.Perm (Fin k))
    (hmem : ∀ t (x : Fin k → SignedValueGroup O), x ∈ U.piece t ↔ x ∘ σ ∈ V.piece (τ t))
    (hform : ∀ t (x : U.piece t), U.form t x =
      V.form (τ t) ⟨x.val ∘ σ, (hmem t x.val).mp x.property⟩ *
        signElement O (Equiv.Perm.sign σ)) :
    U.Isomorphic 𝕂 V := by
  refine ⟨⟨U.permEquiv V τ σ hmem, U.definable_permEquiv V τ σ hmem, fun p => ?_, ⟨fun _ => ∅,
    fun _ => definable_empty, fun _ => gammaDimLT_empty k, fun p _ => ?_⟩⟩⟩
  · change (U.form p.1 p.2).2 = (V.form (τ p.1) ⟨p.2.val ∘ σ, _⟩).2 *
      (valueJacobian O p.2.val (p.2.val ∘ σ)).2
    rw [valueJacobian_perm, hform p.1 p.2, Prod.snd_mul, signElement_snd, Prod.snd_one, mul_one]
  · refine ⟨σ.permMatrix 𝕂, (signElement O (Equiv.Perm.sign σ)).1, ⟨univ,
      @isOpen_univ _ (@Pi.topologicalSpace (Fin k) _ fun _ => gammaTopology O),
      mem_univ _, 0, fun q hq hs _ => ⟨?_, fun i => ?_, fun i => ?_⟩⟩,
      sign_det_permMatrix 𝕂 σ, ?_⟩
    · change τ q.1 = τ p.1
      rw [hq]
    · exact hs (σ i)
    · change Additive.ofMul (q.2.val (σ i)).2 = _
      rw [permMatrix_sum, Pi.zero_apply, add_zero]
    · change U.form p.1 p.2 = V.form (τ p.1) ⟨p.2.val ∘ σ, _⟩ *
        valueJacobian O p.2.val (p.2.val ∘ σ) * ((signElement O (Equiv.Perm.sign σ)).1, 1)
      rw [valueJacobian_perm, mul_one, ← signElement_eq_pair, hform p.1 p.2]

end Reindex

/-! ### Identities in `K₊ μΓ[*]` -/

section Classes

variable (𝕂 : Type*) [Field 𝕂] [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂]
  [Module 𝕂 (Additive O.ValueGroupˣ)]
  (hmul : A.Definable J {v : Fin 3 → SignedValueGroup O | v 2 = v 0 * v 1})

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Every object of `μΓ[k]` is isomorphic to itself. -/
theorem MuValueObject.isomorphic_refl {k : ℕ} (U : MuValueObject (J := J) A k) :
    U.Isomorphic 𝕂 U :=
  MuValueObject.isomorphic_of_perm 𝕂 U U (Equiv.refl _) 1 (fun _ _ => Iff.rfl) fun t x => by
    rw [Equiv.Perm.sign_one, map_one, mul_one]
    rfl

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The class of the product of two objects is the product of their classes. -/
theorem cls_prod_gamma {k l : ℕ} (U : MuValueObject (J := J) A k)
    (V : MuValueObject (J := J) A l) :
    (muGamma A 𝕂).cls (U.prod hmul V) = (muGamma A 𝕂).cls U * (muGamma A 𝕂).cls V :=
  GradedScissors.cls_eq_mul (C := muGamma A 𝕂)
    (MuValueObject.isomorphic_refl 𝕂 (U.prod hmul V))

omit [LinearOrder K] [IsStrictOrderedRing K] [IsStrictOrderedRing 𝕂] in
theorem MuValueObject.form_congr {k : ℕ} (U : MuValueObject (J := J) A k) {t t' : Fin U.tags}
    (ht : t = t') {y y' : Fin k → SignedValueGroup O} (hy : y = y') (h : y ∈ U.piece t)
    (h' : y' ∈ U.piece t') : U.form t ⟨y, h⟩ = U.form t' ⟨y', h'⟩ := by
  subst ht
  subst hy
  rfl

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Moving the coordinates by a cast between equal degrees does not change the class. -/
theorem cls_relabel_cast_gamma {m n : ℕ} (h : m = n) (U : MuValueObject (J := J) A m) :
    (muGamma A 𝕂).cls (U.relabel (finCongr h)) = (muGamma A 𝕂).cls U := by
  subst h
  apply GradedScissors.cls_eq_of_iso (C := muGamma A 𝕂)
  refine MuValueObject.isomorphic_of_perm 𝕂 _ _ (Equiv.refl _) 1 (fun t x => ?_) (fun t x => ?_)
  · change x ∘ finCongr rfl ∈ U.piece t ↔ x ∈ U.piece t
    rw [finCongr_refl]
    rfl
  · rw [Equiv.Perm.sign_one, map_one, mul_one]
    exact U.form_congr rfl (funext fun _ => rfl) _ _

omit [LinearOrder K] [IsStrictOrderedRing K] [IsStrictOrderedRing 𝕂] in
/-- A point with the volume form `1` is the unit. -/
theorem cls_point_one_gamma (h1 : A.Definable J {v : Fin 1 → SignedValueGroup O | v 0 = 1}) :
    (muGamma A 𝕂).cls (MuValueObject.point (J := J) (A := A) 1 h1) = 1 :=
  GradedScissors.cls_eq_one (C := muGamma A 𝕂)
    ⟨⟨(0 : Fin 1), ⟨Fin.elim0, mem_univ _⟩⟩, fun _ => Sigma.subtype_ext
      (Subsingleton.elim (α := Fin 1) _ _)
      (funext fun i => i.elim0), rfl⟩

omit [LinearOrder K] [IsStrictOrderedRing K] [IsStrictOrderedRing 𝕂] in
/-- Points with the same volume form have the same class. -/
theorem cls_point_congr_gamma {c c' : SignedValueGroup O}
    (hc : A.Definable J {v : Fin 1 → SignedValueGroup O | v 0 = c})
    (hc' : A.Definable J {v : Fin 1 → SignedValueGroup O | v 0 = c'}) (h : c = c') :
    (muGamma A 𝕂).cls (MuValueObject.point c hc) = (muGamma A 𝕂).cls (MuValueObject.point c' hc') := by
  subst h
  rfl

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The product of two points is the point with the product of the volume forms. -/
theorem cls_point_mul_gamma {c c' : SignedValueGroup O}
    (hc : A.Definable J {v : Fin 1 → SignedValueGroup O | v 0 = c})
    (hc' : A.Definable J {v : Fin 1 → SignedValueGroup O | v 0 = c'}) :
    (muGamma A 𝕂).cls (MuValueObject.point c hc) * (muGamma A 𝕂).cls (MuValueObject.point c' hc') =
      (muGamma A 𝕂).cls (MuValueObject.point (c * c') (gdef_const_mul hmul hc hc')) := by
  rw [← cls_prod_gamma 𝕂 hmul]
  apply GradedScissors.cls_eq_of_iso (C := muGamma A 𝕂)
  refine MuValueObject.isomorphic_of_perm 𝕂 _ _ (finCongr (Nat.one_mul 1)) 1
    (fun _ _ => ⟨fun _ => mem_univ _, fun _ => ⟨mem_univ _, mem_univ _⟩⟩) (fun _ _ => ?_)
  change c * c' = c * c' * signElement O (Equiv.Perm.sign (1 : Equiv.Perm (Fin 0)))
  rw [Equiv.Perm.sign_one, map_one, mul_one]

omit [IsStrictOrderedRing K] in
theorem finProdFinEquiv_symm_one_mul_snd {n : ℕ} (t : Fin (1 * n)) :
    ((finProdFinEquiv.symm t).2 : ℕ) = t := by
  simp [finProdFinEquiv]
  exact Nat.mod_eq_of_lt (by simpa using t.isLt)

omit [IsStrictOrderedRing K] in
theorem finProdFinEquiv_symm_mul_one_fst {n : ℕ} (t : Fin (n * 1)) :
    ((finProdFinEquiv.symm t).1 : ℕ) = t := by
  simp [finProdFinEquiv]

include hmul in
omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The classes of points commute with every class. -/
theorem cls_point_mul_comm_gamma {c : SignedValueGroup O}
    (hc : A.Definable J {v : Fin 1 → SignedValueGroup O | v 0 = c}) {k : ℕ}
    (X : MuValueObject (J := J) A k) :
    (muGamma A 𝕂).cls (MuValueObject.point c hc) * (muGamma A 𝕂).cls X =
      (muGamma A 𝕂).cls X * (muGamma A 𝕂).cls (MuValueObject.point c hc) := by
  rw [← cls_prod_gamma 𝕂 hmul, ← cls_prod_gamma 𝕂 hmul,
    ← cls_relabel_cast_gamma 𝕂 (Nat.zero_add k) ((MuValueObject.point c hc).prod hmul X),
    ← cls_relabel_cast_gamma 𝕂 (Nat.add_zero k) (X.prod hmul (MuValueObject.point c hc))]
  apply GradedScissors.cls_eq_of_iso (C := muGamma A 𝕂)
  let τ : Fin ((MuValueObject.point (J := J) (A := A) c hc).tags * X.tags) ≃
      Fin (X.tags * (MuValueObject.point (J := J) (A := A) c hc).tags) := finCongr (by
    change 1 * X.tags = X.tags * 1
    ring)
  have htag (t : Fin ((MuValueObject.point (J := J) (A := A) c hc).tags * X.tags)) :
      (finProdFinEquiv.symm t).2 = (finProdFinEquiv.symm (τ t)).1 :=
    Fin.ext ((finProdFinEquiv_symm_one_mul_snd (n := X.tags) t).trans
      (finProdFinEquiv_symm_mul_one_fst (n := X.tags) (τ t)).symm)
  have hcoord (x : Fin k → SignedValueGroup O) :
      (x ∘ finCongr (Nat.zero_add k)) ∘ finSumFinEquiv ∘ Sum.inr =
        (x ∘ finCongr (Nat.add_zero k)) ∘ finSumFinEquiv ∘ Sum.inl := by
    funext i
    simp only [Function.comp_apply]
    congr 1
    ext
    simp
    rfl
  refine MuValueObject.isomorphic_of_perm 𝕂 _ _ τ 1 (fun t x => ?_) (fun t x => ?_)
  · change (x ∘ finCongr (Nat.zero_add k)) ∘ finSumFinEquiv ∘ Sum.inl ∈ univ ∧
        (x ∘ finCongr (Nat.zero_add k)) ∘ finSumFinEquiv ∘ Sum.inr ∈
          X.piece (finProdFinEquiv.symm t).2 ↔
      (x ∘ finCongr (Nat.add_zero k)) ∘ finSumFinEquiv ∘ Sum.inl ∈
          X.piece (finProdFinEquiv.symm (τ t)).1 ∧
        (x ∘ finCongr (Nat.add_zero k)) ∘ finSumFinEquiv ∘ Sum.inr ∈ univ
    rw [hcoord]
    have e := congrArg (fun b => (x ∘ finCongr (Nat.add_zero k)) ∘ finSumFinEquiv ∘ Sum.inl ∈
      X.piece b) (htag t)
    exact ⟨fun h => ⟨e.mp h.2, mem_univ _⟩, fun h => ⟨mem_univ _, e.mpr h.1⟩⟩
  · obtain ⟨y, hy⟩ := x
    change c * X.form _ ⟨(y ∘ finCongr (Nat.zero_add k)) ∘ finSumFinEquiv ∘ Sum.inr, _⟩ =
      X.form _ ⟨(y ∘ finCongr (Nat.add_zero k)) ∘ finSumFinEquiv ∘ Sum.inl, _⟩ * c *
        signElement O (Equiv.Perm.sign (1 : Equiv.Perm (Fin k)))
    rw [Equiv.Perm.sign_one, map_one, mul_one, mul_comm]
    exact congrArg (· * c) (X.form_congr (htag t) (hcoord y) _ _)

end Classes

/-! ### The exchange rule -/

section ExchangeRule

variable (𝕂 : Type*) [Field 𝕂] [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂]
  [Module 𝕂 (Additive O.ValueGroupˣ)]
  (hmul : A.Definable J {v : Fin 3 → SignedValueGroup O | v 2 = v 0 * v 1})

include hmul in
omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem gdef_signElement (s : ℤˣ) :
    A.Definable J {v : Fin 1 → SignedValueGroup O | v 0 = signElement O s} := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · rw [map_one]
    exact gdef_one hmul
  · exact gdef_neg_one hmul

/-- The point of degree `0` with the volume form `±1`. -/
abbrev signPointGamma (s : ℤˣ) : MuValueObject (J := J) A 0 :=
  MuValueObject.point (signElement O s) (gdef_signElement hmul s)

/-- The point `[-1]` of `μΓ[0]`, with the volume form `-1`. -/
abbrev minusOnePointGamma : MuValueObject (J := J) A 0 :=
  signPointGamma hmul (-1)

omit [LinearOrder K] [IsStrictOrderedRing K] [IsStrictOrderedRing 𝕂] in
theorem cls_signPointGamma_one : (muGamma A 𝕂).cls (signPointGamma hmul 1) = 1 := by
  rw [cls_point_congr_gamma 𝕂 _ (gdef_one hmul) (map_one _)]
  exact cls_point_one_gamma 𝕂 (gdef_one hmul)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem cls_signPointGamma_mul (s s' : ℤˣ) :
    (muGamma A 𝕂).cls (signPointGamma hmul s) * (muGamma A 𝕂).cls (signPointGamma hmul s') =
      (muGamma A 𝕂).cls (signPointGamma hmul (s * s')) := by
  rw [cls_point_mul_gamma 𝕂 hmul]
  exact cls_point_congr_gamma 𝕂 _ _ (map_mul _ _ _).symm

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- `[-1]^n` is the point with the volume form `(-1)^n`. -/
theorem cls_minusOnePointGamma_pow (n : ℕ) :
    (muGamma A 𝕂).cls (minusOnePointGamma hmul) ^ n =
      (muGamma A 𝕂).cls (signPointGamma hmul ((-1) ^ n)) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, cls_signPointGamma_one]
  | succ n ih => rw [pow_succ, ih, cls_signPointGamma_mul 𝕂 hmul, pow_succ]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- `[-1]^2 = 1` in `K₊ μΓ[0]`. -/
theorem cls_minusOnePointGamma_sq :
    (muGamma A 𝕂).cls (minusOnePointGamma hmul) ^ 2 = 1 := by
  rw [cls_minusOnePointGamma_pow 𝕂 hmul, show ((-1 : ℤˣ) ^ 2) = 1 by decide,
    cls_signPointGamma_one]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The exchange of the factors: `U × V` is isomorphic to `V × U` times the point with the volume
form `(-1)^{kl}`, with the degrees identified. -/
theorem exchange_isomorphic_gamma {k l : ℕ} (U : MuValueObject (J := J) A k)
    (V : MuValueObject (J := J) A l) :
    (U.prod hmul V).Isomorphic 𝕂 (((V.prod hmul U).prod hmul
      (signPointGamma hmul ((-1) ^ (k * l)))).relabel
        (finCongr (by omega : l + k + 0 = k + l))) := by
  let fc : Fin (l + k + 0) ≃ Fin (k + l) := finCongr (by omega)
  let τ : Fin (U.tags * V.tags) ≃
      Fin ((V.tags * U.tags) * (signPointGamma (J := J) (A := A) hmul ((-1) ^ (k * l))).tags) :=
    finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans (finProdFinEquiv.trans
      (finCongr (by change V.tags * U.tags = V.tags * U.tags * 1; ring))))
  have hτ (t : Fin (U.tags * V.tags)) : finProdFinEquiv.symm (finProdFinEquiv.symm (τ t)).1 =
      ((finProdFinEquiv.symm t).2, (finProdFinEquiv.symm t).1) := by
    have e : (finProdFinEquiv.symm (τ t)).1 =
        finProdFinEquiv ((finProdFinEquiv.symm t).2, (finProdFinEquiv.symm t).1) :=
      Fin.ext ((finProdFinEquiv_symm_mul_one_fst (n := V.tags * U.tags) (τ t)).trans rfl)
    rw [e, Equiv.symm_apply_apply]
  have hb (t : Fin (U.tags * V.tags)) : (finProdFinEquiv.symm t).2 =
      (finProdFinEquiv.symm (finProdFinEquiv.symm (τ t)).1).1 := by rw [hτ]
  have ha (t : Fin (U.tags * V.tags)) : (finProdFinEquiv.symm t).1 =
      (finProdFinEquiv.symm (finProdFinEquiv.symm (τ t)).1).2 := by rw [hτ]
  have e1 (j : Fin l) : fc (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inl j)))) =
      (finCongr (Nat.add_comm k l)).symm (Fin.castAdd k j) := Fin.ext (by simp [fc])
  have e2 (i : Fin k) : fc (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inr i)))) =
      (finCongr (Nat.add_comm k l)).symm (Fin.natAdd l i) := Fin.ext (by simp [fc])
  have hB (x : Fin (k + l) → SignedValueGroup O) :
      (((x ∘ blockSwap k l) ∘ fc) ∘ finSumFinEquiv ∘ Sum.inl) ∘ finSumFinEquiv ∘ Sum.inl =
        x ∘ finSumFinEquiv ∘ Sum.inr := by
    funext j
    simp only [Function.comp_apply]
    rw [e1, blockSwap_castAdd, finSumFinEquiv_apply_right]
  have hA (x : Fin (k + l) → SignedValueGroup O) :
      (((x ∘ blockSwap k l) ∘ fc) ∘ finSumFinEquiv ∘ Sum.inl) ∘ finSumFinEquiv ∘ Sum.inr =
        x ∘ finSumFinEquiv ∘ Sum.inl := by
    funext i
    simp only [Function.comp_apply]
    rw [e2, blockSwap_natAdd, finSumFinEquiv_apply_left]
  refine MuValueObject.isomorphic_of_perm 𝕂 _ _ τ (blockSwap k l) (fun t x => ?_) (fun t x => ?_)
  · change (x ∘ finSumFinEquiv ∘ Sum.inl ∈ U.piece (finProdFinEquiv.symm t).1 ∧
        x ∘ finSumFinEquiv ∘ Sum.inr ∈ V.piece (finProdFinEquiv.symm t).2) ↔
      ((((x ∘ blockSwap k l) ∘ fc) ∘ finSumFinEquiv ∘ Sum.inl) ∘ finSumFinEquiv ∘ Sum.inl ∈
          V.piece (finProdFinEquiv.symm (finProdFinEquiv.symm (τ t)).1).1 ∧
        (((x ∘ blockSwap k l) ∘ fc) ∘ finSumFinEquiv ∘ Sum.inl) ∘ finSumFinEquiv ∘ Sum.inr ∈
          U.piece (finProdFinEquiv.symm (finProdFinEquiv.symm (τ t)).1).2) ∧
        ((x ∘ blockSwap k l) ∘ fc) ∘ finSumFinEquiv ∘ Sum.inr ∈ univ
    rw [hA, hB]
    have eV := congrArg (fun b => x ∘ finSumFinEquiv ∘ Sum.inr ∈ V.piece b) (hb t)
    have eU := congrArg (fun b => x ∘ finSumFinEquiv ∘ Sum.inl ∈ U.piece b) (ha t)
    exact ⟨fun h => ⟨⟨eV.mp h.2, eU.mp h.1⟩, mem_univ _⟩,
      fun h => ⟨eU.mpr h.1.2, eV.mpr h.1.1⟩⟩
  · obtain ⟨y, hy⟩ := x
    change U.form _ ⟨y ∘ finSumFinEquiv ∘ Sum.inl, _⟩ * V.form _ ⟨y ∘ finSumFinEquiv ∘ Sum.inr, _⟩ =
      (V.form _ ⟨(((y ∘ blockSwap k l) ∘ fc) ∘ finSumFinEquiv ∘ Sum.inl) ∘
          finSumFinEquiv ∘ Sum.inl, _⟩ *
        U.form _ ⟨(((y ∘ blockSwap k l) ∘ fc) ∘ finSumFinEquiv ∘ Sum.inl) ∘
          finSumFinEquiv ∘ Sum.inr, _⟩ * signElement O ((-1) ^ (k * l))) *
        signElement O (Equiv.Perm.sign (blockSwap k l))
    rw [sign_blockSwap, mul_assoc _ (signElement O _), signElement_mul_self, mul_one, mul_comm]
    exact congrArg₂ (· * ·) (V.form_congr (hb t) (hB y).symm _ _)
      (U.form_congr (ha t) (hA y).symm _ _)

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **The exchange rule** (the paragraph after Definition 3.14), in `K₊ μΓ[*]`:
`[U][V] = [-1]^{kl}[V][U]` for objects `U`, `V` of degrees `k`, `l`. -/
theorem exchange_gamma {k l : ℕ} (U : MuValueObject (J := J) A k)
    (V : MuValueObject (J := J) A l) :
    (muGamma A 𝕂).cls U * (muGamma A 𝕂).cls V =
      (muGamma A 𝕂).cls (minusOnePointGamma hmul) ^ (k * l) *
        ((muGamma A 𝕂).cls V * (muGamma A 𝕂).cls U) := by
  rw [← cls_prod_gamma 𝕂 hmul U V, GradedScissors.cls_eq_of_iso (C := muGamma A 𝕂)
    (exchange_isomorphic_gamma 𝕂 hmul U V), cls_relabel_cast_gamma, cls_prod_gamma 𝕂 hmul,
    cls_minusOnePointGamma_pow 𝕂 hmul, ← cls_prod_gamma 𝕂 hmul V U,
    cls_point_mul_comm_gamma 𝕂 hmul]

end ExchangeRule

end IntegrationTCVF.Section3
