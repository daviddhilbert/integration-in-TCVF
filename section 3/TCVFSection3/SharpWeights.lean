module

public import TCVFSection3.ProductCovers
import all Section4.NormalRectangles
import all Section4.ResidueWeights
import all Section4.RectangleClasses
import all Section4.SignedRectangleFactors
import all Section4.SignedValueGeneration
import all Section4.ValuePullback

/-!
# The weight of the lift of a value object

The class of an object of `μΓ[h]` is the sum of the classes of its pieces (`cls_eq_sum_single`).
The pullback `(Z^♯, σ ∘ vrv)` of a set `Z ⊆ Γ^h` with a volume form `σ` is covered by one
weighted rectangle for each pattern of signs `b ∈ {±1}^h` (`sharpCover`): the rectangle has no
residue coordinates, its values are those `γ` with `(b_i γ_i)_i ∈ Z`, and its chart multiplies the
coordinates with `b_i = -1` by `rv(-1)`. The value factor of the rectangle of `b` is isomorphic in
`μΓ[h]` to the part of `(Z, σ)` with the signs `b` (`patPiece_isomorphic`), so the weight of the
pullback is the image of `[(Z, σ)]` (`coverWeight_sharpObject`).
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

/-! ### The pieces of an object of `μΓ` -/

section Tags

variable [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Module F (Additive O.ValueGroupˣ)]
  {JS : Language} [JS.Structure (SignedValueGroup O)] {A : Set (SignedValueGroup O)}

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- A map of the tags that keeps the coordinates and the volume forms and is a bijection on the
points is an isomorphism of `μΓ[k]`. -/
theorem MuValueObject.isomorphic_of_tagMap {k : ℕ} (U V : MuValueObject (J := JS) A k)
    (f : Fin U.tags → Fin V.tags)
    (hmem : ∀ t x, x ∈ U.piece t → x ∈ V.piece (f t))
    (hsurj : ∀ t' y, y ∈ V.piece t' → ∃ t, f t = t' ∧ y ∈ U.piece t)
    (hinj : ∀ t₁ t₂ x, x ∈ U.piece t₁ → x ∈ U.piece t₂ → f t₁ = f t₂ → t₁ = t₂)
    (hform : ∀ t (x : U.piece t), U.form t x = V.form (f t) ⟨x.val, hmem t x.val x.property⟩) :
    U.Isomorphic F V := by
  let g : U.data.points → V.data.points := fun p =>
    ⟨f p.1, ⟨p.2.val, hmem p.1 p.2.val p.2.property⟩⟩
  have hg : Function.Bijective g := by
    constructor
    · rintro ⟨t₁, x₁⟩ ⟨t₂, x₂⟩ h
      have h1 : f t₁ = f t₂ := congrArg Sigma.fst h
      have h2 : x₁.val = x₂.val :=
        congrArg (fun q : V.data.points => (q.2 : Fin k → SignedValueGroup O)) h
      have ht : t₁ = t₂ := hinj t₁ t₂ x₁.val x₁.property (h2 ▸ x₂.property) h1
      exact Sigma.subtype_ext ht h2
    · rintro ⟨t', y⟩
      obtain ⟨t, ht, hy⟩ := hsurj t' y.val y.property
      exact ⟨⟨t, ⟨y.val, hy⟩⟩, Sigma.subtype_ext ht rfl⟩
  let Φ := Equiv.ofBijective g hg
  refine ⟨⟨Φ, U.definable_graph_of_perm V Φ f (Equiv.refl _) (fun _ => ⟨rfl, rfl⟩)
    (fun t x hx => hmem t x hx), fun p => ?_, ⟨fun _ => ∅, fun _ => definable_empty,
    fun _ => gammaDimLT_empty k, fun p _ => ?_⟩⟩⟩
  · change (U.form p.1 p.2).2 = (V.form (f p.1) ⟨p.2.val, _⟩).2 *
      (valueJacobian O p.2.val p.2.val).2
    rw [hform p.1 p.2]
    simp [valueJacobian]
  · refine ⟨1, 1, ⟨univ, @isOpen_univ _ (@Pi.topologicalSpace (Fin k) _ fun _ => gammaTopology O),
      mem_univ _, 0, fun q hq hs _ => ⟨?_, fun i => hs i, fun i => ?_⟩⟩, ?_, ?_⟩
    · change f q.1 = f p.1
      rw [hq]
    · change Additive.ofMul (q.2.val i).2 =
        ∑ j, (1 : Matrix (Fin k) (Fin k) F) i j • Additive.ofMul (q.2.val j).2 + (0 : Fin k → _) i
      simp [Matrix.one_apply]
    · simp
    · change U.form p.1 p.2 = V.form (f p.1) ⟨p.2.val, _⟩ * valueJacobian O p.2.val p.2.val *
        ((1 : SignTypeˣ), 1)
      rw [hform p.1 p.2]
      simp [valueJacobian]

/-- The pieces of an object with their tags in a finite set `s`, and empty sets elsewhere. -/
@[expose]
def tagPart {k : ℕ} (U : MuValueObject (J := JS) A k) (s : Finset (Fin U.tags)) (t : Fin U.tags) :
    Set (Fin k → SignedValueGroup O) :=
  if t ∈ s then U.piece t else ∅

omit [LinearOrder K] [IsStrictOrderedRing K] [IsStrictOrderedRing F] in
theorem mem_tagPart {k : ℕ} {U : MuValueObject (J := JS) A k} {s : Finset (Fin U.tags)}
    {t : Fin U.tags} {x : Fin k → SignedValueGroup O} :
    x ∈ tagPart U s t ↔ t ∈ s ∧ x ∈ U.piece t := by
  unfold tagPart
  split_ifs with h
  · exact ⟨fun hx => ⟨h, hx⟩, fun hx => hx.2⟩
  · exact ⟨fun hx => absurd hx (notMem_empty x), fun hx => absurd hx.1 h⟩

omit [LinearOrder K] [IsStrictOrderedRing K] [IsStrictOrderedRing F] in
theorem tagPart_definable {k : ℕ} (U : MuValueObject (J := JS) A k) (s : Finset (Fin U.tags))
    (t : Fin U.tags) : A.Definable JS (tagPart U s t) := by
  unfold tagPart
  split_ifs
  · exact U.isDefinable t
  · exact definable_empty

omit [LinearOrder K] [IsStrictOrderedRing K] [IsStrictOrderedRing F] in
theorem tagPart_subset {k : ℕ} (U : MuValueObject (J := JS) A k) (s : Finset (Fin U.tags))
    (t : Fin U.tags) : tagPart U s t ⊆ U.piece t := fun _ hx => (mem_tagPart.mp hx).2

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The restriction to the pieces with tags in `s` has the class of the sum of these pieces. -/
theorem cls_restrict_tagPart {k : ℕ} (U : MuValueObject (J := JS) A k) (s : Finset (Fin U.tags)) :
    (muGamma (J := JS) A F).cls (U.restrict (tagPart U s) (tagPart_definable U s)
        (tagPart_subset U s)) =
      ∑ t ∈ s, (muGamma (J := JS) A F).cls (MuValueObject.single (U.piece t) (U.isDefinable t)
        (U.form t) (U.form_definable t)) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    apply GradedScissors.cls_eq_zero (C := muGamma (J := JS) A F)
    exact ⟨fun p => absurd (mem_tagPart.mp (show p.2.val ∈ tagPart U ∅ p.1 from
      p.2.property)).1 (Finset.notMem_empty _)⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ← ih]
    apply GradedScissors.cls_eq_add (C := muGamma (J := JS) A F)
    refine ⟨tagPart U {a}, tagPart U s, tagPart_definable U {a}, tagPart_definable U s,
      fun t x hx => ?_, fun t x hx => ?_, fun t => ?_, fun t => ?_, ?_, ?_⟩
    · obtain ⟨ht, hx⟩ := mem_tagPart.mp hx
      exact mem_tagPart.mpr ⟨Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp ht)), hx⟩
    · obtain ⟨ht, hx⟩ := mem_tagPart.mp hx
      exact mem_tagPart.mpr ⟨Finset.mem_insert_of_mem ht, hx⟩
    · refine Set.disjoint_left.mpr fun x h1 h2 => ?_
      have e := Finset.mem_singleton.mp (mem_tagPart.mp h1).1
      exact ha (e ▸ (mem_tagPart.mp h2).1)
    · change tagPart U {a} t ∪ tagPart U s t = tagPart U (insert a s) t
      ext x
      simp only [mem_union, mem_tagPart, Finset.mem_singleton, Finset.mem_insert]
      tauto
    · refine MuValueObject.isomorphic_of_tagMap _ _ (fun _ => ⟨0, Nat.one_pos⟩) (fun t x hx => ?_)
        (fun t' y hy => ⟨a, Subsingleton.elim (α := Fin 1) _ _,
          mem_tagPart.mpr ⟨Finset.mem_singleton_self a, hy⟩⟩)
        (fun t₁ t₂ x h₁ h₂ _ => ?_) (fun t x => ?_)
      · obtain ⟨ht, hx⟩ := mem_tagPart.mp hx
        rw [Finset.mem_singleton] at ht
        exact ht ▸ hx
      · exact (Finset.mem_singleton.mp (mem_tagPart.mp h₁).1).trans
          (Finset.mem_singleton.mp (mem_tagPart.mp h₂).1).symm
      · have ht := Finset.mem_singleton.mp (mem_tagPart.mp x.property).1
        exact U.form_congr ht rfl _ _
    · exact MuValueObject.isomorphic_of_tagMap _ _ id (fun _ _ hx => hx)
        (fun t' _ hy => ⟨t', rfl, hy⟩) (fun _ _ _ _ _ h => h) (fun _ _ => rfl)

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **The class of an object of `μΓ[k]` is the sum of the classes of its pieces.** -/
theorem cls_eq_sum_single {k : ℕ} (U : MuValueObject (J := JS) A k) :
    (muGamma (J := JS) A F).cls U =
      ∑ t, (muGamma (J := JS) A F).cls (MuValueObject.single (U.piece t) (U.isDefinable t)
        (U.form t) (U.form_definable t)) := by
  rw [← cls_restrict_tagPart U Finset.univ]
  apply GradedScissors.cls_eq_of_iso (C := muGamma (J := JS) A F)
  exact MuValueObject.isomorphic_of_tagMap _ _ id
    (fun t x hx => mem_tagPart.mpr ⟨Finset.mem_univ t, hx⟩)
    (fun t' y hy => ⟨t', rfl, (mem_tagPart.mp hy).2⟩) (fun _ _ _ _ _ h => h) (fun _ _ => rfl)

end Tags

/-! ### Sign patterns -/

section Patterns

/-- Multiplying the signed values by the signs `b`. -/
@[expose]
def patFlip {h : ℕ} (b : Fin h → SignTypeˣ) (β : Fin h → SignedValueGroup O) :
    Fin h → SignedValueGroup O :=
  fun i => ((b i, 1) : SignedValueGroup O) * β i

/-- The sign `Π b_i` of a pattern, as a signed value. -/
@[expose]
def patConst {h : ℕ} (b : Fin h → SignTypeˣ) : SignedValueGroup O := (∏ i, b i, 1)

/-- The coordinates with the sign `-1` in a pattern. -/
@[expose]
def patBool {h : ℕ} (b : Fin h → SignTypeˣ) (i : Fin h) : Bool := decide (b i = -1)

/-- The values `γ` with `(b_i γ_i)_i ∈ Z`. -/
@[expose]
def patValues {h : ℕ} (Z : Set (Fin h → SignedValueGroup O)) (b : Fin h → SignTypeˣ) :
    Set (Fin h → Additive O.ValueGroupˣ) :=
  {γ | positiveValueLabel O ∘ γ ∈ patFlip b ⁻¹' Z}

/-- The part of `Z` with the signs `b`. -/
@[expose]
def patPiece {h : ℕ} (Z : Set (Fin h → SignedValueGroup O)) (b : Fin h → SignTypeˣ) :
    Set (Fin h → SignedValueGroup O) :=
  {β | β ∈ Z ∧ ∀ i, (β i).1 = b i}

/-- The volume form `β ↦ σ(bβ) Π b_i` on the values of the rectangle of the pattern `b`. -/
@[expose]
def patForm {h : ℕ} {Z : Set (Fin h → SignedValueGroup O)} (σ : Z → SignedValueGroup O)
    (b : Fin h → SignTypeˣ) (β : Fin h → SignedValueGroup O) : SignedValueGroup O := by
  classical
  exact (if hβ : patFlip b β ∈ Z then σ ⟨_, hβ⟩ else 1) * patConst b

theorem signUnit_mul_self : ∀ a : SignTypeˣ, a * a = 1 := by decide

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem signPair_mul_self (a : SignTypeˣ) :
    ((a, 1) : SignedValueGroup O) * (a, 1) = 1 := by
  rw [Prod.mk_mul_mk, signUnit_mul_self, one_mul]
  rfl

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem patFlip_patFlip {h : ℕ} (b : Fin h → SignTypeˣ) (β : Fin h → SignedValueGroup O) :
    patFlip b (patFlip b β) = β := by
  funext i
  unfold patFlip
  rw [← mul_assoc, signPair_mul_self, one_mul]

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem patConst_mul_self {h : ℕ} (b : Fin h → SignTypeˣ) :
    patConst (O := O) b * patConst b = 1 :=
  signPair_mul_self _

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem patFlip_fst {h : ℕ} (b : Fin h → SignTypeˣ) (β : Fin h → SignedValueGroup O) (i : Fin h) :
    (patFlip b β i).1 = b i * (β i).1 := rfl

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem patFlip_snd {h : ℕ} (b : Fin h → SignTypeˣ) (β : Fin h → SignedValueGroup O) (i : Fin h) :
    (patFlip b β i).2 = (β i).2 := one_mul _

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem valueJacobian_patFlip {h : ℕ} (b : Fin h → SignTypeˣ) (β : Fin h → SignedValueGroup O) :
    valueJacobian O β (patFlip b β) = patConst b := by
  unfold valueJacobian patFlip
  rw [Finset.prod_mul_distrib]
  have e : ∏ i, ((b i, 1) : SignedValueGroup O) = patConst b := by
    unfold patConst
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_prod]
    · rw [Prod.snd_prod]
      simp
  rw [e, mul_comm (patConst b), ← mul_assoc, inv_mul_cancel, one_mul]

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem patSign_eq {h : ℕ} (b : Fin h → SignTypeˣ) (i : Fin h) :
    (if patBool b i then signElement O (-1) else 1) = ((b i, 1) : SignedValueGroup O) := by
  unfold patBool
  by_cases hb : b i = -1
  · simp only [hb, decide_true, ite_true]
    rfl
  · have h1 : b i = 1 := by
      by_contra h'
      exact hb (signUnit_eq_neg_one _ h')
    simp only [h1]
    rfl

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem patPiece_subset {h : ℕ} {Z : Set (Fin h → SignedValueGroup O)} {b : Fin h → SignTypeˣ} :
    patPiece Z b ⊆ Z := fun _ hx => hx.1

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem patForm_of_mem {h : ℕ} {Z : Set (Fin h → SignedValueGroup O)} (σ : Z → SignedValueGroup O)
    (b : Fin h → SignTypeˣ) {β : Fin h → SignedValueGroup O} (hβ : patFlip b β ∈ Z) :
    patForm σ b β = σ ⟨_, hβ⟩ * patConst b := by
  unfold patForm
  rw [dite_eq_left hβ]

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem mem_signedSet_patValues {h : ℕ} {Z : Set (Fin h → SignedValueGroup O)}
    {b : Fin h → SignTypeˣ} {β : Fin h → SignedValueGroup O} :
    β ∈ signedSet (patValues Z b) ↔ (∀ i, (β i).1 = 1) ∧ patFlip b β ∈ Z := by
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    exact ⟨fun i => rfl, hγ⟩
  · rintro ⟨h1, h2⟩
    have e : positiveValueLabel O ∘ (fun i => Additive.ofMul (β i).2) = β :=
      funext fun i => Prod.ext (h1 i).symm rfl
    refine ⟨fun i => Additive.ofMul (β i).2, ?_, e⟩
    change positiveValueLabel O ∘ (fun i => Additive.ofMul (β i).2) ∈ patFlip b ⁻¹' Z
    rw [e]
    exact h2

theorem lab_signFlip_patBool {h : ℕ} (b : Fin h → SignTypeˣ) {t : Fin h → RV0 O}
    (ht : ∀ i, t i ≠ 0) :
    signedLabel O hO.out ∘ signFlip (patBool b) t = patFlip b (signedLabel O hO.out ∘ t) := by
  funext i
  change signedLabel O hO.out (signFlip (patBool b) t i) = _
  rw [signedLabel_signFlip (patBool b) ht i, patSign_eq]
  rfl

end Patterns

/-! ### Definability of the patterns -/

section PatternDefinability

variable {JS : Language} [JS.Structure (SignedValueGroup O)] {A : Set (SignedValueGroup O)}
  (hmul : A.Definable JS {v : Fin 3 → SignedValueGroup O | v 2 = v 0 * v 1})

include hmul

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem gdef_signConst (a : SignTypeˣ) :
    A.Definable JS {v : Fin 1 → SignedValueGroup O | v 0 = (a, 1)} := by
  by_cases ha : a = 1
  · subst ha
    exact gdef_one hmul
  · rw [signUnit_eq_neg_one a ha]
    exact gdef_neg_one hmul

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem gdef_constMul_coord {I : Type*} {c : SignedValueGroup O}
    (hc : A.Definable JS {v : Fin 1 → SignedValueGroup O | v 0 = c}) (i j : I) :
    A.Definable JS {w : I → SignedValueGroup O | w j = c * w i} := by
  have h := Definable.exists_of_finite (β := Fin 1)
    ((hc.preimage_comp (fun _ : Fin 1 => (Sum.inr 0 : I ⊕ Fin 1))).inter
      (gdef_mul hmul (Sum.inr 0 : I ⊕ Fin 1) (Sum.inl i) (Sum.inl j)))
  convert h using 1
  ext w
  change w j = c * w i ↔ ∃ u : Fin 1 → SignedValueGroup O, u 0 = c ∧ w j = u 0 * w i
  exact ⟨fun h => ⟨fun _ => c, rfl, h⟩, fun ⟨u, hu, h⟩ => hu ▸ h⟩

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- The graph of the multiplication by a sign pattern on a definable set is definable. -/
theorem patFlip_graph_definable {h : ℕ} (b : Fin h → SignTypeˣ)
    {E : Set (Fin h → SignedValueGroup O)} (hE : A.Definable JS E) :
    A.Definable JS {w : Fin h ⊕ Fin h → SignedValueGroup O |
      w ∘ Sum.inl ∈ E ∧ w ∘ Sum.inr = patFlip b (w ∘ Sum.inl)} := by
  have h := (hE.preimage_comp Sum.inl).inter (definable_iInter_of_finite fun i : Fin h =>
    gdef_constMul_coord hmul (gdef_signConst hmul (b i)) (Sum.inl i : Fin h ⊕ Fin h) (Sum.inr i))
  convert h using 1
  ext w
  constructor
  · rintro ⟨hw, he⟩
    exact ⟨hw, mem_iInter.mpr fun i => congrFun he i⟩
  · rintro ⟨hw, he⟩
    exact ⟨hw, funext fun i => mem_iInter.mp he i⟩

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem patFlip_preimage_definable {h : ℕ} (b : Fin h → SignTypeˣ)
    {Z : Set (Fin h → SignedValueGroup O)} (hZ : A.Definable JS Z) :
    A.Definable JS (patFlip b ⁻¹' Z) := by
  have h := Definable.exists_of_finite (β := Fin h)
    ((patFlip_graph_definable hmul b (Set.definable_univ (L := JS) (A := A))).inter
      (hZ.preimage_comp Sum.inr))
  convert h using 1
  ext β
  constructor
  · intro hβ
    exact ⟨patFlip b β, ⟨mem_univ _, rfl⟩, hβ⟩
  · rintro ⟨u, ⟨-, hu⟩, hZu⟩
    change u = patFlip b β at hu
    change u ∈ Z at hZu
    change patFlip b β ∈ Z
    rw [← hu]
    exact hZu

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- **A volume form composed with a map with definable graph, times a definable constant, is
definable.** -/
theorem form_comp_definable {h : ℕ} {D E : Set (Fin h → SignedValueGroup O)}
    (f : (Fin h → SignedValueGroup O) → Fin h → SignedValueGroup O) (hf : ∀ x ∈ E, f x ∈ D)
    (hgraph : A.Definable JS {w : Fin h ⊕ Fin h → SignedValueGroup O |
      w ∘ Sum.inl ∈ E ∧ w ∘ Sum.inr = f (w ∘ Sum.inl)})
    (σ : D → SignedValueGroup O)
    (hσ : A.Definable JS {w : Fin (h + 1) → SignedValueGroup O |
      ∃ x : D, x.val = Fin.init w ∧ w (Fin.last h) = σ x})
    {c : SignedValueGroup O} (hc : A.Definable JS {v : Fin 1 → SignedValueGroup O | v 0 = c})
    (g : (Fin h → SignedValueGroup O) → SignedValueGroup O)
    (hg : ∀ x (hx : x ∈ E), g x = σ ⟨f x, hf x hx⟩ * c) :
    A.Definable JS {w : Fin (h + 1) → SignedValueGroup O |
      ∃ x : E, x.val = Fin.init w ∧ w (Fin.last h) = g x.val} := by
  let e1 : Fin h ⊕ Fin h → Fin (h + 1) ⊕ (Fin h ⊕ Fin 2) :=
    Sum.elim (fun i => .inl i.castSucc) (fun i => .inr (.inl i))
  let e2 : Fin (h + 1) → Fin (h + 1) ⊕ (Fin h ⊕ Fin 2) :=
    fun i => Fin.lastCases (.inr (.inr 0)) (fun j => .inr (.inl j)) i
  have Q := Definable.exists_of_finite (β := Fin h ⊕ Fin 2)
    ((hgraph.preimage_comp e1).inter ((hσ.preimage_comp e2).inter
      ((hc.preimage_comp (fun _ : Fin 1 => (Sum.inr (Sum.inr 1) : Fin (h + 1) ⊕ (Fin h ⊕ Fin 2)))).inter
        (gdef_mul hmul (Sum.inr (Sum.inr 0) : Fin (h + 1) ⊕ (Fin h ⊕ Fin 2)) (Sum.inr (Sum.inr 1))
          (Sum.inl (Fin.last h))))))
  have k1 (w : Fin (h + 1) → SignedValueGroup O) (u : Fin h ⊕ Fin 2 → SignedValueGroup O) :
      Fin.init (Sum.elim w u ∘ e2) = u ∘ Sum.inl :=
    init_comp_lastCases (Sum.elim w u) _ _
  have k2 (w : Fin (h + 1) → SignedValueGroup O) (u : Fin h ⊕ Fin 2 → SignedValueGroup O) :
      (Sum.elim w u ∘ e2) (Fin.last h) = u (.inr 0) := by
    simp [e2]
  convert Q using 1
  ext w
  constructor
  · rintro ⟨x, hx, hw⟩
    let y : D := ⟨f x.val, hf _ x.property⟩
    refine ⟨Sum.elim (f x.val) ![σ y, c], ⟨?_, ?_⟩, ⟨y, ?_, ?_⟩, rfl, ?_⟩
    · change Fin.init w ∈ E
      rw [← hx]
      exact x.property
    · change f x.val = f (Fin.init w)
      rw [hx]
    · rw [k1]
      rfl
    · exact k2 w _
    · change w (Fin.last h) = σ y * c
      rw [hw, hg _ x.property]
  · rintro ⟨u, ⟨h1, h2⟩, ⟨y, hy, hy'⟩, h3, h4⟩
    change Fin.init w ∈ E at h1
    change u ∘ Sum.inl = f (Fin.init w) at h2
    rw [k1] at hy
    have hy'' : u (.inr 0) = σ y := (k2 w u).symm.trans hy'
    change u (Sum.inr 1) = c at h3
    change w (Fin.last h) = u (Sum.inr 0) * u (Sum.inr 1) at h4
    have hyv : y = ⟨f (Fin.init w), hf _ h1⟩ := Subtype.ext (hy.trans h2)
    refine ⟨⟨Fin.init w, h1⟩, rfl, ?_⟩
    rw [hg _ h1, h4, h3, hy'', hyv]

end PatternDefinability

/-! ### The cover of a pullback by sign patterns -/

section PatternCharts

variable [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Module F (Additive (PositiveRV O))]
  [Module F (Additive O.ValueGroupˣ)]
  {J JG JS : Language} [J.Structure K] [J.Structure (Residue O)] [JG.Structure O.ValueGroupˣ]
  [JS.Structure (SignedValueGroup O)] {P : F → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}
  {v : Additive (PositiveRV O) →ₗ[F] Additive O.ValueGroupˣ}
  {G : Submodule F (Additive O.ValueGroupˣ)} {A : Set (SignedValueGroup O)}

local instance swAdditiveStructure : JG.Structure (Additive O.ValueGroupˣ) :=
  inferInstanceAs (JG.Structure O.ValueGroupˣ)

local instance swSignedStructure : JS.Structure (SignTypeˣ × Additive O.ValueGroupˣ) :=
  inferInstanceAs (JS.Structure (SignedValueGroup O))

local notation "M₀" => canonicalStructure (L := J) O hO.out P
local notation "lab" => signedLabel O hO.out

variable (interpret : SignedInterpretation (J := JG) (H := JS) (G : Set (Additive O.ValueGroupˣ)) A)
  (hmul : A.Definable JS {v : Fin 3 → SignedValueGroup O | v 2 = v 0 * v 1})
  (hv : ∀ x, v x = Additive.ofMul (positiveValueMap O x.toMul))
  (powers : ∀ e (x : Additive (PositiveRV O)), positiveRVToRV0 O (e • x).toMul =
    P e (positiveRVToRV0 O x.toMul))
  (neg : rv O (-1) ∈ S.carrier .rv)
  (pull : ∀ {r} {D : Set (Fin r → Additive O.ValueGroupˣ)},
    (G : Set (Additive O.ValueGroupˣ)).Definable JG D →
      isRVSet (canonicalStructure (L := J) O hO.out P) S (positiveSharp O v D))
  (defSharp : ∀ {k} {D : Set (Fin k → SignedValueGroup O)}, A.Definable JS D →
    isRVSet (canonicalStructure (L := J) O hO.out P) S
      (sharp (canonicalStructure (L := J) O hO.out P) (signedLabel O hO.out) D))
  {h : ℕ} {Z : Set (Fin h → SignedValueGroup O)} (hZ : A.Definable JS Z)
  (σ : Z → SignedValueGroup O)
  (hσ : A.Definable JS {w : Fin (h + 1) → SignedValueGroup O |
    ∃ x : Z, x.val = Fin.init w ∧ w (Fin.last h) = σ x})

include interpret hmul hZ in
omit [LinearOrder F] [IsStrictOrderedRing F] [Module F (Additive (PositiveRV O))]
  [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem patValues_definable (b : Fin h → SignTypeˣ) :
    (G : Set (Additive O.ValueGroupˣ)).Definable JG (patValues Z b) :=
  (interpret _).mp (patFlip_preimage_definable hmul b hZ) (fun _ => 1)

include interpret hZ in
omit [LinearOrder F] [IsStrictOrderedRing F] [Module F (Additive (PositiveRV O))]
  [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem patPiece_definable (b : Fin h → SignTypeˣ) : A.Definable JS (patPiece Z b) := by
  have hs := signed_stratum_definable (V := Additive O.ValueGroupˣ) (Z := SignTypeˣ) (J := JG)
    (H := JS) (G : Set (Additive O.ValueGroupˣ)) A @interpret b univ Set.definable_univ
  convert hZ.inter hs using 1
  ext β
  constructor
  · rintro ⟨hβ, hb⟩
    exact ⟨hβ, fun i => Additive.ofMul (β i).2, mem_univ _,
      funext fun i => Prod.ext (hb i).symm rfl⟩
  · rintro ⟨hβ, γ, -, hγ⟩
    exact ⟨hβ, fun i => by rw [← hγ]; rfl⟩

/-- **The weighted rectangle of the sign pattern `b`**: no residue coordinates, the values `γ`
with `(b_i γ_i)_i ∈ Z`, and the volume form `β ↦ σ(bβ) Π b_i`. -/
@[expose]
def patRect (b : Fin h → SignTypeˣ) :
    WRect (S := S) (v := v) (G := G) (JG := JG) (JS := JS) (A := A) h where
  rect := ⟨0, h, Nat.zero_add h, univ, patValues Z b,
    unit_univ_definable O v hv hO.out P S (Equiv.refl (Fin 0)),
    patValues_definable interpret hmul hZ b⟩
  form := patForm σ b
  form_def := form_comp_definable hmul (patFlip b)
    (fun _ hx => (mem_signedSet_patValues.mp hx).2)
    (patFlip_graph_definable hmul b
      (signedSet_definable interpret (patValues_definable interpret hmul hZ b)))
    σ hσ (gdef_signConst hmul (∏ i, b i)) (patForm σ b) (fun _ hx => patForm_of_mem σ b
      (mem_signedSet_patValues.mp hx).2)

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem patRect_canon_symm (b : Fin h → SignTypeˣ) (i : Fin h) :
    (patRect (S := S) (G := G) interpret hmul hv hZ σ hσ b).canon.symm i = Sum.inr i := by
  rw [Equiv.symm_apply_eq]
  apply Fin.ext
  simp [WRect.canon, patRect]

include hv in
omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem mem_patRect_points (b : Fin h → SignTypeˣ) {p : Fin 0 ⊕ Fin h → RV0 O} :
    p ∈ (patRect (S := S) (G := G) interpret hmul hv hZ σ hσ b).rect.points ↔
      (∀ j, IsPositiveRV O (p (.inr j))) ∧ patFlip b (lab ∘ (p ∘ Sum.inr)) ∈ Z := by
  change p ∘ Sum.inl ∈ unitSet O v (Equiv.refl _) univ ∧
    p ∘ Sum.inr ∈ positiveSharp O v {γ | positiveValueLabel O ∘ γ ∈ patFlip b ⁻¹' Z} ↔ _
  rw [mem_positiveSharp_iff hv]
  constructor
  · rintro ⟨-, h⟩
    exact h
  · intro h
    exact ⟨⟨Fin.elim0, mem_univ _, funext fun i => i.elim0⟩, h⟩

include hv in
omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem patChart_mem (b : Fin h → SignTypeˣ)
    (p : (patRect (S := S) (G := G) interpret hmul hv hZ σ hσ b).rect.points) :
    signFlip (patBool b) (p.val ∘ Sum.inr) ∈ sharp M₀ lab Z := by
  obtain ⟨hpos, hZ'⟩ := (mem_patRect_points interpret hmul hv hZ σ hσ b).mp p.property
  have hnz : ∀ j, (p.val ∘ Sum.inr) j ≠ 0 := fun j => (hpos j).ne_zero
  refine ⟨fun j => signFlip_ne_zero _ hnz j, ?_⟩
  change lab ∘ signFlip (patBool b) (p.val ∘ Sum.inr) ∈ Z
  rw [lab_signFlip_patBool b hnz]
  exact hZ'

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem detSign_one : detSign (1 : Matrix (Fin h) (Fin h) F) = 1 := by
  simp [detSign]

/-- **The chart of the rectangle of the pattern `b`** in the pullback `(Z^♯, σ ∘ vrv)`: the
coordinates with `b_i = -1` are multiplied by `rv(-1)`. -/
@[expose]
def patChart (b : Fin h → SignTypeˣ) :
    WChart (patRect (S := S) (G := G) interpret hmul hv hZ σ hσ b)
      (sharpObject defSharp hZ σ hσ) where
  toFun p := ⟨signFlip (patBool b) (p.val ∘ Sum.inr),
    patChart_mem interpret hmul hv hZ σ hσ b p⟩
  injective p q hpq := by
    have h1 : signFlip (patBool b) (p.val ∘ Sum.inr) = signFlip (patBool b) (q.val ∘ Sum.inr) :=
      congrArg Subtype.val hpq
    have h2 := signFlip_injective (patBool b) h1
    exact Subtype.ext (funext fun (i : Fin 0 ⊕ Fin h) => by
      rcases i with i | i
      · exact i.elim0
      · exact congrFun h2 i)
  graph := by
    have h := isRVSet_inter (isRVSet_precomp (M := M₀) (S := S)
      (Sum.inl : Fin 0 ⊕ Fin h → (Fin 0 ⊕ Fin h) ⊕ Fin h)
      ((patRect (S := S) (G := G) interpret hmul hv hZ σ hσ b).rect.points_definable pull))
      (isRVSet_precomp (M := M₀) (S := S)
        (Sum.map Sum.inr id : Fin h ⊕ Fin h → (Fin 0 ⊕ Fin h) ⊕ Fin h)
        (isRVSet_mapGraph_signFlip neg (patBool b)))
    refine (congrArg (isRVSet M₀ S) (Set.ext fun w => ?_)).mpr h
    constructor
    · rintro ⟨p, hp, hF⟩
      refine ⟨?_, ?_⟩
      · change w ∘ Sum.inl ∈ (patRect (S := S) (G := G) interpret hmul hv hZ σ hσ b).rect.points
        rw [← hp]
        exact p.property
      · change w ∘ Sum.inr = signFlip (patBool b) ((w ∘ Sum.inl) ∘ Sum.inr)
        rw [← hF, ← hp]
    · rintro ⟨h1, h2⟩
      exact ⟨⟨w ∘ Sum.inl, h1⟩, rfl, h2.symm⟩
  c i := if patBool b i then rv O (-1) else 1
  c_ne i := by
    split_ifs
    · exact rv_neg_one_ne_zero
    · exact WithZero.coe_ne_zero
  M := 1
  det_ne := by simp
  label p := by
    obtain ⟨hpos, -⟩ := (mem_patRect_points interpret hmul hv hZ σ hσ b).mp p.property
    have hpc : p.val ∘ (patRect (S := S) (G := G) interpret hmul hv hZ σ hσ b).canon.symm =
        p.val ∘ Sum.inr :=
      funext fun i => congrArg p.val (patRect_canon_symm interpret hmul hv hZ σ hσ b i)
    change signFlip (patBool b) (p.val ∘ Sum.inr) = _
    rw [hpc]
    funext i
    rw [scaledMonomial_one, Finset.prod_eq_single i (fun j _ hj => ?_)
      (fun h => absurd (Finset.mem_univ i) h)]
    · rw [Matrix.one_apply_eq, Function.comp_apply, power_one_of_pos P powers (hpos i)]
      unfold signFlip
      split_ifs
      · rfl
      · exact (one_mul (M := RV0 O) _).symm
    · rw [Matrix.one_apply_ne (Ne.symm hj), Function.comp_apply,
        power_zero_of_pos P powers (hpos j)]
  form p := by
    obtain ⟨hpos, hZ'⟩ := (mem_patRect_points interpret hmul hv hZ σ hσ b).mp p.property
    have hnz : ∀ j, (p.val ∘ Sum.inr) j ≠ 0 := fun j => (hpos j).ne_zero
    have hlab := lab_signFlip_patBool b hnz
    have hmem : lab ∘ signFlip (patBool b) (p.val ∘ Sum.inr) ∈ Z := hlab ▸ hZ'
    have hpc : (fun i => lab (p.val ((patRect (S := S) (G := G) interpret hmul hv hZ σ hσ b).canon.symm
        i))) = lab ∘ (p.val ∘ Sum.inr) :=
      funext fun i => by rw [patRect_canon_symm interpret hmul hv hZ σ hσ b i]; rfl
    show patForm σ b (lab ∘ (p.val ∘ Sum.inr)) =
      sharpForm σ (signFlip (patBool b) (p.val ∘ Sum.inr)) *
        valueJacobian O (fun i => lab (p.val
          ((patRect (S := S) (G := G) interpret hmul hv hZ σ hσ b).canon.symm i)))
          (lab ∘ signFlip (patBool b) (p.val ∘ Sum.inr)) *
        signElement O (detSign (1 : Matrix (Fin h) (Fin h) F))
    have e2 : (⟨lab ∘ signFlip (patBool b) (p.val ∘ Sum.inr), hmem⟩ : Z) =
        ⟨patFlip b (lab ∘ (p.val ∘ Sum.inr)), hZ'⟩ := Subtype.ext hlab
    rw [hpc, sharpForm_of_mem σ hmem, patForm_of_mem σ b hZ', e2, hlab, valueJacobian_patFlip,
      detSign_one, map_one, mul_one]

include hv in
theorem mem_patChart_image (b : Fin h → SignTypeˣ) {x : Fin h → RV0 O} :
    x ∈ (patChart interpret hmul hv powers neg pull defSharp hZ σ hσ b).image ↔
      x ∈ sharp M₀ lab Z ∧ ∀ i, (lab (x i)).1 = b i := by
  constructor
  · rintro ⟨p, rfl⟩
    obtain ⟨hpos, -⟩ := (mem_patRect_points interpret hmul hv hZ σ hσ b).mp p.property
    have hnz : ∀ j, (p.val ∘ Sum.inr) j ≠ 0 := fun j => (hpos j).ne_zero
    refine ⟨patChart_mem interpret hmul hv hZ σ hσ b p, fun i => ?_⟩
    have e := congrFun (lab_signFlip_patBool b hnz) i
    change lab (signFlip (patBool b) (p.val ∘ Sum.inr) i) = patFlip b (lab ∘ (p.val ∘ Sum.inr)) i
      at e
    change (lab (signFlip (patBool b) (p.val ∘ Sum.inr) i)).1 = b i
    rw [e, patFlip_fst, Function.comp_apply, (signedLabel_pos O hO.out (hnz i)).mpr (hpos i),
      mul_one]
  · rintro ⟨hx, hb⟩
    have hxnz : ∀ i, x i ≠ 0 := hx.1
    let t := signFlip (patBool b) x
    have htnz : ∀ j, t j ≠ 0 := signFlip_ne_zero _ hxnz
    have hlt : lab ∘ t = patFlip b (lab ∘ x) := lab_signFlip_patBool b hxnz
    have hpos : ∀ j, IsPositiveRV O (t j) := fun j => by
      refine (signedLabel_pos O hO.out (htnz j)).mp ?_
      have e := congrFun hlt j
      change lab (t j) = patFlip b (lab ∘ x) j at e
      rw [e, patFlip_fst]
      change b j * (lab (x j)).1 = 1
      rw [hb j, signUnit_mul_self]
    have hp : (Sum.elim (Fin.elim0 : Fin 0 → RV0 O) t) ∈
        (patRect (S := S) (G := G) interpret hmul hv hZ σ hσ b).rect.points := by
      refine (mem_patRect_points interpret hmul hv hZ σ hσ b).mpr ⟨hpos, ?_⟩
      change patFlip b (lab ∘ t) ∈ Z
      rw [hlt, patFlip_patFlip]
      exact hx.2
    exact ⟨⟨_, hp⟩, signFlip_signFlip (patBool b) x⟩

include hv in
theorem patChart_disjoint :
    Pairwise fun b b' : Fin h → SignTypeˣ =>
      Disjoint (patChart interpret hmul hv powers neg pull defSharp hZ σ hσ b).image
        (patChart interpret hmul hv powers neg pull defSharp hZ σ hσ b').image := by
  intro b b' hne
  refine Set.disjoint_left.mpr fun x h1 h2 => hne (funext fun i => ?_)
  exact ((mem_patChart_image interpret hmul hv powers neg pull defSharp hZ σ hσ b).mp h1).2 i
    |>.symm.trans (((mem_patChart_image interpret hmul hv powers neg pull defSharp hZ σ hσ b').mp
      h2).2 i)

include hv in
theorem patChart_cover :
    (⋃ b : Fin h → SignTypeˣ,
      (patChart interpret hmul hv powers neg pull defSharp hZ σ hσ b).image) =
      (sharpObject (S := S) defSharp hZ σ hσ).carrier := by
  ext x
  simp only [mem_iUnion]
  constructor
  · rintro ⟨b, hb⟩
    exact ((mem_patChart_image interpret hmul hv powers neg pull defSharp hZ σ hσ b).mp hb).1
  · intro hx
    exact ⟨fun i => (lab (x i)).1,
      (mem_patChart_image interpret hmul hv powers neg pull defSharp hZ σ hσ _).mpr
        ⟨hx, fun _ => rfl⟩⟩

/-- **The cover of the pullback `(Z^♯, σ ∘ vrv)` by the rectangles of the sign patterns.** -/
@[expose]
def sharpCover :
    WCover (v := v) (G := G) (JG := JG) (JS := JS) (A := A) (sharpObject defSharp hZ σ hσ)
      (sharpObject (S := S) defSharp hZ σ hσ).carrier :=
  (WCover.ofFamily (fun b => patRect (S := S) (G := G) interpret hmul hv hZ σ hσ b)
    (fun b => patChart interpret hmul hv powers neg pull defSharp hZ σ hσ b)
    (patChart_disjoint interpret hmul hv powers neg pull defSharp hZ σ hσ)).congrSet
    (patChart_cover interpret hmul hv powers neg pull defSharp hZ σ hσ)

end PatternCharts

/-! ### The weight of a pullback -/

section SharpWeight

variable [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Module F (Additive (PositiveRV O))]
  [Module F (Additive O.ValueGroupˣ)] [IsStrictOrderedModule F (Additive O.ValueGroupˣ)]
  [DenselyOrdered O.ValueGroupˣ] [Nontrivial O.ValueGroupˣ]
  {J JG JS : Language} [J.Structure K] [J.Structure (Residue O)] [JG.Structure O.ValueGroupˣ]
  [JS.Structure (SignedValueGroup O)] {P : F → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}
  {v : Additive (PositiveRV O) →ₗ[F] Additive O.ValueGroupˣ}
  {G : Submodule F (Additive O.ValueGroupˣ)} {A : Set (SignedValueGroup O)}

local instance swwAdditiveStructure : JG.Structure (Additive O.ValueGroupˣ) :=
  inferInstanceAs (JG.Structure O.ValueGroupˣ)

local instance swwSignedStructure : JS.Structure (SignTypeˣ × Additive O.ValueGroupˣ) :=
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
  (defSharp : ∀ {k} {D : Set (Fin k → SignedValueGroup O)}, A.Definable JS D →
    isRVSet (canonicalStructure (L := J) O hO.out P) S
      (sharp (canonicalStructure (L := J) O hO.out P) (signedLabel O hO.out) D))

local notation "M₀" => canonicalStructure (L := J) O hO.out P

omit [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] [DenselyOrdered O.ValueGroupˣ]
  [Nontrivial O.ValueGroupˣ] [IsStrictOrderedRing F] [LinearOrder F] in
/-- The residue factor of the rectangle of a sign pattern is the unit. -/
theorem patRect_unitObj_cls {h : ℕ} {Z : Set (Fin h → SignedValueGroup O)}
    (hZ : A.Definable JS Z) (σ : Z → SignedValueGroup O)
    (hσ : A.Definable JS {w : Fin (h + 1) → SignedValueGroup O |
      ∃ x : Z, x.val = Fin.init w ∧ w (Fin.last h) = σ x}) (b : Fin h → SignTypeˣ) :
    (muGammaRES M₀ S).cls
      ((patRect (S := S) (G := G) interpret hmul hv hZ σ hσ b).unitObj hv hs) = 1 := by
  apply GradedScissors.cls_eq_one (C := muGammaRES M₀ S)
  refine ⟨Fin.elim0, ?_, fun _ => rfl⟩
  ext x
  constructor
  · intro _
    exact funext fun i => i.elim0
  · intro hx
    rw [hx]
    exact ⟨Fin.elim0, mem_univ _, funext fun i => i.elim0⟩

omit [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] [DenselyOrdered O.ValueGroupˣ]
  [Nontrivial O.ValueGroupˣ] in
/-- **The value factor of the rectangle of the pattern `b` is isomorphic to the part of `(Z, σ)`
with the signs `b`**, by the multiplication by `b`. -/
theorem patPiece_isomorphic {h : ℕ} {Z : Set (Fin h → SignedValueGroup O)}
    (hZ : A.Definable JS Z) (σ : Z → SignedValueGroup O)
    (hσ : A.Definable JS {w : Fin (h + 1) → SignedValueGroup O |
      ∃ x : Z, x.val = Fin.init w ∧ w (Fin.last h) = σ x}) (b : Fin h → SignTypeˣ) :
    (MuValueObject.single (patPiece Z b) (patPiece_definable interpret hZ b)
        (fun x => σ ⟨x.val, patPiece_subset x.property⟩)
        (form_def_restrict hσ (patPiece_definable interpret hZ b) patPiece_subset)).Isomorphic F
      ((patRect (S := S) (G := G) interpret hmul hv hZ σ hσ b).valueObj interpret) := by
  let η : patPiece Z b ≃ signedSet (patValues Z b) :=
    { toFun := fun x => ⟨patFlip b x.val, mem_signedSet_patValues.mpr ⟨fun i => by
          rw [patFlip_fst, x.property.2 i, signUnit_mul_self], by
          rw [patFlip_patFlip]; exact x.property.1⟩⟩
      invFun := fun y => ⟨patFlip b y.val, (mem_signedSet_patValues.mp y.property).2, fun i => by
          rw [patFlip_fst, (mem_signedSet_patValues.mp y.property).1 i, mul_one]⟩
      left_inv := fun x => Subtype.ext (patFlip_patFlip b x.val)
      right_inv := fun y => Subtype.ext (patFlip_patFlip b y.val) }
  refine single_isomorphic_of_affine (F := F) (patPiece_definable interpret hZ b)
    (signedSet_definable interpret (patValues_definable interpret hmul hZ b)) _ _ _
    (patRect (S := S) (G := G) interpret hmul hv hZ σ hσ b).form_def η ?_
    (fun y hy i => (mem_signedSet_patValues.mp hy).1 i) 1 0 (fun x i => ?_) 1 (by simp)
    (fun x => ?_)
  · convert patFlip_graph_definable hmul b (patPiece_definable interpret hZ b) using 1
    ext w
    constructor
    · rintro ⟨x, hx, hy⟩
      refine ⟨hx ▸ x.property, ?_⟩
      rw [← hy, ← hx]
      rfl
    · rintro ⟨h1, h2⟩
      exact ⟨⟨w ∘ Sum.inl, h1⟩, rfl, h2.symm⟩
  · change Additive.ofMul (patFlip b x.val i).2 =
      ∑ j, (1 : Matrix (Fin h) (Fin h) F) i j • Additive.ofMul (x.val j).2 +
        (0 : Fin h → Additive O.ValueGroupˣ) i
    rw [patFlip_snd]
    simp [Matrix.one_apply]
  · have hm : patFlip b (patFlip b x.val) ∈ Z := by
      rw [patFlip_patFlip]
      exact x.property.1
    change σ ⟨x.val, x.property.1⟩ = patForm σ b (patFlip b x.val) *
      valueJacobian O x.val (patFlip b x.val) * ((1 : SignTypeˣ), 1)
    have e : (⟨patFlip b (patFlip b x.val), hm⟩ : Z) = ⟨x.val, x.property.1⟩ :=
      Subtype.ext (patFlip_patFlip b x.val)
    rw [patForm_of_mem σ b hm, valueJacobian_patFlip, e, mul_assoc (σ _), patConst_mul_self,
      mul_one]
    simp

omit [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] [DenselyOrdered O.ValueGroupˣ]
  [Nontrivial O.ValueGroupˣ] in
/-- The tensor of the rectangle of the pattern `b` is the image of the part of `(Z, σ)` with the
signs `b`. -/
theorem patRect_tens {h : ℕ} {Z : Set (Fin h → SignedValueGroup O)}
    (hZ : A.Definable JS Z) (σ : Z → SignedValueGroup O)
    (hσ : A.Definable JS {w : Fin (h + 1) → SignedValueGroup O |
      ∃ x : Z, x.val = Fin.init w ∧ w (Fin.last h) = σ x}) (b : Fin h → SignTypeˣ) :
    (patRect (S := S) (G := G) interpret hmul hv hZ σ hσ b).tens interpret hv hs res val =
      val ((muGamma (J := JS) A F).cls (MuValueObject.single (patPiece Z b)
        (patPiece_definable interpret hZ b) (fun x => σ ⟨x.val, patPiece_subset x.property⟩)
        (form_def_restrict hσ (patPiece_definable interpret hZ b) patPiece_subset))) := by
  unfold WRect.tens
  rw [patRect_unitObj_cls interpret hmul hv hs hZ σ hσ b, map_one, one_mul]
  congr 1
  exact (GradedScissors.cls_eq_of_iso (C := muGamma (J := JS) A F)
    (patPiece_isomorphic interpret hmul hv hZ σ hσ b)).symm

include interpret affine hmul laws sat neg hres trace cells smooth separate witness omin constRank
  balNeg avoid lang hv hs pull g agrees units clamp powers base qe pd prim baseRes rep balPt reflect
  decomp in
/-- **The weight of the pullback `(Z^♯, σ ∘ vrv)` is the image of `[(Z, σ)]`.** -/
theorem coverWeight_sharpObject {h : ℕ} {Z : Set (Fin h → SignedValueGroup O)}
    (hZ : A.Definable JS Z) (σ : Z → SignedValueGroup O)
    (hσ : A.Definable JS {w : Fin (h + 1) → SignedValueGroup O |
      ∃ x : Z, x.val = Fin.init w ∧ w (Fin.last h) = σ x}) :
    coverWeight interpret sat neg res val hv hs powers reflect decomp
        (sharpObject defSharp hZ σ hσ) =
      val ((muGamma (J := JS) A F).cls (MuValueObject.single Z hZ σ hσ)) := by
  rw [coverWeight_eq interpret affine hmul laws sat neg hres trace cells smooth Tsec separate
      witness omin constRank res val balNeg avoid lang hv hs pull g agrees units clamp powers base
      qe pd B prim baseRes rep balPt reflect decomp
      (sharpCover interpret hmul hv powers neg pull defSharp hZ σ hσ)]
  have hsum : ∑ t, ((sharpCover interpret hmul hv powers neg pull defSharp hZ σ hσ).rect t).tens
      interpret hv hs res val = ∑ b, (patRect (S := S) (G := G) interpret hmul hv hZ σ hσ b).tens
        interpret hv hs res val :=
    WCover.ofFamily_sum interpret res val hv hs
      (fun b => patRect (S := S) (G := G) interpret hmul hv hZ σ hσ b)
      (fun b => patChart interpret hmul hv powers neg pull defSharp hZ σ hσ b)
      (patChart_disjoint interpret hmul hv powers neg pull defSharp hZ σ hσ)
  rw [hsum]
  rw [Finset.sum_congr rfl fun b _ => patRect_tens interpret hmul res val hv hs hZ σ hσ b,
    ← map_sum]
  congr 1
  let e := Fintype.equivFin (Fin h → SignTypeˣ)
  have hdisj : Pairwise fun i j => Disjoint (patPiece Z (e.symm i)) (patPiece Z (e.symm j)) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun x hi hj => hij (e.symm.injective (funext fun l => ?_))
    exact (hi.2 l).symm.trans (hj.2 l)
  have hcov : ⋃ i, patPiece Z (e.symm i) = Z := by
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      exact hi.1
    · intro hx
      exact ⟨e (fun l => (x l).1), hx, fun l => by rw [Equiv.symm_apply_apply]⟩
  rw [cls_single_iUnion (F := F) (Fintype.card (Fin h → SignTypeˣ)) hZ σ hσ
    (fun i => patPiece Z (e.symm i)) (fun i => patPiece_definable interpret hZ _)
    (fun _ => patPiece_subset) hdisj hcov]
  exact (Fintype.sum_equiv e.symm _ _ fun _ => rfl).symm

include interpret affine hmul laws sat neg hres trace cells smooth separate witness omin constRank
  balNeg avoid lang hv hs pull g agrees units clamp powers base qe pd prim baseRes rep balPt reflect
  decomp hcomm in
/-- **The left inverse undoes the lift of `μΓ`**: the image under `coverLift` of the lift
`Σ_t [(I_t^♯, ω_t ∘ vrv)]` of an object `(I, ω)` of `μΓ[k]` is the image of `[(I, ω)]`. -/
theorem coverLift_gammaValue {k : ℕ} (U : MuValueObject (J := JS) A k) :
    coverLift interpret affine hmul laws sat neg hres trace cells smooth Tsec separate witness omin
      constRank res val balNeg avoid lang hv hs pull g agrees units clamp powers base qe pd B prim
      baseRes rep balPt reflect decomp hcomm (gammaValue defSharp U) =
      val ((muGamma (J := JS) A F).cls U) := by
  unfold gammaValue
  rw [map_sum, cls_eq_sum_single U, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [coverLift_cls, coverWeight_sharpObject interpret affine hmul laws sat neg hres trace cells
    smooth Tsec separate witness omin constRank res val balNeg avoid lang hv hs pull g agrees units
    clamp powers base qe pd B prim baseRes rep balPt reflect decomp defSharp]

end SharpWeight

end IntegrationTCVF.Section3
