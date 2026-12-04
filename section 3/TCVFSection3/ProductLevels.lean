module

public import TCVFSection3.GradedPresentation
public import TCVFSection3.ProductHoms
public import TCVFSection3.Remark312Injective

/-!
# The homogeneous parts of `K μΓRES[*]` and `K vΓRES[*]`

The products of objects of `μΓRV` are compatible with isomorphisms, cuts, empty objects, units and
the product relation (`GradedScissors.LevelProducts`) in every full subcategory of `μΓRV` that is
closed under products and restrictions to definable subsets and contains the point with the volume
form `1` (`muGammaRVFullProducts`). This covers `μΓRES` and `vΓRES`, so in both presented rings the
homogeneous part of degree `k` is the Grothendieck group of the category in degree `k`, and
Remark 3.12 holds for the presented rings: the homomorphism `K vΓRES[*] → K μΓRES[*]` is a
bijection between the homogeneous parts of every positive degree (`remark_3_12_ring`).

The isomorphisms used are products of isomorphisms (`MuGammaRVObject.isomorphic_prod`),
restrictions of a product to a cylinder, the identification of a unit object with the point with
the volume form `1`, and the reindexings of coordinates that identify `E × V` and `V × E` with `V`
for that point `E`, and `(U × V) × X` with `U × (V × X)`.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5 FirstOrder Set

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]

theorem combine_assoc {α : Type*} {m n p : ℕ} (a : Fin m → α) (b : Fin n → α) (c : Fin p → α)
    (i : Fin (m + (n + p))) :
    combine (combine a b) c ((finCongr (Nat.add_assoc m n p)).symm i) =
      combine a (combine b c) i := by
  refine Fin.addCases (fun i => ?_) (fun j => Fin.addCases (fun j => ?_) (fun j => ?_) j) i
  · have : (finCongr (Nat.add_assoc m n p)).symm (Fin.castAdd (n + p) i) =
        Fin.castAdd p (Fin.castAdd n i) := Fin.ext rfl
    rw [this, combine_castAdd, combine_castAdd, combine_castAdd]
  · have : (finCongr (Nat.add_assoc m n p)).symm (Fin.natAdd m (Fin.castAdd p j)) =
        Fin.castAdd p (Fin.natAdd m j) := Fin.ext rfl
    rw [this, combine_castAdd, combine_natAdd, combine_natAdd, combine_castAdd]
  · have : (finCongr (Nat.add_assoc m n p)).symm (Fin.natAdd m (Fin.natAdd n j)) =
        Fin.natAdd (m + n) j := Fin.ext (by simp [Nat.add_assoc])
    rw [this, combine_natAdd, combine_natAdd, combine_natAdd]

section Canonical

variable {L : Language} [L.Structure K] [L.Structure (Residue O)] {E : Type*}
  {P : E → RV0 O → RV0 O} {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

/-- The point with the volume form `1`. -/
@[expose]
def onePoint : MuGammaRVObject M₀ S 0 :=
  MuGammaRVObject.point 1 one_mem_base (WithZero.coe_ne_zero : (1 : RV0 O) ≠ 0)

theorem onePoint_isUnit : (muGammaRV M₀ S).IsUnit (onePoint (S := S)) :=
  ⟨Fin.elim0, Set.eq_singleton_iff_unique_mem.mpr ⟨mem_univ _, fun _ _ => funext fun i => i.elim0⟩,
    fun _ => signedLabel_one⟩

/-! ### Empty products -/

theorem MuGammaRVObject.prod_carrier_eq_empty_left {k l : ℕ} {U : MuGammaRVObject M₀ S k}
    (V : MuGammaRVObject M₀ S l) (h : U.carrier = ∅) : (U.prod V).carrier = ∅ :=
  eq_empty_of_forall_notMem fun w hw => by
    have h1 : w ∘ finSumFinEquiv ∘ Sum.inl ∈ U.carrier := hw.1
    rw [h] at h1
    exact h1

theorem MuGammaRVObject.prod_carrier_eq_empty_right {k l : ℕ} (U : MuGammaRVObject M₀ S k)
    {V : MuGammaRVObject M₀ S l} (h : V.carrier = ∅) : (U.prod V).carrier = ∅ :=
  eq_empty_of_forall_notMem fun w hw => by
    have h2 : w ∘ finSumFinEquiv ∘ Sum.inr ∈ V.carrier := hw.2
    rw [h] at h2
    exact h2

variable (laws : OrdinaryRVProjectionLaws (canonicalStructure (L := L) O hO.out P))
  (sat : RVCountableSaturation S)
include laws sat

/-! ### Cuts of products -/

/-- A cut of the second factor cuts the product. -/
theorem MuGammaRVObject.isCut_prod_right {k l : ℕ} (U : MuGammaRVObject M₀ S k)
    (V : MuGammaRVObject M₀ S l) (A B : Set (Fin V.arity → RV0 O)) (hA : isRVSet M₀ S A)
    (hB : isRVSet M₀ S B) (hAV : A ⊆ V.carrier) (hBV : B ⊆ V.carrier) (hAB : Disjoint A B)
    (hcover : A ∪ B = V.carrier) :
    (muGammaRV M₀ S).IsCut (U.prod V) (U.prod (V.restrict A hA hAV))
      (U.prod (V.restrict B hB hBV)) := by
  have hsub (D : Set (Fin V.arity → RV0 O)) (hD : isRVSet M₀ S D) (hDV : D ⊆ V.carrier) :
      (U.prod (V.restrict D hD hDV)).carrier ⊆ (U.prod V).carrier :=
    fun w hw => ⟨hw.1, hDV hw.2⟩
  refine ⟨_, _, (U.prod (V.restrict A hA hAV)).definable,
    (U.prod (V.restrict B hB hBV)).definable, hsub A hA hAV, hsub B hB hBV, ?_, ?_, ?_, ?_⟩
  · exact Set.disjoint_left.mpr fun w hwA hwB => Set.disjoint_left.mp hAB hwA.2 hwB.2
  · ext w
    constructor
    · rintro (hw | hw)
      · exact hsub A hA hAV hw
      · exact hsub B hB hBV hw
    · intro hw
      have h2 : w ∘ finSumFinEquiv ∘ Sum.inr ∈ A ∪ B := by
        rw [hcover]
        exact hw.2
      rcases h2 with h2 | h2
      · exact Or.inl ⟨hw.1, h2⟩
      · exact Or.inr ⟨hw.1, h2⟩
  · exact MuGammaRVObject.isomorphic_of_reindex laws sat _ _ (Equiv.refl _) (fun _ => Iff.rfl) 1
      (fun _ => rfl) (fun _ => by rw [Equiv.Perm.sign_one, map_one, mul_one]; rfl)
  · exact MuGammaRVObject.isomorphic_of_reindex laws sat _ _ (Equiv.refl _) (fun _ => Iff.rfl) 1
      (fun _ => rfl) (fun _ => by rw [Equiv.Perm.sign_one, map_one, mul_one]; rfl)

/-- A cut of the first factor cuts the product. -/
theorem MuGammaRVObject.isCut_prod_left {k l : ℕ} (U : MuGammaRVObject M₀ S k)
    (V : MuGammaRVObject M₀ S l) (A B : Set (Fin U.arity → RV0 O)) (hA : isRVSet M₀ S A)
    (hB : isRVSet M₀ S B) (hAU : A ⊆ U.carrier) (hBU : B ⊆ U.carrier) (hAB : Disjoint A B)
    (hcover : A ∪ B = U.carrier) :
    (muGammaRV M₀ S).IsCut (U.prod V) ((U.restrict A hA hAU).prod V)
      ((U.restrict B hB hBU).prod V) := by
  have hsub (D : Set (Fin U.arity → RV0 O)) (hD : isRVSet M₀ S D) (hDU : D ⊆ U.carrier) :
      ((U.restrict D hD hDU).prod V).carrier ⊆ (U.prod V).carrier :=
    fun w hw => ⟨hDU hw.1, hw.2⟩
  refine ⟨_, _, ((U.restrict A hA hAU).prod V).definable,
    ((U.restrict B hB hBU).prod V).definable, hsub A hA hAU, hsub B hB hBU, ?_, ?_, ?_, ?_⟩
  · exact Set.disjoint_left.mpr fun w hwA hwB => Set.disjoint_left.mp hAB hwA.1 hwB.1
  · ext w
    constructor
    · rintro (hw | hw)
      · exact hsub A hA hAU hw
      · exact hsub B hB hBU hw
    · intro hw
      have h1 : w ∘ finSumFinEquiv ∘ Sum.inl ∈ A ∪ B := by
        rw [hcover]
        exact hw.1
      rcases h1 with h1 | h1
      · exact Or.inl ⟨h1, hw.2⟩
      · exact Or.inr ⟨h1, hw.2⟩
  · exact MuGammaRVObject.isomorphic_of_reindex laws sat _ _ (Equiv.refl _) (fun _ => Iff.rfl) 1
      (fun _ => rfl) (fun _ => by rw [Equiv.Perm.sign_one, map_one, mul_one]; rfl)
  · exact MuGammaRVObject.isomorphic_of_reindex laws sat _ _ (Equiv.refl _) (fun _ => Iff.rfl) 1
      (fun _ => rfl) (fun _ => by rw [Equiv.Perm.sign_one, map_one, mul_one]; rfl)

/-! ### Units -/

/-- Every unit object is isomorphic to the point with the volume form `1`. -/
theorem MuGammaRVObject.isomorphic_onePoint {U : MuGammaRVObject M₀ S 0}
    (hU : (muGammaRV M₀ S).IsUnit U) : U.Isomorphic (onePoint (S := S)) := by
  obtain ⟨x, hx, hform⟩ := hU
  have hxU : x ∈ U.carrier := by
    rw [hx]
    rfl
  let F : U.carrier ≃ (onePoint (S := S)).carrier :=
    { toFun := fun _ => ⟨Fin.elim0, mem_univ _⟩
      invFun := fun _ => ⟨x, hxU⟩
      left_inv := fun y => Subtype.ext (by
        have : y.val ∈ ({x} : Set _) := hx ▸ y.property
        exact this.symm)
      right_inv := fun y => Subtype.ext (funext fun i => i.elim0) }
  have hF : SortedDefinableOver M₀ S.carrier
      (rvGraph (X := CanonicalSort O) fun y : U.carrier => (F y).val) := by
    have h := isRVSet_precomp (M := M₀) (S := S)
      (Sum.inl : Fin U.arity → Fin U.arity ⊕ Fin (onePoint (S := S)).arity) U.definable
    unfold isRVSet at h
    convert h using 1
    ext a
    constructor
    · rintro ⟨y, hy, -⟩
      show a .rv ∘ Sum.inl ∈ U.carrier
      rw [← hy]
      exact y.property
    · intro ha
      exact ⟨⟨_, ha⟩, rfl, funext fun i => i.elim0⟩
  exact gammaHom_of_perm laws sat U _ F hF 1 (fun _ => funext fun i => i.elim0) (fun y => by
    rw [hform y, Equiv.Perm.sign_one, map_one, mul_one]
    exact signedLabel_one.symm)

/-- The product `E × V` with the point `E` with the volume form `1` is isomorphic to `V`. -/
theorem MuGammaRVObject.isomorphic_onePoint_prod {l : ℕ} (V : MuGammaRVObject M₀ S l) :
    (((onePoint (S := S)).prod V).relabel (finCongr (Nat.zero_add l))).Isomorphic V := by
  let τ : Fin V.arity ≃ Fin (0 + V.arity) := finCongr (Nat.zero_add _).symm
  have hcoord (x : Fin (0 + V.arity) → RV0 O) : x ∘ finSumFinEquiv ∘ Sum.inr = x ∘ τ := by
    funext i
    simp only [Function.comp_apply]
    congr 1
    all_goals (ext; simp [τ])
  refine MuGammaRVObject.isomorphic_of_reindex laws sat _ _ τ (fun x => ?_) 1
    (fun x => ?_) (fun x => ?_)
  · have e := congrArg (· ∈ V.carrier) (hcoord x)
    exact ⟨fun h => e.mp h.2, fun h => ⟨mem_univ _, e.mpr h⟩⟩
  · have hx : (⟨x.val ∘ finSumFinEquiv ∘ Sum.inr, x.property.2⟩ : V.carrier) =
        ⟨x.val ∘ τ, hcoord x.val ▸ x.property.2⟩ := Subtype.ext (hcoord x.val)
    funext i
    change V.label ⟨x.val ∘ τ, _⟩ i = Sum.elim (fun j : Fin 0 => j.elim0)
      (V.label ⟨x.val ∘ finSumFinEquiv ∘ Sum.inr, x.property.2⟩)
      (finSumFinEquiv.symm ((finCongr (Nat.zero_add l)).symm i))
    rw [finSumFinEquiv_symm_zero_add, Equiv.apply_symm_apply, Sum.elim_inr, hx]
  · have hx : (⟨x.val ∘ finSumFinEquiv ∘ Sum.inr, x.property.2⟩ : V.carrier) =
        ⟨x.val ∘ τ, hcoord x.val ▸ x.property.2⟩ := Subtype.ext (hcoord x.val)
    change signedLabel O hO.out 1 * V.form ⟨x.val ∘ finSumFinEquiv ∘ Sum.inr, x.property.2⟩ =
      V.form ⟨x.val ∘ τ, _⟩ * signElement O (Equiv.Perm.sign 1)
    rw [hx, signedLabel_one, one_mul, Equiv.Perm.sign_one, map_one, mul_one]

/-- The product `V × E` with the point `E` with the volume form `1` is isomorphic to `V`. -/
theorem MuGammaRVObject.isomorphic_prod_onePoint {k : ℕ} (U : MuGammaRVObject M₀ S k) :
    ((U.prod (onePoint (S := S))).relabel (finCongr (Nat.add_zero k))).Isomorphic U := by
  let τ : Fin U.arity ≃ Fin (U.arity + 0) := finCongr (Nat.add_zero _).symm
  have hcoord (x : Fin (U.arity + 0) → RV0 O) : x ∘ finSumFinEquiv ∘ Sum.inl = x ∘ τ := by
    funext i
    simp only [Function.comp_apply]
    congr 1
  refine MuGammaRVObject.isomorphic_of_reindex laws sat _ _ τ (fun x => ?_) 1
    (fun x => ?_) (fun x => ?_)
  · have e := congrArg (· ∈ U.carrier) (hcoord x)
    exact ⟨fun h => e.mp h.1, fun h => ⟨e.mpr h, mem_univ _⟩⟩
  · have hx : (⟨x.val ∘ finSumFinEquiv ∘ Sum.inl, x.property.1⟩ : U.carrier) =
        ⟨x.val ∘ τ, hcoord x.val ▸ x.property.1⟩ := Subtype.ext (hcoord x.val)
    funext i
    change U.label ⟨x.val ∘ τ, _⟩ i = Sum.elim
      (U.label ⟨x.val ∘ finSumFinEquiv ∘ Sum.inl, x.property.1⟩) (fun j : Fin 0 => j.elim0)
      (finSumFinEquiv.symm ((finCongr (Nat.add_zero k)).symm i))
    rw [finSumFinEquiv_symm_add_zero, Sum.elim_inl, hx]
    rfl
  · have hx : (⟨x.val ∘ finSumFinEquiv ∘ Sum.inl, x.property.1⟩ : U.carrier) =
        ⟨x.val ∘ τ, hcoord x.val ▸ x.property.1⟩ := Subtype.ext (hcoord x.val)
    change U.form ⟨x.val ∘ finSumFinEquiv ∘ Sum.inl, x.property.1⟩ * signedLabel O hO.out 1 =
      U.form ⟨x.val ∘ τ, _⟩ * signElement O (Equiv.Perm.sign 1)
    rw [hx, signedLabel_one, mul_one, Equiv.Perm.sign_one, map_one, mul_one]

/-! ### Associativity -/

/-- `(U × V) × X` is isomorphic to `U × (V × X)`. -/
theorem MuGammaRVObject.isomorphic_prod_assoc {k l m : ℕ} (U : MuGammaRVObject M₀ S k)
    (V : MuGammaRVObject M₀ S l) (X : MuGammaRVObject M₀ S m) :
    (((U.prod V).prod X).relabel (finCongr (Nat.add_assoc k l m))).Isomorphic
      (U.prod (V.prod X)) := by
  let τ : Fin (U.arity + (V.arity + X.arity)) ≃ Fin (U.arity + V.arity + X.arity) :=
    finCongr (Nat.add_assoc _ _ _).symm
  have h1 (x : Fin (U.arity + V.arity + X.arity) → RV0 O) :
      (x ∘ τ) ∘ finSumFinEquiv ∘ Sum.inl =
        (x ∘ finSumFinEquiv ∘ Sum.inl) ∘ finSumFinEquiv ∘ Sum.inl := by
    funext i
    simp only [Function.comp_apply]
    congr 1
  have h2 (x : Fin (U.arity + V.arity + X.arity) → RV0 O) :
      ((x ∘ τ) ∘ finSumFinEquiv ∘ Sum.inr) ∘ finSumFinEquiv ∘ Sum.inl =
        (x ∘ finSumFinEquiv ∘ Sum.inl) ∘ finSumFinEquiv ∘ Sum.inr := by
    funext i
    simp only [Function.comp_apply]
    congr 1
  have h3 (x : Fin (U.arity + V.arity + X.arity) → RV0 O) :
      ((x ∘ τ) ∘ finSumFinEquiv ∘ Sum.inr) ∘ finSumFinEquiv ∘ Sum.inr =
        x ∘ finSumFinEquiv ∘ Sum.inr := by
    funext i
    simp only [Function.comp_apply]
    congr 1
    all_goals (ext; simp [τ, Nat.add_assoc])
  refine MuGammaRVObject.isomorphic_of_reindex laws sat _ _ τ (fun x => ?_) 1
    (fun x => ?_) (fun x => ?_)
  · constructor
    · rintro ⟨⟨hU, hV⟩, hX⟩
      exact ⟨(h1 x).symm ▸ hU, (h2 x).symm ▸ hV, (h3 x).symm ▸ hX⟩
    · rintro ⟨hU, hV, hX⟩
      exact ⟨⟨h1 x ▸ hU, h2 x ▸ hV⟩, h3 x ▸ hX⟩
  · have eU : (⟨(x.val ∘ τ) ∘ finSumFinEquiv ∘ Sum.inl, (h1 x.val).symm ▸ x.property.1.1⟩ :
        U.carrier) = ⟨(x.val ∘ finSumFinEquiv ∘ Sum.inl) ∘ finSumFinEquiv ∘ Sum.inl,
          x.property.1.1⟩ := Subtype.ext (h1 x.val)
    have eV : (⟨((x.val ∘ τ) ∘ finSumFinEquiv ∘ Sum.inr) ∘ finSumFinEquiv ∘ Sum.inl,
        (h2 x.val).symm ▸ x.property.1.2⟩ : V.carrier) =
        ⟨(x.val ∘ finSumFinEquiv ∘ Sum.inl) ∘ finSumFinEquiv ∘ Sum.inr, x.property.1.2⟩ :=
      Subtype.ext (h2 x.val)
    have eX : (⟨((x.val ∘ τ) ∘ finSumFinEquiv ∘ Sum.inr) ∘ finSumFinEquiv ∘ Sum.inr,
        (h3 x.val).symm ▸ x.property.2⟩ : X.carrier) =
        ⟨x.val ∘ finSumFinEquiv ∘ Sum.inr, x.property.2⟩ := Subtype.ext (h3 x.val)
    funext i
    change combine (U.label ⟨(x.val ∘ τ) ∘ finSumFinEquiv ∘ Sum.inl, _⟩)
        (combine (V.label ⟨((x.val ∘ τ) ∘ finSumFinEquiv ∘ Sum.inr) ∘ finSumFinEquiv ∘ Sum.inl, _⟩)
          (X.label ⟨((x.val ∘ τ) ∘ finSumFinEquiv ∘ Sum.inr) ∘ finSumFinEquiv ∘ Sum.inr, _⟩)) i =
      combine (combine
          (U.label ⟨(x.val ∘ finSumFinEquiv ∘ Sum.inl) ∘ finSumFinEquiv ∘ Sum.inl,
            x.property.1.1⟩)
          (V.label ⟨(x.val ∘ finSumFinEquiv ∘ Sum.inl) ∘ finSumFinEquiv ∘ Sum.inr,
            x.property.1.2⟩))
        (X.label ⟨x.val ∘ finSumFinEquiv ∘ Sum.inr, x.property.2⟩)
        ((finCongr (Nat.add_assoc k l m)).symm i)
    rw [combine_assoc, eU, eV, eX]
  · have eU : (⟨(x.val ∘ τ) ∘ finSumFinEquiv ∘ Sum.inl, (h1 x.val).symm ▸ x.property.1.1⟩ :
        U.carrier) = ⟨(x.val ∘ finSumFinEquiv ∘ Sum.inl) ∘ finSumFinEquiv ∘ Sum.inl,
          x.property.1.1⟩ := Subtype.ext (h1 x.val)
    have eV : (⟨((x.val ∘ τ) ∘ finSumFinEquiv ∘ Sum.inr) ∘ finSumFinEquiv ∘ Sum.inl,
        (h2 x.val).symm ▸ x.property.1.2⟩ : V.carrier) =
        ⟨(x.val ∘ finSumFinEquiv ∘ Sum.inl) ∘ finSumFinEquiv ∘ Sum.inr, x.property.1.2⟩ :=
      Subtype.ext (h2 x.val)
    have eX : (⟨((x.val ∘ τ) ∘ finSumFinEquiv ∘ Sum.inr) ∘ finSumFinEquiv ∘ Sum.inr,
        (h3 x.val).symm ▸ x.property.2⟩ : X.carrier) =
        ⟨x.val ∘ finSumFinEquiv ∘ Sum.inr, x.property.2⟩ := Subtype.ext (h3 x.val)
    change U.form ⟨(x.val ∘ finSumFinEquiv ∘ Sum.inl) ∘ finSumFinEquiv ∘ Sum.inl,
          x.property.1.1⟩ *
        V.form ⟨(x.val ∘ finSumFinEquiv ∘ Sum.inl) ∘ finSumFinEquiv ∘ Sum.inr, x.property.1.2⟩ *
        X.form ⟨x.val ∘ finSumFinEquiv ∘ Sum.inr, x.property.2⟩ =
      U.form ⟨(x.val ∘ τ) ∘ finSumFinEquiv ∘ Sum.inl, _⟩ *
        (V.form ⟨((x.val ∘ τ) ∘ finSumFinEquiv ∘ Sum.inr) ∘ finSumFinEquiv ∘ Sum.inl, _⟩ *
          X.form ⟨((x.val ∘ τ) ∘ finSumFinEquiv ∘ Sum.inr) ∘ finSumFinEquiv ∘ Sum.inr, _⟩) *
        signElement O (Equiv.Perm.sign 1)
    rw [eU, eV, eX, Equiv.Perm.sign_one, map_one, mul_one, mul_assoc]

/-! ### Residue objects and unit volume forms -/

omit laws sat in
theorem MuGammaRVObject.prod_isResidue {k l : ℕ} {U : MuGammaRVObject M₀ S k}
    {V : MuGammaRVObject M₀ S l} (hU : U.IsResidue) (hV : V.IsResidue) : (U.prod V).IsResidue := by
  have hU' := (rvObject_isResidue_iff _ _ _ U.toRVObject).mp hU
  have hV' := (rvObject_isResidue_iff _ _ _ V.toRVObject).mp hV
  refine (rvObject_isResidue_iff _ _ _ (U.prod V).toRVObject).mpr ?_
  refine ((hU'.prod hV').image fun p => combine p.1 p.2).subset ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨(signedLabel O hO.out ∘ (x.val ∘ finSumFinEquiv ∘ Sum.inl),
      signedLabel O hO.out ∘ (x.val ∘ finSumFinEquiv ∘ Sum.inr)),
    ⟨⟨⟨_, x.property.1⟩, rfl⟩, ⟨⟨_, x.property.2⟩, rfl⟩⟩,
    combine_split (signedLabel O hO.out ∘ x.val)⟩

omit laws sat in
theorem MuGammaRVObject.prod_hasUnitForm {k l : ℕ} {U : MuGammaRVObject M₀ S k}
    {V : MuGammaRVObject M₀ S l} (hU : U.HasUnitForm) (hV : V.HasUnitForm) :
    (U.prod V).HasUnitForm := fun x => by
  change U.form _ * V.form _ = 1
  rw [hU, hV, one_mul]

omit laws sat in
theorem onePoint_isResidue : (onePoint (S := S)).IsResidue :=
  (rvObject_isResidue_iff _ _ _ (onePoint (S := S)).toRVObject).mpr
    (Set.Subsingleton.finite fun _ _ _ _ => funext fun i => i.elim0)

omit laws sat in
theorem onePoint_hasUnitForm : (onePoint (S := S)).HasUnitForm := fun _ => signedLabel_one

/-! ### Full subcategories -/

omit laws sat in
/-- In a full subcategory of `μΓRV`, an object moved to an equal degree is isomorphic to every
object to which the object with its label composed with the cast is isomorphic. -/
theorem iso_objCast_full
    (Q : ∀ {k : ℕ}, MuGammaRVObject (canonicalStructure (L := L) O hO.out P) S k → Prop)
    {m n : ℕ} (h : m = n) (W : ((muGammaRV M₀ S).full Q).Obj m)
    (V : ((muGammaRV M₀ S).full Q).Obj n) (hW : (W.1.relabel (finCongr h)).Isomorphic V.1) :
    ((muGammaRV M₀ S).full Q).Iso (GradedScissors.objCast h W) V := by
  subst h
  exact hW

/-- The products of a full subcategory of `μΓRV` that is closed under products and restrictions to
definable subsets and contains the point with the volume form `1`. -/
@[expose]
def muGammaRVFullProducts
    (Q : ∀ {k : ℕ}, MuGammaRVObject (canonicalStructure (L := L) O hO.out P) S k → Prop)
    (hprod : ∀ {k l : ℕ} {U : MuGammaRVObject M₀ S k} {V : MuGammaRVObject M₀ S l},
      Q U → Q V → Q (U.prod V))
    (hres : ∀ {k : ℕ} {U : MuGammaRVObject M₀ S k} (A : Set (Fin U.arity → RV0 O))
      (hA : isRVSet M₀ S A) (hAU : A ⊆ U.carrier), Q U → Q (U.restrict A hA hAU))
    (hone : Q (onePoint (S := S))) : ((muGammaRV M₀ S).full Q).LevelProducts where
  prod U V := ⟨U.1.prod V.1, hprod U.2 V.2⟩
  isProduct U V := MuGammaRVObject.isomorphic_refl laws sat (U.1.prod V.1)
  unit := ⟨onePoint, hone⟩
  isUnit := onePoint_isUnit
  iso_left V h := by
    obtain ⟨F⟩ := h
    obtain ⟨G⟩ := MuGammaRVObject.isomorphic_refl laws sat V.1
    exact GradedScissors.lcls_eq_of_iso (MuGammaRVObject.isomorphic_prod laws sat F G)
  iso_right {k l} U {V V'} h := by
    obtain ⟨F⟩ := MuGammaRVObject.isomorphic_refl laws sat U.1
    obtain ⟨G⟩ := h
    exact GradedScissors.lcls_eq_of_iso (MuGammaRVObject.isomorphic_prod laws sat F G)
  cut_left {k l U U₁ U₂} V h := by
    obtain ⟨A, B, hA, hB, hAU, hBU, hAB, hcover, ⟨F⟩, ⟨G⟩⟩ := h
    obtain ⟨I⟩ := MuGammaRVObject.isomorphic_refl laws sat V.1
    let C := (muGammaRV M₀ S).full Q
    let UA : C.Obj (k + l) := ⟨(U.1.restrict A hA hAU).prod V.1, hprod (hres A hA hAU U.2) V.2⟩
    let UB : C.Obj (k + l) := ⟨(U.1.restrict B hB hBU).prod V.1, hprod (hres B hB hBU U.2) V.2⟩
    have hcut : C.IsCut ⟨U.1.prod V.1, hprod U.2 V.2⟩ UA UB :=
      MuGammaRVObject.isCut_prod_left laws sat U.1 V.1 A B hA hB hAU hBU hAB hcover
    have h1 : C.lcls UA = C.lcls (⟨U₁.1.prod V.1, hprod U₁.2 V.2⟩ : C.Obj (k + l)) :=
      GradedScissors.lcls_eq_of_iso (MuGammaRVObject.isomorphic_prod laws sat F I)
    have h2 : C.lcls UB = C.lcls (⟨U₂.1.prod V.1, hprod U₂.2 V.2⟩ : C.Obj (k + l)) :=
      GradedScissors.lcls_eq_of_iso (MuGammaRVObject.isomorphic_prod laws sat G I)
    exact (GradedScissors.lcls_eq_add hcut).trans (by rw [h1, h2])
  cut_right {k l} U {V V₁ V₂} h := by
    obtain ⟨A, B, hA, hB, hAV, hBV, hAB, hcover, ⟨F⟩, ⟨G⟩⟩ := h
    obtain ⟨I⟩ := MuGammaRVObject.isomorphic_refl laws sat U.1
    let C := (muGammaRV M₀ S).full Q
    let VA : C.Obj (k + l) := ⟨U.1.prod (V.1.restrict A hA hAV), hprod U.2 (hres A hA hAV V.2)⟩
    let VB : C.Obj (k + l) := ⟨U.1.prod (V.1.restrict B hB hBV), hprod U.2 (hres B hB hBV V.2)⟩
    have hcut : C.IsCut ⟨U.1.prod V.1, hprod U.2 V.2⟩ VA VB :=
      MuGammaRVObject.isCut_prod_right laws sat U.1 V.1 A B hA hB hAV hBV hAB hcover
    have h1 : C.lcls VA = C.lcls (⟨U.1.prod V₁.1, hprod U.2 V₁.2⟩ : C.Obj (k + l)) :=
      GradedScissors.lcls_eq_of_iso (MuGammaRVObject.isomorphic_prod laws sat I F)
    have h2 : C.lcls VB = C.lcls (⟨U.1.prod V₂.1, hprod U.2 V₂.2⟩ : C.Obj (k + l)) :=
      GradedScissors.lcls_eq_of_iso (MuGammaRVObject.isomorphic_prod laws sat I G)
    exact (GradedScissors.lcls_eq_add hcut).trans (by rw [h1, h2])
  empty_left V h :=
    GradedScissors.lcls_eq_zero (MuGammaRVObject.prod_carrier_eq_empty_left V.1 h)
  empty_right {k l} U {V} h :=
    GradedScissors.lcls_eq_zero (MuGammaRVObject.prod_carrier_eq_empty_right U.1 h)
  unit_left {l E} V hE := by
    let C := (muGammaRV M₀ S).full Q
    obtain ⟨F⟩ := MuGammaRVObject.isomorphic_onePoint laws sat hE
    obtain ⟨I⟩ := MuGammaRVObject.isomorphic_refl laws sat V.1
    have h1 : C.Iso (GradedScissors.objCast (Nat.zero_add l) ⟨E.1.prod V.1, hprod E.2 V.2⟩)
        (GradedScissors.objCast (Nat.zero_add l) ⟨onePoint.prod V.1, hprod hone V.2⟩) :=
      GradedScissors.iso_objCast (C := C) _ (MuGammaRVObject.isomorphic_prod laws sat F I)
    have h2 : C.Iso (GradedScissors.objCast (Nat.zero_add l) ⟨onePoint.prod V.1, hprod hone V.2⟩)
        V :=
      iso_objCast_full Q _ ⟨onePoint.prod V.1, hprod hone V.2⟩ V
        (MuGammaRVObject.isomorphic_onePoint_prod laws sat V.1)
    exact (GradedScissors.lcls_eq_of_iso h1).trans (GradedScissors.lcls_eq_of_iso h2)
  unit_right {k} U := by
    let C := (muGammaRV M₀ S).full Q
    have h : C.Iso (GradedScissors.objCast (Nat.add_zero k) ⟨U.1.prod onePoint, hprod U.2 hone⟩)
        U :=
      iso_objCast_full Q _ ⟨U.1.prod onePoint, hprod U.2 hone⟩ U
        (MuGammaRVObject.isomorphic_prod_onePoint laws sat U.1)
    exact GradedScissors.lcls_eq_of_iso h
  assoc {k l m U V W} X h := by
    let C := (muGammaRV M₀ S).full Q
    obtain ⟨F⟩ := h
    obtain ⟨I⟩ := MuGammaRVObject.isomorphic_refl laws sat X.1
    have h1 : C.Iso (GradedScissors.objCast (Nat.add_assoc k l m)
          ⟨(U.1.prod V.1).prod X.1, hprod (hprod U.2 V.2) X.2⟩)
        (GradedScissors.objCast (Nat.add_assoc k l m) ⟨W.1.prod X.1, hprod W.2 X.2⟩) :=
      GradedScissors.iso_objCast (C := C) _ (MuGammaRVObject.isomorphic_prod laws sat F I)
    have h2 : C.Iso (GradedScissors.objCast (Nat.add_assoc k l m)
          ⟨(U.1.prod V.1).prod X.1, hprod (hprod U.2 V.2) X.2⟩)
        ⟨U.1.prod (V.1.prod X.1), hprod U.2 (hprod V.2 X.2)⟩ :=
      iso_objCast_full Q _ ⟨(U.1.prod V.1).prod X.1, hprod (hprod U.2 V.2) X.2⟩
        ⟨U.1.prod (V.1.prod X.1), hprod U.2 (hprod V.2 X.2)⟩
        (MuGammaRVObject.isomorphic_prod_assoc laws sat U.1 V.1 X.1)
    exact (GradedScissors.lcls_eq_of_iso h1).symm.trans (GradedScissors.lcls_eq_of_iso h2)

/-- The products of `μΓRES`. -/
@[expose]
def muGammaRESProducts : (muGammaRES M₀ S).LevelProducts :=
  muGammaRVFullProducts laws sat (fun U => U.IsResidue)
    (fun hU hV => MuGammaRVObject.prod_isResidue hU hV)
    (fun A hA hAU hU => MuGammaRVObject.restrict_isResidue hU A hA hAU) onePoint_isResidue

/-- The products of `vΓRES`. -/
@[expose]
def volGammaRESProducts : (volGammaRES M₀ S).LevelProducts :=
  muGammaRVFullProducts laws sat (fun U => U.IsResidue ∧ U.HasUnitForm)
    (fun hU hV => ⟨MuGammaRVObject.prod_isResidue hU.1 hV.1,
      MuGammaRVObject.prod_hasUnitForm hU.2 hV.2⟩)
    (fun A hA hAU hU => ⟨MuGammaRVObject.restrict_isResidue hU.1 A hA hAU,
      MuGammaRVObject.restrict_hasUnitForm hU.2 A hA hAU⟩)
    ⟨onePoint_isResidue, onePoint_hasUnitForm⟩

/-! ### Remark 3.12 for the presented rings -/

/-- The homomorphism `K vΓRES[*] → K μΓRES[*]` induced by the inclusion of categories. -/
@[expose]
def volGammaRESToMuGammaRESRing : (volGammaRES M₀ S).Ring →+* (muGammaRES M₀ S).Ring :=
  GradedScissors.ringMap (volGammaRES M₀ S) (muGammaRES M₀ S) (fun U => ⟨U.1, U.2.1⟩)
    id id id id id

variable (T : RVValueSection O)
  (separate : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)),
    isRVSet (canonicalStructure (L := L) O hO.out P) S D →
    SeparatedSets (fun _ => True) (fun _ => True)
      {w : (I → O.ValueGroupˣ) × (I → Residue O) | (fun i => T.join (w.1 i) (w.2 i)) ∈ D})
  (witness : ∀ {n} (D : Set (Fin n → RV0 O)),
    isRVSet (canonicalStructure (L := L) O hO.out P) S D → D.Nonempty →
    ∃ x ∈ D, ∀ i, x i ∈ S.carrier .rv)

include separate witness in
/-- **Remark 3.12** for the presented rings: for `k > 0`, the homomorphism
`K vΓRES[*] → K μΓRES[*]` is a bijection from the homogeneous part of degree `k` of `K vΓRES[*]`
onto that of `K μΓRES[*]`. -/
theorem remark_3_12_ring (tsmooth : TorsorGenericSmoothness O M₀) (k : ℕ) :
    Set.BijOn (volGammaRESToMuGammaRESRing (S := S))
      ((volGammaRES M₀ S).ringHomogeneous (k + 1))
      ((muGammaRES M₀ S).ringHomogeneous (k + 1)) :=
  GradedScissors.LevelProducts.ringHom_bijOn_homogeneous (muGammaRESProducts laws sat) _
    (volToMuLevel (k + 1)) (remark_3_12 T separate witness laws sat tsmooth k) fun U =>
      (GradedScissors.ringMap_rcls (volGammaRES M₀ S) (muGammaRES M₀ S) (fun U => ⟨U.1, U.2.1⟩)
        id id id id id U).trans
        ((GradedScissors.levelToRing_lcls _ _).symm.trans (congrArg _ (volToMuLevel_lcls U).symm))

end Canonical

/-! ### With the inputs of the first paper, in one universe -/

section Induced

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

/-- **Remark 3.12 for the presented rings, from the first paper's inputs**, in one universe
(`torsorGenericSmoothness_of_induced`). -/
theorem remark_3_12_ring_of_induced (T : RVValueSection O)
    (separate : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)), isRVSet M₀ S D →
      SeparatedSets (fun _ => True) (fun _ => True)
        {w : (I → O.ValueGroupˣ) × (I → Residue O) | (fun i => T.join (w.1 i) (w.2 i)) ∈ D})
    (witness : ∀ {n} (D : Set (Fin n → RV0 O)), isRVSet M₀ S D → D.Nonempty →
      ∃ x ∈ D, ∀ i, x i ∈ S.carrier .rv)
    (laws : OrdinaryRVProjectionLaws M₀) (sat : RVCountableSaturation S)
    (induced : HasInducedResidueDefinability O M₀)
    (smooth : GeneralizedEuler.Section3.HasOMinimalGenericSmoothness L (Residue O)) (k : ℕ) :
    Set.BijOn (volGammaRESToMuGammaRESRing (S := S))
      ((volGammaRES M₀ S).ringHomogeneous (k + 1))
      ((muGammaRES M₀ S).ringHomogeneous (k + 1)) :=
  remark_3_12_ring laws sat T separate witness (torsorGenericSmoothness_of_induced induced smooth) k

end Induced

end IntegrationTCVF.Section3
