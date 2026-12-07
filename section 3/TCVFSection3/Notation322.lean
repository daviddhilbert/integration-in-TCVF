module

public import TCVFSection3.Proposition331
public import TCVFSection3.ResidueOrientation
public import TCVFSection3.ResidueRays
public import TCVFSection3.CellConnected
public import TCVFSection3.ResidueCovers
import all Section2.ResidueClassification
import all Section4.ResidueEulerMeasure

/-!
# Notation 3.22 · `φ` is an isomorphism on `K μΓRES[*]`

The homomorphism `φ : K₊ μΓRES[*] → ℤΓ ⊕ X fn(|Γ|, ℤ)[X]`, `[U] ↦ Σ_t χ(U_t) p_t X^k`
(`phiHom`), extends to the Grothendieck ring (`phiRing`), takes values in
`ℤΓ ⊕ X ℤ|Γ|[X]` (`phiTarget`, `phiRing_mem`) and is an isomorphism onto it (`notation_3_22`).

* **Normal form** (`rcls_mem_basicSpan`): every class of `K μΓRES[k]` is a `ℤ`-combination of the
  classes `[1]^k · [t]` of points `t` of the base (`basicRcls`). An object is cut into pieces with
  injective labels, constant volume forms and constant signed values of the labels; each is a
  scaled set `c · A` of positive residues, so its class is `[A] · [t₀]`
  (`rcls_mem_basicSpan_piece`), and the class of a set of positive residues is a multiple of
  `[1]^k` (`posRcls_eq_zsmul`): cut it into cells; a graph over a cell `D` is in bijection with
  `D × {1}` and a band over `D` with `D × K^+` (`posRcls_cell`), and `[K^+] = -[1]`
  (`rcls_Tres_add_oneRes`).
* **The images** (`phiRing_basic`): `φ([1]) = X` (from `φ([K^+]) = -X`, the first paper's
  `unitLine`) and `φ([t]) = p_{vrv t}`, so `φ([1]^k [t])` is `p_{vrv t}` in degree `0` and
  `p_{|vrv t|} X^k` in positive degree; `[1]^k [t]` depends only on that weight class, since `[-1]`
  acts trivially in positive degree (`basicRcls_congr`).
* **Injectivity** (`phiRing_injective`): reading off the coefficients (`evKey`) recovers a
  combination of basic classes from its image. **Surjectivity** (`phiRing_surjective`): every
  signed value over the base is that of a point of the base (`exists_point_lab`).

On `K₊` the map is not injective: `φ([K^+] + [1]) = 0`.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 FirstOrder Set

set_option backward.isDefEq.respectTransparency false

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]

/-! ### Residue objects -/

section Objects

variable {J : Language} [J.Structure K] [J.Structure (Residue O)] {E : Type*}
  {P : E → RV0 O → RV0 O} {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}

local notation "M₀" => canonicalStructure (L := J) O hO.out P

theorem Oneset_pos : ∀ x ∈ Oneset O, ∀ i, x i ∈ positiveResidues := fun x hx i => by
  rw [Fin.fin_one_eq_zero i, show x 0 = 1 from hx, ← residueRV_one O]
  exact residueRV_mem_positiveResidues one_pos

theorem Tset_pos : ∀ x ∈ Tset O, ∀ i, x i ∈ positiveResidues := fun x hx i => by
  rw [Fin.fin_one_eq_zero i]
  obtain ⟨r, hr, hx⟩ := mem_Tset_iff.mp hx
  rw [← hx]
  exact residueRV_mem_positiveResidues hr

/-- The embedded image of a set of positive residues consists of positive residues. -/
theorem embedded_pos {n : ℕ} {C : Set (Fin n → Residue O)} (hC : ∀ y ∈ C, ∀ i, 0 < y i) :
    ∀ x ∈ embeddedResidueSet O C, ∀ i, x i ∈ positiveResidues := by
  rintro _ ⟨y, rfl⟩ i
  exact residueRV_mem_positiveResidues (hC y.val y.property i)

/-- `{1}` with the volume form `1`, an object of `μΓRES[1]`. -/
abbrev oneRes : (muGammaRES M₀ S).Obj 1 :=
  posResObj (Oneset O) isRVSet_Oneset Oneset_pos (fun _ => 1) (isRVSet_unitForm isRVSet_Oneset)

/-- `K^+` with the volume form `1`, an object of `μΓRES[1]`. -/
abbrev Tres : (muGammaRES M₀ S).Obj 1 :=
  posResObj (Tset O) isRVSet_Tset Tset_pos (fun _ => 1) (isRVSet_unitForm isRVSet_Tset)

/-- The point `t` of degree `0`, with the volume form `vrv(t)`. -/
abbrev ptRes (t : RV0 O) (ht : t ∈ S.carrier .rv) (ht0 : t ≠ 0) : (muGammaRES M₀ S).Obj 0 :=
  ⟨MuGammaRVObject.point t ht ht0, MuGammaRVObject.point_isResidue t ht ht0⟩

/-- `A × E` as a set of `(n + 1)`-tuples, with the last coordinate in `E`. -/
@[expose]
def snocSet {n : ℕ} (A : Set (Fin n → RV0 O)) (E : Set (Fin 1 → RV0 O)) :
    Set (Fin (n + 1) → RV0 O) :=
  {x | Fin.init x ∈ A ∧ (fun _ => x (Fin.last n)) ∈ E}

theorem isRVSet_snocSet {n : ℕ} {A : Set (Fin n → RV0 O)} {E : Set (Fin 1 → RV0 O)}
    (hA : isRVSet M₀ S A) (hE : isRVSet M₀ S E) : isRVSet M₀ S (snocSet A E) :=
  isRVSet_inter (isRVSet_precomp (M := M₀) (S := S) Fin.castSucc hA)
    (isRVSet_precomp (M := M₀) (S := S) (fun _ : Fin 1 => Fin.last n) hE)

theorem snocSet_pos {n : ℕ} {A : Set (Fin n → RV0 O)} {E : Set (Fin 1 → RV0 O)}
    (hA : ∀ x ∈ A, ∀ i, x i ∈ positiveResidues) (hE : ∀ x ∈ E, ∀ i, x i ∈ positiveResidues) :
    ∀ x ∈ snocSet A E, ∀ i, x i ∈ positiveResidues := by
  intro x hx i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact hE _ hx.2 0
  · exact hA _ hx.1 j

variable (laws : OrdinaryRVProjectionLaws (canonicalStructure (L := J) O hO.out P))
  (sat : RVCountableSaturation S)

include laws sat in
/-- A cut of a set of positive residues into two definable parts, with the volume form `1`. -/
theorem cls_posResObj_union {n : ℕ} {A B C : Set (Fin n → RV0 O)} (hA : isRVSet M₀ S A)
    (hB : isRVSet M₀ S B) (hC : isRVSet M₀ S C) (hpos : ∀ x ∈ A, ∀ i, x i ∈ positiveResidues)
    (hBC : Disjoint B C) (hcover : B ∪ C = A) :
    (muGammaRES M₀ S).cls (posResObj A hA hpos (fun _ => 1) (isRVSet_unitForm hA)) =
      (muGammaRES M₀ S).cls (posResObj B hB (fun x hx => hpos x (hcover ▸ Or.inl hx))
          (fun _ => 1) (isRVSet_unitForm hB)) +
        (muGammaRES M₀ S).cls (posResObj C hC (fun x hx => hpos x (hcover ▸ Or.inr hx))
          (fun _ => 1) (isRVSet_unitForm hC)) := by
  apply GradedScissors.cls_eq_add (C := muGammaRES M₀ S)
  refine ⟨B, C, hB, hC, fun x hx => hcover ▸ Or.inl hx, fun x hx => hcover ▸ Or.inr hx, hBC,
    hcover, ?_, ?_⟩
  · exact MuGammaRVObject.isomorphic_of_reindex laws sat _ _ (Equiv.refl _) (fun _ => Iff.rfl) 1
      (fun _ => rfl) (fun _ => by simp; rfl)
  · exact MuGammaRVObject.isomorphic_of_reindex laws sat _ _ (Equiv.refl _) (fun _ => Iff.rfl) 1
      (fun _ => rfl) (fun _ => by simp; rfl)

include laws sat in
/-- **`[K^+] = -[1]` in `K μΓRES[1]`**: `K^+ = (0, 1) ⊔ {1} ⊔ (1, ∞)` and both intervals are
isomorphic to `K^+`. -/
theorem rcls_Tres_add_oneRes (hres : ResidueFieldQE O J) :
    (muGammaRES M₀ S).rcls (Tres (S := S)) + (muGammaRES M₀ S).rcls (oneRes (S := S)) = 0 := by
  have hOT : isRVSet M₀ S (Oneset O ∪ Thigh O) :=
    SortedDefinableOver.union isRVSet_Oneset (isRVSet_Thigh hres)
  have h1 := cls_posResObj_union laws sat isRVSet_Tset (isRVSet_Tlow hres) hOT Tset_pos
    disjoint_Tlow_rest Tset_eq_cut.symm
  have h2 := cls_posResObj_union laws sat hOT isRVSet_Oneset (isRVSet_Thigh hres)
    (fun x hx => Tset_pos x (by rw [Tset_eq_cut]; exact Or.inr hx)) disjoint_Oneset_Thigh rfl
  have hlow : (muGammaRES M₀ S).Iso (posResObj (Tlow O) (isRVSet_Tlow hres)
      (fun x hx => Tset_pos x (Tlow_subset hx)) (fun _ => 1)
      (isRVSet_unitForm (isRVSet_Tlow hres))) (Tres (S := S)) := Tlow_isomorphic laws sat hres
  have hhigh : (muGammaRES M₀ S).Iso (posResObj (Thigh O) (isRVSet_Thigh hres)
      (fun x hx => Tset_pos x (Thigh_subset hx)) (fun _ => 1)
      (isRVSet_unitForm (isRVSet_Thigh hres))) (Tres (S := S)) := Thigh_isomorphic laws sat hres
  rw [h2, GradedScissors.cls_eq_of_iso (C := muGammaRES M₀ S) hlow,
    GradedScissors.cls_eq_of_iso (C := muGammaRES M₀ S) hhigh] at h1
  have h := congrArg (muGammaRES M₀ S).toRing h1
  simp only [map_add, GradedScissors.toRing_cls] at h
  rw [add_comm]
  exact add_eq_left.mp (h.symm.trans (by abel))

include laws sat in
/-- **`[A × E] = [A] · [E]`** for sets of positive residues with the volume form `1`. -/
theorem cls_posResObj_snocSet {n : ℕ} {A : Set (Fin n → RV0 O)} {E : Set (Fin 1 → RV0 O)}
    (hA : isRVSet M₀ S A) (hE : isRVSet M₀ S E) (hAp : ∀ x ∈ A, ∀ i, x i ∈ positiveResidues)
    (hEp : ∀ x ∈ E, ∀ i, x i ∈ positiveResidues) :
    (muGammaRES M₀ S).cls (posResObj (snocSet A E) (isRVSet_snocSet hA hE) (snocSet_pos hAp hEp)
        (fun _ => 1) (isRVSet_unitForm (isRVSet_snocSet hA hE))) =
      (muGammaRES M₀ S).cls (posResObj A hA hAp (fun _ => 1) (isRVSet_unitForm hA)) *
        (muGammaRES M₀ S).cls (posResObj E hE hEp (fun _ => 1) (isRVSet_unitForm hE)) := by
  let UA := posResObj (S := S) A hA hAp (fun _ => 1) (isRVSet_unitForm hA)
  let UE := posResObj (S := S) E hE hEp (fun _ => 1) (isRVSet_unitForm hE)
  refine Eq.trans ?_ (cls_res_prod laws sat UA.1 UE.1 UA.2 UE.2)
  apply GradedScissors.cls_eq_of_iso (C := muGammaRES M₀ S)
  have hcoord (x : Fin (n + 1) → RV0 O) :
      x ∈ snocSet A E ↔ x ∘ (Equiv.refl (Fin (n + 1))) ∈ (UA.1.prod UE.1).carrier := by
    change _ ↔ (x ∘ finSumFinEquiv ∘ Sum.inl ∈ A ∧ x ∘ finSumFinEquiv ∘ Sum.inr ∈ E)
    have e1 : x ∘ finSumFinEquiv ∘ Sum.inl = Fin.init x := by
      funext i
      change x (finSumFinEquiv (Sum.inl i)) = x (Fin.castSucc i)
      rw [finSumFinEquiv_apply_left]
      rfl
    have e2 : x ∘ finSumFinEquiv ∘ Sum.inr = fun _ : Fin 1 => x (Fin.last n) := by
      funext j
      rw [Fin.fin_one_eq_zero j]
      change x (finSumFinEquiv (Sum.inr 0)) = x (Fin.last n)
      rw [finSumFinEquiv_apply_right]
      rfl
    rw [e1, e2]
    exact Iff.rfl
  refine MuGammaRVObject.isomorphic_of_reindex laws sat _ _ (Equiv.refl _) hcoord 1
    (fun x => ?_) (fun x => ?_)
  · funext i
    obtain ⟨j, rfl⟩ := (finSumFinEquiv (m := n) (n := 1)).surjective i
    change Sum.elim (fun j => x.val (finSumFinEquiv (Sum.inl j)))
      (fun j => x.val (finSumFinEquiv (Sum.inr j)))
      (finSumFinEquiv.symm (finSumFinEquiv j)) = x.val (finSumFinEquiv j)
    rw [Equiv.symm_apply_apply]
    cases j <;> rfl
  · change (1 : SignedValueGroup O) = 1 * 1 * signElement O (Equiv.Perm.sign 1)
    simp

variable (hres : ResidueFieldQE O J) (neg : rv O (-1) ∈ S.carrier .rv)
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
  (witness : ∀ {n} (D : Set (Fin n → RV0 O)),
    isRVSet (canonicalStructure (L := J) O hO.out P) S D → D.Nonempty →
    ∃ x ∈ D, ∀ i, x i ∈ S.carrier .rv)
  (omin : IsOMinimal (K := Residue O) J)
  (constRank : HasConstantRankFibers J (Residue O))

include laws sat hres neg trace cells smooth separate witness omin constRank in
/-- **A bijection of sets of positive residues with a definable graph preserves the class** of
their embedded images in `K₊ μΓRES[r]`, `r > 0`. -/
theorem cls_posResObj_embedded_eq {r : ℕ} (hr : 0 < r) {C C' : Set (Fin r → Residue O)}
    (hC : (residueRV O ⁻¹' S.carrier .rv).Definable J C)
    (hC' : (residueRV O ⁻¹' S.carrier .rv).Definable J C')
    (hCpos : ∀ y ∈ C, ∀ i, 0 < y i) (hC'pos : ∀ y ∈ C', ∀ i, 0 < y i)
    (φ : (Fin r → Residue O) → Fin r → Residue O)
    (hφ : (residueRV O ⁻¹' S.carrier .rv).Definable J
      {w : Fin r ⊕ Fin r → Residue O | w ∘ Sum.inl ∈ C ∧ w ∘ Sum.inr = φ (w ∘ Sum.inl)})
    (hbij : BijOn φ C C') :
    (muGammaRES M₀ S).cls (posResObj (embeddedResidueSet O C) (isRVSet_embedded_base hres hC)
        (embedded_pos hCpos) (fun _ => 1) (isRVSet_unitForm (isRVSet_embedded_base hres hC))) =
      (muGammaRES M₀ S).cls (posResObj (embeddedResidueSet O C') (isRVSet_embedded_base hres hC')
        (embedded_pos hC'pos) (fun _ => 1)
        (isRVSet_unitForm (isRVSet_embedded_base hres hC'))) := by
  let q : embeddedResidueSet O C ≃ embeddedResidueSet O C' :=
    (equivEmbeddedResidueSet O C).symm.trans
      ((hbij.equiv φ).trans (equivEmbeddedResidueSet O C'))
  have hq (y : C) : (q (equivEmbeddedResidueSet O C y)).val = residueRV O ∘ φ y.val := by
    change (equivEmbeddedResidueSet O C' (hbij.equiv φ
      ((equivEmbeddedResidueSet O C).symm (equivEmbeddedResidueSet O C y)))).val = _
    rw [Equiv.symm_apply_apply]
    rfl
  refine cls_res_eq_of_bijection laws sat hres neg trace cells smooth T separate witness omin
    constRank hr _ _ _ _ q ?_
  convert isRVSet_embedded_base (S := S) hres hφ using 1
  ext w
  constructor
  · rintro ⟨x, hx, hqx⟩
    obtain ⟨y, hy⟩ := (equivEmbeddedResidueSet O C).surjective x
    subst hy
    refine ⟨⟨Sum.elim y.val (φ y.val), ⟨y.property, rfl⟩⟩, funext fun i => ?_⟩
    cases i with
    | inl i => exact congrFun hx i
    | inr i =>
      have := congrFun hqx i
      rw [hq y] at this
      exact this
  · rintro ⟨⟨g, hg1, hg2⟩, rfl⟩
    refine ⟨equivEmbeddedResidueSet O C ⟨_, hg1⟩, rfl, ?_⟩
    rw [hq]
    funext i
    change residueRV O (φ (g ∘ Sum.inl) i) = residueRV O (g (Sum.inr i))
    have h := congrFun hg2 i
    simp only [Function.comp_apply] at h
    rw [← h]


/-- The class in `K μΓRES[n]` of a definable set of positive residues with the volume form `1`. -/
@[expose]
def posRcls {n : ℕ} (A : Set (Fin n → RV0 O)) (hA : isRVSet M₀ S A)
    (hpos : ∀ x ∈ A, ∀ i, x i ∈ positiveResidues) : (muGammaRES M₀ S).Ring :=
  (muGammaRES M₀ S).rcls (posResObj A hA hpos (fun _ => 1) (isRVSet_unitForm hA))

theorem posRcls_congr {n : ℕ} {A A' : Set (Fin n → RV0 O)} (h : A = A') (hA : isRVSet M₀ S A)
    (hA' : isRVSet M₀ S A') (hp : ∀ x ∈ A, ∀ i, x i ∈ positiveResidues)
    (hp' : ∀ x ∈ A', ∀ i, x i ∈ positiveResidues) : posRcls A hA hp = posRcls A' hA' hp' := by
  subst h
  rfl

theorem posRcls_empty {n : ℕ} (hA : isRVSet M₀ S (∅ : Set (Fin n → RV0 O)))
    (hp : ∀ x ∈ (∅ : Set (Fin n → RV0 O)), ∀ i, x i ∈ positiveResidues) : posRcls ∅ hA hp = 0 := by
  unfold posRcls
  rw [← GradedScissors.toRing_cls, GradedScissors.cls_eq_zero (C := muGammaRES M₀ S)
    (U := posResObj (∅ : Set (Fin n → RV0 O)) hA hp (fun _ => 1) (isRVSet_unitForm hA)) rfl,
    map_zero]

/-- The residue tuples whose first `n` coordinates are in `D` and whose last is in `E`. -/
@[expose]
def residueSnoc {n : ℕ} (D : Set (Fin n → Residue O)) (E : Set (Fin 1 → Residue O)) :
    Set (Fin (n + 1) → Residue O) :=
  {z | Fin.init z ∈ D ∧ (fun _ => z (Fin.last n)) ∈ E}

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem embedded_residueSnoc {n : ℕ} (D : Set (Fin n → Residue O)) (E : Set (Fin 1 → Residue O)) :
    embeddedResidueSet O (residueSnoc D E) =
      snocSet (embeddedResidueSet O D) (embeddedResidueSet O E) := by
  ext x
  simp only [embeddedResidueSet_eq_image, snocSet, residueSnoc, mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨z, ⟨hzD, hzE⟩, rfl⟩
    exact ⟨⟨Fin.init z, hzD, rfl⟩, ⟨_, hzE, rfl⟩⟩
  · rintro ⟨⟨y, hy, hyx⟩, ⟨e, he, hex⟩⟩
    refine ⟨Fin.snoc y (e 0), ⟨by simpa using hy, ?_⟩, ?_⟩
    · convert he using 1
      funext j
      rw [Fin.fin_one_eq_zero j]
      simp
    · funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · have := congrFun hex 0
        simpa using this
      · have := congrFun hyx j
        simpa [Fin.init] using this

theorem residueSnoc_pos {n : ℕ} {D : Set (Fin n → Residue O)} {E : Set (Fin 1 → Residue O)}
    (hD : ∀ y ∈ D, ∀ i, 0 < y i) (hE : ∀ y ∈ E, ∀ i, 0 < y i) :
    ∀ z ∈ residueSnoc D E, ∀ i, 0 < z i := by
  intro z hz i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact hE _ hz.2 0
  · exact hD _ hz.1 j

omit [LinearOrder K] [IsStrictOrderedRing K] hO [J.Structure K] in
theorem definable_residueSnoc {B : Set (Residue O)} {n : ℕ} {D : Set (Fin n → Residue O)}
    {E : Set (Fin 1 → Residue O)} (hD : B.Definable J D) (hE : B.Definable J E) :
    B.Definable J (residueSnoc D E) :=
  (hD.preimage_comp Fin.castSucc).inter (hE.preimage_comp fun _ : Fin 1 => Fin.last n)

omit [LinearOrder K] [IsStrictOrderedRing K] hO [J.Structure K] in
/-- The graph of a map with definable coordinates over a definable set is definable. -/
theorem definable_graph_of_map {B : Set (Residue O)} {r : ℕ} {C : Set (Fin r → Residue O)}
    (hC : B.Definable J C) {φ : (Fin r → Residue O) → Fin r → Residue O}
    (hφ : ∀ j, B.DefinableFun J fun z => φ z j) :
    B.Definable J {w : Fin r ⊕ Fin r → Residue O | w ∘ Sum.inl ∈ C ∧
      w ∘ Sum.inr = φ (w ∘ Sum.inl)} := by
  have hin : B.DefinableMap J (fun w : Fin r ⊕ Fin r → Residue O => w ∘ Sum.inl) :=
    fun _ => Set.DefinableFun.proj J
  have h := definable_iInter_of_finite fun j : Fin r =>
    (Set.DefinableFun.proj (A := B) J (i := (Sum.inr j : Fin r ⊕ Fin r))).ofPred_eq
      ((hφ j).comp hin)
  convert (hC.preimage_comp Sum.inl).inter h using 1
  ext w
  simp [funext_iff]

/-- A fibrewise bijection of a band onto `(0, ∞)` gives a bijection of the band onto
`D × (0, ∞)`. -/
theorem bijOn_band {n : ℕ} {D : Set (Fin n → Residue O)} {lo hi : Option ((Fin n → Residue O) → Residue O)}
    (ψ : (Fin n → Residue O) → Residue O → Residue O)
    (hψ : ∀ y ∈ D, BijOn (ψ y) (bandFiber lo hi y) (Ioi 0)) :
    BijOn (fun z : Fin (n + 1) → Residue O => (Fin.snoc (Fin.init z) (ψ (Fin.init z)
      (z (Fin.last n))) : Fin (n + 1) → Residue O)) (bandOver D lo hi)
      (residueSnoc D {v : Fin 1 → Residue O | 0 < v 0}) := by
  refine ⟨fun z hz => ?_, fun z hz z' hz' h => ?_, fun z' hz' => ?_⟩
  · have hz' := snoc_mem_bandOver.mp (by rwa [Fin.snoc_init_self] : Fin.snoc (Fin.init z)
      (z (Fin.last n)) ∈ bandOver D lo hi)
    refine ⟨by simpa using hz'.1, ?_⟩
    simp only [mem_ofPred_eq, Fin.snoc_last]
    exact (hψ _ hz'.1).mapsTo hz'.2
  · have hz1 := snoc_mem_bandOver.mp (by rwa [Fin.snoc_init_self] : Fin.snoc (Fin.init z)
      (z (Fin.last n)) ∈ bandOver D lo hi)
    have hz1' := snoc_mem_bandOver.mp (by rwa [Fin.snoc_init_self] : Fin.snoc (Fin.init z')
      (z' (Fin.last n)) ∈ bandOver D lo hi)
    have hi : Fin.init z = Fin.init z' := by simpa using congrArg Fin.init h
    have hl : ψ (Fin.init z) (z (Fin.last n)) = ψ (Fin.init z') (z' (Fin.last n)) := by
      simpa using congrFun h (Fin.last n)
    rw [hi] at hl hz1
    have hl' := (hψ _ hz1.1).injOn hz1.2 hz1'.2 hl
    rw [← Fin.snoc_init_self z, ← Fin.snoc_init_self z', hi, hl']
  · obtain ⟨hy, hv⟩ := hz'
    obtain ⟨t, ht, hψt⟩ := (hψ _ hy).surjOn (show z' (Fin.last n) ∈ Ioi 0 from hv)
    refine ⟨Fin.snoc (Fin.init z') t, snoc_mem_bandOver.mpr ⟨hy, ht⟩, ?_⟩
    simp only [Fin.init_snoc, Fin.snoc_last, hψt]
    exact Fin.snoc_init_self z'

include laws sat in
theorem posRcls_snocSet {n : ℕ} {A : Set (Fin n → RV0 O)} {E : Set (Fin 1 → RV0 O)}
    (hA : isRVSet M₀ S A) (hE : isRVSet M₀ S E) (hAp : ∀ x ∈ A, ∀ i, x i ∈ positiveResidues)
    (hEp : ∀ x ∈ E, ∀ i, x i ∈ positiveResidues) :
    posRcls (snocSet A E) (isRVSet_snocSet hA hE) (snocSet_pos hAp hEp) =
      posRcls A hA hAp * posRcls E hE hEp := by
  unfold posRcls
  rw [← GradedScissors.toRing_cls, ← GradedScissors.toRing_cls, ← GradedScissors.toRing_cls,
    cls_posResObj_snocSet laws sat hA hE hAp hEp, map_mul]

include laws sat hres neg trace cells smooth separate witness omin constRank in
theorem posRcls_embedded_eq {r : ℕ} (hr : 0 < r) {C C' : Set (Fin r → Residue O)}
    (hC : (residueRV O ⁻¹' S.carrier .rv).Definable J C)
    (hC' : (residueRV O ⁻¹' S.carrier .rv).Definable J C')
    (hCpos : ∀ y ∈ C, ∀ i, 0 < y i) (hC'pos : ∀ y ∈ C', ∀ i, 0 < y i)
    (φ : (Fin r → Residue O) → Fin r → Residue O)
    (hφ : (residueRV O ⁻¹' S.carrier .rv).Definable J
      {w : Fin r ⊕ Fin r → Residue O | w ∘ Sum.inl ∈ C ∧ w ∘ Sum.inr = φ (w ∘ Sum.inl)})
    (hbij : BijOn φ C C') :
    posRcls (embeddedResidueSet O C) (isRVSet_embedded_base hres hC) (embedded_pos hCpos) =
      posRcls (embeddedResidueSet O C') (isRVSet_embedded_base hres hC') (embedded_pos hC'pos) := by
  unfold posRcls
  rw [← GradedScissors.toRing_cls, ← GradedScissors.toRing_cls,
    cls_posResObj_embedded_eq laws sat hres neg trace cells smooth T separate witness omin constRank
      hr hC hC' hCpos hC'pos φ hφ hbij]

include laws sat hres neg trace cells smooth separate witness omin constRank in
/-- **The class of a cell of positive residues is a multiple of `[1]^n`** in `K μΓRES[n]`: a
graph over a cell `D` is in bijection with `D × {1}`, and a band over `D` with `D × K^+`, with
`[K^+] = -[1]`. -/
theorem posRcls_cell {n : ℕ} {C : Set (Fin n → Residue O)} (hcell : IsOMinimalCell J n C) :
    ∀ (hC : (residueRV O ⁻¹' S.carrier .rv).Definable J C) (hpos : ∀ y ∈ C, ∀ i, 0 < y i),
      ∃ N : ℤ, posRcls (embeddedResidueSet O C) (isRVSet_embedded_base hres hC)
        (embedded_pos hpos) = N • (muGammaRES M₀ S).rcls (oneRes (S := S)) ^ n := by
  classical
  obtain ⟨-, -, F, -, -, hF⟩ := id hres
  have hOne : (residueRV O ⁻¹' S.carrier .rv).Definable J {v : Fin 1 → Residue O | v 0 = 1} :=
    (Set.DefinableFun.proj (A := residueRV O ⁻¹' S.carrier .rv) J (i := (0 : Fin 1))).ofPred_eq (fieldDefinableFun_one F hF)
  have hPos : (residueRV O ⁻¹' S.carrier .rv).Definable J {v : Fin 1 → Residue O | 0 < v 0} :=
    definable_lt_of_fun F hF (fieldDefinableFun_zero F hF) (Set.DefinableFun.proj J)
  have hOneE : Oneset O = embeddedResidueSet O {v : Fin 1 → Residue O | v 0 = 1} :=
    Oneset_eq_embedded
  have hOnePos : ∀ v ∈ {v : Fin 1 → Residue O | v 0 = 1}, ∀ i, 0 < v i := fun v hv i => by
    rw [Fin.fin_one_eq_zero i, show v 0 = 1 from hv]
    exact one_pos
  have hPosPos : ∀ v ∈ {v : Fin 1 → Residue O | 0 < v 0}, ∀ i, 0 < v i := fun v hv i => by
    rw [Fin.fin_one_eq_zero i]
    exact hv
  -- the base of a cell over `D` is `D`, the projection of the cell
  have hbase {m : ℕ} {D : Set (Fin m → Residue O)} {C' : Set (Fin (m + 1) → Residue O)}
      (hC'def : (residueRV O ⁻¹' S.carrier .rv).Definable J C') (hsub : ∀ z ∈ C', Fin.init z ∈ D)
      (hfib : ∀ y ∈ D, ∃ t, Fin.snoc y t ∈ C') : (residueRV O ⁻¹' S.carrier .rv).Definable J D := by
    have h : D = (fun g : Fin (m + 1) → Residue O => g ∘ Fin.castSucc) '' C' := by
      ext y
      constructor
      · intro hy
        obtain ⟨t, ht⟩ := hfib y hy
        exact ⟨_, ht, by funext i; simp⟩
      · rintro ⟨z, hz, rfl⟩
        exact hsub z hz
    rw [h]
    exact hC'def.image_comp Fin.castSucc
  intro hC hpos
  induction hcell with
  | zero =>
    refine ⟨1, ?_⟩
    rw [pow_zero, one_zsmul]
    unfold posRcls
    rw [← GradedScissors.toRing_cls, GradedScissors.cls_eq_one (C := muGammaRES M₀ S) ?_, map_one]
    refine ⟨Fin.elim0, Set.eq_singleton_iff_unique_mem.mpr
      ⟨⟨⟨Fin.elim0, mem_univ _⟩, funext fun i => i.elim0⟩, fun _ _ => funext fun i => i.elim0⟩,
      fun _ => rfl⟩
  | @graph n D f hD hfc hfdef ih =>
    have hDdef := hbase hC (fun z hz => hz.1) fun y hy => ⟨f y, by simp [graphOver, hy]⟩
    have hDpos : ∀ y ∈ D, ∀ i, 0 < y i := fun y hy i => by
      have := hpos (Fin.snoc y (f y)) (by simp [graphOver, hy]) (Fin.castSucc i)
      simpa using this
    obtain ⟨N, hN⟩ := ih hDdef hDpos
    let φ : (Fin (n + 1) → Residue O) → Fin (n + 1) → Residue O := fun z =>
      Fin.snoc (Fin.init z) 1
    have hφdef : (residueRV O ⁻¹' S.carrier .rv).Definable J {w : Fin (n + 1) ⊕ Fin (n + 1) → Residue O |
        w ∘ Sum.inl ∈ graphOver D f ∧ w ∘ Sum.inr = φ (w ∘ Sum.inl)} := by
      refine definable_graph_of_map hC fun j => ?_
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa [φ] using fieldDefinableFun_one F hF (A := residueRV O ⁻¹' S.carrier .rv) (I := Fin (n + 1))
      · simpa [φ, Fin.init] using Set.DefinableFun.proj (A := residueRV O ⁻¹' S.carrier .rv) J (i := Fin.castSucc i)
    have hbij : BijOn φ (graphOver D f) (residueSnoc D {v : Fin 1 → Residue O | v 0 = 1}) := by
      refine ⟨fun z hz => ⟨by simpa [φ] using hz.1, by simp [φ]⟩, fun z hz z' hz' h => ?_,
        fun z' hz' => ?_⟩
      · have hi : Fin.init z = Fin.init z' := by simpa [φ] using congrArg Fin.init h
        have hl : z (Fin.last n) = z' (Fin.last n) := by rw [hz.2, hz'.2, hi]
        rw [← Fin.snoc_init_self z, ← Fin.snoc_init_self z', hi, hl]
      · refine ⟨Fin.snoc (Fin.init z') (f (Fin.init z')), by simp [graphOver, hz'.1], ?_⟩
        have h1 : z' (Fin.last n) = 1 := hz'.2
        simp only [φ, Fin.init_snoc]
        rw [← h1]
        exact Fin.snoc_init_self z'
    refine ⟨N, ?_⟩
    rw [posRcls_embedded_eq laws sat hres neg trace cells smooth T separate witness omin constRank
        (Nat.succ_pos n) hC (definable_residueSnoc hDdef hOne) hpos
        (residueSnoc_pos hDpos hOnePos) φ hφdef hbij,
      posRcls_congr (embedded_residueSnoc D _) _ (isRVSet_snocSet (isRVSet_embedded_base hres hDdef)
        (isRVSet_embedded_base hres hOne)) _ (snocSet_pos (embedded_pos hDpos)
        (embedded_pos hOnePos)),
      posRcls_snocSet laws sat (isRVSet_embedded_base hres hDdef) (isRVSet_embedded_base hres hOne)
        (embedded_pos hDpos) (embedded_pos hOnePos), hN,
      posRcls_congr hOneE.symm _ isRVSet_Oneset _ Oneset_pos,
      smul_mul_assoc]
    change N • (_ ^ n * (muGammaRES M₀ S).rcls (oneRes (S := S))) = _
    rw [← pow_succ]
  | @band n D lo hi hD hlo hhi hlohi ih =>
    rcases (bandOver D lo hi).eq_empty_or_nonempty with hemp | hne
    · refine ⟨0, ?_⟩
      have he : embeddedResidueSet O (bandOver D lo hi) = ∅ := by
        rw [hemp, embeddedResidueSet_eq_image, image_empty]
      rw [zero_zsmul, posRcls_congr he _ (he ▸ isRVSet_embedded_base hres hC) _
        (fun x hx => hx.elim)]
      exact posRcls_empty _ _
    obtain ⟨f, rfl⟩ := band_lower_isSome hpos hne
    have hfib : ∀ y ∈ D, ∃ t, Fin.snoc y t ∈ bandOver D (some f) hi := fun y hy => by
      obtain ⟨t, ht⟩ := bandFiber_nonempty (lo := some f) (hi := hi) (y := y)
        (fun f' hf' g hg => hlohi f' hf' g hg y hy)
      exact ⟨t, snoc_mem_bandOver.mpr ⟨hy, ht⟩⟩
    have hDdef := hbase hC (fun z hz => hz.1) hfib
    have hDpos : ∀ y ∈ D, ∀ i, 0 < y i := fun y hy i => by
      obtain ⟨t, ht⟩ := hfib y hy
      have := hpos _ ht (Fin.castSucc i)
      simpa using this
    obtain ⟨N, hN⟩ := ih hDdef hDpos
    have hGLB (y) (hy : y ∈ D) : fiberGLB (bandOver D (some f) hi) y = f y :=
      fiberGLB_eq (isGLB_fiber_bandOver (fun g hg x hx => hlohi f rfl g hg x hx) hy)
    have hGLBdef : (residueRV O ⁻¹' S.carrier .rv).DefinableFun J (fiberGLB (bandOver D (some f) hi)) :=
      definableFun_fiberGLB F hF hC
    have hinit : (residueRV O ⁻¹' S.carrier .rv).DefinableMap J (fun z : Fin (n + 1) → Residue O => Fin.init z) :=
      fun i => Set.DefinableFun.proj J
    -- a fibrewise reparametrization onto `(0, ∞)` with definable graph
    obtain ⟨ψ, hψdef, hψ⟩ : ∃ ψ : (Fin n → Residue O) → Residue O → Residue O,
        (residueRV O ⁻¹' S.carrier .rv).DefinableFun J (fun z : Fin (n + 1) → Residue O => ψ (Fin.init z) (z (Fin.last n))) ∧
        ∀ y ∈ D, BijOn (ψ y) (bandFiber (some f) hi y) (Ioi 0) := by
      cases hi with
      | none =>
        refine ⟨fun y s => s - fiberGLB (bandOver D (some f) none) y,
          fieldDefinableFun_sub F hF (Set.DefinableFun.proj J) (hGLBdef.comp hinit),
          fun y hy => ?_⟩
        beta_reduce
        rw [hGLB y hy]
        refine ⟨fun s hs => ?_, fun s _ s' _ h => by simpa using h, fun t ht => ?_⟩
        · have : f y < s := hs.1 f rfl
          exact sub_pos.mpr this
        · refine ⟨t + f y, ⟨fun f' hf' => ?_, fun g hg => absurd hg (by simp)⟩, by ring⟩
          simp only [Option.mem_def, Option.some.injEq] at hf'
          subst hf'
          have : (0 : Residue O) < t := ht
          linarith
      | some g =>
        have hLUB (y) (hy : y ∈ D) : fiberLUB (bandOver D (some f) (some g)) y = g y :=
          fiberLUB_eq (isLUB_fiber_bandOver (fun x hx => hlohi f rfl g rfl x hx) hy)
        refine ⟨fun y s => (s - fiberGLB (bandOver D (some f) (some g)) y) *
            (fiberLUB (bandOver D (some f) (some g)) y - s)⁻¹,
          fieldDefinableFun_mul F hF (fieldDefinableFun_sub F hF (Set.DefinableFun.proj J)
            (hGLBdef.comp hinit)) (fieldDefinableFun_inv F hF (fieldDefinableFun_sub F hF
              ((definableFun_fiberLUB F hF hC).comp hinit) (Set.DefinableFun.proj J))),
          fun y hy => ?_⟩
        beta_reduce
        rw [hGLB y hy, hLUB y hy]
        have hfg := hlohi f rfl g rfl y hy
        have hmem (s : Residue O) : s ∈ bandFiber (some f) (some g) y ↔ f y < s ∧ s < g y := by
          simp [bandFiber]
        refine ⟨fun s hs => ?_, fun s hs s' hs' h => ?_, fun t ht => ?_⟩
        · obtain ⟨h1, h2⟩ := (hmem s).mp hs
          exact mul_pos (sub_pos.mpr h1) (inv_pos.mpr (sub_pos.mpr h2))
        · obtain ⟨h1, h2⟩ := (hmem s).mp hs
          obtain ⟨h1', h2'⟩ := (hmem s').mp hs'
          have hb : g y - s ≠ 0 := (sub_pos.mpr h2).ne'
          have hb' : g y - s' ≠ 0 := (sub_pos.mpr h2').ne'
          change (s - f y) * (g y - s)⁻¹ = (s' - f y) * (g y - s')⁻¹ at h
          field_simp at h
          have : (s - s') * (g y - f y) = 0 := by linear_combination h
          rcases mul_eq_zero.mp this with h3 | h3
          · linarith
          · exact absurd h3 (sub_pos.mpr hfg).ne'
        · have ht' : (0 : Residue O) < t := ht
          have h1t : (0 : Residue O) < 1 + t := by linarith
          refine ⟨(f y + t * g y) / (1 + t), (hmem _).mpr ⟨?_, ?_⟩, ?_⟩
          · rw [lt_div_iff₀ h1t]
            nlinarith
          · rw [div_lt_iff₀ h1t]
            nlinarith
          · have hb : g y - (f y + t * g y) / (1 + t) ≠ 0 := by
              rw [sub_ne_zero]
              intro h
              rw [eq_div_iff h1t.ne'] at h
              nlinarith
            change ((f y + t * g y) / (1 + t) - f y) * (g y - (f y + t * g y) / (1 + t))⁻¹ = t
            rw [mul_inv_eq_iff_eq_mul₀ hb]
            field_simp
            ring
    let φ : (Fin (n + 1) → Residue O) → Fin (n + 1) → Residue O := fun z =>
      Fin.snoc (Fin.init z) (ψ (Fin.init z) (z (Fin.last n)))
    have hφdef : (residueRV O ⁻¹' S.carrier .rv).Definable J {w : Fin (n + 1) ⊕ Fin (n + 1) → Residue O |
        w ∘ Sum.inl ∈ bandOver D (some f) hi ∧ w ∘ Sum.inr = φ (w ∘ Sum.inl)} := by
      refine definable_graph_of_map hC fun j => ?_
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa [φ] using hψdef
      · simpa [φ, Fin.init] using Set.DefinableFun.proj (A := residueRV O ⁻¹' S.carrier .rv) J (i := Fin.castSucc i)
    refine ⟨-N, ?_⟩
    rw [posRcls_embedded_eq laws sat hres neg trace cells smooth T separate witness omin constRank
        (Nat.succ_pos n) hC (definable_residueSnoc hDdef hPos) hpos
        (residueSnoc_pos hDpos hPosPos) φ hφdef (bijOn_band ψ hψ),
      posRcls_congr (embedded_residueSnoc D _) _ (isRVSet_snocSet (isRVSet_embedded_base hres hDdef)
        (isRVSet_embedded_base hres hPos)) _ (snocSet_pos (embedded_pos hDpos)
        (embedded_pos hPosPos)),
      posRcls_snocSet laws sat (isRVSet_embedded_base hres hDdef) (isRVSet_embedded_base hres hPos)
        (embedded_pos hDpos) (embedded_pos hPosPos), hN,
      posRcls_congr Tset_eq_embedded.symm _ isRVSet_Tset _ Tset_pos]
    change N • _ * (muGammaRES M₀ S).rcls (Tres (S := S)) = _
    have hT := rcls_Tres_add_oneRes (S := S) laws sat hres
    set a := (muGammaRES M₀ S).rcls (oneRes (S := S))
    have h1 : a ^ n * (muGammaRES M₀ S).rcls (Tres (S := S)) = -(a ^ n * a) :=
      eq_neg_of_add_eq_zero_left (by rw [← mul_add, hT, mul_zero])
    rw [smul_mul_assoc, h1, smul_neg, ← pow_succ, neg_zsmul]

include laws sat hres neg trace cells smooth separate witness omin constRank in
/-- **The class of a definable set of positive residues is a multiple of `[1]^n`** in
`K μΓRES[n]`: cut it into cells. -/
theorem posRcls_eq_zsmul {n : ℕ} {X : Set (Fin n → RV0 O)} (hX : isRVSet M₀ S X)
    (hpos : ∀ x ∈ X, ∀ i, x i ∈ positiveResidues) :
    ∃ N : ℤ, posRcls X hX hpos = N • (muGammaRES M₀ S).rcls (oneRes (S := S)) ^ n := by
  classical
  have hD := trace X hX
  have hXD : X = embeddedResidueSet O (residueTrace O X) := by
    rw [embeddedResidueSet_eq_image]
    ext x
    constructor
    · intro hx
      have he : residueRV O ∘ (rvResidue O ∘ x) = x :=
        funext fun i => residueRV_rvResidue_of_pos (hpos x hx i)
      refine ⟨rvResidue O ∘ x, ?_, he⟩
      change residueRV O ∘ (rvResidue O ∘ x) ∈ X
      rwa [he]
    · rintro ⟨y, hy, rfl⟩
      exact hy
  have hDpos : ∀ y ∈ residueTrace O X, ∀ i, 0 < y i := fun y hy i => by
    have := rvResidue_pos_of_pos (hpos _ hy i)
    rwa [Function.comp_apply, rvResidue_residueRV] at this
  obtain ⟨m, C, hCdef, hCcell, hdisj, hcover⟩ := cells _ hD
  have hCD (i : Fin m) : C i ⊆ residueTrace O X := hcover ▸ subset_iUnion C i
  choose N hN using fun i => posRcls_cell laws sat hres neg trace cells smooth T separate witness
    omin constRank (hCcell i) (hCdef i) (fun y hy => hDpos y (hCD i hy))
  refine ⟨∑ i, N i, ?_⟩
  have hsub (i : Fin m) : embeddedResidueSet O (C i) ⊆ X := by
    rw [hXD, embeddedResidueSet_eq_image, embeddedResidueSet_eq_image]
    exact image_mono (hCD i)
  have hcut := cls_res_posResObj_iUnion laws sat m hX hpos (fun _ => 1) (isRVSet_unitForm hX)
    (fun i => embeddedResidueSet O (C i)) (fun i => isRVSet_embedded_base hres (hCdef i)) hsub
    (fun i j hij => by
      simp only [embeddedResidueSet_eq_image]
      exact (disjoint_image_iff embedded_injective).mpr (hdisj hij))
    (by
      conv_rhs => rw [hXD]
      simp only [embeddedResidueSet_eq_image, ← image_iUnion, hcover])
  unfold posRcls
  have hsum (s : Finset (Fin m)) : ∑ i ∈ s, N i • (muGammaRES M₀ S).rcls (oneRes (S := S)) ^ n =
      (∑ i ∈ s, N i) • (muGammaRES M₀ S).rcls (oneRes (S := S)) ^ n := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, ih, add_zsmul]
  rw [← GradedScissors.toRing_cls, hcut, map_sum, ← hsum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [GradedScissors.toRing_cls]
  exact hN i


local notation "lab" => signedLabel O hO.out

/-- A nonzero leading term with the signed label `1` is a positive residue. -/
theorem mem_positiveResidues_of_lab {x : RV0 O} (hx : x ≠ 0) (h : lab x = 1) :
    x ∈ positiveResidues := by
  have hpos : IsPositiveRV O x := (signedLabel_pos O hO.out hx).mp (by rw [h]; rfl)
  have h1 : unsignedValue O x = 1 := by
    rw [unsignedValue_of_signedLabel O hO.out x hx, h]
    rfl
  exact mem_Tset_iff.mp (show (fun _ : Fin 1 => x) ∈ Tset O from ⟨hpos, h1⟩)

/-- The basic class `[1]^k · [t]` of `K μΓRES[k]`. -/
@[expose]
def basicRcls (k : ℕ) (t : RV0 O) (ht : t ∈ S.carrier .rv) (ht0 : t ≠ 0) :
    (muGammaRES M₀ S).Ring :=
  (muGammaRES M₀ S).rcls (oneRes (S := S)) ^ k * (muGammaRES M₀ S).rcls (ptRes t ht ht0)

/-- The subgroup of `K μΓRES[*]` generated by the basic classes of degree `k`. -/
@[expose]
def basicSpan (k : ℕ) : AddSubgroup (muGammaRES M₀ S).Ring :=
  AddSubgroup.closure {x | ∃ (t : RV0 O) (ht : t ∈ S.carrier .rv) (ht0 : t ≠ 0),
    x = basicRcls k t ht ht0}

include laws sat hres neg trace cells smooth separate witness omin constRank in
/-- **A residue object with an injective label, a constant volume form and constant signed values
of the label has its class in the span of the basic classes**: it is the image of its label, a
scaled set `c · A` of positive residues with a constant volume form, so its class is
`[A] · [t₀]` for a point `t₀` of the base, and `[A]` is a multiple of `[1]^k`. -/
theorem rcls_mem_basicSpan_piece {k : ℕ} {Z : MuGammaRVObject M₀ S k} (hZ : Z.IsResidue)
    (hinj : Function.Injective fun x : Z.carrier => (Z.label x : Fin k → RV0 O))
    (hconst : ∀ x y : Z.carrier, Z.form x = Z.form y ∧
      (fun j => lab (Z.label x j)) = fun j => lab (Z.label y j)) :
    (muGammaRES M₀ S).rcls (⟨Z, hZ⟩ : (muGammaRES M₀ S).Obj k) ∈ basicSpan k := by
  classical
  rcases Z.carrier.eq_empty_or_nonempty with hempty | ⟨x₀, hx₀⟩
  · rw [← GradedScissors.toRing_cls, GradedScissors.cls_eq_zero (C := muGammaRES M₀ S)
      (U := ⟨Z, hZ⟩) hempty, map_zero]
    exact zero_mem _
  let Bl : Set (Fin k → RV0 O) := range fun x : Z.carrier => (Z.label x : Fin k → RV0 O)
  have hB : isRVSet M₀ S Bl := definable_range_of_rvGraph Z.label Z.graph
  have hnzB : ∀ y ∈ Bl, ∀ i, y i ≠ 0 := by
    rintro _ ⟨x, rfl⟩ i
    exact label_ne_zero Z.toRVObject x i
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
  set c : Fin k → RV0 O := (Z.label x₂ : Fin k → RV0 O) with hcdef
  let t₀ : RV0 O := w 0 * ∏ i, c i
  have ht₀ : t₀ ∈ S.carrier .rv :=
    mul_mem_base (hw 0) (Finset.prod_induction _ (· ∈ S.carrier .rv) (fun _ _ => mul_mem_base)
      one_mem_base fun i _ => hcS i)
  have ht₀0 : t₀ ≠ 0 := mul_ne_zero hw0 (Finset.prod_ne_zero_iff.mpr fun i _ => hc0 i)
  have hσt : lab t₀ = Z.form x₂ * ∏ i, lab (c i) := by
    rw [signedLabel_mul O hO.out hw0 (Finset.prod_ne_zero_iff.mpr fun i _ => hc0 i),
      signedLabel_prod _ fun i _ => hc0 i, hwφ]
  -- the scaled set `A = c⁻¹ Bl` of positive residues
  let A : Set (Fin k → RV0 O) := {t | (fun i => c i * t i) ∈ Bl}
  have hA : isRVSet M₀ S A := isRVSet_mul_preimage hB c hcS
  have hAnz : ∀ t ∈ A, ∀ i, t i ≠ 0 := fun t ht i => right_ne_zero_of_mul (hnzB _ ht i)
  have hAlab : ∀ t ∈ A, ∀ i, lab (t i) = 1 := fun t ht i => by
    have e := hlab _ ht i
    change lab (c i * t i) = lab (c i) at e
    rw [signedLabel_mul O hO.out (hc0 i) (hAnz t ht i)] at e
    exact mul_eq_left.mp e
  have hApos : ∀ t ∈ A, ∀ i, t i ∈ positiveResidues := fun t ht i =>
    mem_positiveResidues_of_lab (hAnz t ht i) (hAlab t ht i)
  let ZB := MuGammaRVObject.ofSet Bl hB hnzB Z.imageForm (Z.isRVSet_imageForm hinj)
  let ZA := MuGammaRVObject.ofSet A hA hAnz (fun _ => lab t₀) (isRVSet_constForm hA ht₀ ht₀0)
  have hZB : ZB.IsResidue := (rvObject_isResidue_iff _ _ _ _).mpr
    ((Set.finite_singleton (fun i => lab (c i))).subset (by
      rintro _ ⟨y, rfl⟩
      exact funext fun i => hlab y.val y.property i))
  have hZA : ZA.IsResidue := (rvObject_isResidue_iff _ _ _ _).mpr
    ((Set.finite_singleton (fun _ : Fin k => (1 : SignedValueGroup O))).subset (by
      rintro _ ⟨y, rfl⟩
      exact funext fun i => hAlab y.val y.property i))
  -- `Z ≅ (Bl, imageForm) ≅ (A, vrv(t₀)) ≅ (A, 1) × [t₀]`
  have iso1 : Z.Isomorphic ZB := isomorphic_ofSet_imageForm laws sat Z hinj
  have iso2 : ZA.Isomorphic ZB := by
    refine isomorphic_of_scale laws sat hA hB hAnz hnzB (fun _ => lab t₀) ZA.form_graph
      (fun x => Z.imageForm x.val) ZB.form_graph c hc0 (isRVSet_mapGraph_mul hcS hc0)
      (fun t => Iff.rfl) (fun x => ?_)
    have e1 : Z.imageForm (fun i => c i * x.val i) = Z.form x₂ := hφ _ x.property
    have e2 : valueJacobian O (fun i => lab (x.val i)) (fun i => lab (c i * x.val i)) =
        ∏ i, lab (c i) := by
      have hcl : (fun i => lab (c i * x.val i)) = fun i => lab (c i) := funext fun i => by
        rw [signedLabel_mul O hO.out (hc0 i) (hAnz _ x.property i), hAlab _ x.property i, mul_one]
      rw [hcl, show (fun i => lab (x.val i)) = fun _ => 1 from funext (hAlab _ x.property)]
      unfold valueJacobian
      simp
    change lab t₀ = Z.imageForm (fun i => c i * x.val i) *
      valueJacobian O (fun i => lab (x.val i)) (fun i => lab (c i * x.val i))
    rw [e2, e1, hσt]
  let UA := posResObj (S := S) A hA hApos (fun _ => 1) (isRVSet_unitForm hA)
  let X := UA.1
  have iso3 : ((X.prod (MuGammaRVObject.point t₀ ht₀ ht₀0)).relabel
      (finCongr (Nat.add_zero k))).Isomorphic ZA :=
    posResObj_prod_point_isomorphic laws sat hA hApos ht₀ ht₀0
  have hP := MuGammaRVObject.point_isResidue (S := S) t₀ ht₀ ht₀0
  have hprod := MuGammaRVObject.prod_isResidue UA.2 hP
  have hcls : (muGammaRES M₀ S).cls (⟨Z, hZ⟩ : (muGammaRES M₀ S).Obj k) =
      (muGammaRES M₀ S).cls UA * (muGammaRES M₀ S).cls (ptRes (S := S) t₀ ht₀ ht₀0) := by
    rw [GradedScissors.cls_eq_of_iso (C := muGammaRES M₀ S) (U := ⟨Z, hZ⟩) (V := ⟨ZB, hZB⟩) iso1,
      ← GradedScissors.cls_eq_of_iso (C := muGammaRES M₀ S) (U := ⟨ZA, hZA⟩) (V := ⟨ZB, hZB⟩) iso2,
      ← GradedScissors.cls_eq_of_iso (C := muGammaRES M₀ S)
        (U := ⟨_, MuGammaRVObject.relabel_isResidue _ hprod⟩) (V := ⟨ZA, hZA⟩) iso3,
      cls_res_relabel_cast laws sat (Nat.add_zero k) _ hprod
        (MuGammaRVObject.relabel_isResidue _ hprod)]
    exact cls_res_prod laws sat X _ UA.2 hP
  obtain ⟨N, hN⟩ := posRcls_eq_zsmul laws sat hres neg trace cells smooth T separate witness omin
    constRank hA hApos
  rw [← GradedScissors.toRing_cls, hcls, map_mul, GradedScissors.toRing_cls,
    GradedScissors.toRing_cls]
  change posRcls A hA hApos * _ ∈ _
  rw [hN, smul_mul_assoc]
  have hmem : basicRcls k t₀ ht₀ ht₀0 ∈ basicSpan (S := S) k :=
    AddSubgroup.subset_closure ⟨t₀, ht₀, ht₀0, rfl⟩
  exact zsmul_mem hmem N

include laws sat hres neg trace cells smooth separate witness omin constRank in
/-- **The normal form**: the class of every object of `μΓRES[k]` is a `ℤ`-combination of the basic
classes `[1]^k · [t]`. Cut it by Lemma 3.16 into pieces with constant volume forms and signed
values of the labels, and these by the lexicographic tags into pieces with injective labels. -/
theorem rcls_mem_basicSpan {k : ℕ} (W : (muGammaRES M₀ S).Obj k) :
    (muGammaRES M₀ S).rcls W ∈ basicSpan k := by
  classical
  obtain ⟨X, hX⟩ := W
  obtain ⟨n, Q, hQ, hdisj, hcover, hconst⟩ := exists_formLabel_partition T separate witness X hX
  rw [← GradedScissors.toRing_cls, cls_res_partition laws sat n X hX Q hQ hdisj hcover, map_sum]
  refine sum_mem fun i _ => ?_
  let Xi := X.restrict (Q i) (hQ i) (hcover ▸ subset_iUnion Q i)
  have hXi : Xi.IsResidue := MuGammaRVObject.restrict_isResidue hX _ _ _
  let _ := rvLinearOrder O hO.out
  let lt (x y : Fin Xi.arity → RV0 O) := toLex x < toLex y
  have hlt := canonical_lex_definable (J := J) O hO.out P S (n := Xi.arity)
  obtain ⟨N, hdisjT, hcoverT⟩ := Xi.tag_partition lt (fun D hD hanti hne => sat D hD hanti hne)
  have hT (t : Fin N) : isRVSet M₀ S (Xi.tagPiece lt t.val) := Xi.tagPiece_definable lt hlt t.val
  change (muGammaRES M₀ S).toRing ((muGammaRES M₀ S).cls (⟨Xi, hXi⟩ : (muGammaRES M₀ S).Obj k)) ∈ _
  rw [cls_res_partition laws sat N Xi hXi _ hT hdisjT hcoverT, map_sum]
  refine sum_mem fun t _ => ?_
  rw [GradedScissors.toRing_cls]
  refine rcls_mem_basicSpan_piece laws sat hres neg trace cells smooth T separate witness omin
    constRank _ ?_ fun x y => ?_
  · exact Xi.tagPiece_injective lt (fun a b => lt_trans a b) (fun _ => lt_irrefl _)
      (fun a b ne => lt_or_gt_of_ne (fun he => ne (toLex.injective he))) t.val
  · have hx : x.val ∈ Q i := (hcoverT ▸ subset_iUnion _ t) x.property
    have hy : y.val ∈ Q i := (hcoverT ▸ subset_iUnion _ t) y.property
    exact hconst i ⟨x.val, _⟩ ⟨y.val, _⟩ hx hy

include laws sat hres neg trace cells smooth separate witness in
/-- **The basic class depends only on the weight class of the point**: in degree `0` on its signed
value, in positive degree only on its absolute value, since `[-1]` acts trivially there. -/
theorem basicRcls_congr {k : ℕ} {t t' : RV0 O} (ht : t ∈ S.carrier .rv) (ht0 : t ≠ 0)
    (ht' : t' ∈ S.carrier .rv) (ht'0 : t' ≠ 0)
    (h : weightClass O k (lab t) = weightClass O k (lab t')) :
    basicRcls k t ht ht0 = basicRcls k t' ht' ht'0 := by
  have hpt {s s' : RV0 O} (hs : s ∈ S.carrier .rv) (hs0 : s ≠ 0) (hs' : s' ∈ S.carrier .rv)
      (hs'0 : s' ≠ 0) (e : lab s = lab s') :
      (muGammaRES M₀ S).rcls (ptRes (S := S) s hs hs0) =
        (muGammaRES M₀ S).rcls (ptRes (S := S) s' hs' hs'0) := by
    apply GradedScissors.rcls_eq_of_iso (C := muGammaRES M₀ S)
    refine MuGammaRVObject.isomorphic_of_reindex laws sat _ _ (Equiv.refl _) (fun _ => Iff.rfl) 1
      (fun x => funext fun i => i.elim0) (fun x => ?_)
    change lab s = lab s' * signElement O (Equiv.Perm.sign 1)
    rw [e, Equiv.Perm.sign_one, map_one, mul_one]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [weightClass_zero, weightClass_zero] at h
    unfold basicRcls
    rw [hpt ht ht0 ht' ht'0 h]
  have h2 : (lab t).2 = (lab t').2 := by
    have := congrArg Prod.snd h
    simpa [weightClass, hk.ne'] using this
  by_cases hs : (lab t).1 = (lab t').1
  · unfold basicRcls
    rw [hpt ht ht0 ht' ht'0 (Prod.ext hs h2)]
  have hflip : lab t' = lab t * signElement O (-1) := by
    have hsign : ∀ a b : SignTypeˣ, a ≠ b → b = a * -1 := by decide
    refine Prod.ext ?_ ?_
    · change (lab t').1 = (lab t).1 * (if (-1 : ℤˣ) = 1 then 1 else -1)
      have hif : (if (-1 : ℤˣ) = 1 then (1 : SignTypeˣ) else -1) = -1 := by decide
      rw [hif]
      exact hsign _ _ hs
    · change (lab t').2 = (lab t).2 * 1
      rw [mul_one, h2]
  have hP := MuGammaRVObject.point_isResidue (S := S) t ht ht0
  have hY := MuGammaRVObject.prod_isResidue (oneRes (S := S)).2 hP
  have e1 : (muGammaRES M₀ S).cls (ptRes (S := S) t' ht' ht'0) =
      (muGammaRES M₀ S).cls (⟨(MuGammaRVObject.point t ht ht0).negForm neg, hP⟩ :
        (muGammaRES M₀ S).Obj 0) := by
    apply GradedScissors.cls_eq_of_iso (C := muGammaRES M₀ S)
    refine MuGammaRVObject.isomorphic_of_reindex laws sat _ _ (Equiv.refl _) (fun _ => Iff.rfl) 1
      (fun x => funext fun i => i.elim0) (fun x => ?_)
    change lab t' = lab t * signElement O (-1) * signElement O (Equiv.Perm.sign 1)
    rw [hflip, Equiv.Perm.sign_one, map_one, mul_one]
  have key : (muGammaRES M₀ S).cls (oneRes (S := S)) *
      (muGammaRES M₀ S).cls (ptRes (S := S) t' ht' ht'0) =
      (muGammaRES M₀ S).cls (oneRes (S := S)) * (muGammaRES M₀ S).cls (ptRes (S := S) t ht ht0) := by
    have hprod : (muGammaRES M₀ S).cls (oneRes (S := S)) *
        (muGammaRES M₀ S).cls (⟨MuGammaRVObject.point t ht ht0, hP⟩ : (muGammaRES M₀ S).Obj 0) =
        (muGammaRES M₀ S).cls (⟨(oneRes (S := S)).1.prod (MuGammaRVObject.point t ht ht0), hY⟩ :
          (muGammaRES M₀ S).Obj (1 + 0)) :=
      (cls_res_prod laws sat (oneRes (S := S)).1 _ (oneRes (S := S)).2 hP).symm
    rw [e1, ← cls_res_mul_minusOne laws sat neg _ hP, ← mul_assoc, hprod,
      cls_res_mul_minusOne laws sat neg _ hY,
      cls_res_negForm_pos laws sat neg hres trace cells smooth T separate witness Nat.one_pos _ hY,
      ← hprod]
  have key' : (muGammaRES M₀ S).rcls (oneRes (S := S)) *
      (muGammaRES M₀ S).rcls (ptRes (S := S) t' ht' ht'0) =
      (muGammaRES M₀ S).rcls (oneRes (S := S)) * (muGammaRES M₀ S).rcls (ptRes (S := S) t ht ht0) := by
    rw [← GradedScissors.toRing_cls, ← GradedScissors.toRing_cls, ← GradedScissors.toRing_cls,
      ← map_mul, ← map_mul, key]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  unfold basicRcls
  rw [pow_succ, mul_assoc, mul_assoc, key']

end Objects

/-! ### `φ` on `K μΓRES[*]` -/

section Phi

variable {F : Type*} [Field F] [LinearOrder F] [Module F (Additive O.ValueGroupˣ)]
  {JG : Language} [JG.Structure O.ValueGroupˣ] {Gm : Submodule F (Additive O.ValueGroupˣ)}

attribute [local instance] lambdaRingAdditiveStructure

variable (χ : EulerCharacteristic (Additive O.ValueGroupˣ) JG)
  (hV : OrderedValueData JG Gm.toAddSubgroup)

variable {J : Language} [J.Structure K] [J.Structure (Residue O)] {E : Type*}
  {P : E → RV0 O → RV0 O} {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}
  (T : RVValueSection O)
  (separate : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)),
    isRVSet (canonicalStructure (L := J) O hO.out P) S D →
    SeparatedSets (fun _ => True) (fun _ => True)
      {w : (I → O.ValueGroupˣ) × (I → Residue O) | (fun i => T.join (w.1 i) (w.2 i)) ∈ D})
  (witness : ∀ {n} (D : Set (Fin n → RV0 O)),
    isRVSet (canonicalStructure (L := J) O hO.out P) S D → D.Nonempty →
    ∃ x ∈ D, ∀ i, x i ∈ S.carrier .rv)
  (ordinary :
    ResidueSemiring (canonicalStructure (L := J) O hO.out P) S (signedLabel O hO.out) →+* ℤ)
  (base : ∀ t : S.carrier .rv, Additive.ofMul (RVValueSection.valueCoordinate t.val) ∈ Gm)

local notation "M₀" => canonicalStructure (L := J) O hO.out P

local notation "lab" => signedLabel O hO.out

/-- **Notation 3.22 on `K μΓRES[*]`**: `φ`, extended to the Grothendieck ring. -/
@[expose]
def phiRing : (muGammaRES M₀ S).Ring →+* lambdaTarget χ hV :=
  (muGammaRES M₀ S).ringLift (phiHom χ hV T separate witness ordinary base)

omit [LinearOrder F] in
theorem phiRing_rcls {k : ℕ} (U : (muGammaRES M₀ S).Obj k) :
    phiRing χ hV T separate witness ordinary base ((muGammaRES M₀ S).rcls U) =
      phiVal χ hV T separate witness ordinary U := by
  rw [phiRing, GradedScissors.ringLift_rcls, phiHom_cls]

/-- The weighted sum over a point of degree `0` is the value at its weight. -/
theorem weightSum_singleton {M : Type*} [AddCommGroup M] {U : (muGammaRES M₀ S).Obj 0}
    {x : Fin U.1.arity → RV0 O} (hxm : x ∈ U.1.carrier) (hx : ∀ y ∈ U.1.carrier, y = x)
    (f : SignedValueGroup O → M) :
    weightSum T separate witness ordinary U f = f (U.1.weightAt ⟨x, hxm⟩) := by
  have hw (y : U.1.carrier) : U.1.weightAt y = U.1.weightAt ⟨x, hxm⟩ := by
    rw [show y = ⟨x, hxm⟩ from Subtype.ext (hx y.val y.property)]
  rw [weightSum_eq T separate witness ordinary U f {U.1.weightAt ⟨x, hxm⟩}
      fun y => Finset.mem_singleton.mpr (hw y), Finset.sum_singleton]
  have hset : (U.1.weightPart T separate witness U.2 (U.1.weightAt ⟨x, hxm⟩)).toRVObject.carrier =
      {x} := by
    change U.1.weightSet _ = {x}
    ext u
    refine ⟨fun ⟨h, _⟩ => hx u h, fun h => ?_⟩
    subst h
    exact ⟨hxm, rfl⟩
  unfold weightEulerObj
  rw [residue_class_one (U.1.weightPart T separate witness U.2 (U.1.weightAt ⟨x, hxm⟩)).toRVObject
    (U.1.weightPart_isResidue T separate witness U.2 (U.1.weightAt ⟨x, hxm⟩)) ⟨x, hset⟩, map_one,
    one_smul]

variable {JS : Language} [JS.Structure (SignedValueGroup O)] {A : Set (SignedValueGroup O)}
  (defSharp : ∀ {k} {D : Set (Fin k → SignedValueGroup O)}, A.Definable JS D →
    isRVSet (canonicalStructure (L := J) O hO.out P) S
      (sharp (canonicalStructure (L := J) O hO.out P) (signedLabel O hO.out) D))
  (hmul : A.Definable JS {v : Fin 3 → SignedValueGroup O | v 2 = v 0 * v 1})
  (laws : OrdinaryRVProjectionLaws (canonicalStructure (L := J) O hO.out P))
  (sat : RVCountableSaturation S) (hres : ResidueFieldQE O J)

omit [LinearOrder F] in
/-- `φ([K^+]) = -X`: the Euler characteristic of the unit line is `-1`. -/
theorem phiRing_Tres (unitLine : ordinary (unitLineClass defSharp (ones_definable hmul 1)) = -1) :
    (phiRing χ hV T separate witness ordinary base
      ((muGammaRES M₀ S).rcls (Tres (S := S)))).val = (0, Polynomial.monomial 1 (-1)) := by
  rw [phiRing_rcls]
  have hw (y : (Tres (S := S)).1.carrier) : (Tres (S := S)).1.weightAt y = 1 := by
    let v : Fin 1 → RV0 O := y.val
    have hy : v ∈ Tset O := y.property
    have h1 : lab (v 0) = 1 := signedLabel_of_unit hy.1 hy.2
    change weightClass O 1 (1 * ∏ i : Fin 1, lab (v i)) = 1
    rw [Fin.prod_univ_one, h1, mul_one]
    rfl
  have hE : weightEulerObj T separate witness ordinary 1 (Tres (S := S)) = -1 := by
    unfold weightEulerObj
    rw [← unitLine, ← residueClass_box_one defSharp (ones_definable hmul 1) (fun _ => 1)
      (fun _ => one_mem_base) (fun _ => rv_one_ne_zero)]
    congr 1
    apply residue_class_iso
    have hset : (Tres (S := S)).1.weightSet 1 = rvBox O (fun _ : Fin 1 => (1 : RV0 O)) := by
      ext x
      rw [mem_rvBox_iff (fun _ => rv_one_ne_zero)]
      constructor
      · rintro ⟨hx, -⟩ i
        rw [Fin.fin_one_eq_zero i, signedLabel_one]
        exact ⟨Tset_ne_zero x hx 0, signedLabel_of_unit hx.1 hx.2⟩
      · intro hx
        have h0 := hx 0
        rw [signedLabel_one] at h0
        have hmem : x ∈ Tset O := mem_Tset_iff.mpr (mem_positiveResidues_of_lab h0.1 h0.2)
        exact ⟨hmem, hw ⟨x, hmem⟩⟩
    change RVDefinablyEquivalent M₀ S.carrier ((Tres (S := S)).1.weightSet 1)
      (rvBox O (fun _ : Fin 1 => (1 : RV0 O)))
    rw [hset]
    exact ⟨Equiv.refl _, definable_identity_label _ S (isRVSet_rvBox _ fun _ => one_mem_base)⟩
  change (phiDeg0 T separate witness ordinary (Tres (S := S)),
    Polynomial.monomial 1 (phiFn χ hV T separate witness ordinary (Tres (S := S)))) = _
  unfold phiDeg0 phiFn
  simp only [one_ne_zero, ↓reduceIte]
  rw [weightSum_eq T separate witness ordinary _ _ {1}
      fun y => Finset.mem_singleton.mpr (hw y), Finset.sum_singleton, hE, absPoint_one]
  simp

include laws sat hres in
omit [LinearOrder F] in
/-- `φ([1]) = X`, from `[K^+] + [1] = 0`. -/
theorem phiRing_oneRes (unitLine : ordinary (unitLineClass defSharp (ones_definable hmul 1)) = -1) :
    (phiRing χ hV T separate witness ordinary base
      ((muGammaRES M₀ S).rcls (oneRes (S := S)))).val = (0, Polynomial.monomial 1 1) := by
  have h := congrArg (fun z => (phiRing χ hV T separate witness ordinary base z).val)
    (rcls_Tres_add_oneRes (S := S) laws sat hres)
  simp only [map_add, map_zero, Subring.coe_add, ZeroMemClass.coe_zero] at h
  rw [phiRing_Tres χ hV T separate witness ordinary base defSharp hmul unitLine] at h
  rw [eq_neg_of_add_eq_zero_right h]
  simp

omit [LinearOrder F] in
theorem phiRing_ptRes (t : RV0 O) (ht : t ∈ S.carrier .rv) (ht0 : t ≠ 0) :
    (phiRing χ hV T separate witness ordinary base
      ((muGammaRES M₀ S).rcls (ptRes (S := S) t ht ht0))).val =
      (pointVal Gm (lab t), Polynomial.monomial 0 (absPoint χ hV (lab t))) := by
  rw [phiRing_rcls]
  have hxm : (Fin.elim0 : Fin 0 → RV0 O) ∈ (ptRes (S := S) t ht ht0).1.carrier := mem_univ _
  have hx : ∀ y ∈ (ptRes (S := S) t ht ht0).1.carrier, y = Fin.elim0 := fun y _ =>
    funext fun i => i.elim0
  have hw : (ptRes (S := S) t ht ht0).1.weightAt ⟨_, hxm⟩ = lab t := by
    change weightClass O 0 (lab t * ∏ i : Fin 0, _) = lab t
    rw [Finset.univ_eq_empty, Finset.prod_empty, mul_one, weightClass_zero]
  change (phiDeg0 T separate witness ordinary (ptRes (S := S) t ht ht0),
    Polynomial.monomial 0 (phiFn χ hV T separate witness ordinary (ptRes (S := S) t ht ht0))) = _
  unfold phiDeg0 phiFn
  rw [weightSum_singleton T separate witness ordinary hxm hx, weightSum_singleton T separate
    witness ordinary hxm hx, hw]
  simp

include laws sat hres in
omit [LinearOrder F] in
/-- `φ([1]^k [t]) = (0^k p_{vrv t}, p_{|vrv t|} X^k)`. -/
theorem phiRing_basic (unitLine : ordinary (unitLineClass defSharp (ones_definable hmul 1)) = -1)
    (k : ℕ) (t : RV0 O) (ht : t ∈ S.carrier .rv) (ht0 : t ≠ 0) :
    (phiRing χ hV T separate witness ordinary base (basicRcls k t ht ht0)).val =
      ((0 : MonoidAlgebra ℤ (baseSignedGroup F Gm)) ^ k * pointVal Gm (lab t),
        Polynomial.monomial k (absPoint χ hV (lab t))) := by
  unfold basicRcls
  rw [map_mul, map_pow, Subring.coe_mul, Subring.coe_pow,
    phiRing_oneRes χ hV T separate witness ordinary base defSharp hmul laws sat hres unitLine,
    phiRing_ptRes,
    Prod.pow_mk, Prod.mk_mul_mk, Polynomial.monomial_pow, Polynomial.monomial_mul_monomial]
  simp

variable {χ hV} in
/-- The coefficient of the classes of key `κ = (k, w)` in `ℤΓ ⊕ X fn(|Γ|, ℤ)[X]`: in degree `0`
the coefficient of `p_w`, in positive degree the value at `|w|` of the coefficient of `X^k` (for
`w` of sign `+`). -/
@[expose]
def evKey (κ : ℕ × SignedValueGroup O) : lambdaTarget χ hV →+ ℤ where
  toFun x := by
    classical
    exact if κ.1 = 0 then (if h : Additive.ofMul κ.2.2 ∈ Gm then x.val.1.coeff ⟨κ.2, h⟩ else 0)
      else if κ.2.1 = 1 then (x.val.2.coeff κ.1).toFun (Additive.ofMul κ.2.2) else 0
  map_zero' := by
    simp only [ZeroMemClass.coe_zero, Prod.fst_zero, Prod.snd_zero, Polynomial.coeff_zero,
      EulerFn.zero_toFun]
    split_ifs <;> rfl
  map_add' x y := by
    simp only [Subring.coe_add, Prod.fst_add, Prod.snd_add, MonoidAlgebra.coeff_add,
      Finsupp.add_apply, Polynomial.coeff_add, EulerFn.add_toFun]
    split_ifs <;> simp

include T separate witness base in
omit [LinearOrder F] in
theorem lab_mem_base (t : RV0 O) (ht : t ∈ S.carrier .rv) (ht0 : t ≠ 0) :
    Additive.ofMul (lab t).2 ∈ Gm := by
  have h := MuGammaRVObject.weight_mem_base T separate witness (G := Gm.toAddSubgroup) base
    (MuGammaRVObject.point t ht ht0) (MuGammaRVObject.point_isResidue t ht ht0)
    ⟨Fin.elim0, mem_univ _⟩
  have hw : (MuGammaRVObject.point (S := S) t ht ht0).weightAt ⟨Fin.elim0, mem_univ _⟩ = lab t := by
    change weightClass O 0 (lab t * ∏ i : Fin 0, _) = lab t
    rw [Finset.univ_eq_empty, Finset.prod_empty, mul_one, weightClass_zero]
  rw [hw] at h
  exact h

include laws sat hres in
omit [LinearOrder F] in
theorem evKey_phiRing_basic
    (unitLine : ordinary (unitLineClass defSharp (ones_definable hmul 1)) = -1)
    (κ : ℕ × SignedValueGroup O) (k : ℕ) (t : RV0 O) (ht : t ∈ S.carrier .rv) (ht0 : t ≠ 0) :
    evKey κ (phiRing χ hV T separate witness ordinary base (basicRcls k t ht ht0)) =
      if (k, weightClass O k (lab t)) = κ then 1 else 0 := by
  classical
  have hb := lab_mem_base T separate witness base t ht ht0
  obtain ⟨κ1, κ2⟩ := κ
  change (if κ1 = 0 then (if h : Additive.ofMul κ2.2 ∈ Gm then
      (phiRing χ hV T separate witness ordinary base (basicRcls k t ht ht0)).val.1.coeff ⟨κ2, h⟩
      else 0) else if κ2.1 = 1 then
      ((phiRing χ hV T separate witness ordinary base (basicRcls k t ht ht0)).val.2.coeff κ1).toFun
        (Additive.ofMul κ2.2) else 0) = _
  rw [phiRing_basic χ hV T separate witness ordinary base defSharp hmul laws sat hres unitLine]
  simp only [Prod.mk.injEq]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [pow_zero, one_mul, weightClass_zero]
    by_cases hκ1 : κ1 = 0
    · subst hκ1
      simp only [↓reduceIte, pointVal_of_mem hb, MonoidAlgebra.coeff_single, Finsupp.single_apply,
        Subtype.mk.injEq]
      split_ifs <;> simp_all
    · simp [hκ1, Polynomial.coeff_C, Ne.symm hκ1]
  · have hk0 : k ≠ 0 := hk.ne'
    simp only [zero_pow hk0, zero_mul, weightClass, hk0, ↓reduceIte]
    by_cases hκ1 : κ1 = 0
    · subst hκ1
      simp [hk0]
    · simp only [hκ1, ↓reduceIte, Polynomial.coeff_monomial, absPoint_of_mem χ hV hb]
      by_cases hkk : k = κ1
      · subst hkk
        by_cases hs : κ2.1 = 1
        · simp only [hs, ↓reduceIte, true_and, EulerFn.pt_toFun]
          rcases κ2 with ⟨a, b⟩
          simp only at hs
          subst hs
          simp only [Prod.mk.injEq, true_and]
          split_ifs <;> simp_all [eq_comm]
        · simp only [hs, ↓reduceIte, true_and]
          rw [ite_eq_right_iff.mpr]
          rintro rfl
          exact absurd rfl hs
      · simp [hkk]

variable (neg : rv O (-1) ∈ S.carrier .rv)
  (trace : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)),
    isRVSet (canonicalStructure (L := J) O hO.out P) S D →
      (residueRV O ⁻¹' S.carrier .rv).Definable J (residueTrace O D))
  (cells : HasCellDecomposition J (residueRV O ⁻¹' S.carrier .rv))
  (smooth : HasOMinimalGenericSmoothness J (Residue O))
  (omin : IsOMinimal (K := Residue O) J)
  (constRank : HasConstantRankFibers J (Residue O))

/-- The basic class with key `κ`, or `0` if there is none. -/
@[expose]
def keyRcls (κ : ℕ × SignedValueGroup O) : (muGammaRES M₀ S).Ring := by
  classical
  exact if h : ∃ t : RV0 O, ∃ ht : t ∈ S.carrier .rv, ∃ ht0 : t ≠ 0,
      (κ.1, weightClass O κ.1 (lab t)) = κ then
    basicRcls κ.1 h.choose h.choose_spec.choose h.choose_spec.choose_spec.choose else 0

include laws sat hres neg trace cells smooth separate witness in
omit [LinearOrder F] in
theorem keyRcls_key (k : ℕ) (t : RV0 O) (ht : t ∈ S.carrier .rv) (ht0 : t ≠ 0) :
    keyRcls (S := S) (k, weightClass O k (lab t)) = basicRcls k t ht ht0 := by
  classical
  have h : ∃ t' : RV0 O, ∃ ht' : t' ∈ S.carrier .rv, ∃ ht'0 : t' ≠ 0,
      ((k, weightClass O k (lab t)).1, weightClass O (k, weightClass O k (lab t)).1 (lab t')) =
        (k, weightClass O k (lab t)) := ⟨t, ht, ht0, rfl⟩
  unfold keyRcls
  rw [dite_eq_left h]
  exact basicRcls_congr laws sat hres neg trace cells smooth T separate witness _ _ _ _
    (congrArg Prod.snd h.choose_spec.choose_spec.choose_spec)

include laws sat hres neg trace cells smooth separate witness omin constRank in
omit [LinearOrder F] in
/-- **`φ` is injective on `K μΓRES[*]`**: by the normal form every class is a combination of basic
classes, which `φ` sends to `p_t` (degree `0`) and `p_{|t|} X^k` (degree `k > 0`), and a basic class
depends only on that image. -/
theorem phiRing_injective
    (unitLine : ordinary (unitLineClass defSharp (ones_definable hmul 1)) = -1) :
    Function.Injective (phiRing χ hV T separate witness ordinary base) := by
  classical
  set φ := phiRing χ hV T separate witness ordinary base
  let Basic : Set (muGammaRES M₀ S).Ring := {x | ∃ (k : ℕ) (t : RV0 O) (ht : t ∈ S.carrier .rv)
    (ht0 : t ≠ 0), x = basicRcls k t ht ht0}
  have hall (y : (muGammaRES M₀ S).Ring) : y ∈ AddSubgroup.closure Basic := by
    have hy : y ∈ AddSubgroup.closure (Set.range fun g : (muGammaRES M₀ S).Generator =>
        (muGammaRES M₀ S).rcls g.2) := by
      rw [(muGammaRESProducts laws sat).closure_rcls]
      exact AddSubgroup.mem_top y
    refine (AddSubgroup.closure_le _).mpr ?_ hy
    rintro _ ⟨⟨k, U⟩, rfl⟩
    have hsub : {x | ∃ (t : RV0 O) (ht : t ∈ S.carrier .rv) (ht0 : t ≠ 0),
        x = basicRcls k t ht ht0} ⊆ Basic := fun x ⟨t, ht, ht0, hx⟩ => ⟨k, t, ht, ht0, hx⟩
    exact (AddSubgroup.closure_mono hsub)
      (rcls_mem_basicSpan laws sat hres neg trace cells smooth T separate witness omin constRank U)
  have hrep (y : (muGammaRES M₀ S).Ring) : ∃ s : Finset (ℕ × SignedValueGroup O),
      (∀ κ ∉ s, evKey κ (φ y) = 0) ∧ y = ∑ κ ∈ s, evKey κ (φ y) • keyRcls (S := S) κ := by
    refine AddSubgroup.closure_induction (p := fun y _ => ∃ s : Finset (ℕ × SignedValueGroup O),
      (∀ κ ∉ s, evKey κ (φ y) = 0) ∧ y = ∑ κ ∈ s, evKey κ (φ y) • keyRcls (S := S) κ)
      ?_ ?_ ?_ ?_ (hall y)
    · rintro _ ⟨k, t, ht, ht0, rfl⟩
      refine ⟨{(k, weightClass O k (lab t))}, fun κ hκ => ?_, ?_⟩
      · rw [evKey_phiRing_basic χ hV T separate witness ordinary base defSharp hmul laws sat hres
          unitLine]
        simp only [Finset.mem_singleton] at hκ
        simp [Ne.symm hκ]
      · rw [Finset.sum_singleton, evKey_phiRing_basic χ hV T separate witness ordinary base defSharp
          hmul laws sat hres unitLine]
        simp only [↓reduceIte, one_zsmul]
        exact (keyRcls_key T separate witness laws sat hres neg trace cells smooth k t ht ht0).symm
    · exact ⟨∅, fun κ _ => by simp, by simp⟩
    · rintro x y - - ⟨s, hs, hx⟩ ⟨s', hs', hy⟩
      refine ⟨s ∪ s', fun κ hκ => ?_, ?_⟩
      · rw [map_add, map_add, hs κ fun h => hκ (Finset.mem_union_left _ h),
          hs' κ fun h => hκ (Finset.mem_union_right _ h), add_zero]
      · have e1 : x = ∑ κ ∈ s ∪ s', evKey κ (φ x) • keyRcls (S := S) κ := by
          refine hx.trans (Finset.sum_subset Finset.subset_union_left fun κ _ hκ => ?_)
          rw [hs κ hκ, zero_zsmul]
        have e2 : y = ∑ κ ∈ s ∪ s', evKey κ (φ y) • keyRcls (S := S) κ := by
          refine hy.trans (Finset.sum_subset Finset.subset_union_right fun κ _ hκ => ?_)
          rw [hs' κ hκ, zero_zsmul]
        conv_lhs => rw [e1, e2]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun κ _ => ?_
        rw [map_add, map_add, add_zsmul]
    · rintro x - ⟨s, hs, hx⟩
      refine ⟨s, fun κ hκ => by rw [map_neg, map_neg, hs κ hκ, neg_zero], ?_⟩
      conv_lhs => rw [hx]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun κ _ => ?_
      rw [map_neg, map_neg, neg_zsmul]
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨s, -, hs⟩ := hrep y
  rw [hs]
  simp [hy]

variable {χ hV} in
/-- **`ℤΓ ⊕ X ℤ|Γ|[X]`** inside `ℤΓ ⊕ X fn(|Γ|, ℤ)[X]`: the elements all of whose coefficients are
in `ℤ|Γ|`, the subring of `fn(|Γ|, ℤ)` generated by the points. -/
@[expose]
def phiTarget : Subring (lambdaTarget χ hV) where
  carrier := {x | ∀ k, x.val.2.coeff k ∈ EulerFn.ptRing χ hV}
  mul_mem' {a b} ha hb k := by
    change (a.val.2 * b.val.2).coeff k ∈ _
    rw [Polynomial.coeff_mul]
    exact sum_mem fun q _ => mul_mem (ha q.1) (hb q.2)
  one_mem' k := by
    change (1 : Polynomial (EulerFn χ hV)).coeff k ∈ _
    rw [Polynomial.coeff_one]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  add_mem' {a b} ha hb k := by
    change (a.val.2 + b.val.2).coeff k ∈ _
    rw [Polynomial.coeff_add]
    exact add_mem (ha k) (hb k)
  zero_mem' k := by
    change (0 : Polynomial (EulerFn χ hV)).coeff k ∈ _
    rw [Polynomial.coeff_zero]
    exact zero_mem _
  neg_mem' {a} ha k := by
    change (-a.val.2).coeff k ∈ _
    rw [Polynomial.coeff_neg]
    exact neg_mem (ha k)

omit [LinearOrder K] [IsStrictOrderedRing K] hO [LinearOrder F] in
theorem absPoint_mem_ptRing (w : SignedValueGroup O) : absPoint χ hV w ∈ EulerFn.ptRing χ hV := by
  unfold absPoint
  split_ifs with h
  · exact Subring.subset_closure ⟨⟨_, h⟩, rfl⟩
  · exact zero_mem _

include laws sat in
omit [LinearOrder F] in
/-- `φ` takes values in `ℤΓ ⊕ X ℤ|Γ|[X]`. -/
theorem phiRing_mem (y : (muGammaRES M₀ S).Ring) :
    phiRing χ hV T separate witness ordinary base y ∈ phiTarget := by
  have hy : y ∈ AddSubgroup.closure (Set.range fun g : (muGammaRES M₀ S).Generator =>
      (muGammaRES M₀ S).rcls g.2) := by
    rw [(muGammaRESProducts laws sat).closure_rcls]
    exact AddSubgroup.mem_top y
  refine AddSubgroup.closure_induction (p := fun y _ =>
    phiRing χ hV T separate witness ordinary base y ∈ phiTarget) ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨⟨k, U⟩, rfl⟩ i
    rw [phiRing_rcls]
    change (Polynomial.monomial k (phiFn χ hV T separate witness ordinary U)).coeff i ∈ _
    rw [Polynomial.coeff_monomial]
    split_ifs
    · exact sum_mem fun t _ => zsmul_mem (absPoint_mem_ptRing χ hV t) _
    · exact zero_mem _
  · rw [map_zero]
    exact zero_mem _
  · intro a b _ _ ha hb
    rw [map_add]
    exact add_mem ha hb
  · intro a _ ha
    rw [map_neg]
    exact neg_mem ha

omit [LinearOrder K] [IsStrictOrderedRing K] hO [LinearOrder F] in
/-- `ℤ|Γ|` is spanned additively by the points. -/
theorem ptRing_le_closure :
    (EulerFn.ptRing χ hV : Set (EulerFn χ hV)) ⊆
      AddSubgroup.closure (Set.range fun γ : Gm => (EulerFn.pt γ.1 γ.2 : EulerFn χ hV)) := by
  let M : Submonoid (EulerFn χ hV) :=
    { carrier := Set.range fun γ : Gm => (EulerFn.pt γ.1 γ.2 : EulerFn χ hV)
      mul_mem' := by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        exact ⟨a + b, (EulerFn.pt_mul_pt a.2 b.2).symm⟩
      one_mem' := ⟨0, EulerFn.pt_zero⟩ }
  intro x hx
  exact AddSubgroup.closure_mono (SetLike.coe_subset_coe.mpr
    (Submonoid.closure_le.mpr subset_rfl : Submonoid.closure _ ≤ M)) (Subring.mem_closure_iff.mp hx)

omit [LinearOrder F] in
/-- **Every signed value over the base is the signed value of a point of the base**, from the
positive representatives of the values of the base and `rv(-1)`. -/
theorem exists_point_lab [Module F (Additive (PositiveRV O))]
    {v : Additive (PositiveRV O) →ₗ[F] Additive O.ValueGroupˣ}
    (hv : ∀ x, v x = Additive.ofMul (positiveValueMap O x.toMul))
    {s : Additive O.ValueGroupˣ →ₗ[F] Additive (PositiveRV O)} (hs : v.comp s = LinearMap.id)
    (reps : ∀ γ : Gm, positiveRVToRV0 O (s γ.val).toMul ∈ S.carrier .rv)
    (neg : rv O (-1) ∈ S.carrier .rv) (γ : SignedValueGroup O) (hγ : Additive.ofMul γ.2 ∈ Gm) :
    ∃ t : RV0 O, ∃ _ : t ∈ S.carrier .rv, ∃ _ : t ≠ 0, lab t = γ := by
  let g : Gm := ⟨Additive.ofMul γ.2, hγ⟩
  let u := positiveRVToRV0 O (s g.val).toMul
  have hu0 : u ≠ 0 := (positiveRVToRV0_pos O _).ne_zero
  have hlu : lab u = (1, γ.2) := by
    rw [signedLabel_code]
    have h := hv (s g.val)
    rw [show v (s g.val) = g.val from LinearMap.congr_fun hs g.val] at h
    change (1, (Additive.ofMul (positiveValueMap O (s g.val).toMul)).toMul) = _
    rw [← h]
    rfl
  have hsign : ∀ a : SignTypeˣ, a = 1 ∨ a = -1 := by decide
  rcases hsign γ.1 with h1 | h1
  · exact ⟨u, reps g, hu0, by rw [hlu, ← h1]⟩
  · refine ⟨rv O (((-1 : ℤˣ) : ℤ) : K) * u, mul_mem_base (signRep_mem neg (-1)) (reps g),
      mul_ne_zero (signRep_ne_zero (-1)) hu0, ?_⟩
    rw [signedLabel_mul O hO.out (signRep_ne_zero (-1)) hu0, signedLabel_signRep, hlu]
    refine Prod.ext ?_ ?_
    · change (if (-1 : ℤˣ) = 1 then 1 else -1) * 1 = γ.1
      rw [h1]
      decide
    · change 1 * γ.2 = γ.2
      rw [one_mul]

include laws sat hres neg in
omit [LinearOrder F] in
/-- **`φ` maps onto `ℤΓ ⊕ X ℤ|Γ|[X]`**: `φ([t]) = p_{vrv t}` and `φ([1]^k [t]) = p_{|vrv t|} X^k`,
and every signed value over the base is that of a point of the base. -/
theorem phiRing_surjective [Module F (Additive (PositiveRV O))]
    {v : Additive (PositiveRV O) →ₗ[F] Additive O.ValueGroupˣ}
    (hv : ∀ x, v x = Additive.ofMul (positiveValueMap O x.toMul))
    {s : Additive O.ValueGroupˣ →ₗ[F] Additive (PositiveRV O)} (hs : v.comp s = LinearMap.id)
    (reps : ∀ γ : Gm, positiveRVToRV0 O (s γ.val).toMul ∈ S.carrier .rv)
    (unitLine : ordinary (unitLineClass defSharp (ones_definable hmul 1)) = -1)
    {x : lambdaTarget χ hV} (hx : x ∈ phiTarget) :
    x ∈ (phiRing χ hV T separate witness ordinary base).range := by
  classical
  set φ := phiRing χ hV T separate witness ordinary base
  have hpt (γ : SignedValueGroup O) (hγ : Additive.ofMul γ.2 ∈ Gm) :
      ∃ (t : RV0 O) (ht : t ∈ S.carrier .rv) (ht0 : t ≠ 0), lab t = γ :=
    exists_point_lab hv hs reps neg γ hγ
  -- the positive degrees
  have hhom (k : ℕ) (hk : k ≠ 0) (f : EulerFn χ hV) (hf : f ∈ EulerFn.ptRing χ hV) :
      homogElt k hk f ∈ φ.range := by
    refine AddSubgroup.closure_induction (p := fun f _ => homogElt k hk f ∈ φ.range) ?_ ?_ ?_ ?_
      (ptRing_le_closure χ hV hf)
    · rintro _ ⟨g, rfl⟩
      obtain ⟨t, ht, ht0, hlab⟩ := hpt (1, g.val.toMul) g.property
      refine ⟨basicRcls k t ht ht0, Subtype.ext ?_⟩
      rw [phiRing_basic χ hV T separate witness ordinary base defSharp hmul laws sat hres unitLine,
        hlab, absPoint_of_mem χ hV (show Additive.ofMul ((1, g.val.toMul) :
          SignedValueGroup O).2 ∈ Gm from g.property), zero_pow hk, zero_mul]
      rfl
    · rw [homogElt_zero]
      exact zero_mem _
    · intro a b _ _ ha hb
      rw [homogElt_add]
      exact add_mem ha hb
    · intro a _ ha
      rw [homogElt_neg]
      exact neg_mem ha
  -- degree `0`
  have hmem0 (a : MonoidAlgebra ℤ (baseSignedGroup F Gm)) :
      iotaHom χ hV a = (Polynomial.C (iotaHom χ hV a)).coeff 0 := by
    rw [Polynomial.coeff_C_zero]
  have hdeg0 (a : MonoidAlgebra ℤ (baseSignedGroup F Gm)) :
      (⟨(a, Polynomial.C (iotaHom χ hV a)), hmem0 a⟩ : lambdaTarget χ hV) ∈ φ.range := by
    induction a using MonoidAlgebra.induction_linear with
    | zero =>
      convert zero_mem φ.range using 1
      apply Subtype.ext
      simp
    | add a b ha hb =>
      convert add_mem ha hb using 1
      apply Subtype.ext
      simp
    | single γ n =>
      obtain ⟨t, ht, ht0, hlab⟩ := hpt γ.val γ.property
      have h1 : (⟨(MonoidAlgebra.single γ 1, Polynomial.C (iotaHom χ hV (MonoidAlgebra.single γ 1))),
          hmem0 _⟩ : lambdaTarget χ hV) ∈ φ.range := by
        refine ⟨(muGammaRES M₀ S).rcls (ptRes (S := S) t ht ht0), Subtype.ext ?_⟩
        change (φ ((muGammaRES M₀ S).rcls (ptRes (S := S) t ht ht0))).val =
          (MonoidAlgebra.single γ 1, Polynomial.C (iotaHom χ hV (MonoidAlgebra.single γ 1)))
        rw [phiRing_ptRes, hlab, pointVal_of_mem γ.property, absPoint_of_mem χ hV γ.property,
          iotaHom_single, Polynomial.monomial_zero_left]
      convert zsmul_mem h1 n using 1
      apply Subtype.ext
      refine Prod.ext ?_ ?_
      · change MonoidAlgebra.single γ n = n • MonoidAlgebra.single γ 1
        rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      · change Polynomial.C (iotaHom χ hV (MonoidAlgebra.single γ n)) =
          n • Polynomial.C (iotaHom χ hV (MonoidAlgebra.single γ 1))
        rw [← map_zsmul, ← map_zsmul, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  -- the decomposition
  obtain ⟨⟨a, Q⟩, hQ⟩ := x
  have hQ0 : iotaHom χ hV a = Q.coeff 0 := hQ
  have hcoef : ∀ k, Q.coeff k ∈ EulerFn.ptRing χ hV := hx
  set N := Q.natDegree
  have hsplit : (⟨(a, Q), hQ⟩ : lambdaTarget χ hV) =
      ⟨(a, Polynomial.C (iotaHom χ hV a)), hmem0 a⟩ +
        ∑ i ∈ Finset.range N, homogElt (i + 1) (Nat.succ_ne_zero i) (Q.coeff (i + 1)) := by
    apply Subtype.ext
    simp only [Subring.coe_add, AddSubmonoidClass.coe_finsetSum, homogElt]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, Prod.fst_sum]
      simp
    · simp only [Prod.snd_add, Prod.snd_sum]
      conv_lhs => rw [Q.as_sum_range' (N + 1) (Nat.lt_succ_self _)]
      rw [Finset.sum_range_succ', hQ0, Polynomial.monomial_zero_left, add_comm]
  rw [hsplit]
  exact add_mem (hdeg0 a) (sum_mem fun i _ => hhom (i + 1) _ _ (hcoef (i + 1)))

include laws sat hres neg trace cells smooth separate witness omin constRank in
omit [LinearOrder F] in
/-- **Notation 3.22: `φ : K μΓRES[*] → ℤΓ ⊕ X ℤ|Γ|[X]` is a ring isomorphism.** -/
theorem notation_3_22 [Module F (Additive (PositiveRV O))]
    {v : Additive (PositiveRV O) →ₗ[F] Additive O.ValueGroupˣ}
    (hv : ∀ x, v x = Additive.ofMul (positiveValueMap O x.toMul))
    {s : Additive O.ValueGroupˣ →ₗ[F] Additive (PositiveRV O)} (hs : v.comp s = LinearMap.id)
    (reps : ∀ γ : Gm, positiveRVToRV0 O (s γ.val).toMul ∈ S.carrier .rv)
    (unitLine : ordinary (unitLineClass defSharp (ones_definable hmul 1)) = -1) :
    Function.Bijective ((phiRing χ hV T separate witness ordinary base).codRestrict phiTarget
      (phiRing_mem χ hV T separate witness ordinary base laws sat)) := by
  refine ⟨fun y y' h => phiRing_injective χ hV T separate witness ordinary base defSharp hmul laws
    sat hres neg trace cells smooth omin constRank unitLine (congrArg Subtype.val h), fun x => ?_⟩
  obtain ⟨y, hy⟩ := phiRing_surjective χ hV T separate witness ordinary base defSharp hmul laws sat
    hres neg hv hs reps unitLine x.property
  exact ⟨y, Subtype.ext hy⟩

end Phi

end IntegrationTCVF.Section3
