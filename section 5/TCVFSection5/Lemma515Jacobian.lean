module

public import TCVFSection5.RVMorphismAlgebra
public import TCVFSection4.SimultaneousSpecial
public import Section3.PiecewiseOrderCalculus
public import TCVFSection4.PaperForms
import TCVFSection2.DiscToDiscDerived
import TCVFSection4.Definability
import all Section5.ZeroDimensionalLabels
import Mathlib.Topology.Algebra.Order.UpperLower
import all Section3.AffineSlopes
import all TCVFSection5.SpecialBlowups
import all TCVFSection4.LabelReduction
import TCVFSection3.VFProducts

/-!
# Radius scaling and Jacobians of unary RV lifts

The valuation of the field derivative determines the radius scaling of a
definable disc bijection. This gives the weight identity on formed pullbacks
and allows a measured bijection of unary lifts to descend to an RV isomorphism.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section5

section RadiusScaling

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section5
  IntegrationTCVF.Section2 IntegrationTCVF.Section3 IntegrationTCVF.Section4 FirstOrder FirstOrder.Language Set Topology

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "⊤ₛ" => topSubstructure (L := L) (O := O) (hO := hO.out) (power := P)

attribute [local instance] Preorder.topology

private theorem valuation_natCast_sub (i j : ℕ) (hne : i ≠ j) :
    O.valuation ((i : K) - j) = 1 := by
  have pos (n : ℕ) (hn : n ≠ 0) : O.valuation (n : K) = 1 := by
    have h₁ : (1 : K) ≤ (n : K) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have h₂ : |(1 : K)| ≤ |(n : K)| := by rwa [abs_one, abs_of_nonneg (zero_le_one.trans h₁)]
    exact (O.valuation_le_one ⟨_, natCast_mem O n⟩).antisymm
      (by simpa only [map_one] using valuation_le_of_abs_le_abs O hO.out h₂)
  rcases lt_or_gt_of_ne hne with h | h
  · rw [← neg_sub, Valuation.map_neg, ← Nat.cast_sub h.le]
    exact pos _ (Nat.sub_ne_zero_of_lt h)
  · rw [← Nat.cast_sub h.le]
    exact pos _ (Nat.sub_ne_zero_of_lt h)

private theorem exists_pair_of_disc_cover {ι : Type*} [Finite ι] (C : ι → Set K)
    {a : K} {ρ δ : O.ValueGroup} (cover : openDisc O a ρ ⊆ ⋃ i, C i) (hδ : δ < ρ) :
    ∃ i, ∃ x ∈ C i, ∃ y ∈ C i, O.valuation (x - y) = δ := by
  classical
  obtain ⟨d, hd⟩ := O.valuation_surjective δ
  let x (n : ℕ) := a + (n : K) * d
  have hx (n : ℕ) : x n ∈ openDisc O a ρ := by
    change O.valuation (a + (n : K) * d - a) < ρ
    rw [add_sub_cancel_left, map_mul, hd]
    exact (mul_le_of_le_one_left zero_le (O.valuation_le_one ⟨_, natCast_mem O n⟩)).trans_lt hδ
  choose i hi using fun n => mem_iUnion.mp (cover (hx n))
  obtain ⟨m, n, hmn, he⟩ := Finite.exists_ne_map_eq_of_infinite i
  refine ⟨i m, x m, hi m, x n, he ▸ hi n, ?_⟩
  rw [show x m - x n = ((m : K) - n) * d by dsimp [x]; ring,
    map_mul, valuation_natCast_sub m n hmn, hd, one_mul]

private theorem radius_eq_of_affine_cover
    {ι : Type*} [Finite ι] {a b : K} {r s κ : O.ValueGroup} {f : K → K}
    (hκ : κ ≠ 0) (himg : f '' openDisc O a r = openDisc O b s)
    (C : ι → Set K) (cover : (⋃ i, C i) = openDisc O a r)
    (aff : ∀ i, ValAffineOn O (C i) f κ) :
    s = κ * r := by
  have hκpos := pos_iff_ne_zero.mpr hκ
  have sub (i : ι) : C i ⊆ openDisc O a r := cover ▸ subset_iUnion C i
  have diff {z x y : K} {v : O.ValueGroup} (hx : x ∈ openDisc O z v)
      (hy : y ∈ openDisc O z v) : O.valuation (x - y) < v := by
    rw [← sub_sub_sub_cancel_right x y z]
    exact (O.valuation.map_sub _ _).trans_lt (max_lt hx hy)
  apply le_antisymm
  · by_contra! hlt
    have cover' : openDisc O b s ⊆ ⋃ i, f '' C i := by
      rw [← himg, ← cover, image_iUnion]
    obtain ⟨i, _, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hxy⟩ :=
      exists_pair_of_disc_cover (fun i => f '' C i) cover' hlt
    rw [aff i x hx y hy] at hxy
    exact ((mul_lt_mul_of_pos_left (diff (sub i hx) (sub i hy)) hκpos).ne) hxy
  · by_contra! hlt
    obtain ⟨i, x, hx, y, hy, hxy⟩ :=
      exists_pair_of_disc_cover C cover.ge ((div_lt_iff₀ hκpos).mpr (mul_comm κ r ▸ hlt))
    have hfx : f x ∈ openDisc O b s := himg ▸ mem_image_of_mem _ (sub i hx)
    have hfy : f y ∈ openDisc O b s := himg ▸ mem_image_of_mem _ (sub i hy)
    have h := diff hfx hfy
    rw [aff i x hx y hy, hxy, mul_comm κ, div_mul_cancel₀ s hκ] at h
    exact lt_irrefl _ h

/-- A definable disc bijection whose order derivative has one valuation away from a finite
set scales the radius by that valuation. -/
theorem unary_disc_radius_of_derivative {F : OrderedFieldTerms L}
    (I : Section2Inputs K L O hO.out P F)
    {t s : RV0 O} (ht : t ≠ 0) (hs : s ≠ 0) {f : K → K} {κ : O.ValueGroup} (hκ : κ ≠ 0)
    (hbij : BijOn f {x | rv O x = t} {x | rv O x = s})
    (definable : DefinableRelation (canonicalStructure (L := L) O hO.out P)
      (topSubstructure (L := L) (O := O) (hO := hO.out) (power := P)).carrier
      (fun a b : fieldAssignment 1 (CanonicalSort O) =>
        rv O (a .vf 0) = t ∧ f (a .vf 0) = b .vf 0))
    {bad : Set K} (hbad : bad.Finite)
    (hder : ∀ x, rv O x = t → x ∉ bad →
      ∃ d, HasOrderDerivativeAt f x d ∧ O.valuation d = κ) :
    unsignedValue O s = unsignedValue O t * κ := by
  classical
  let : OrderTopology K := ⟨rfl⟩
  obtain ⟨a, rfl⟩ := rv_surjective O t
  obtain ⟨b, rfl⟩ := rv_surjective O s
  have ha : a ≠ 0 := fun he => ht (he ▸ map_zero _)
  have hb : b ≠ 0 := fun he => hs (he ▸ map_zero _)
  let A := {x | rv O x = rv O a}
  obtain ⟨m, D, hD, data⟩ := I.mono A f definable
  choose g hg hgf using fun i => (data i).2.2.1
  choose n C d hCcover hC using fun i => I.calculus (g i) (hg i)
  choose cells hcells coverC using fun i j => I.omin _ (hC i j).1
  let Index := (i : Fin m) × (j : Fin (n i)) × (cells i j)
  let Piece (i : Index) := D i.1 ∩ i.2.2.val
  have hsub (i : Index) : Piece i ⊆ A := inter_subset_left.trans (data i.1).1
  have hsubC (i : Index) : Piece i ⊆ C i.1 i.2.1 := fun x hx =>
    (coverC i.1 i.2.1).symm ▸ mem_iUnion₂.mpr ⟨_, i.2.2.property, hx.2⟩
  have hconv (i : Index) : (Piece i).OrdConnected := by
    obtain ⟨_, l, u, _, _, he⟩ := (data i.1).2.1
    exact (he ▸ valuativeInterval_ordConnected l u).inter
      (IntegrationTCVF.Section2.IsUnaryCell.ordConnected (hcells i.1 i.2.1 _ i.2.2.property))
  have hcover : A ⊆ ⋃ i, Piece i := by
    intro x hx
    obtain ⟨i, hi⟩ := (hD x hx).exists
    obtain ⟨j, hj⟩ := (hCcover i x).exists
    obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.mp (coverC i j ▸ hj)
    exact mem_iUnion.mpr ⟨⟨i, j, ⟨c, hc⟩⟩, hi, hxc⟩
  let B := bad ∪ ⋃ i, Piece i \ interior (Piece i)
  have hB : B.Finite :=
    hbad.union (finite_iUnion fun i => finite_noninterior_of_ordConnected (hconv i))
  let : Finite B := hB.to_subtype
  let sign (x : K) (y : B) := decide (x ≤ y.val)
  let part (i : Index × (B → Bool) ⊕ B) : Set K := match i with
    | .inl (i, side) => {x ∈ interior (Piece i) | x ∉ B ∧ sign x = side}
    | .inr y => A ∩ {y.val}
  have cover : (⋃ i, part i) = A := by
    apply Subset.antisymm
    · apply iUnion_subset
      rintro (⟨i, _⟩ | y) x hx
      · exact hsub i (interior_subset hx.1)
      · exact hx.1
    · intro x hx
      by_cases hxB : x ∈ B
      · exact mem_iUnion_of_mem (.inr ⟨x, hxB⟩) ⟨hx, rfl⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hx)
      have hi' : x ∈ interior (Piece i) := by
        by_contra h
        exact hxB (Or.inr (mem_iUnion_of_mem i ⟨hi, h⟩))
      exact mem_iUnion_of_mem (.inl (i, sign x)) ⟨hi', hxB, rfl⟩
  have aff (p) : ValAffineOn O (part p) f κ := by
    intro x hx y hy
    by_cases he : x = y
    · subst y
      simp
    cases p with
    | inr z => exact (he (hx.2.trans hy.2.symm)).elim
    | inl p =>
      obtain ⟨i, side⟩ := p
      have hxP := interior_subset hx.1
      have hyP := interior_subset hy.1
      obtain ⟨c, hc, hm⟩ := (hC i.1 i.2.1).2.2.2.1 x (hsubC i hxP) y (hsubC i hyP) he
      have hcP := (hconv i).interior.uIcc_subset hx.1 hy.1 hc
      have hcB : c ∉ B := by
        intro hcB
        have hsign : sign x ⟨c, hcB⟩ = sign y ⟨c, hcB⟩ :=
          congrFun (hx.2.2.trans hy.2.2.symm) _
        change decide (x ≤ c) = decide (y ≤ c) at hsign
        have hxc : x ≠ c := fun h => hx.2.1 (h ▸ hcB)
        have hyc : y ≠ c := fun h => hy.2.1 (h ▸ hcB)
        rcases lt_or_gt_of_ne he with h | h
        · have hc' : c ∈ Icc x y := (uIcc_of_le h.le) ▸ hc
          simp [(lt_of_le_of_ne hc'.1 hxc).le, (lt_of_le_of_ne hc'.2 hyc.symm).not_ge] at hsign
        · have hc' : c ∈ Icc y x := by rwa [uIcc_comm x y, uIcc_of_le h.le] at hc
          simp [(lt_of_le_of_ne hc'.1 hyc).le, (lt_of_le_of_ne hc'.2 hxc.symm).not_ge] at hsign
      have heq : f x - f y = d i.1 i.2.1 c * (x - y) := by
        rwa [hgf i.1 hxP.1, hgf i.1 hyP.1] at hm
      have hval : O.valuation (d i.1 i.2.1 c) = κ := by
        rcases (hC i.1 i.2.1).2.2.1 with deriv | zero
        · have hg' := deriv c (hsubC i (interior_subset hcP))
          have hf' := derivative_of_eqOn_open isOpen_interior hcP
            ((hgf i.1).mono (interior_subset.trans inter_subset_left)) hg'
          obtain ⟨e, hf, hval⟩ := hder c (hsub i (interior_subset hcP))
            (fun h => hcB (Or.inl h))
          rwa [hf'.unique hf]
        · have habs := zero c (hsubC i (interior_subset hcP))
          rw [habs, zero_mul, sub_eq_zero] at heq
          exact (he (hbij.injOn (hsub i hxP) (hsub i hyP) heq)).elim
      rw [heq, map_mul, hval]
  have hr : A = openDisc O a (O.valuation a) := rv_fiber_eq_openDisc O ha
  have hsr : {x | rv O x = rv O b} = openDisc O b (O.valuation b) := rv_fiber_eq_openDisc O hb
  rw [unsignedValue_rv, unsignedValue_rv, mul_comm]
  have himg : f '' A = {x | rv O x = rv O b} := hbij.image_eq
  rw [hr, hsr] at himg
  exact radius_eq_of_affine_cover hκ himg part (hr ▸ cover) aff

/-- The exceptional set of a unary VF morphism is finite at fixed tags. -/
theorem unary_exception_finite {F : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P F) {S : SortedSubstructure M₀} {r : ℕ}
    {N : Set (SortedAssignment (CanonicalSort O) (MixedVariables 1 (Fin r)))}
    (hN : SortedDefinableOver M₀ S.carrier N) (hDim : VFDimLT N 1) (s : Fin r → RV0 O) :
    {a : K | mixedPoint (fun _ => a) s ∈ N}.Finite := by
  have : OrderTopology K := ⟨rfl⟩
  let U : Set K := {a | mixedPoint (fun _ => a) s ∈ N}
  let V := sortedFiber (mixedTuple '' N) s
  let e := Homeomorph.funUnique (Fin 1) K
  have hU : e '' V = U := by
    rw [e.image_eq_preimage_symm]
    exact Set.ext fun a => IntegrationTCVF.Section4.mem_mixedTuple_image_iff (fun _ => a) s
  obtain ⟨φ, hφ⟩ := mixedPred_fix_rv (MixedPred.toTop (mixedPred_of_sorted mem_fromSorted_iff hN)) s
  have hUdef : SortedDefinableOver M₀ (fun _ => univ)
      {x : fieldAssignment 1 (CanonicalSort O) | x .vf 0 ∈ U} := ⟨φ, fun x => by
    have he : (fun _ : Fin 1 => x .vf 0) = x .vf := funext fun i => by rw [Fin.eq_zero i]
    change mixedPoint (fun _ => x .vf 0) s ∈ N ↔ _
    rw [he]
    exact hφ x⟩
  apply finite_of_emptyInterior_of_finiteConvexUnion
    ((I.holly U hUdef).finiteConvexUnion O hO.out)
  rw [← hU, ← e.image_interior, IntegrationTCVF.Section3.interior_fiber_eq_empty_of_vfDimLT hDim, image_empty]

omit [IsStrictOrderedRing K] in
private theorem orderDerivative_of_unaryJacobian
    {g : (Fin 1 → K) → Fin 1 → K} {a J : K}
    (hg : HasVFJacobianAt g (fun _ => a) J) :
    HasOrderDerivativeAt (fun x => g (fun _ => x) 0) a J := by
  obtain ⟨D, hd, hdet⟩ := hg
  rw [Matrix.det_fin_one] at hdet
  rw [← hdet]
  have he (x : K) : Function.update (fun _ : Fin 1 => a) 0 x = fun _ => x := by
    funext i
    rw [Fin.eq_zero i, Function.update_self]
  simpa only [he] using hd 0 0

/-- A bijection between formed RV-pullbacks that matches their RV-discs and satisfies
the generic VF-Jacobian law preserves total weights at every RV-disc. -/
theorem unary_formedPullback_weight {F : OrderedFieldTerms L}
    (I : CovarianceInputs (L := L) O P F) {S : SortedSubstructure M₀} {r q : ℕ}
    {A : Set ((Fin 1 → K) × (Fin r → RV0 O))}
    {B : Set ((Fin 1 → K) × (Fin q → RV0 O))}
    {ω : (Fin 1 → K) × (Fin r → RV0 O) → RV0 O}
    {σ : (Fin 1 → K) × (Fin q → RV0 O) → RV0 O}
    (hA : IsFormedPullback S A ω) (hB : IsFormedPullback S B σ)
    {f : (Fin 1 → K) × (Fin r → RV0 O) → (Fin 1 → K) × (Fin q → RV0 O)}
    (hbij : BijOn f A B) (hgraph : MixedPred (O := O) (J := L) (P := P) S (GraphOn A f))
    (hmatch : ∀ x ∈ A, ∀ y ∈ A, polydiscRVMap O x = polydiscRVMap O y ↔
      polydiscRVMap O (f x) = polydiscRVMap O (f y))
    {N : Set (SortedAssignment (CanonicalSort O) (MixedVariables 1 (Fin r)))}
    (hN : SortedDefinableOver M₀ S.carrier N) (hDim : VFDimLT N 1)
    (hJac : ∀ x ∈ A, mixedPoint x.1 x.2 ∉ N → ∃ J, HasVFJacobianAt (fiberMap f x.2) x.1 J ∧
      ω x = σ (f x) * rv O J)
    (p : (Fin 1 → K) × (Fin r → RV0 O)) (hp : p ∈ A) :
    unsignedValue O (ω p) = unsignedValue O (σ (f p)) *
      absGammaJacobian O (rv O ∘ p.1) (rv O ∘ (f p).1) := by
  let t := rv O (p.1 0)
  let s := rv O ((f p).1 0)
  let g (a : K) := (f (fun _ => a, p.2)).1 0
  let Apoint (a : K) : (Fin 1 → K) × (Fin r → RV0 O) := (fun _ => a, p.2)
  let Bpoint (b : K) : (Fin 1 → K) × (Fin q → RV0 O) := (fun _ => b, (f p).2)
  have hAp (a : K) (ha : rv O a = t) : (rv O ∘ (Apoint a).1) = rv O ∘ p.1 :=
    funext fun i => Fin.eq_zero i ▸ ha
  have hAin (a : K) (ha : rv O a = t) : Apoint a ∈ A :=
    hA.pullback p hp _ (hAp a ha) rfl
  have hAt (a : K) (ha : rv O a = t) : polydiscRVMap O (Apoint a) = polydiscRVMap O p :=
    Prod.ext (hAp a ha) rfl
  have hBq : f p ∈ B := hbij.mapsTo hp
  have hBt (a : K) (ha : rv O a = t) : polydiscRVMap O (f (Apoint a)) = polydiscRVMap O (f p) :=
    (hmatch _ (hAin a ha) _ hp).mp (hAt a ha)
  have hgs (a : K) (ha : rv O a = t) : rv O (g a) = s :=
    congrFun (congrArg Prod.fst (hBt a ha)) 0
  have hgB (a : K) (ha : rv O a = t) : f (Apoint a) = Bpoint (g a) :=
    Prod.ext (funext fun i => Fin.eq_zero i ▸ rfl) (show (f (Apoint a)).2 = (f p).2 from congrArg (Prod.snd : (Fin 1 → RV0 O) × (Fin q → RV0 O) → _) (hBt a ha))
  have hfun {a b : K} (ha : rv O a = t) (hb : rv O b = t) (he : g a = g b) : a = b :=
    congrArg (fun x => x.1 0)
      (hbij.injOn (hAin a ha) (hAin b hb) ((hgB a ha).trans ((congrArg Bpoint he).trans (hgB b hb).symm)))
  have hsurj (b : K) (hb : rv O b = s) : ∃ a, rv O a = t ∧ g a = b := by
    have he : polydiscRVMap O (Bpoint b) = polydiscRVMap O (f p) :=
      Prod.ext (funext fun i => Fin.eq_zero i ▸ hb) rfl
    have hBin : Bpoint b ∈ B := hB.pullback _ hBq _ (congrArg Prod.fst he) rfl
    obtain ⟨x, hx, hfx⟩ := hbij.surjOn hBin
    have hxp : polydiscRVMap O x = polydiscRVMap O p :=
      (hmatch x hx p hp).mpr (hfx ▸ he)
    have hxA : x = Apoint (x.1 0) := Prod.ext (funext fun i => Fin.eq_zero i ▸ rfl) (show x.2 = p.2 from congrArg (Prod.snd : (Fin 1 → RV0 O) × (Fin r → RV0 O) → _) hxp)
    refine ⟨x.1 0, congrFun (congrArg Prod.fst hxp) 0, ?_⟩
    exact congrArg (fun z => z.1 0) (hxA ▸ hfx)
  have ht : t ≠ 0 := (rv_eq_zero_iff O).not.mpr (hA.nonzero p hp 0)
  have hs : s ≠ 0 := (rv_eq_zero_iff O).not.mpr (hB.nonzero _ hBq 0)
  let κ := unsignedValue O (ω p) / unsignedValue O (σ (f p))
  have hσ0 : unsignedValue O (σ (f p)) ≠ 0 := unsignedValue_ne_zero O (hB.form_ne_zero _ hBq)
  have hκ : κ ≠ 0 := div_ne_zero (unsignedValue_ne_zero O (hA.form_ne_zero p hp)) hσ0
  have hGraph : DefinableRelation M₀ ⊤ₛ.carrier (fun a b : fieldAssignment 1 (CanonicalSort O) =>
      rv O (a .vf 0) = t ∧ g (a .vf 0) = b .vf 0) := by
    let fiv : Fin 1 ⊕ Fin 1 ≃ Fin (1 + 1) := finSumFinEquiv
    let tag (w : (Fin r ⊕ Fin q) ⊕ Unit) : RV0 O := Sum.elim (Sum.elim p.2 (f p).2) (fun _ => t) w
    have h := mixedPred_fix_rv
      ((((IntegrationTCVF.Section4.MixedPred.toTop hgraph).comap fiv Sum.inl).and (mixedPred_rv_eq (fiv (.inl 0)) (.inr ())))) tag
    let ρ : ∀ z, MixedVariables 2 Empty z →
        SumVariables (MixedVariables 1 Empty) (MixedVariables 1 Empty) z
      | .vf => fiv.symm
      | .rv => fun i => i.elim
    obtain ⟨φ, hφ⟩ := h.pullback_relabel ρ
    refine ⟨φ, fun v => ?_⟩
    refine Iff.trans ?_ (hφ v)
    symm
    let a := v .vf (.inl 0)
    let b := v .vf (.inr 0)
    have hv (j : Fin 1 ⊕ Fin 1) : v .vf (fiv.symm (fiv j)) = v .vf j := by simp
    have he₁ : (fun i => v .vf (fiv.symm (fiv (.inl i)))) = (fun _ => a) :=
      funext fun i => Fin.eq_zero i ▸ hv (.inl 0)
    have he₂ : (fun i => v .vf (fiv.symm (fiv (.inr i)))) = (fun _ => b) :=
      funext fun i => Fin.eq_zero i ▸ hv (.inr 0)
    change (((fun i => v .vf (fiv.symm (fiv (.inl i)))), p.2) ∈ A ∧
      f ((fun i => v .vf (fiv.symm (fiv (.inl i)))), p.2) =
        ((fun i => v .vf (fiv.symm (fiv (.inr i)))), (f p).2)) ∧
      t = rv O (v .vf (fiv.symm (fiv (.inl 0)))) ↔ rv O a = t ∧ g a = b
    rw [he₁, he₂, hv]
    constructor
    · rintro ⟨⟨_, he⟩, ht⟩
      exact ⟨ht.symm, congrArg (fun x => x.1 0) he⟩
    · rintro ⟨ht, he⟩
      exact ⟨⟨hAin a ht, (hgB a ht).trans (congrArg Bpoint he)⟩, ht.symm⟩
  have hDer (x : K) (hx : rv O x = t) (hE : mixedPoint (fun _ => x) p.2 ∉ N) :
      ∃ d, HasOrderDerivativeAt g x d ∧ O.valuation d = κ := by
    obtain ⟨J, hJ, hw⟩ := hJac _ (hAin x hx) hE
    have hsvalue := hB.form_const (f p) hBq _ (hbij.mapsTo (hAin x hx))
      (congrArg Prod.fst (hBt x hx)) (show (f (Apoint x)).2 = (f p).2 from congrArg (Prod.snd : (Fin 1 → RV0 O) × (Fin q → RV0 O) → _) (hBt x hx))
    rw [hA.form_const p hp _ (hAin x hx) (hAp x hx) rfl, hsvalue] at hw
    refine ⟨J, orderDerivative_of_unaryJacobian hJ, ?_⟩
    have hv := congrArg (unsignedValue O) hw
    rw [map_mul, unsignedValue_rv] at hv
    change _ = unsignedValue O (ω p) / unsignedValue O (σ (f p))
    rw [hv, mul_comm, mul_div_cancel_right₀ _ hσ0]
  have hrad := unary_disc_radius_of_derivative I.section2 ht hs hκ
    ⟨hgs, fun _ hx _ hy he => hfun hx hy he, fun b hb => hsurj b hb⟩ hGraph
    (unary_exception_finite I hN hDim p.2) hDer
  rw [absGammaJacobian, Fin.prod_univ_one, Fin.prod_univ_one]
  change unsignedValue O (ω p) = unsignedValue O (σ (f p)) *
    ((unsignedValue O t)⁻¹ * unsignedValue O s)
  rw [hrad, ← mul_assoc (unsignedValue O t)⁻¹, inv_mul_cancel₀ (unsignedValue_ne_zero O ht), one_mul]
  rw [show κ = _ from rfl, mul_comm, div_mul_cancel₀ _ hσ0]

end RadiusScaling

section LiftJacobian

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder Set Filter Topology

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
attribute [local instance] Preorder.topology

/-- The field points over an RV label cannot all lie in a VF-small set. -/
theorem exists_point_on_unary_rv_fiber_outside (reg : VFRegularity S) {r : ℕ}
    {N : Set (SortedAssignment (CanonicalSort O) (MixedVariables 1 (Fin r)))}
    (hN : VFDimLT N 1) (u : Fin 1 → RV0 O) (hu : ∀ i, u i ≠ 0)
    (t : Fin r → RV0 O) :
    ∃ a : Fin 1 → K, rv O ∘ a = u ∧ mixedPoint a t ∉ N := by
  obtain ⟨c, hc₀, hc⟩ := exists_small_of_vfRegularity reg
  have hOpen := (isClopen_rv_tuple_fiber hc₀ hc hu).2
  have hEmpty := IntegrationTCVF.Section3.interior_fiber_eq_empty_of_vfDimLT hN t
  choose a ha using fun i => rv_surjective O (u i)
  by_contra! h
  have hSub : {b : Fin 1 → K | rv O ∘ b = u} ⊆ sortedFiber (mixedTuple '' N) t :=
    fun b hb => ⟨mixedPoint b t, h b hb, rfl⟩
  have hA : a ∈ interior {b : Fin 1 → K | rv O ∘ b = u} :=
    hOpen.interior_eq.symm ▸ funext ha
  exact (show a ∈ (∅ : Set (Fin 1 → K)) from hEmpty ▸ interior_mono hSub hA).elim

/-- The field Jacobian determines the RV Jacobian on a piece with injective labels. -/
private theorem hom_of_lift_of_injective (I : RVAlgebraInputs S) (reg : VFRegularity S)
    (U V : MuRVObject M₀ S 1) (e : U.carrier ≃ V.carrier)
    (he : SortedDefinableOver M₀ S.carrier (rvGraph fun x => (e x).val))
    (hU : Function.Injective U.label) (hV : Function.Injective V.label)
    (f : ((Fin 1 → K) × (Fin U.arity → RV0 O)) → ((Fin 1 → K) × (Fin V.arity → RV0 O)))
    (hf : MixedPred (J := L) S (GraphOn (fromSorted (MuRVObject.lift U).carrier) f))
    (hlift : ∀ (x : U.carrier) (a : Fin 1 → K), rv O ∘ a = U.label x →
      rv O ∘ (f (a, x.val)).1 = V.label (e x))
    (hJac : ∀ x : U.carrier, ∃ (a : Fin 1 → K) (J : K),
      rv O ∘ a = U.label x ∧ HasVFJacobianAt (fun b => (f (b, x.val)).1) a J ∧
        U.form x = V.form (e x) * rv O J)
    (hWeight : ∀ x : U.carrier, unsignedValue O (U.form x) =
      unsignedValue O (V.form (e x)) * absGammaJacobian O (U.label x) (V.label (e x))) :
    U.Isomorphic V := by
  classical
  obtain ⟨c, hc₀, hc⟩ := exists_small_of_vfRegularity reg
  let D := range U.label
  let pick : D → U.carrier := (Equiv.ofInjective U.label hU).symm
  have hPick (x : U.carrier) : pick ⟨U.label x, mem_range_self x⟩ = x :=
    (Equiv.ofInjective U.label hU).symm_apply_apply x
  let Φ (u : Fin 1 → RV0 O) := if hu : u ∈ D then V.label (e (pick ⟨u, hu⟩)) else 0
  let Fs (a : Fin 1 → K) := if hu : rv O ∘ a ∈ D then
    (f (a, (pick ⟨_, hu⟩).val)).1 else a
  have hΦ (x : U.carrier) : Φ (U.label x) = V.label (e x) := by
    simp only [Φ, dite_eq_left (show U.label x ∈ D from mem_range_self x), hPick]
  have hFs (x : U.carrier) (b : Fin 1 → K) (hb : rv O ∘ b = U.label x) :
      Fs b = (f (b, x.val)).1 := by
    simp only [Fs, hb, dite_eq_left (show U.label x ∈ D from mem_range_self x), hPick]
  have hD : isRVSet M₀ S D := definable_range_of_rvGraph U.label U.graph
  have hGraphΦ : isRVSet M₀ S {w : Fin 1 ⊕ Fin 1 → RV0 O |
      w ∘ Sum.inl ∈ D ∧ w ∘ Sum.inr = Φ (w ∘ Sum.inl)} := by
    convert isRVSet_rvCorrespondence U.toRVObject V.toRVObject e he using 1
    ext w
    symm
    constructor
    · rintro ⟨x, hx⟩
      have hx₁ : U.label x = w ∘ Sum.inl := congrArg Prod.fst hx
      have hx₂ : V.label (e x) = w ∘ Sum.inr := congrArg Prod.snd hx
      exact ⟨hx₁ ▸ mem_range_self x, hx₂.symm.trans ((congrArg Φ hx₁).symm.trans (hΦ x)).symm⟩
    · rintro ⟨⟨x, hx⟩, hy⟩
      exact ⟨x, Prod.ext hx ((hΦ x).symm.trans ((congrArg Φ hx).trans hy.symm))⟩
  have hMem (x : U.carrier) (a : Fin 1 → K) (ha : rv O ∘ a = U.label x) :
      (a, x.val) ∈ fromSorted (MuRVObject.lift U).carrier :=
    (MuRVObject.mem_lift_iff U (mixedPoint a x.val)).mpr ⟨x.property, ha.symm⟩
  have hDefD : MixedPred (J := L) S (I := Fin 1 ⊕ Fin 1) (R := Empty)
      (fun v _ => rv O ∘ (v ∘ Sum.inl) ∈ D) := by
    refine (((mixedPred_of_isRVSet (I := Fin 1 ⊕ Fin 1) hD
      (Sum.inr : Fin 1 → Empty ⊕ Fin 1)).and
      (MixedPred.iInter fun i : Fin 1 => mixedPred_rv_eq (Sum.inl i) (Sum.inr i))).comap Sum.inl id |>.exists_mixed
        (Y := Empty) (Z := Fin 1)).congr fun v _ => ?_
    constructor
    · rintro ⟨_, z, hz, he⟩
      exact (show z = rv O ∘ (v ∘ Sum.inl) from funext he) ▸ hz
    · exact fun hv => ⟨Empty.elim, rv O ∘ (v ∘ Sum.inl), hv, fun _ => rfl⟩
  have hDefFs : MixedPred (J := L) S (I := Fin 1 ⊕ Fin 1) (R := Empty)
      (fun v _ => v ∘ Sum.inr = Fs (v ∘ Sum.inl)) := by
    have hDom : MixedPred (J := L) S (I := Fin 1 ⊕ Fin 1) (R := Empty)
        (fun v _ => ∃ (t : Fin U.arity → RV0 O) (s : Fin V.arity → RV0 O),
          (v ∘ Sum.inl, t) ∈ fromSorted (MuRVObject.lift U).carrier ∧
            f (v ∘ Sum.inl, t) = (v ∘ Sum.inr, s)) :=
      ((hf.comap Sum.inl (Sum.inr : Fin U.arity ⊕ Fin V.arity → Empty ⊕ _)).exists_mixed
        (Y := Empty) (Z := Fin U.arity ⊕ Fin V.arity)).congr fun v _ => by
        change (∃ _ : Empty → K, ∃ z : Fin U.arity ⊕ Fin V.arity → RV0 O,
          (v ∘ Sum.inl, z ∘ Sum.inl) ∈ fromSorted (MuRVObject.lift U).carrier ∧
            f (v ∘ Sum.inl, z ∘ Sum.inl) = (v ∘ Sum.inr, z ∘ Sum.inr)) ↔ _
        exact ⟨fun ⟨_, z, hz, he⟩ => ⟨_, _, hz, he⟩,
          fun ⟨t, s, ht, he⟩ => ⟨Empty.elim, Sum.elim t s, ht, he⟩⟩
    have hZero : MixedPred (J := L) S (I := Fin 1 ⊕ Fin 1) (R := Empty)
        (fun v _ => v ∘ Sum.inr = v ∘ Sum.inl) :=
      (MixedPred.iInter fun i : Fin 1 => MixedPred.eq_vf (Sum.inr i) (Sum.inl i)).congr
        fun _ _ => ⟨fun h => funext h, fun h i => congrFun h i⟩
    refine (hDom.or (hDefD.not.and hZero)).congr fun v _ => ?_
    constructor
    · rintro (⟨t, s, ht, he⟩ | ⟨h, h0⟩)
      · obtain ⟨hu, hu'⟩ := (MuRVObject.mem_lift_iff U (mixedPoint (v ∘ Sum.inl) t)).mp ht
        rw [hFs ⟨t, hu⟩ (v ∘ Sum.inl) hu'.symm]
        exact (congrArg Prod.fst he).symm
      · simpa only [Fs, dite_eq_right h] using h0
    · intro hv
      by_cases h : rv O ∘ (v ∘ Sum.inl) ∈ D
      · obtain ⟨x, hx⟩ := h
        have hp := hFs x (v ∘ Sum.inl) hx.symm
        exact Or.inl ⟨x.val, (f (v ∘ Sum.inl, x.val)).2, hMem x _ hx.symm,
          Prod.ext (hp.symm.trans hv.symm) rfl⟩
      · exact Or.inr ⟨h, by simpa only [Fs, dite_eq_right h] using hv⟩
  obtain ⟨Bad, hBad, hBadSmall, hGood⟩ := lemma_4_20_bijection
    I.laws I.sat I.tsmooth I.section_ I.separate I.rdi I.pure I.interpret hD
    (by rintro _ ⟨x, rfl⟩; exact U.nonzero x) Φ hGraphΦ
    (by
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ he
      rw [hΦ, hΦ] at he
      exact congrArg U.label (e.injective (hV he)))
    (by rintro _ ⟨x, rfl⟩; rw [hΦ]; exact V.nonzero (e x))
    Fs hDefFs (by
      intro a ha
      obtain ⟨x, hx⟩ := ha
      rw [hFs x a hx.symm, ← hx, hΦ]
      exact hlift x a hx.symm)
  refine ⟨⟨e, he, ⟨_, isRVSet_label_preimage U.toRVObject hBad,
    rvDimLT_label_preimage_small I.laws I.sat U.toRVObject hBad hBadSmall, ?_⟩, hWeight⟩⟩
  intro x hx
  change U.carrier at x
  have hx' : U.label x ∉ Bad := fun h => hx ⟨x.property, h⟩
  obtain ⟨Jr, hJr, hLead⟩ := hGood (U.label x) (mem_range_self x) hx'
  have hCorr : (range fun y : D => (y.val, Φ y.val)) = U.data.correspondence V.data e := by
    ext z
    change (∃ y : D, (y.val, Φ y.val) = z) ↔
      ∃ y : U.carrier, (U.label y, V.label (e y)) = z
    constructor
    · rintro ⟨⟨_, x, rfl⟩, hx⟩
      exact ⟨x, by rwa [hΦ] at hx⟩
    · rintro ⟨x, hx⟩
      exact ⟨⟨U.label x, mem_range_self x⟩, by change (U.label x, Φ (U.label x)) = z; rwa [hΦ]⟩
  rw [hCorr, hΦ x] at hJr
  obtain ⟨a, J, ha, hJ, hForm⟩ := hJac x
  obtain ⟨J', hJ', hLead'⟩ := hLead a ha
  have hEq : EqOn (fun b => (f (b, x.val)).1) Fs {b | rv O ∘ b = U.label x} :=
    fun b hb => (hFs x b hb).symm
  have hOpen := (isClopen_rv_tuple_fiber hc₀ hc (U.nonzero x)).2
  have : OrderTopology K := ⟨rfl⟩
  obtain ⟨M, hM, rfl⟩ := hJ
  have hJF : HasVFJacobianAt Fs a M.det :=
    ⟨M, fun i j => hasOrderDerivativeAt_partial_congr hOpen ha hEq (hM i j), rfl⟩
  rw [hasVFJacobianAt_unique hJF hJ', hLead', hΦ x] at hForm
  exact ⟨Jr, hJr, hForm⟩

/-- A unary VF Jacobian identity and the everywhere weight equation descend to an RV isomorphism. -/
theorem isomorphic_of_unary_lift_at_rep (I : RVAlgebraInputs S) (reg : VFRegularity S)
    (U V : MuRVObject M₀ S 1) (e : U.carrier ≃ V.carrier)
    (he : SortedDefinableOver M₀ S.carrier (rvGraph fun x => (e x).val))
    (f : ((Fin 1 → K) × (Fin U.arity → RV0 O)) → ((Fin 1 → K) × (Fin V.arity → RV0 O)))
    (hf : MixedPred (J := L) S (GraphOn (fromSorted (MuRVObject.lift U).carrier) f))
    (hlift : ∀ (x : U.carrier) (a : Fin 1 → K), rv O ∘ a = U.label x →
      rv O ∘ (f (a, x.val)).1 = V.label (e x))
    (hJac : ∀ x : U.carrier, ∃ (a : Fin 1 → K) (J : K),
      rv O ∘ a = U.label x ∧ HasVFJacobianAt (fun b => (f (b, x.val)).1) a J ∧
        U.form x = V.form (e x) * rv O J)
    (hWeight : ∀ x : U.carrier, unsignedValue O (U.form x) =
      unsignedValue O (V.form (e x)) * absGammaJacobian O (U.label x) (V.label (e x))) :
    U.Isomorphic V := by
  classical
  obtain ⟨n, A, hdA, disA, covA, injA⟩ := exists_label_partition I.sat U.toRVObject
  obtain ⟨m, B, hdB, disB, covB, injB⟩ := exists_label_partition I.sat V.toRVObject
  let uv := (finProdFinEquiv : Fin n × Fin m ≃ Fin (n * m)).symm
  let C (i : Fin (n * m)) := A (uv i).1 ∩
    {w | ∃ x : U.carrier, x.val = w ∧ (e x).val ∈ B (uv i).2}
  have hdC i : isRVSet M₀ S (C i) :=
    isRVSet_inter (hdA _) (isRVSet_preimage_of_graph U.toRVObject V.toRVObject e he (hdB _))
  have hCU i : C i ⊆ U.carrier := inter_subset_left.trans (covA ▸ subset_iUnion A _)
  have hTarget {i : Fin (n * m)} {x : U.carrier} (hx : x.val ∈ C i) : (e x).val ∈ B (uv i).2 := by
    obtain ⟨y, hy, hby⟩ := hx.2
    exact (Subtype.ext hy : y = x) ▸ hby
  have hcovC : ⋃ i, C i = U.carrier := by
    refine Subset.antisymm (iUnion_subset hCU) ?_
    intro u hu
    obtain ⟨i, hi⟩ := mem_iUnion.mp (covA.symm ▸ hu)
    have hmem : (e ⟨u, hu⟩).val ∈ ⋃ j, B j := covB.symm ▸ (e ⟨u, hu⟩).property
    obtain ⟨j, hj⟩ := mem_iUnion.mp hmem
    exact mem_iUnion.mpr ⟨uv.symm (i, j), by simpa only [C, Equiv.apply_symm_apply] using
      ⟨hi, ⟨⟨u, hu⟩, rfl, hj⟩⟩⟩
  have hdisC : Pairwise fun i j => Disjoint (C i) (C j) := by
    intro i j hij
    refine disjoint_left.mpr fun u hu hv => ?_
    obtain h | h := not_and_or.mp (Prod.ext_iff.not.mp (uv.injective.ne hij))
    · exact disjoint_left.mp (disA h) hu.1 hv.1
    · let x : U.carrier := ⟨u, hCU i hu⟩
      exact disjoint_left.mp (disB h) (hTarget (x := x) hu) (hTarget (x := x) hv)
  let eC (i : Fin (n * m)) (w : C i) : Fin V.arity → RV0 O :=
    (e ⟨w.val, hCU i w.property⟩).val
  let E (i : Fin (n * m)) := range (eC i)
  have hdeC i : SortedDefinableOver M₀ S.carrier (rvGraph (eC i)) :=
    rvGraph_restrict (hCU i) (fun x => (e x).val) he (hdC i)
  have hdE i : isRVSet M₀ S (E i) :=
    definable_range_of_rvGraph (M := M₀) (A := S.carrier) (X := CanonicalSort O) (eC i) (hdeC i)
  have hEV i : E i ⊆ V.carrier := fun _ ⟨x, hx⟩ => hx ▸ (e ⟨x.val, hCU i x.property⟩).property
  have hcovE : ⋃ i, E i = V.carrier := by
    refine Subset.antisymm (iUnion_subset hEV) ?_
    intro v hv
    let x := e.symm ⟨v, hv⟩
    have hm : x.val ∈ ⋃ i, C i := hcovC.symm ▸ x.property
    obtain ⟨i, hi⟩ := mem_iUnion.mp hm
    exact mem_iUnion.mpr ⟨i, ⟨⟨x.val, hi⟩,
      congrArg Subtype.val (e.apply_symm_apply ⟨v, hv⟩)⟩⟩
  have hdisE : Pairwise fun i j => Disjoint (E i) (E j) := by
    intro i j hij
    refine disjoint_left.mpr ?_
    rintro _ ⟨x, rfl⟩ ⟨y, heq⟩
    have hxy : y.val = x.val := congrArg Subtype.val (e.injective (Subtype.ext heq))
    exact disjoint_left.mp (hdisC hij) x.property (hxy ▸ y.property)
  refine isomorphic_of_partition I C E hdC hdE hdisC hdisE hcovC hcovE fun i => ?_
  let Ui := U.restrict (C i) (hdC i) (hCU i)
  let Vi := V.restrict (E i) (hdE i) (hEV i)
  have heCi : Function.Injective (eC i) :=
    fun x y h => Subtype.ext (congrArg (fun z : U.carrier => z.val) (e.injective (Subtype.ext h)))
  let ei : Ui.carrier ≃ Vi.carrier := Equiv.ofInjective (eC i) heCi
  have hiU : Function.Injective Ui.label :=
    restrict_label_injective U.toRVObject (hsub := hCU i) (fun _ hx _ hy h => injA (uv i).1 hx.1 hy.1 h)
  have hiV : Function.Injective Vi.label := by
    apply restrict_label_injective V.toRVObject (hsub := hEV i)
    intro x hx y hy
    obtain ⟨x', hx'⟩ := hx
    obtain ⟨y', hy'⟩ := hy
    refine injB (uv i).2 ?_ ?_
    · change x.val ∈ B (uv i).2
      rw [← hx']
      exact hTarget (x := ⟨x'.val, hCU i x'.property⟩) x'.property
    · change y.val ∈ B (uv i).2
      rw [← hy']
      exact hTarget (x := ⟨y'.val, hCU i y'.property⟩) y'.property
  have hfi : MixedPred (J := L) S (GraphOn (fromSorted (MuRVObject.lift Ui).carrier) f) := by
    refine (hf.and (mixedPred_of_isRVSet (hdC i) Sum.inl)).congr fun v t => ?_
    have hmem : (v ∘ Sum.inl, t ∘ Sum.inl) ∈ fromSorted (MuRVObject.lift Ui).carrier ↔
        (v ∘ Sum.inl, t ∘ Sum.inl) ∈ fromSorted (MuRVObject.lift U).carrier ∧ t ∘ Sum.inl ∈ C i := by
      change mixedPoint _ _ ∈ (MuRVObject.lift Ui).carrier ↔
        mixedPoint _ _ ∈ (MuRVObject.lift U).carrier ∧ _
      constructor
      · intro h
        obtain ⟨hm, hl⟩ := (MuRVObject.mem_lift_iff Ui (mixedPoint _ _)).mp h
        exact ⟨(MuRVObject.mem_lift_iff U (mixedPoint _ _)).mpr ⟨hCU i hm, hl⟩, hm⟩
      · rintro ⟨h, hm⟩
        obtain ⟨_, hl⟩ := (MuRVObject.mem_lift_iff U (mixedPoint _ _)).mp h
        exact (MuRVObject.mem_lift_iff Ui (mixedPoint _ _)).mpr ⟨hm, hl⟩
    exact ⟨fun ⟨⟨hx, heq⟩, hx'⟩ => ⟨hmem.mpr ⟨hx, hx'⟩, heq⟩,
      fun ⟨hx, heq⟩ => ⟨⟨(hmem.mp hx).1, heq⟩, (hmem.mp hx).2⟩⟩
  exact hom_of_lift_of_injective I reg Ui Vi ei (hdeC i) hiU hiV f hfi
    (fun x a ha => hlift ⟨x.val, hCU i x.property⟩ a ha)
    (fun x => hJac ⟨x.val, hCU i x.property⟩)
    (fun x => hWeight ⟨x.val, hCU i x.property⟩)

/-- A unary VF Jacobian identity outside a small set supplies a representative of every RV label. -/
theorem isomorphic_of_unary_lift (I : RVAlgebraInputs S) (reg : VFRegularity S)
    (U V : MuRVObject M₀ S 1) (e : U.carrier ≃ V.carrier)
    (he : SortedDefinableOver M₀ S.carrier (rvGraph fun x => (e x).val))
    (f : ((Fin 1 → K) × (Fin U.arity → RV0 O)) → ((Fin 1 → K) × (Fin V.arity → RV0 O)))
    (hf : MixedPred (J := L) S (GraphOn (fromSorted (MuRVObject.lift U).carrier) f))
    (hlift : ∀ (x : U.carrier) (a : Fin 1 → K), rv O ∘ a = U.label x →
      rv O ∘ (f (a, x.val)).1 = V.label (e x))
    (N : Set (SortedAssignment (CanonicalSort O) (MixedVariables 1 (Fin U.arity))))
    (hN : VFDimLT N 1)
    (hJac : ∀ (x : U.carrier) (a : Fin 1 → K), rv O ∘ a = U.label x →
      mixedPoint a x.val ∉ N →
      ∃ J, HasVFJacobianAt (fun b => (f (b, x.val)).1) a J ∧
        U.form x = V.form (e x) * rv O J)
    (hWeight : ∀ x : U.carrier, unsignedValue O (U.form x) =
      unsignedValue O (V.form (e x)) * absGammaJacobian O (U.label x) (V.label (e x))) :
    U.Isomorphic V := by
  refine isomorphic_of_unary_lift_at_rep I reg U V e he f hf hlift (fun x => ?_) hWeight
  obtain ⟨a, ha, haN⟩ := exists_point_on_unary_rv_fiber_outside reg hN (U.label x) (U.nonzero x) x.val
  obtain ⟨J, hJ, hForm⟩ := hJac x a ha haN
  exact ⟨a, J, ha, hJ, hForm⟩

/-- A bijection between lifts which matches the fibers of their tags induces a definable
bijection of RV objects. -/
theorem exists_unary_lift_tag_equiv (U V : MuRVObject M₀ S 1)
    {f : ((Fin 1 → K) × (Fin U.arity → RV0 O)) → ((Fin 1 → K) × (Fin V.arity → RV0 O))}
    (hf : MixedPred (J := L) S (GraphOn (fromSorted (MuRVObject.lift U).carrier) f))
    (hbij : BijOn f (fromSorted (MuRVObject.lift U).carrier) (fromSorted (MuRVObject.lift V).carrier))
    (hTag : ∀ x ∈ fromSorted (MuRVObject.lift U).carrier,
      ∀ y ∈ fromSorted (MuRVObject.lift U).carrier, x.2 = y.2 ↔ (f x).2 = (f y).2) :
    ∃ e : U.carrier ≃ V.carrier,
      SortedDefinableOver M₀ S.carrier (rvGraph fun x => (e x).val) ∧
      ∀ (x : U.carrier) (a : Fin 1 → K), rv O ∘ a = U.label x →
        (e x).val = (f (a, x.val)).2 := by
  classical
  have hChoose (x : U.carrier) : ∃ a : Fin 1 → K, rv O ∘ a = U.label x := by
    choose a ha using fun i => rv_surjective O (U.label x i)
    exact ⟨a, funext ha⟩
  choose a₀ ha₀ using hChoose
  have hMem (x : U.carrier) (a : Fin 1 → K) (ha : rv O ∘ a = U.label x) :
      (a, x.val) ∈ fromSorted (MuRVObject.lift U).carrier :=
    (MuRVObject.mem_lift_iff U (mixedPoint a x.val)).mpr ⟨x.property, ha.symm⟩
  let e₀ (x : U.carrier) : V.carrier :=
    ⟨(f (a₀ x, x.val)).2, ((MuRVObject.mem_lift_iff V _).mp
      (hbij.mapsTo (hMem x (a₀ x) (ha₀ x)))).choose⟩
  have hEval (x : U.carrier) (a : Fin 1 → K) (ha : rv O ∘ a = U.label x) :
      (e₀ x).val = (f (a, x.val)).2 :=
    (hTag _ (hMem x _ (ha₀ x)) _ (hMem x a ha)).mp rfl
  have hE : Function.Bijective e₀ := by
    refine ⟨fun x y he => Subtype.ext
      ((hTag _ (hMem x _ (ha₀ x)) _ (hMem y _ (ha₀ y))).mpr (congrArg Subtype.val he)), ?_⟩
    intro y
    choose b hb using fun i => rv_surjective O (V.label y i)
    have hy : (b, y.val) ∈ fromSorted (MuRVObject.lift V).carrier :=
      (MuRVObject.mem_lift_iff V (mixedPoint b y.val)).mpr ⟨y.property, (funext hb).symm⟩
    obtain ⟨q, hq, he⟩ := hbij.surjOn hy
    obtain ⟨hqu, hqLabel⟩ := (MuRVObject.mem_lift_iff U (mixedPoint q.1 q.2)).mp hq
    exact ⟨⟨q.2, hqu⟩, Subtype.ext ((hEval ⟨q.2, hqu⟩ q.1 hqLabel.symm).trans
      (congrArg Prod.snd he))⟩
  let e := Equiv.ofBijective e₀ hE
  refine ⟨e, ?_, hEval⟩
  have hProj : MixedPred (J := L) S (I := Empty) (R := Fin U.arity ⊕ Fin V.arity)
      (fun _ t => ∃ (a b : Fin 1 → K),
        (a, t ∘ Sum.inl) ∈ fromSorted (MuRVObject.lift U).carrier ∧
          f (a, t ∘ Sum.inl) = (b, t ∘ Sum.inr)) :=
    ((hf.comap (Sum.inr : Fin 1 ⊕ Fin 1 → Empty ⊕ (Fin 1 ⊕ Fin 1)) Sum.inl).exists_mixed
      (Y := Fin 1 ⊕ Fin 1) (Z := Empty)).congr fun _ t => by
      change (∃ v : Fin 1 ⊕ Fin 1 → K, ∃ _ : Empty → RV0 O,
        (v ∘ Sum.inl, t ∘ Sum.inl) ∈ fromSorted (MuRVObject.lift U).carrier ∧
          f (v ∘ Sum.inl, t ∘ Sum.inl) = (v ∘ Sum.inr, t ∘ Sum.inr)) ↔ _
      exact ⟨fun ⟨v, _, hv, he⟩ => ⟨_, _, hv, he⟩,
        fun ⟨a, b, ha, he⟩ => ⟨Sum.elim a b, Empty.elim, ha, he⟩⟩
  change isRVSet M₀ S {t : Fin U.arity ⊕ Fin V.arity → RV0 O |
    ∃ x : U.carrier, x.val = t ∘ Sum.inl ∧ (e x).val = t ∘ Sum.inr}
  refine isRVSet_of_mixedPred (hProj.congr fun _ t => ?_)
  change _ ↔ ∃ x : U.carrier, x.val = t ∘ Sum.inl ∧ (e x).val = t ∘ Sum.inr
  constructor
  · rintro ⟨a, b, ha, he⟩
    obtain ⟨hu, hl⟩ := (MuRVObject.mem_lift_iff U (mixedPoint a (t ∘ Sum.inl))).mp ha
    exact ⟨⟨t ∘ Sum.inl, hu⟩, rfl,
      (hEval ⟨t ∘ Sum.inl, hu⟩ a hl.symm).trans (congrArg Prod.snd he)⟩
  · rintro ⟨x, hx, he⟩
    exact ⟨a₀ x, (f (a₀ x, x.val)).1, hx ▸ hMem x (a₀ x) (ha₀ x),
      Prod.ext (congrArg (fun t' => (f (a₀ x, t')).1) hx.symm)
        ((congrArg (fun t' => (f (a₀ x, t')).2) hx.symm).trans he)⟩

/-- A bijection of unary lifts satisfies the total-weight identity on their RV objects. -/
theorem unary_lift_weight {F : OrderedFieldTerms L}
    (I : RVAlgebraInputs S) (Icov : CovarianceInputs (L := L) O P F)
    (U V : MuRVObject M₀ S 1) (e : U.carrier ≃ V.carrier)
    {f : ((Fin 1 → K) × (Fin U.arity → RV0 O)) → ((Fin 1 → K) × (Fin V.arity → RV0 O))}
    (hf : MixedPred (J := L) S (GraphOn (fromSorted (MuRVObject.lift U).carrier) f))
    (hbij : BijOn f (fromSorted (MuRVObject.lift U).carrier) (fromSorted (MuRVObject.lift V).carrier))
    (heval : ∀ (x : U.carrier) (a : Fin 1 → K), rv O ∘ a = U.label x →
      (e x).val = (f (a, x.val)).2)
    {N : Set (SortedAssignment (CanonicalSort O) (MixedVariables 1 (Fin U.arity)))}
    (hN : SortedDefinableOver M₀ S.carrier N) (hDim : VFDimLT N 1)
    (hJac : ∀ (x : U.carrier) (a : Fin 1 → K), rv O ∘ a = U.label x →
      mixedPoint a x.val ∉ N →
      ∃ J, HasVFJacobianAt (fun b => (f (b, x.val)).1) a J ∧
        U.form x = V.form (e x) * rv O J) :
    ∀ x : U.carrier, unsignedValue O (U.form x) =
      unsignedValue O (V.form (e x)) * absGammaJacobian O (U.label x) (V.label (e x)) := by
  obtain ⟨ω, hU, -, -, hω⟩ := formed_lift I U
  obtain ⟨σ, hV, -, -, hσ⟩ := formed_lift I V
  let A := fromSorted (MuRVObject.lift U).carrier
  let B := fromSorted (MuRVObject.lift V).carrier
  have hxTag {x : (Fin 1 → K) × (Fin U.arity → RV0 O)} (hx : x ∈ A) :
      ∃ h : x.2 ∈ U.carrier, rv O ∘ x.1 = U.label ⟨x.2, h⟩ := by
    obtain ⟨h, heq⟩ := (MuRVObject.mem_lift_iff U (mixedPoint x.1 x.2)).mp hx
    exact ⟨h, heq.symm⟩
  have hyTag {y : (Fin 1 → K) × (Fin V.arity → RV0 O)} (hy : y ∈ B) :
      ∃ h : y.2 ∈ V.carrier, rv O ∘ y.1 = V.label ⟨y.2, h⟩ := by
    obtain ⟨h, heq⟩ := (MuRVObject.mem_lift_iff V (mixedPoint y.1 y.2)).mp hy
    exact ⟨h, heq.symm⟩
  have hA : nonzeroPart A = A :=
    Subset.antisymm (fun _ h => h.1) (fun x hx => (hω x hx (hxTag hx).choose).1)
  have hB : nonzeroPart B = B :=
    Subset.antisymm (fun _ h => h.1) (fun y hy => (hσ y hy (hyTag hy).choose).1)
  rw [show nonzeroPart (fromSorted (MuRVObject.lift U).carrier) = A from hA] at hU
  rw [show nonzeroPart (fromSorted (MuRVObject.lift V).carrier) = B from hB] at hV
  have hF {x : (Fin 1 → K) × (Fin U.arity → RV0 O)} {hx : x.2 ∈ U.carrier}
      (he : rv O ∘ x.1 = U.label ⟨x.2, hx⟩) :
      polydiscRVMap O (f x) = (V.label (e ⟨x.2, hx⟩), (e ⟨x.2, hx⟩).val) := by
    have hmem : x ∈ A := (MuRVObject.mem_lift_iff U (mixedPoint x.1 x.2)).mpr ⟨hx, he.symm⟩
    obtain ⟨hy, hy'⟩ := hyTag (hbij.mapsTo hmem)
    have hov : (⟨(f x).2, hy⟩ : V.carrier) = e ⟨x.2, hx⟩ :=
      Subtype.ext (heval ⟨x.2, hx⟩ x.1 he).symm
    exact Prod.ext (hy'.trans (congrArg V.label hov)) (congrArg Subtype.val hov)
  have hMatch : ∀ x ∈ A, ∀ y ∈ A, polydiscRVMap O x = polydiscRVMap O y ↔
      polydiscRVMap O (f x) = polydiscRVMap O (f y) := by
    intro x hx y hy
    obtain ⟨hxu, hxL⟩ := hxTag hx
    obtain ⟨hyu, hyL⟩ := hxTag hy
    rw [hF hxL, hF hyL]
    constructor
    · intro heq
      have hxy : (⟨x.2, hxu⟩ : U.carrier) = ⟨y.2, hyu⟩ :=
        Subtype.ext (congrArg (Prod.snd : (Fin 1 → RV0 O) × (Fin U.arity → RV0 O) → _) heq)
      rw [hxy]
    · intro heq
      have hxy := e.injective (Subtype.ext (congrArg Prod.snd heq))
      exact Prod.ext (hxL.trans ((congrArg U.label hxy).trans hyL.symm))
        (congrArg Subtype.val hxy)
  have hForm (x : (Fin 1 → K) × (Fin U.arity → RV0 O)) (hx : x ∈ A)
      (hxu : x.2 ∈ U.carrier) (hxL : rv O ∘ x.1 = U.label ⟨x.2, hxu⟩) :
      σ (f x) = V.form (e ⟨x.2, hxu⟩) := by
    have hy := hbij.mapsTo hx
    exact (hσ (f x) hy (hyTag hy).choose).2.trans
      (congrArg V.form (Subtype.ext (congrArg Prod.snd (hF hxL))))
  intro x
  choose a ha using fun i => rv_surjective O (U.label x i)
  have ha' : rv O ∘ a = U.label x := funext ha
  have hp : (a, x.val) ∈ A :=
    (MuRVObject.mem_lift_iff U (mixedPoint a x.val)).mpr ⟨x.property, ha'.symm⟩
  have hw := unary_formedPullback_weight Icov hU hV hbij hf hMatch hN hDim
    (fun p hp hpn => by
      obtain ⟨hu, he⟩ := hxTag hp
      obtain ⟨J, hJ, hEq⟩ := hJac ⟨p.2, hu⟩ p.1 he hpn
      exact ⟨J, hJ, ((hω p hp hu).2.trans hEq).trans
        (congrArg (· * rv O J) (hForm p hp hu he).symm)⟩) (a, x.val) hp
  change unsignedValue O (ω (a, x.val)) = unsignedValue O (σ (f (a, x.val))) *
    absGammaJacobian O (rv O ∘ a) (rv O ∘ (f (a, x.val)).1) at hw
  have hv : rv O ∘ (f (a, x.val)).1 = V.label (e x) := congrArg Prod.fst (hF ha')
  exact ((congrArg (unsignedValue O) (hω (a, x.val) hp x.property).2).symm.trans hw).trans
    (congrArg₂ (· * ·) (congrArg (unsignedValue O) (hForm (a, x.val) hp x.property ha'))
      (congrArg₂ (absGammaJacobian O) ha' hv))

end LiftJacobian

end IntegrationTCVF.Section5
