module

public import TCVFSection4.SpecialMorphisms
public import TCVFSection4.PreparationChains
import TCVFSection3.VFProducts

/-!
# The first paper's preparation maps have Jacobian `1`

The first paper's Corollary 5.6 (`preparedMap_of_definable`, Lemma 4.11 here) gives a definable
injection that prepares definable tests, built in the first paper's proof from one-coordinate
preparations (`headMap`) and preparations of smaller field arity acting on the other coordinates
(`liftTailMap`, `mapKeepingTags`). This module proves that the maps produced by the same
construction have Jacobian `1` outside a definable set of `VF`-dimension less than the field
arity (`preparedMap_of_definable_unimodular`). The induction carries a definable special chain
for the composite, using `definableSpecialSuccessor`, and verifies the Jacobian as follows.

* a one-coordinate preparation is, near a point where its `RV`-output is constant, a shear of
  that coordinate by a function of the others (`prepUnimodularOn_headMap`, through
  `jacobian_eq_one_of_shear`);
* a map acting on the other coordinates has, at a point where that map has Jacobian `1`, a block
  triangular matrix of partial derivatives with first row and column `e₀`
  (`PrepUnimodularOn.liftTail`); keeping further `RV`-coordinates changes nothing
  (`PrepUnimodularOn.keepTags`);
* composites: `IsUnimodularOn.comp`.

The `RV`-coordinates of the first paper's maps are indexed by finite types; `finConj` reads a map
in `Fin`-indexed coordinates, and `PrepUnimodularOn` asks for unimodularity in every such reading.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section4

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3 FirstOrder
  FirstOrder.Language Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

attribute [local instance] Preorder.topology

/-! ### Reading maps in `Fin`-indexed `RV`-coordinates -/

section Recode

variable {n : ℕ} {I J H : Type}

/-- Recoding the `RV`-coordinates of a point along `e : I ≃ Fin r`. -/
@[expose]
def recode {r : ℕ} (e : I ≃ Fin r) (p : (Fin n → K) × (I → RV0 O)) :
    (Fin n → K) × (Fin r → RV0 O) :=
  (p.1, p.2 ∘ e.symm)

/-- A map of points read in `Fin`-indexed `RV`-coordinates. -/
@[expose]
def finConj {r r' : ℕ} (eI : I ≃ Fin r) (eJ : J ≃ Fin r')
    (f : (Fin n → K) × (I → RV0 O) → (Fin n → K) × (J → RV0 O))
    (q : (Fin n → K) × (Fin r → RV0 O)) : (Fin n → K) × (Fin r' → RV0 O) :=
  recode eJ (f (q.1, q.2 ∘ eI))

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem recode_injective {r : ℕ} (e : I ≃ Fin r) :
    Function.Injective (recode (O := O) (n := n) e) := fun p q h => by
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  refine Prod.ext h1 (funext fun i => ?_)
  simpa using congrFun h2 (e i)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem recode_symm_apply {r : ℕ} (e : I ≃ Fin r) (q : (Fin n → K) × (Fin r → RV0 O)) :
    recode e (q.1, q.2 ∘ e) = q := by
  simp [recode, Function.comp_assoc]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem finConj_comp {r r' r'' : ℕ} (eI : I ≃ Fin r) (eJ : J ≃ Fin r') {T : Type}
    (eT : T ≃ Fin r'') (f : (Fin n → K) × (I → RV0 O) → (Fin n → K) × (J → RV0 O))
    (g : (Fin n → K) × (J → RV0 O) → (Fin n → K) × (T → RV0 O)) :
    finConj eI eT (g ∘ f) = finConj eJ eT g ∘ finConj eI eJ f := by
  funext q
  simp [finConj, recode, Function.comp_assoc]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem finConj_image {r r' : ℕ} (eI : I ≃ Fin r) (eJ : J ≃ Fin r')
    (f : (Fin n → K) × (I → RV0 O) → (Fin n → K) × (J → RV0 O))
    (A : Set ((Fin n → K) × (I → RV0 O))) :
    finConj eI eJ f '' (recode eI '' A) = recode eJ '' (f '' A) := by
  ext q
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨f p, ⟨p, hp, rfl⟩, by simp [finConj, recode, Function.comp_assoc]⟩
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨recode eI p, ⟨p, hp, rfl⟩, by simp [finConj, recode, Function.comp_assoc]⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem recode_eq_iff {r : ℕ} (e : I ≃ Fin r) (x : (Fin n → K) × (I → RV0 O))
    (a : Fin n → K) (b : Fin r → RV0 O) : recode e x = (a, b) ↔ x = (a, b ∘ e) :=
  ⟨fun h => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      refine Prod.ext h1 ?_
      rw [← h2]
      funext i
      simp,
    fun h => by rw [h]; simp [recode, Function.comp_assoc]⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem finConj_injOn {r r' : ℕ} (eI : I ≃ Fin r) (eJ : J ≃ Fin r')
    {f : (Fin n → K) × (I → RV0 O) → (Fin n → K) × (J → RV0 O)}
    {A : Set ((Fin n → K) × (I → RV0 O))} (hf : InjOn f A) :
    InjOn (finConj eI eJ f) (recode eI '' A) := by
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ h
  have h' : f p = f q := by
    have := recode_injective eJ h
    simpa [recode, Function.comp_assoc] using this
  rw [hf hp hq h']

end Recode

/-- **The graph of a map with a definable graph** (the first paper's `PointMapDefinable`),
read in `Fin`-indexed coordinates. -/
theorem mixedPred_graph_finConj {S : SortedSubstructure M₀} {n : ℕ} {I J : Type} {r r' : ℕ}
    (eI : I ≃ Fin r) (eJ : J ≃ Fin r')
    {f : (Fin n → K) × (I → RV0 O) → (Fin n → K) × (J → RV0 O)}
    (hf : PointMapDefinable M₀ S f) :
    MixedPred (O := O) (J := L) (P := P) S (GraphOn univ (finConj eI eJ f)) := by
  let ρ : ∀ s, SumVariables (MixedVariables n I) (MixedVariables n J) s →
      VRVars (Fin n ⊕ Fin n) (Fin r ⊕ Fin r') s
    | .vf => id
    | .rv => Sum.map eI eJ
  have h : MixedPred (O := O) (J := L) (P := P) S (I := Fin n ⊕ Fin n) (R := Fin r ⊕ Fin r')
      (fun v t => f (v ∘ Sum.inl, t ∘ Sum.inl ∘ eI) = (v ∘ Sum.inr, t ∘ Sum.inr ∘ eJ)) :=
    SortedDefinableOver.pullback_relabel hf ρ
  refine h.congr fun v t => ?_
  simp only [GraphOn, mem_univ, true_and, finConj]
  rw [recode_eq_iff]
  exact Iff.rfl

/-! ### Unimodular maps of preparation points -/

/-- `f` is unimodular on `A` in every reading in `Fin`-indexed `RV`-coordinates. -/
@[expose]
def PrepUnimodularOn (S : SortedSubstructure M₀) {n : ℕ} {I J : Type}
    (A : Set ((Fin n → K) × (I → RV0 O)))
    (f : (Fin n → K) × (I → RV0 O) → (Fin n → K) × (J → RV0 O)) : Prop :=
  ∀ (r r' : ℕ) (eI : I ≃ Fin r) (eJ : J ≃ Fin r'),
    IsUnimodularOn (O := O) (L := L) (P := P) S (recode eI '' A) (finConj eI eJ f)

/-- Composites of unimodular maps of preparation points are unimodular. -/
theorem PrepUnimodularOn.comp {S : SortedSubstructure M₀} (I : VFDimensionInputs S)
    (reg : VFRegularity S) {n : ℕ} {I₀ J T : Type} [Finite J]
    {A : Set ((Fin n → K) × (I₀ → RV0 O))}
    {f : (Fin n → K) × (I₀ → RV0 O) → (Fin n → K) × (J → RV0 O)}
    {g : (Fin n → K) × (J → RV0 O) → (Fin n → K) × (T → RV0 O)}
    (hf : PrepUnimodularOn (L := L) (P := P) S A f)
    (hg : PrepUnimodularOn (L := L) (P := P) S (f '' A) g) :
    PrepUnimodularOn (L := L) (P := P) S A (g ∘ f) := by
  intro r r'' eI eT
  let eJ := Finite.equivFin J
  have hg' := hg _ _ eJ eT
  rw [← finConj_image eI eJ] at hg'
  rw [finConj_comp eI eJ eT]
  exact (hf _ _ eI eJ).comp I reg hg'

/-- A unimodular map restricts to a definable subset. -/
theorem PrepUnimodularOn.mono {S : SortedSubstructure M₀} (I : VFDimensionInputs S)
    (reg : VFRegularity S) {n : ℕ} {I₀ J : Type} {A A' : Set ((Fin n → K) × (I₀ → RV0 O))}
    {f : (Fin n → K) × (I₀ → RV0 O) → (Fin n → K) × (J → RV0 O)}
    (hf : PrepUnimodularOn (L := L) (P := P) S A f)
    (hA' : ∀ (r : ℕ) (e : I₀ ≃ Fin r),
      MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ recode e '' A'))
    (hsub : A' ⊆ A) : PrepUnimodularOn (L := L) (P := P) S A' f := fun r r' eI eJ =>
  (hf r r' eI eJ).mono I reg (hA' r eI) (image_mono hsub)

/-! ### Dimension of fibers -/

omit [IsStrictOrderedRing K] hO in
/-- The `RV`-fibers of a set of `VF`-dimension less than `n` in `VF^n × RV^m` have empty
interior. -/
theorem interior_fiber_eq_empty_of_vfDimLT {n m : ℕ}
    {D : Set (SortedAssignment (CanonicalSort O) (MixedVariables n (Fin m)))} (h : VFDimLT D n)
    (y : Fin m → RV0 O) : interior (sortedFiber (mixedTuple '' D) y) = ∅ :=
  IntegrationTCVF.Section3.interior_fiber_eq_empty_of_vfDimLT h y

omit [IsStrictOrderedRing K] [Field K] in
/-- A set of `(n+1)`-tuples whose tails lie in a set with empty interior has empty interior. -/
theorem interior_preimage_tail {n : ℕ} {F : Set (Fin n → K)} (hF : interior F = ∅) :
    interior {a : Fin (n + 1) → K | a ∘ Fin.succ ∈ F} = ∅ := by
  let e := (Homeomorph.piCongrLeft (Y := fun _ => K) (finCongr (Nat.add_comm 1 n))).symm
  have h : IsOpenMap (fun a : Fin (n + 1) → K => a ∘ Fin.succ) := by
    convert isOpenMap_snd.comp ((Fin.appendHomeomorph (X := K) 1 n).symm.isOpenMap.comp
      e.isOpenMap) using 1
    funext a i
    change a i.succ = a (Fin.cast (Nat.add_comm 1 n) (Fin.natAdd 1 i))
    congr 1
    exact Fin.ext (Nat.add_comm _ _)
  change interior ((fun a : Fin (n + 1) → K => a ∘ Fin.succ) ⁻¹' F) = ∅
  apply Set.eq_empty_of_subset_empty
  simpa only [hF, preimage_empty] using
    h.interior_preimage_subset_preimage_interior (s := F)

/-! ### Jacobians of the pieces of the construction -/

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem recode_image_univ {n : ℕ} {I : Type} {r : ℕ} (e : I ≃ Fin r) :
    recode (O := O) (n := n) e '' univ = univ :=
  eq_univ_of_forall fun q => ⟨(q.1, q.2 ∘ e), trivial, recode_symm_apply e q⟩

/-- **A one-coordinate preparation is unimodular**: near a point where its `RV`-output is
constant, its label is constant, so it moves the first coordinate by a function of the others. -/
theorem prepUnimodularOn_headMap {S : SortedSubstructure M₀} (I : VFDimensionInputs S)
    (reg : VFRegularity S) {n : ℕ} {I₀ : Type} {k : ℕ}
    (P' : (Fin n → K) → UnaryPreparation O (PreparationLabels O (RV0 O) k))
    (hhead : PointMapDefinable M₀ S (headMap (I := I₀) P')) :
    PrepUnimodularOn (L := L) (P := P) S univ (headMap (I := I₀) P') := by
  intro r r' eI eJ
  rw [recode_image_univ]
  have hinj : InjOn (finConj eI eJ (headMap (I := I₀) P')) univ := by
    rw [← recode_image_univ eI]
    refine finConj_injOn eI eJ fun p _ q _ h => ?_
    simp only [headMap, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have ht : p.1 ∘ Fin.succ = q.1 ∘ Fin.succ := by
      funext i
      simpa using congrFun h1 i.succ
    have h0 := congrFun h1 0
    simp only [Fin.cons_zero] at h0
    have hl : ((P' (p.1 ∘ Fin.succ)).map (p.1 0)).2 = ((P' (q.1 ∘ Fin.succ)).map (q.1 0)).2 := by
      have := congrArg (decodeHistory O k) (funext fun j => congrFun h2 (Sum.inr j))
      simpa [decode_encode_history] using this
    have hm : (P' (p.1 ∘ Fin.succ)).map (p.1 0) = (P' (p.1 ∘ Fin.succ)).map (q.1 0) := by
      rw [ht] at h0 hl ⊢
      exact Prod.ext h0 hl
    have hx := (P' (p.1 ∘ Fin.succ)).map_injective hm
    refine Prod.ext (funext fun i => Fin.cases hx (fun j => congrFun ht j) i) ?_
    funext i
    simpa using congrFun h2 (Sum.inl i)
  refine isUnimodularOn_of_jacobianOne (fun _ => Iff.rfl) (fun _ => Iff.rfl)
    IntegrationTCVF.Section4.mixedPred_true.to_set
    (mixedPred_image (mixedPred_graph_finConj eI eJ hhead)).to_set hinj rfl
    (mixedPred_graph_finConj eI eJ hhead)
    (EssentialBijection.ofInjOn_jacobianOne I reg _ _ _ _ _ _ _ sortedDefinableOver_empty
      (vfDimLT_empty _) fun a t _ _ U hU haU hUc J hJ => ?_)
  -- the label of the first coordinate is constant on `U`
  let L₀ := ((P' (a ∘ Fin.succ)).map (a 0)).2
  have hlab : ∀ a' ∈ U, ((P' (a' ∘ Fin.succ)).map (a' 0)).2 = L₀ := fun a' ha' => by
    have h := (hUc a' ha').2
    simp only [finConj, recode, headMap] at h
    have h' := congrArg (decodeHistory O k) (funext fun j => by
      simpa using congrFun h (eJ (Sum.inr j)))
    simpa [decode_encode_history] using h'
  refine jacobian_eq_one_of_shear hU haU 0 (fun a' => (P' (a' ∘ Fin.succ)).offset L₀)
    (fun s => ?_) (fun a' ha' => ?_) hJ
  · have : (Function.update a 0 s) ∘ Fin.succ = a ∘ Fin.succ := by
      funext i
      simp
    simp only [this]
  · have hl := hlab a' ha'
    simp only [finConj, recode, headMap, UnaryPreparation.map] at hl ⊢
    rw [hl, ← Fin.cons_self_tail a', Fin.update_cons_zero]
    rfl

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem mem_mixedTuple_image_iff {n m : ℕ}
    {D : Set (SortedAssignment (CanonicalSort O) (MixedVariables n (Fin m)))}
    (a : Fin n → K) (y : Fin m → RV0 O) : (a, y) ∈ mixedTuple '' D ↔ mixedPoint a y ∈ D := by
  constructor
  · rintro ⟨x, hx, he⟩
    have h1 : x .vf = a := congrArg Prod.fst he
    have h2 : x .rv = y := congrArg Prod.snd he
    rw [← h1, ← h2, mixedPoint_eta]
    exact hx
  · exact fun h => ⟨_, h, rfl⟩

/-- **The identity is unimodular.** -/
theorem prepUnimodularOn_id {S : SortedSubstructure M₀} (I : VFDimensionInputs S)
    (reg : VFRegularity S) {n : ℕ} {I₀ : Type} [Finite I₀] :
    PrepUnimodularOn (L := L) (P := P) S univ (id : (Fin n → K) × (I₀ → RV0 O) → _) := by
  intro r r' eI eJ
  have hdef : PointMapDefinable M₀ S (id : (Fin n → K) × (I₀ → RV0 O) → _) :=
    (DefinableRelation.diagonal (M := M₀) (A := S.carrier) (U := MixedVariables n I₀)).congr
      (fun _ _ => ⟨fun h => congrArg mixedTuple h, fun h => mixedTuple_injective h⟩)
  rw [recode_image_univ]
  have hinj : InjOn (finConj eI eJ (id : (Fin n → K) × (I₀ → RV0 O) → _)) univ := by
    rw [← recode_image_univ eI]
    exact finConj_injOn eI eJ (injOn_id univ)
  exact IntegrationTCVF.Section4.isUnimodularOn_of_fst I reg hinj
    (mixedPred_graph_finConj eI eJ hdef)
    fun _ _ => rfl

/-- **A map acting on all coordinates but the first is unimodular** when the map is: at a point
where it has Jacobian `1`, the matrix of partial derivatives of the lifted map has first row and
column `e₀` and the matrix of the map in the other entries. -/
theorem PrepUnimodularOn.liftTail {S : SortedSubstructure M₀} (I : VFDimensionInputs S)
    (reg : VFRegularity S) {n : ℕ} {I₀ J : Type}
    {g : (Fin n → K) × (I₀ → RV0 O) → (Fin n → K) × (J → RV0 O)}
    (hg : PrepUnimodularOn (L := L) (P := P) S univ g) (hdef : PointMapDefinable M₀ S g)
    (hinj : Function.Injective g) :
    PrepUnimodularOn (L := L) (P := P) S univ (liftTailMap g) := by
  classical
  intro r r' eI eJ
  rw [recode_image_univ]
  have hG := hg r r' eI eJ
  rw [recode_image_univ] at hG
  obtain ⟨_, _, _, N, hN, hNk, hJN⟩ := hG
  let G := finConj eI eJ g
  have hinj' : InjOn (finConj eI eJ (liftTailMap g)) univ := by
    rw [← recode_image_univ eI]
    refine finConj_injOn eI eJ fun p _ q _ h => ?_
    simp only [liftTailMap, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have h0 := congrFun h1 0
    simp only [Fin.cons_zero] at h0
    have ht : g (tailPoint p) = g (tailPoint q) :=
      Prod.ext (funext fun i => by simpa using congrFun h1 i.succ) h2
    have ht' := Prod.mk.inj (hinj ht)
    refine Prod.ext (funext fun i => Fin.cases h0 (fun j => congrFun ht'.1 j) i) ht'.2
  have hgr := mixedPred_graph_finConj eI eJ (PointMapDefinable.liftTail hdef)
  -- the points whose tail lies in the bad set of `g`
  let N₀ : Set (SortedAssignment (CanonicalSort O) (MixedVariables (n + 1) (Fin r))) :=
    {x | mixedPoint (x .vf ∘ Fin.succ) (x .rv) ∈ N}
  have hN₀ : SortedDefinableOver M₀ S.carrier N₀ :=
    ((MixedPred.of_set hN).comap Fin.succ id).to_set
  have hN₀k : VFDimLT N₀ (n + 1) := vfDimLT_of_interior_fiber fun y => by
    have e : sortedFiber (mixedTuple '' N₀) y =
        {a : Fin (n + 1) → K | a ∘ Fin.succ ∈ sortedFiber (mixedTuple '' N) y} := by
      ext a
      change (a, y) ∈ mixedTuple '' N₀ ↔ (a ∘ Fin.succ, y) ∈ mixedTuple '' N
      rw [mem_mixedTuple_image_iff, mem_mixedTuple_image_iff]
      rfl
    rw [e]
    exact IntegrationTCVF.Section4.interior_preimage_tail
      (IntegrationTCVF.Section3.interior_fiber_eq_empty_of_vfDimLT hNk y)
  refine isUnimodularOn_of_jacobianOne (fun _ => Iff.rfl) (fun _ => Iff.rfl)
    IntegrationTCVF.Section4.mixedPred_true.to_set
    (mixedPred_image hgr).to_set hinj' rfl hgr
    (EssentialBijection.ofInjOn_jacobianOne I reg _ _ _ _ _ _ _ hN₀ hN₀k
      fun a t _ haN _ _ _ _ J hJ => ?_)
  obtain ⟨J₀, ⟨UG, gv, hUG, hbU, hval, DG, hDG, hdet⟩, h1⟩ :=
    hJN ⟨mixedPoint (a ∘ Fin.succ) t, trivial⟩ haN
  have hJ₀ : J₀ = 1 := by simpa using h1.symm
  have heq : EqOn gv (fun b' => (G (b', t)).1) UG := fun b' hb' => by
    obtain ⟨_, -, hv⟩ := hval b' hb'
    exact hv.symm
  obtain ⟨D, hD, rfl⟩ := hJ
  rw [← hJ₀, ← hdet]
  -- the entries of the lifted matrix
  have hrow : ∀ j, D 0 j = if (0 : Fin (n + 1)) = j then 1 else 0 := fun j =>
    (hD 0 j).unique (by simpa [finConj, recode, liftTailMap] using
      hasOrderDerivativeAt_update_coord a 0 j)
  have hblock : ∀ i j, D i.succ j.succ = DG i j := fun i j => by
    have h2 := hasOrderDerivativeAt_partial_congr hUG hbU heq (hDG i j)
    refine (hD i.succ j.succ).unique ?_
    have e :
        (fun s : K => (finConj eI eJ (liftTailMap g) (Function.update a j.succ s, t)).1 i.succ) =
        fun s => (G (Function.update (a ∘ Fin.succ) j s, t)).1 i := by
      funext s
      simp only [finConj, recode, liftTailMap, tailPoint, G, Fin.cons_succ]
      rw [Function.update_comp_eq_of_injective _ (Fin.succ_injective _)]
    rw [e]
    simpa using h2
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp only [hrow, Fin.val_zero, pow_zero, one_mul, ite_true, Fin.succAbove_zero]
  have hz : ∀ j : Fin n, (if (0 : Fin (n + 1)) = j.succ then (1 : K) else 0) = 0 := fun j => by
    simp [(Fin.succ_ne_zero j).symm]
  simp only [hz, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  congr 1
  ext i j
  exact hblock i j

/-- **Keeping further `RV`-coordinates preserves unimodularity**: the `VF`-part of the map is that
of the original one at the original `RV`-coordinates. -/
theorem PrepUnimodularOn.keepTags {S : SortedSubstructure M₀} (I : VFDimensionInputs S)
    (reg : VFRegularity S) {n : ℕ} {I₀ J H : Type} [Finite I₀] [Finite J] [Finite H]
    {f : (Fin n → K) × (I₀ → RV0 O) → (Fin n → K) × (J → RV0 O)}
    (hf : PrepUnimodularOn (L := L) (P := P) S univ f) (hdef : PointMapDefinable M₀ S f)
    (hinj : Function.Injective f) :
    PrepUnimodularOn (L := L) (P := P) S univ (mapKeepingTags (H := H) f) := by
  intro R R' eIH eJH
  rw [recode_image_univ]
  let eI := Finite.equivFin I₀
  let eJ := Finite.equivFin J
  have hG := hf _ _ eI eJ
  rw [recode_image_univ] at hG
  obtain ⟨_, _, _, N, hN, hNk, hJN⟩ := hG
  let τ : (Fin R → RV0 O) → Fin (Nat.card I₀) → RV0 O := fun t i => t (eIH (Sum.inl (eI.symm i)))
  have hinj' : InjOn (finConj eIH eJH (mapKeepingTags (H := H) f)) univ := by
    rw [← recode_image_univ eIH]
    exact finConj_injOn eIH eJH (mapKeepingTags_injective hinj).injOn
  have hgr := mixedPred_graph_finConj eIH eJH (PointMapDefinable.keepTags (H := H) hdef)
  let N₀ : Set (SortedAssignment (CanonicalSort O) (MixedVariables n (Fin R))) :=
    {x | mixedPoint (x .vf) (τ (x .rv)) ∈ N}
  have hN₀ : SortedDefinableOver M₀ S.carrier N₀ :=
    ((MixedPred.of_set hN).comap id fun i => eIH (Sum.inl (eI.symm i))).to_set
  have hN₀k : VFDimLT N₀ n := vfDimLT_of_interior_fiber fun y => by
    have e : sortedFiber (mixedTuple '' N₀) y = sortedFiber (mixedTuple '' N) (τ y) := by
      ext a
      change (a, y) ∈ mixedTuple '' N₀ ↔ (a, τ y) ∈ mixedTuple '' N
      rw [mem_mixedTuple_image_iff, mem_mixedTuple_image_iff]
      rfl
    rw [e]
    exact IntegrationTCVF.Section3.interior_fiber_eq_empty_of_vfDimLT hNk _
  refine isUnimodularOn_of_jacobianOne (fun _ => Iff.rfl) (fun _ => Iff.rfl)
    IntegrationTCVF.Section4.mixedPred_true.to_set
    (mixedPred_image hgr).to_set hinj' rfl hgr
    (EssentialBijection.ofInjOn_jacobianOne I reg _ _ _ _ _ _ _ hN₀ hN₀k
      fun a t _ haN _ _ _ _ J hJ => ?_)
  obtain ⟨J₀, hJ₀, h1⟩ := hJN ⟨mixedPoint a (τ t), trivial⟩ haN
  have e : (fun a' => (finConj eIH eJH (mapKeepingTags (H := H) f) (a', t)).1) =
      fun a' => (finConj eI eJ f (a', τ t)).1 := by
    funext a'
    simp only [finConj, recode, mapKeepingTags, τ]
    congr 3
    funext i
    simp
  rw [e] at hJ
  rw [EssentialBijection.ofInjOn_jacobian_eq _ _ _ _ _ _ _ hJ₀ hJ]
  simpa using h1.symm

/-- A map that is unimodular on the whole space is unimodular on the image of a definable
injection. -/
theorem PrepUnimodularOn.image_mono {S : SortedSubstructure M₀} (Idim : VFDimensionInputs S)
    (reg : VFRegularity S) {n : ℕ} {I₀ J T : Type} [Finite I₀]
    {g : (Fin n → K) × (J → RV0 O) → (Fin n → K) × (T → RV0 O)}
    (hg : PrepUnimodularOn (L := L) (P := P) S univ g)
    {f : (Fin n → K) × (I₀ → RV0 O) → (Fin n → K) × (J → RV0 O)} (hf : PointMapDefinable M₀ S f) :
    PrepUnimodularOn (L := L) (P := P) S (f '' univ) g :=
  hg.mono Idim reg (fun r e => by
    rw [← finConj_image (Finite.equivFin I₀) e, recode_image_univ]
    exact mixedPred_image (mixedPred_graph_finConj _ e hf)) (subset_univ _)

set_option maxHeartbeats 1600000 in
/-- The definable injection of `preparedMap_of_definable` can be taken unimodular and
realized by a special chain with definable steps. The induction on field arity composes a
one-coordinate preparation and two preparations of smaller arity. -/
theorem preparedMap_of_definable_unimodular {S : SortedSubstructure M₀}
    (Idim : VFDimensionInputs S) (reg : VFRegularity S)
    (minusOne : L.Term Empty) (hm : minusOne.realize (Empty.elim : Empty → K) = -1)
    (F : FieldTerms (convexLanguage L))
    (hF : letI := convexStructure O L; InterpretsFieldTerms (K := K) F)
    (sat : ∀ n (I : Type), Finite I →
      RealizesFinitelySatisfiableTypes M₀ (WithBase S.carrier (VerticalPairVariables n I))
        (BaseAssignments S.carrier (VerticalPairVariables n I)))
    (immediate : ∀ n (b : Fin n → K) (x y : K),
      let B := SortedStructure.termGenerated M₀ (centerAssignment O hO.out P S b)
      (∀ c : B.carrier .vf, rv O (x - c.val) = rv O (y - c.val)) →
      SameUnaryType M₀ (B.carrier .vf) x y)
    {n : ℕ} {I J : Type} [Finite I] [Finite J]
    (G : PointTests O n I J) (hG : PointTestsDefinable M₀ S G) :
    ∃ Q : PreparedMap M₀ S G, SpecialChain O (Fin n) Set.univ Q.map ∧
      PrepUnimodularOn (L := L) (P := P) S univ Q.map ∧
      ∃ len, DefinableSpecialChainOfLength O hO.out P S n len univ Q.map := by
  induction n generalizing I J with
  | zero => exact ⟨PreparedMap.zero G, .id univ, prepUnimodularOn_id Idim reg, 0, .id univ⟩
  | succ n ih =>
    obtain ⟨m, terms, ht, hmap, _⟩ := uniform_vertical_preparation O hO.out P S minusOne hm F hF
      (sat n (I ⊕ J) inferInstance) (immediate n) (verticalForm O G)
      (verticalForm_definable O hO.out P S hG)
    let cs := List.ofFn (id : Fin m → Fin m)
    let center := centerValues O hO.out P S terms
    let Q (b : Fin n → K) := centerPreparation (O := O) (center b) cs
    have hhead : PointMapDefinable M₀ S (headMap (I := I) Q) := headMap_definable Q hmap
    have hdiff := centerDifferences_test_definable (I := I) O hO.out P S minusOne hm F hF terms
    obtain ⟨first, -, firstUni, firstLen, firstChain⟩ := ih _ hdiff
    let := first.finiteTags
    have hdG := descendedTest_definable O hO.out P S hG center cs hmap
    have hdU := descendedTest_definable O hO.out P S
      (PointTestsDefinable.univ (M := M₀) (S := S) (n := n+1) (I := I) (J := J)) center cs hmap
    have htailG := transportedTailTest_definable Q first.map hdG first.definable
    have htailU := transportedTailTest_definable Q first.map hdU first.definable
    have hflag := flagTests_definable hO.out P S htailU htailG
    obtain ⟨last, -, lastUni, lastLen, lastChain⟩ := ih _ hflag
    let := last.finiteTags
    have hLead (b : Fin n → K) (t : PreparationLabels O (RV0 O) cs.length) :
        (Q b).lead t = encodeHistory O cs.length t (lastIndex cs.length) := by
      have h := lead_decode_history O (center b ∘ some) cs (encodeHistory O cs.length t)
      rw [decode_encode_history] at h
      exact h
    have hconst (b : Fin n → K) (x y : K) (ξ : I → RV0 O) (s : J → RV0 O)
        (he : (Q b).label x = (Q b).label y) :
        (((Fin.cons x b, ξ),s) ∈ G ↔ ((Fin.cons y b, ξ),s) ∈ G) :=
      ht b x y (Sum.elim ξ s) he
    have hHeadFinite : FiniteFieldPreimages (headMap (I := I) Q) :=
      FiniteFieldPreimages.head Q (fun b =>
        UnaryPreparation.finite_prepared_offsets (O := O) (center b ∘ some) cs)
    have hprefix (ds : List (Fin m)) : PointMapDefinable M₀ S
        (headMap (I := I) (fun b => centerPreparation (O := O) (center b) ds)) :=
      headMap_definable _ (preparationGraph_of_terms O hO.out P S F minusOne hm hF terms ds)
    have hchain := definableSpecialSuccessor center first cs (fun _ => rfl) hprefix
      firstChain lastChain
    refine ⟨PreparedMap.successor Q first.map G first.definable first.injective
      first.finiteFieldPreimages first.oldIndex first.oldAux hhead hHeadFinite
      (lastIndex cs.length) hLead hconst last,
      hchain.toChainOfLength.toChain, ?_, firstLen + cs.length + lastLen, hchain⟩
    -- the map is `liftTail last ∘ liftTail (keepTags first) ∘ head`
    have hKeepDef := (PointMapDefinable.keepTags (H := HistoryIndex cs.length)
      first.definable).liftTail
    have hHead := prepUnimodularOn_headMap (L := L) (P := P) Idim reg Q hhead
    have hKeep := ((firstUni.keepTags (H := HistoryIndex cs.length) Idim reg first.definable
      first.injective).liftTail Idim reg (first.definable.keepTags)
      (mapKeepingTags_injective first.injective))
    have hLast := lastUni.liftTail Idim reg last.definable last.injective
    exact (hHead.comp Idim reg (hKeep.image_mono Idim reg hhead)).comp Idim reg
      (hLast.image_mono Idim reg (hhead.comp hKeepDef))

end IntegrationTCVF.Section4
