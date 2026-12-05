module

public import TCVFSection5.IntegralsChangeVariables
public import TCVFSection5.MainTheoremsAux
import all TCVFSection5.IntegralsChangeVariables
import all TCVFSection5.MainTheoremsAux
import all TCVFSection4.DiamondComposition
import all TCVFSection4.GammaDiamond

/-! Proper Jacobian transformations and the diamond morphisms of their lifted forms. -/

public section
noncomputable section

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}
  {F : OrderedFieldTerms L} {n k m r s : ℕ}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Pt[" n ", " r "]" => (Fin n → K) × (Fin r → RV0 O)

attribute [local instance] Preorder.topology

private def passiveMap (f : Pt[n, r] → Pt[n, s]) {l m : ℕ} :
    Pt[n + l, r + m] → Pt[n + l, s + m] :=
  pointProductMap f id

private def passiveField (f : Pt[n, r] → Pt[n, s]) (t : Fin r → RV0 O)
    (a : Fin (n + k) → K) : Fin (n + k) → K :=
  combine (f (a ∘ Fin.castAdd k, t)).1 (a ∘ Fin.natAdd n)

private def carriedPoint (f : Pt[n, r] → Pt[n, s]) (p : Pt[n + k, r + m]) :
    Pt[n + k, m] :=
  (passiveField f (productLeft p).2 p.1, (productRight p).2)

private def carriedSet (U : Set Pt[n, r]) (Y : Set Pt[n + k, m])
    (f : Pt[n, r] → Pt[n, s]) : Set Pt[n + k, r + m] :=
  {p | productLeft p ∈ U ∧ carriedPoint f p ∈ Y}

private theorem carriedSet_definable
    {U : Set Pt[n, r]} {Y : Set Pt[n + k, m]} {f : Pt[n, r] → Pt[n, s]}
    (hf : MixedPred (O := O) (J := L) (P := P) S (GraphOn U f))
    (hY : MixedPred S (fun a t => (a, t) ∈ Y)) :
    MixedPred S (fun a t => (a, t) ∈ carriedSet U Y f) := by
  let ρ : Fin (n + k) → Fin (n + k) ⊕ Fin n :=
    Fin.addCases Sum.inr (Sum.inl ∘ Fin.natAdd n)
  refine (((hf.comap (Sum.map (Fin.castAdd k) id) (Sum.map (Fin.castAdd m) id)).and
    (hY.comap ρ (Sum.inl ∘ Fin.natAdd r))).exists_mixed).congr fun a t => ?_
  have he (b : Fin n → K) : Sum.elim a b ∘ ρ = combine b (a ∘ Fin.natAdd n) := by
    funext i
    exact Fin.addCases (fun j => by simp [ρ, Function.comp_apply, combine_castAdd])
      (fun j => by simp [ρ, Function.comp_apply, combine_natAdd]) i
  change (∃ b u, (productLeft (a, t) ∈ U ∧ f (productLeft (a, t)) = (b, u)) ∧
      (Sum.elim a b ∘ ρ, (productRight (a, t)).2) ∈ Y) ↔
    productLeft (a, t) ∈ U ∧ carriedPoint f (a, t) ∈ Y
  constructor
  · rintro ⟨b, u, ⟨hp, h⟩, hy⟩
    have h' : (f (productLeft (a, t))).1 = b := congrArg Prod.fst h
    rw [he, ← h'] at hy
    exact ⟨hp, hy⟩
  · rintro ⟨hp, hy⟩
    exact ⟨_, _, ⟨hp, rfl⟩, (he _).symm ▸ hy⟩

private abbrev carriedObj {s : ℕ} (X : MuVFObject M₀ S n) (Y : MuVFObject M₀ S (n + k))
    (f : Pt[n, X.rvArity] → Pt[n, s])
    (hf : MixedPred S (GraphOn (fromSorted X.carrier) f)) (j : Fin Y.rvArity)
    (hj : ∀ p ∈ fromSorted Y.carrier, p.2 j ≠ 0) : MuVFObject M₀ S (n + k) where
  rvArity := X.rvArity + Y.rvArity
  carrier := {p | mixedTuple p ∈ carriedSet (fromSorted X.carrier) (fromSorted Y.carrier) f}
  definable := (carriedSet_definable (Y := fromSorted Y.carrier) hf (MixedPred.of_set Y.definable)).to_set
  dimension := vfDimension_le_arity _
  finiteFibers a := by
    let A := {u | (a ∘ Fin.castAdd k, u) ∈ fromSorted X.carrier}
    let B u := {v | (passiveField f u a, v) ∈ fromSorted Y.carrier}
    have hA : A.Finite := (X.finiteFibers _).subset fun u hu =>
      (IntegrationTCVF.Section4.mem_mixedTuple_image_iff _ _).mpr hu
    have hB u : (B u).Finite := (Y.finiteFibers _).subset fun v hv =>
      (IntegrationTCVF.Section4.mem_mixedTuple_image_iff _ _).mpr hv
    refine (hA.biUnion (fun u _ => (hB u).image (combine u))).subset fun t ht => ?_
    have h := (IntegrationTCVF.Section4.mem_mixedTuple_image_iff _ _).mp ht
    exact mem_iUnion₂.mpr ⟨t ∘ Fin.castAdd Y.rvArity, h.1,
      t ∘ Fin.natAdd X.rvArity, h.2, combine_eta _⟩
  form p := MuVFObject.formExt X (productLeft (mixedTuple p.val)) * p.val .rv (Fin.natAdd X.rvArity j)
  form_ne_zero p := mul_ne_zero
    (by rw [MuVFObject.formExt_of_mem X p.property.1]; exact X.form_ne_zero _)
    (hj _ p.property.2)
  form_graph := by
    let m := X.rvArity + Y.rvArity
    let ρ : Fin X.rvArity ⊕ Fin 1 → (Fin m ⊕ Fin 1) ⊕ Fin 1 :=
      Sum.elim (Sum.inl ∘ Sum.inl ∘ Fin.castAdd Y.rvArity) Sum.inr
    let Q (a : Fin (n + k) → K) (t : Fin m → RV0 O) (u : RV0 O) :=
      (a, t) ∈ carriedSet (fromSorted X.carrier) (fromSorted Y.carrier) f ∧
      u = MuVFObject.formExt X (productLeft (a, t)) * t (Fin.natAdd X.rvArity j)
    have hC := (carriedSet_definable (Y := fromSorted Y.carrier) hf (MixedPred.of_set Y.definable)).comap
      (id : Fin (n + k) → Fin (n + k)) (Sum.inl : Fin m → Fin m ⊕ Fin 1)
    have hω := (MuVFObject.mixedPred_formExt X).comap (Fin.castAdd k) ρ
    have hmul := DefFnRep.mixedOfRV (I := Fin (n + k))
      (isRVSet_mul (S := S) (Sum.inr (0 : Fin 1))
        (Sum.inl (Sum.inl (Fin.natAdd X.rvArity j))) (Sum.inl (Sum.inr (0 : Fin 1))))
    have hQ : MixedPred S (fun (a : Fin (n + k) → K) (t : Fin m ⊕ Fin 1 → RV0 O) =>
        Q a (t ∘ Sum.inl) (t (.inr 0))) := by
      refine (hC.and (DefFnRep.mixedExistsRV (hω.and hmul))).congr fun a t => ?_
      change ((a, t ∘ Sum.inl) ∈ carriedSet (fromSorted X.carrier) (fromSorted Y.carrier) f ∧
        (∃ u : Fin 1 → RV0 O, (productLeft (a, t ∘ Sum.inl) ∈ fromSorted X.carrier ∧
          u 0 = MuVFObject.formExt X (productLeft (a, t ∘ Sum.inl))) ∧
          t (.inr 0) = u 0 * t (.inl (Fin.natAdd X.rvArity j)))) ↔ Q a (t ∘ Sum.inl) (t (.inr 0))
      exact and_congr_right fun hc =>
        ⟨fun ⟨_, ⟨_, he⟩, hm⟩ => hm.trans (congrArg (· * _) he),
          fun h => ⟨fun _ => MuVFObject.formExt X (productLeft (a, t ∘ Sum.inl)), ⟨hc.1, rfl⟩, h⟩⟩
    exact (definableRelation_of_mixedPred_rv (Q := Q) hQ).congr fun a b =>
      ⟨fun ⟨h, he⟩ => ⟨h, he⟩, fun ⟨h, he⟩ => ⟨h, he⟩⟩

private theorem carriedObj_form {s : ℕ} (X : MuVFObject M₀ S n) (Y : MuVFObject M₀ S (n + k))
    (f : Pt[n, X.rvArity] → Pt[n, s])
    (hf : MixedPred S (GraphOn (fromSorted X.carrier) f)) (j : Fin Y.rvArity)
    (hj : ∀ p ∈ fromSorted Y.carrier, p.2 j ≠ 0)
    {p : Pt[n + k, X.rvArity + Y.rvArity]}
    (hp : p ∈ fromSorted (carriedObj X Y f hf j hj).carrier) :
    MuVFObject.formExt (carriedObj X Y f hf j hj) p =
      MuVFObject.formExt X (productLeft p) * (productRight p).2 j :=
  MuVFObject.formExt_of_mem _ hp

private theorem passiveField_cont {U : Set Pt[n, r]} {f : Pt[n, r] → Pt[n, s]}
    {t : Fin r → RV0 O} {u : Fin s → RV0 O}
    (h : ContinuousOn (fiberMap f t) (fiberDom U f t u)) :
    ContinuousOn (passiveField (k := k) f t)
      ((· ∘ Fin.castAdd k) ⁻¹' fiberDom U f t u) := by
  apply continuousOn_pi.mpr
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · have hproj : Continuous (fun (a : Fin (n + k) → K) => a ∘ Fin.castAdd k) :=
      continuous_pi fun j => continuous_apply (Fin.castAdd k j)
    have hcomp := h.comp hproj.continuousOn (mapsTo_preimage _ _)
    exact ((continuous_apply j).comp_continuousOn hcomp).congr fun _ _ => combine_castAdd _ _ _
  · exact (continuous_apply (Fin.natAdd n j)).continuousOn.congr
      fun _ _ => combine_natAdd _ _ _

private theorem properFiber_clopen (cov : CovarianceInputs (L := L) O P F)
    {U : Set Pt[n, r]} (h : IsProperInvariant O U) (t : Fin r → RV0 O) :
    IsClopen (vfFiber U t) := by
  letI properFiberOrderTopology : OrderTopology K := ⟨rfl⟩
  obtain ⟨c, hc, hcv⟩ := cov.section2.nontrivial
  obtain ⟨γ, hγ, hU⟩ := h.radius
  exact ⟨(hU t).isClosed hO.out hc hcv hγ, (hU t).isOpen hO.out hc hcv hγ⟩

private theorem carriedSet_proper (cov : CovarianceInputs (L := L) O P F)
    {U : Set Pt[n, r]} {Y : Set Pt[n + k, m]} {f : Pt[n, r] → Pt[n, s]}
    (hU : IsProperInvariant O U) (hY : IsProperInvariant O Y)
    (hf : MixedPred (O := O) (J := L) (P := P) S (GraphOn U f))
    (hYdef : MixedPred S (fun a t => (a, t) ∈ Y))
    (hc : ∀ t u, ContinuousOn (fiberMap f t) (fiberDom U f t u))
    (hcov : IsProperCovariant (L := L) O P U f) :
    IsProperInvariant O (carriedSet U Y f) := by
  let C := carriedSet U Y f
  have hbounded : IsBoundedVF O (Prod.fst '' C) := by
    obtain ⟨α, hα, hU⟩ := (isBoundedVF_iff _).mp hU.bounded
    obtain ⟨β, _, hY⟩ := (isBoundedVF_iff _).mp hY.bounded
    refine (isBoundedVF_iff _).mpr ⟨max α β, ((zero_lt_iff.mpr hα).trans_le
      (le_max_left _ _)).ne', ?_⟩
    rintro _ ⟨p, hp, rfl⟩ i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · exact (hU _ ⟨productLeft p, hp.1, rfl⟩ j).trans (le_max_left _ _)
    · have h := hY _ ⟨carriedPoint f p, hp.2, rfl⟩ (Fin.natAdd n j)
      rw [show (carriedPoint f p).1 (Fin.natAdd n j) = p.1 (Fin.natAdd n j)
        from combine_natAdd _ _ _] at h
      exact h.trans (le_max_right _ _)
  have hdb : IsDoublyBoundedRV O (Prod.snd '' C) := by
    obtain ⟨α, hα, hU⟩ := (isDoublyBoundedRV_iff _).mp hU.doublyBounded
    obtain ⟨β, hβ, hY⟩ := (isDoublyBoundedRV_iff _).mp hY.doublyBounded
    have hmin : 0 < min α β := lt_min (zero_lt_iff.mpr hα) (zero_lt_iff.mpr hβ)
    refine (isDoublyBoundedRV_iff _).mpr ⟨min α β, hmin.ne', ?_⟩
    rintro _ ⟨p, hp, rfl⟩ i
    have bound {d a : O.ValueGroup} (h : min α β ≤ d) (ha : d ≤ a ∧ a ≤ d⁻¹) :
        min α β ≤ a ∧ a ≤ (min α β)⁻¹ := ⟨h.trans ha.1, ha.2.trans (inv_anti₀ hmin h)⟩
    exact Fin.addCases
      (fun j => bound (min_le_left _ _) (hU _ ⟨productLeft p, hp.1, rfl⟩ j))
      (fun j => bound (min_le_right _ _) (hY _ ⟨carriedPoint f p, hp.2, rfl⟩ j)) i
  apply (isProperInvariant_iff_isClopen cov (MixedPred.toTop (carriedSet_definable hf hYdef))
    hbounded hdb).2
  intro t
  let t₀ := t ∘ Fin.castAdd m
  let t₁ := t ∘ Fin.natAdd r
  let src (a : Fin (n + k) → K) := a ∘ Fin.castAdd k
  let D u := src ⁻¹' fiberDom U f t₀ u
  let E := src ⁻¹' vfFiber U t₀
  let G := passiveField f t₀ ⁻¹' vfFiber Y t₁
  have hsrc : Continuous src := continuous_pi fun _ => continuous_apply _
  have hD u : IsOpen (D u) :=
    (diamond_fibers_clopen cov hcov t₀ u).1.isOpen.preimage hsrc
  have hG := properFiber_clopen cov hY t₁
  have hE := (properFiber_clopen cov hU t₀).preimage hsrc
  have hUnion : ⋃ u, D u = E := by
    ext a
    exact ⟨fun ha => (mem_iUnion.mp ha).choose_spec.1,
      fun ha => mem_iUnion.mpr ⟨(f (src a, t₀)).2, ha, rfl⟩⟩
  change IsClopen (E ∩ G)
  refine ⟨?_, ?_⟩
  · apply isOpen_compl_iff.mp
    rw [compl_inter]
    have heq : Eᶜ ∪ Gᶜ = Eᶜ ∪ (E ∩ Gᶜ) := by
      ext a
      by_cases ha : a ∈ E <;> simp [ha]
    have heq' : E ∩ Gᶜ = ⋃ u, D u ∩ Gᶜ := by rw [← hUnion, iUnion_inter]
    rw [heq, heq']
    exact hE.isClosed.isOpen_compl.union (isOpen_iUnion fun u =>
      (passiveField_cont (hc t₀ u)).isOpen_inter_preimage (hD u) hG.isClosed.isOpen_compl)
  · rw [← hUnion, iUnion_inter]
    exact isOpen_iUnion fun u => (passiveField_cont (hc t₀ u)).isOpen_inter_preimage (hD u) hG.isOpen

private theorem carriedObj_proper (cov : CovarianceInputs (L := L) O P F)
    {s : ℕ} (X : MuVFObject M₀ S n) (Y : MuVFObject M₀ S (n + k))
    (f : Pt[n, X.rvArity] → Pt[n, s]) (hf : MixedPred S (GraphOn (fromSorted X.carrier) f))
    (j : Fin Y.rvArity) (hj : ∀ p ∈ fromSorted Y.carrier, p.2 j ≠ 0)
    (hX : MuVFObject.IsProperInvariantObject X) (hY : IsProperInvariant O (fromSorted Y.carrier))
    (hc : ∀ t u, ContinuousOn (fiberMap f t) (fiberDom (fromSorted X.carrier) f t u))
    (hcov : IsProperCovariant (L := L) O P (fromSorted X.carrier) f) :
    MuVFObject.IsProperInvariantObject (carriedObj X Y f hf j hj) := by
  refine isProperInvariantObject_of_const cov _ (carriedSet_proper cov hX.1 hY hf
    (MixedPred.of_set Y.definable) hc hcov) ?_
  obtain ⟨γ, hγ, hX⟩ := diamondForm_const cov hX
  refine ⟨γ, hγ, fun p hp a ha hq => ?_⟩
  rw [carriedObj_form X Y f hf j hj hp, carriedObj_form X Y f hf j hj hq]
  exact congrArg (· * (productRight p).2 j)
    (hX _ hp.1 _ (fun i => ha (Fin.castAdd k i)))

private theorem idGraph_definable : MixedPred (O := O) (J := L) (P := P) S
    (GraphOn (univ : Set Pt[k, r]) id) := by
  refine ((MixedPred.iInter fun i : Fin k => MixedPred.eq_vf (Sum.inl i) (Sum.inr i)).and
    (MixedPred.iInter fun i : Fin r => MixedPred.eq_rv (Sum.inl i) (Sum.inr i))).congr fun a t => ?_
  simp [GraphOn, Prod.ext_iff, funext_iff, Function.comp_def]

private theorem idFiber_open (t u : Fin r → RV0 O) :
    IsOpen (fiberDom (univ : Set Pt[k, r]) id t u) := by
  by_cases he : t = u
  · have h : fiberDom (univ : Set Pt[k, r]) id t u = univ := Set.ext fun _ => by
      simp [fiberDom, he]
    exact h ▸ isOpen_univ
  · have h : fiberDom (univ : Set Pt[k, r]) id t u = ∅ := Set.ext fun _ => by
      simp [fiberDom, he]
    exact h ▸ isOpen_empty

private theorem passiveMap_left (f : Pt[n, r] → Pt[n, s]) (p : Pt[n + k, r + m]) :
    productLeft (passiveMap f p) = f (productLeft p) :=
  productLeft_join _ _

private theorem passiveMap_right (f : Pt[n, r] → Pt[n, s]) (p : Pt[n + k, r + m]) :
    productRight (passiveMap f p) = productRight p :=
  productRight_join _ _

private theorem carriedPoint_passiveMap {w : ℕ} (f : Pt[n, r] → Pt[n, s])
    (g : Pt[n, s] → Pt[n, w]) (p : Pt[n + k, r + m]) :
    carriedPoint g (passiveMap f p) = carriedPoint (g ∘ f) p := by
  have h (p : Pt[n + k, s + m]) : carriedPoint g p =
      (combine (g (productLeft p)).1 (productRight p).1, (productRight p).2) := rfl
  rw [h, passiveMap_left, passiveMap_right]
  rfl

private def carriedStep (cov : CovarianceInputs (L := L) O P F) (I : MuVFInputs S)
    {X U : MuVFObject M₀ S n} {w : ℕ} (f : DiamondStep X U)
    (Y : MuVFObject M₀ S (n + k)) (g : Pt[n, U.rvArity] → Pt[n, w])
    (hg : MixedPred S (GraphOn (fromSorted U.carrier) g))
    (hgf : MixedPred S (GraphOn (fromSorted X.carrier) (g ∘ f.map)))
    (j : Fin Y.rvArity) (hj : ∀ p ∈ fromSorted Y.carrier, p.2 j ≠ 0)
    (hX : IsProperInvariant O (fromSorted (carriedObj X Y (g ∘ f.map) hgf j hj).carrier))
    (hU : IsProperInvariant O (fromSorted (carriedObj U Y g hg j hj).carrier)) :
    DiamondStep (carriedObj X Y (g ∘ f.map) hgf j hj) (carriedObj U Y g hg j hj) := by
  let C := carriedObj X Y (g ∘ f.map) hgf j hj
  let D := carriedObj U Y g hg j hj
  let M : Pt[n + k, C.rvArity] → Pt[n + k, D.rvArity] := passiveMap f.map
  let A := pointProduct (fromSorted X.carrier) (univ : Set Pt[k, Y.rvArity])
  have hCA : fromSorted C.carrier ⊆ A := fun _ h => ⟨h.1, mem_univ _⟩
  have hi : InjOn M A := pointProductMap_injOn f.injOn (injOn_id _)
  have hfU : BijOn f.map (fromSorted X.carrier) (fromSorted U.carrier) :=
    f.image ▸ f.injOn.bijOn_image
  have hto : MapsTo M (fromSorted C.carrier) (fromSorted D.carrier) := by
    intro p hp
    change productLeft (M p) ∈ fromSorted U.carrier ∧
      carriedPoint g (M p) ∈ fromSorted Y.carrier
    rw [show M = passiveMap f.map from rfl, passiveMap_left, carriedPoint_passiveMap]
    exact ⟨hfU.mapsTo hp.1, hp.2⟩
  have himg : M '' fromSorted C.carrier = fromSorted D.carrier := by
    refine subset_antisymm (image_subset_iff.mpr hto) ?_
    intro p hp
    obtain ⟨x, hx, he⟩ := hfU.surjOn hp.1
    change f.map x = productLeft p at he
    let q := productJoin x (productRight p)
    have hpq : M q = p := by
      change productJoin (f.map (productLeft q)) (productRight q) = p
      rw [show productLeft q = x from productLeft_join _ _,
        show productRight q = productRight p from productRight_join _ _, he, productJoin_eta]
    refine ⟨q, ⟨productLeft_join x (productRight p) ▸ hx, ?_⟩, hpq⟩
    have h : carriedPoint g (M q) ∈ fromSorted Y.carrier := hpq.symm ▸ hp.2
    rw [show M = passiveMap f.map from rfl, carriedPoint_passiveMap] at h
    exact h
  have hG₀ : MixedPred S (GraphOn A M) := pointProductMap_graph f.graph idGraph_definable
  have hG : MixedPred S (GraphOn (fromSorted C.carrier) M) := by
    refine (((MixedPred.of_set C.definable).comap Sum.inl Sum.inl).and hG₀).congr fun _ _ =>
      ⟨fun ⟨h, _, he⟩ => ⟨h, he⟩, fun ⟨h, he⟩ => ⟨h, hCA h, he⟩⟩
  have hc₀ : ∀ t u, ContinuousOn (fiberMap M t) (fiberDom A M t u) :=
    pointProductMap_cont f.cont (fun _ _ => continuous_id.continuousOn)
  have hd t u : fiberDom (fromSorted C.carrier) M t u =
      fiberDom A M t u ∩ vfFiber (fromSorted C.carrier) t :=
    Set.ext fun _ => ⟨fun h => ⟨⟨hCA h.1, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩
  have hr t u : fiberRan (fromSorted C.carrier) M t u =
      fiberRan A M t u ∩ vfFiber (fromSorted D.carrier) u := by
    ext b
    constructor
    · rintro ⟨a, ha, hab⟩
      have h : M (a, t) = (b, u) := Prod.ext hab ha.2
      exact ⟨⟨a, ⟨hCA ha.1, ha.2⟩, hab⟩, show (b, u) ∈ fromSorted D.carrier from h ▸ hto ha.1⟩
    · rintro ⟨⟨a, ha, hab⟩, hD⟩
      have h : M (a, t) = (b, u) := Prod.ext hab ha.2
      obtain ⟨p, hp, he⟩ := himg.symm.subset hD
      have hap := hi ha.1 (hCA hp) (h.trans he.symm)
      exact ⟨a, ⟨hap.symm ▸ hp, ha.2⟩, hab⟩
  have hd₀ t u : IsOpen (fiberDom A M t u) := by
    unfold A M passiveMap
    rw [pointProductMap_fiberDom]
    exact ((diamond_fibers_clopen cov f.covariant _ _).1.isOpen.preimage
      (continuous_pi fun _ => continuous_apply _)).inter
      ((idFiber_open _ _).preimage (continuous_pi fun _ => continuous_apply _))
  have hr₀ t u : IsOpen (fiberRan A M t u) := by
    unfold A M passiveMap
    rw [pointProductMap_fiberRan]
    exact ((diamond_fibers_clopen cov f.covariant _ _).2.isOpen.preimage
      (continuous_pi fun _ => continuous_apply _)).inter
      ((show IsOpen (fiberRan (univ : Set Pt[k, Y.rvArity]) id _ _) by
        change IsOpen (id '' fiberDom (univ : Set Pt[k, Y.rvArity]) id _ _)
        rw [image_id]
        exact idFiber_open _ _).preimage (continuous_pi fun _ => continuous_apply _))
  have hc t u : ContinuousOn (fiberMap M t) (fiberDom (fromSorted C.carrier) M t u) :=
    (hc₀ t u).mono fun _ h => ⟨hCA h.1, h.2⟩
  have hunary : IsUnaryStepOn (fromSorted C.carrier) M := by
    have h := pointProductMap_unaryLeft (B := (univ : Set Pt[k, Y.rvArity]))
      f.unary (show FieldFixedOn _ id from fun _ _ => rfl)
    rcases h with ⟨i, h⟩ | h
    · exact Or.inl ⟨i, fun _ hx => h _ (hCA hx)⟩
    · exact Or.inr fun _ hx => h _ (hCA hx)
  refine ⟨M, hunary, hi.mono hCA, himg, hG, hc, ?_, ?_⟩
  · obtain ⟨M', hM', _, hMdef⟩ := gammaDiamond_total_map cov.section2.terms hG
    apply diamond_covariant_of_eqOn hM'
    refine isProperCovariant_of_bijective cov (MixedPred.toTop (MixedPred.of_set C.definable))
      hMdef hX hU (hM'.image_eq.trans himg) ((hi.mono hCA).congr hM'.symm)
      (fun t u => ?_) (fun t u => ?_) (fun t u => ?_)
    · obtain ⟨he, hh, _⟩ := diamond_fiber_eqOn hM' t u
      exact he ▸ (hc t u).congr hh
    · rw [(diamond_fiber_eqOn hM' t u).1, hd]
      exact (hd₀ t u).inter (properFiber_clopen cov hX _).isOpen
    · rw [(diamond_fiber_eqOn hM' t u).2.2, hr]
      exact (hr₀ t u).inter (properFiber_clopen cov hU _).isOpen
  · obtain ⟨N, hN, hNk, hJ⟩ := diamond_regular_jacobian I (rv O) X.definable U.definable
      f.injOn f.image f.graph f.jacobian
    let Z : MixedSet O k Y.rvArity := univ
    have hZ : SortedDefinableOver M₀ S.carrier Z := by
      simpa [Z] using (sortedDefinableOver_empty (S := S) (k := k) (r := Y.rvArity)).compl
    refine ⟨mixedProd N Z, mixedProd_definable hN hZ,
      vfDimLT_mixedProd_left Z hNk, fun p hp hpN J hJp => ?_⟩
    let q : Pt[n + k, C.rvArity] := (p .vf, p .rv)
    have hq : q ∈ fromSorted C.carrier := (mem_fromSorted_iff p).mp hp
    have hp₀ : mixedLeft p ∈ X.carrier := by
      have hm : mixedPoint (productLeft q).1 (productLeft q).2 ∈ X.carrier := hq.1
      rwa [productLeft_mixedPoint, show mixedPoint q.1 q.2 = p from mixedPoint_eta p] at hm
    obtain ⟨J₀, _, hJ₀, hweight⟩ := hJ ⟨mixedLeft p, hp₀⟩
      (fun hp₀N => hpN ⟨hp₀N, mem_univ _⟩)
    have hId : HasVFJacobianAt (fun x => x) (p .vf ∘ Fin.natAdd n) (1 : K) := by
      simpa using hasVFJacobianAt_perm (1 : Equiv.Perm (Fin k)) (p .vf ∘ Fin.natAdd n)
    change HasVFJacobianAt (fun a => (f.map (a, p .rv ∘ Fin.castAdd Y.rvArity)).1)
      (p .vf ∘ Fin.castAdd k) J₀ at hJ₀
    have he := hasVFJacobianAt_combine hJ₀ hId
    rw [mul_one, combine_eta] at he
    have he' : HasVFJacobianAt (fun a => (M (a, p .rv)).1) (p .vf) J₀ := he
    rw [hasVFJacobianAt_unique hJp he', carriedObj_form X Y _ hgf j hj hq,
      carriedObj_form U Y g hg j hj (hto hq), show M = passiveMap f.map from rfl,
      passiveMap_left, passiveMap_right]
    change MuVFObject.formExt X ((mixedLeft p) .vf, (mixedLeft p) .rv) * _ = _
    rw [hweight]
    have hleft : ((mixedLeft p) .vf, (mixedLeft p) .rv) = productLeft q := rfl
    rw [hleft]
    exact mul_right_comm (G := RV0 O) _ _ _

private abbrev carry (cov : CovarianceInputs (L := L) O P F)
    {X U : MuVFObject M₀ S n} {f} (p : DiamondChain X U f)
    (Y : MuVFObject M₀ S (n + k)) (hY : IsProperInvariant O (fromSorted Y.carrier))
    (j : Fin Y.rvArity) (hj : ∀ p ∈ fromSorted Y.carrier, p.2 j ≠ 0) :
    (muVFDiamond S).Obj (n + k) :=
  let h := IsDiamondChange.chain_geometry cov p
  ⟨carriedObj X Y f h.1 j hj, carriedObj_proper cov X Y f h.1 j hj
    (DiamondHom.source_isProperInvariantObject ⟨f, p⟩) hY h.2.1 h.2.2⟩

private theorem carry_cls_eq (cov : CovarianceInputs (L := L) O P F) (I : MuVFInputs S)
    {X U : MuVFObject M₀ S n} {f} (p : DiamondChain X U f)
    (Y : MuVFObject M₀ S (n + k)) (hY : IsProperInvariant O (fromSorted Y.carrier))
    (j : Fin Y.rvArity) (hj : ∀ p ∈ fromSorted Y.carrier, p.2 j ≠ 0) :
    (muVFDiamond S).cls (carry cov p Y hY j hj) =
      (muVFDiamond S).cls (carry cov (.refl U (IsDiamondChange.chain_target_proper p)) Y hY j hj) := by
  induction p with
  | refl => rfl
  | @cons X Z U g hX f q ih =>
    refine (GradedScissors.cls_eq_of_iso (C := muVFDiamond S) ?_).trans ih
    exact ⟨carriedStep cov I f Y g (IsDiamondChange.chain_geometry cov q).1
      (IsDiamondChange.chain_geometry cov (.cons hX f q)).1 j hj
      (carry cov (.cons hX f q) Y hY j hj).2.1 (carry cov q Y hY j hj).2.1⟩

private def relabelFormStep (cov : CovarianceInputs (L := L) O P F)
    {X U : MuVFObject M₀ S n}
    (hX : IsProperInvariant O (fromSorted X.carrier)) (hU : IsProperInvariant O (fromSorted U.carrier))
    {f : Pt[n, X.rvArity] → Pt[n, U.rvArity]}
    (hfixed : ∀ x, (f x).1 = x.1)
    (hf : BijOn f (fromSorted X.carrier) (fromSorted U.carrier))
    {Q : (Fin X.rvArity → RV0 O) → (Fin U.rvArity → RV0 O) → Prop}
    (hQ : isRVSet M₀ S {t : Fin X.rvArity ⊕ Fin U.rvArity → RV0 O | Q (t ∘ Sum.inl) (t ∘ Sum.inr)})
    (hmem : ∀ a t u, (a, t) ∈ fromSorted X.carrier → (a, u) ∈ fromSorted U.carrier →
      ((f (a, t)).2 = u ↔ Q t u))
    (hform : ∀ x ∈ fromSorted X.carrier, MuVFObject.formExt X x = MuVFObject.formExt U (f x)) :
    DiamondStep X U := by
  have hv : MixedPred (O := O) (J := L) (P := P) S (R := Fin X.rvArity ⊕ Fin U.rvArity)
      (fun (a : Fin n ⊕ Fin n → K) _ => a ∘ Sum.inl = a ∘ Sum.inr) :=
    (MixedPred.iInter fun i : Fin n => MixedPred.eq_vf (Sum.inl i) (Sum.inr i)).congr
      fun _ _ => funext_iff.symm
  have hG : MixedPred S (GraphOn (fromSorted X.carrier) f) := by
    refine ((((MixedPred.of_set X.definable).comap Sum.inl Sum.inl).and
      ((MixedPred.of_set U.definable).comap Sum.inr Sum.inr)).and
        (hv.and (DefFnRep.mixedOfRV hQ))).congr fun a t => ?_
    change (((a ∘ Sum.inl, t ∘ Sum.inl) ∈ fromSorted X.carrier ∧
      (a ∘ Sum.inr, t ∘ Sum.inr) ∈ fromSorted U.carrier) ∧
      a ∘ Sum.inl = a ∘ Sum.inr ∧ Q (t ∘ Sum.inl) (t ∘ Sum.inr)) ↔
      (a ∘ Sum.inl, t ∘ Sum.inl) ∈ fromSorted X.carrier ∧
        f (a ∘ Sum.inl, t ∘ Sum.inl) = (a ∘ Sum.inr, t ∘ Sum.inr)
    constructor
    · rintro ⟨⟨hx, hu⟩, ha, ht⟩
      exact ⟨hx, Prod.ext ((hfixed _).trans ha) ((hmem _ _ _ hx (ha.symm ▸ hu)).mpr ht)⟩
    · rintro ⟨hx, he⟩
      have ha : a ∘ Sum.inl = a ∘ Sum.inr := (hfixed _).symm.trans (congrArg Prod.fst he)
      have hu := he ▸ hf.mapsTo hx
      exact ⟨⟨hx, hu⟩, ha, (hmem _ _ _ hx (ha.symm ▸ hu)).mp (congrArg Prod.snd he)⟩
  have hd t u : IsOpen (fiberDom (fromSorted X.carrier) f t u) := by
    by_cases h : Q t u
    · have he : fiberDom (fromSorted X.carrier) f t u =
          vfFiber (fromSorted X.carrier) t ∩ vfFiber (fromSorted U.carrier) u := by
        ext a
        exact ⟨fun ⟨ha, he⟩ => ⟨ha, show (a, u) ∈ fromSorted U.carrier from
            (show f (a, t) = (a, u) from Prod.ext (hfixed (a, t)) he) ▸ hf.mapsTo ha⟩,
          fun ⟨ha, hb⟩ => ⟨ha, (hmem _ _ _ ha hb).mpr h⟩⟩
      rw [he]
      exact (properFiber_clopen cov hX _).isOpen.inter (properFiber_clopen cov hU _).isOpen
    · have he : fiberDom (fromSorted X.carrier) f t u = ∅ :=
        Set.eq_empty_of_forall_notMem fun a ⟨ha, he⟩ =>
          h ((hmem a t u ha
            ((show f (a, t) = (a, u) from Prod.ext (hfixed (a, t)) he) ▸ hf.mapsTo ha)).mp he)
      rw [he]
      exact isOpen_empty
  have hc t u : ContinuousOn (fiberMap f t) (fiberDom (fromSorted X.carrier) f t u) :=
    continuousOn_id.congr fun a _ => hfixed (a, t)
  have hr t u : IsOpen (fiberRan (fromSorted X.carrier) f t u) :=
    by
      change IsOpen ((fun a => (f (a, t)).1) '' fiberDom (fromSorted X.carrier) f t u)
      rw [image_congr (g := id) (fun a (_ : a ∈ fiberDom (fromSorted X.carrier) f t u) => hfixed (a, t)), image_id]
      exact hd t u
  have hcov : IsProperCovariant (L := L) O P (fromSorted X.carrier) f := by
    obtain ⟨F', hF', _, hdef⟩ := gammaDiamond_total_map cov.section2.terms hG
    apply diamond_covariant_of_eqOn hF'
    refine isProperCovariant_of_bijective cov (MixedPred.toTop (MixedPred.of_set X.definable))
      hdef hX hU (hF'.image_eq.trans hf.image_eq) (hf.injOn.congr hF'.symm)
      (fun t u => ?_) (fun t u => ?_) (fun t u => ?_)
    · obtain ⟨he, hm, _⟩ := diamond_fiber_eqOn hF' t u
      exact he ▸ (hc t u).congr hm
    · exact (diamond_fiber_eqOn hF' t u).1.symm ▸ hd t u
    · exact (diamond_fiber_eqOn hF' t u).2.2.symm ▸ hr t u
  exact ⟨f, Or.inr fun x _ => hfixed x, hf.injOn, hf.image_eq, hG, hc, hcov,
    ∅, sortedDefinableOver_empty, vfDimLT_empty n, fun p hp _ J hJ => by
      rw [jacobian_eq_one_of_eqOn_id isOpen_univ (mem_univ (p .vf))
        (fun a _ => hfixed (a, p .rv)) hJ, map_one, mul_one (M := RV0 O)]
      exact hform _ ((mem_fromSorted_iff p).mp hp)⟩

/-- The proper chain of the base change acts on the sharp lifts of a formed pair, carrying
the lifted heads and the tags of the output chart along each step. -/
theorem ContractionPair.sharp_cls_eq_of_diamondChange
    (cov : CovarianceInputs (L := L) O P F) (I : MuVFInputs S) (U V : ContractionPair S n m k)
    {A B : Set (Fin n → K)} (φ : DefFnBijection S B A) (σ : DefFnWeight S B)
    (hd : IsDiamondChange φ σ)
    (hpU : MuVFObject.IsProperInvariantObject U.sharp)
    (hpV : MuVFObject.IsProperInvariantObject V.sharp)
    (hV : ∀ p ∈ V.carrier, p.1 ∈ A)
    (hU : ∀ b t, (b, t) ∈ U.carrier ↔ b ∈ B ∧ (φ.map b, t) ∈ V.carrier)
    (hform : ∀ b t, (b, t) ∈ U.carrier → U.form (b, t) = V.form (φ.map b, t) * σ.val b) :
    (muVFDiamond S).cls ⟨U.sharp, hpU⟩ = (muVFDiamond S).cls ⟨V.sharp, hpV⟩ := by
  obtain ⟨f, hf⟩ := hd
  let j := Fin.last m
  have hj : ∀ p ∈ fromSorted V.sharp.carrier, p.2 j ≠ 0 :=
    fun _ hp => V.graphFamily_form_ne_zero hp.1
  let X := carry cov f.chain V.sharp hpV.1 j hj
  let Y := carry cov (.refl φ.targetWeight.object (IsDiamondChange.chain_target_proper f.chain))
    V.sharp hpV.1 j hj
  let src (a : Fin (n + k) → K) := a ∘ Fin.castAdd k
  let tail (t : Fin (0 + (m + 1)) → RV0 O) : Fin (m + 1) → RV0 O := t ∘ Fin.natAdd 0
  have hC (a : Fin (n + k) → K) (t : Fin X.1.rvArity → RV0 O) :
      (a, t) ∈ fromSorted X.1.carrier ↔
      (src a, Fin.init (tail t)) ∈ U.carrier ∧
      (∀ i : Fin k, rv O (a (Fin.natAdd n i)) = Fin.init (tail t) (Fin.castLE U.head.le i)) ∧
      tail t j = V.form (φ.map (src a), Fin.init (tail t)) := by
    change (src a ∈ B ∧ (combine (f.map (src a, t ∘ Fin.castAdd (m + 1))).1
      (a ∘ Fin.natAdd n), tail t) ∈ fromSorted V.sharp.carrier) ↔ _
    by_cases hb : src a ∈ B
    · have he : (f.map (src a, t ∘ Fin.castAdd (m + 1))).1 = φ.map (src a) :=
        have he₀ : t ∘ Fin.castAdd (m + 1) = (Fin.elim0 : Fin 0 → RV0 O) :=
          funext fun i => i.elim0
        he₀.symm ▸ hf _ hb
      rw [he, ContractionPair.mem_sharp_change V, combine_comp_castAdd, hU]
      simp only [hb, true_and, combine_natAdd, j, Function.comp_apply]
    · rw [hU]
      simp only [hb, false_and]
  let u (p : Pt[n + k, X.1.rvArity]) : Pt[n + k, m + 1] :=
    (p.1, Fin.snoc (Fin.init (tail p.2)) (U.form (src p.1, Fin.init (tail p.2))))
  have hu₀ (p : Pt[n + k, X.1.rvArity]) : Fin.init (u p).2 = Fin.init (tail p.2) :=
    Fin.init_snoc _ _
  have hu₁ (p : Pt[n + k, X.1.rvArity]) :
      (u p).2 j = U.form (src p.1, Fin.init (tail p.2)) :=
    Fin.snoc_last (α := fun _ => RV0 O) _ _
  have huMap : MapsTo u (fromSorted X.1.carrier) (fromSorted U.sharp.carrier) := by
    rintro ⟨a,t⟩ ht
    obtain ⟨hu, hh, _⟩ := (hC a t).mp ht
    apply (ContractionPair.mem_sharp_change U _ _).mpr
    change (src a, Fin.init (u (a,t)).2) ∈ U.carrier ∧
      (∀ i : Fin k, rv O (a (Fin.natAdd n i)) = Fin.init (u (a,t)).2 (Fin.castLE U.head.le i)) ∧
      (u (a,t)).2 j = U.form (src a, Fin.init (u (a,t)).2)
    rw [hu₀, hu₁]
    exact ⟨hu, hh, rfl⟩
  have hu : BijOn u (fromSorted X.1.carrier) (fromSorted U.sharp.carrier) := by
    refine ⟨huMap, ?_, ?_⟩
    · rintro ⟨a,t⟩ ht ⟨b,z⟩ hz h
      have ha : a = b := congrArg Prod.fst h
      subst b
      have he := congrArg (fun p => Fin.init p.2) h
      rw [hu₀, hu₀] at he
      have hw : tail t j = tail z j := by
        rw [((hC _ _).mp ht).2.2, ((hC _ _).mp hz).2.2, he]
      have htz : tail t = tail z := by
        rw [← Fin.snoc_init_self (tail t), ← Fin.snoc_init_self (tail z), he, hw]
      exact Prod.ext rfl (funext fun i =>
        Fin.addCases (fun j : Fin 0 => j.elim0) (congrFun htz) i)
    · rintro ⟨a,t⟩ ht
      obtain ⟨ha, hh, hw⟩ := (ContractionPair.mem_sharp_change U a t).mp ht
      let z := combine (Fin.elim0 : Fin 0 → RV0 O)
        (Fin.snoc (Fin.init t) (V.form (φ.map (src a), Fin.init t)))
      have hz : tail z = Fin.snoc (Fin.init t) (V.form (φ.map (src a), Fin.init t)) :=
        combine_comp_natAdd _ _
      refine ⟨(a,z), (hC a z).mpr ?_, Prod.ext rfl ?_⟩
      · rw [hz, Fin.init_snoc, Fin.snoc_last]
        exact ⟨ha, hh, rfl⟩
      · change Fin.snoc (Fin.init (tail z)) (U.form (src a, Fin.init (tail z))) = t
        rw [hz, Fin.init_snoc, ← hw]
        exact Fin.snoc_init_self t
  let Q (t : Fin X.1.rvArity → RV0 O) (s : Fin (m + 1) → RV0 O) :=
    Fin.init (tail t) = Fin.init s
  have hQ : isRVSet M₀ S {z : Fin X.1.rvArity ⊕ Fin (m + 1) → RV0 O |
      Q (z ∘ Sum.inl) (z ∘ Sum.inr)} := by
    have h : {z : Fin X.1.rvArity ⊕ Fin (m + 1) → RV0 O | Q (z ∘ Sum.inl) (z ∘ Sum.inr)} =
        ⋂ i : Fin m, {z | z (.inl (Fin.natAdd 0 i.castSucc)) = z (.inr i.castSucc)} := by
      ext z
      simp only [mem_ofPred_eq, mem_iInter]
      exact funext_iff
    rw [h]
    exact isRVSet_iInter fun _ => isRVSet_eq _ _
  have hsource : (muVFDiamond S).cls X = (muVFDiamond S).cls ⟨U.sharp, hpU⟩ := by
    apply GradedScissors.cls_eq_of_iso (C := muVFDiamond S)
    refine ⟨relabelFormStep cov X.2.1 hpU.1 (fun _ => rfl) hu hQ (fun a t z ha hz => ?_)
      (fun p hp => ?_)⟩
    · constructor
      · intro he
        exact (hu₀ (a,t)).symm.trans (congrArg Fin.init he)
      · intro he
        have h := ((ContractionPair.mem_sharp_change U a z).mp hz).2.2
        change Fin.snoc (Fin.init (tail t)) (U.form (src a, Fin.init (tail t))) = z
        rw [he, ← h]
        exact Fin.snoc_init_self z
    · have hp₀ : productLeft p ∈ fromSorted σ.object.carrier := hp.1
      change MuVFObject.formExt X.1 p = MuVFObject.formExt U.sharp (u p)
      have huform : MuVFObject.formExt U.sharp (u p) = (u p).2 j :=
        MuVFObject.formExt_of_mem U.sharp (huMap hp)
      calc
        _ = σ.val (src p.1) * tail p.2 j :=
          (carriedObj_form σ.object V.sharp f.map (IsDiamondChange.chain_geometry cov f.chain).1 j hj hp).trans
            (congrArg (· * tail p.2 j) (MuVFObject.formExt_of_mem σ.object hp₀))
        _ = (u p).2 j := by
          obtain ⟨h, _, hw⟩ := (hC p.1 p.2).mp hp
          rw [hu₁, hw, hform _ _ h]
          exact mul_comm (G := RV0 O) _ _
        _ = _ := huform.symm
  let e : Fin V.sharp.rvArity → Fin Y.1.rvArity := Fin.natAdd 0
  have htarget (p : Pt[n + k, Y.1.rvArity]) :
      p ∈ fromSorted Y.1.carrier ↔ retainTags e p ∈ fromSorted V.sharp.carrier := by
    change (src p.1 ∈ A ∧ (combine (src p.1) (p.1 ∘ Fin.natAdd n), p.2 ∘ e) ∈
      fromSorted V.sharp.carrier) ↔ (p.1, p.2 ∘ e) ∈ fromSorted V.sharp.carrier
    rw [combine_eta]
    exact and_iff_right_of_imp fun h => hV _ ((ContractionPair.mem_sharp_change V _ _).mp h).1
  have he : BijOn (retainTags e) (fromSorted Y.1.carrier) (fromSorted V.sharp.carrier) := by
    refine ⟨fun p => (htarget p).mp, ?_, ?_⟩
    · rintro ⟨a,t⟩ _ ⟨b,u⟩ _ h
      have ha : a = b := congrArg Prod.fst h
      have ht : t ∘ e = u ∘ e := congrArg Prod.snd h
      exact Prod.ext ha (funext fun i =>
        Fin.addCases (fun j : Fin 0 => j.elim0) (congrFun ht) i)
    · intro p hp
      let q := (p.1, combine (Fin.elim0 : Fin 0 → RV0 O) p.2)
      have h : retainTags e q = p := Prod.ext rfl (combine_comp_natAdd _ _)
      exact ⟨q, (htarget q).mpr (h.symm ▸ hp), h⟩
  have hy : (muVFDiamond S).cls Y = (muVFDiamond S).cls ⟨V.sharp, hpV⟩ := by
    apply GradedScissors.cls_eq_of_iso (C := muVFDiamond S)
    refine ⟨retainTagsDiamondStep cov e Y.2.1 hpV.1 he.injOn he.image_eq (fun p hp => ?_)⟩
    have hp₀ : productLeft p ∈ fromSorted φ.targetWeight.object.carrier := hp.1
    change MuVFObject.formExt Y.1 p = MuVFObject.formExt V.sharp (retainTags e p)
    have hgraph := (IsDiamondChange.chain_geometry cov
      (.refl φ.targetWeight.object (IsDiamondChange.chain_target_proper f.chain))).1
    have hVform : MuVFObject.formExt V.sharp (retainTags e p) = (p.2 ∘ e) j :=
      MuVFObject.formExt_of_mem V.sharp (he.mapsTo hp)
    calc
      _ = 1 * (p.2 ∘ e) j :=
        (carriedObj_form φ.targetWeight.object V.sharp id hgraph j hj hp).trans
          (congrArg (· * (p.2 ∘ e) j) (MuVFObject.formExt_of_mem φ.targetWeight.object hp₀))
      _ = _ := (one_mul (M := RV0 O) _).trans hVform.symm
  exact hsource.symm.trans ((carry_cls_eq cov I f.chain V.sharp hpV.1 j hj).trans hy)

end IntegrationTCVF.Section5
