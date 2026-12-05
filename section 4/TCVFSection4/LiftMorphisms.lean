module

public import TCVFSection4.LiftJacobian

/-!
# Morphisms of lifts from maps of `VF^k`

For sets `U, V ⊆ RV^k` with the identity labels and a map `F♯` of `VF^k` that maps `U^♯`
bijectively onto `V^♯` and `rv`-contracts to `Φ`:

* `liftEssential`: the essential bijection `(a, u) ↦ (F♯(a), Φ(u))` between the lifts;
* `liftEssential_preserves`: it preserves volume forms `ω`, `σ` (read through any `χ`) when
  `ω(u) = σ(Φ(u)) · χ(J)` for every `VF`-Jacobian `J` of `F♯` at a point `a ∈ u^♯` outside a set of
  `VF`-dimension less than `k`;
* `liftHom`, `liftGammaHom`: the resulting morphisms of `μVF[k]` and `μΓVF[k]`.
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

/-- The pairs `(a, u)` of the lift of a set `U` with the identity labels: `u ∈ U`, `rv(a) = u`. -/
abbrev idLiftPairs {k : ℕ} (U : Set (Fin k → RV0 O)) : Set ((Fin k → K) × (Fin k → RV0 O)) :=
  {p | p.2 ∈ U ∧ rv O ∘ p.1 = p.2}

theorem mem_idLift_iff {S : SortedSubstructure M₀} {k : ℕ} {U : Set (Fin k → RV0 O)}
    (hU : isRVSet M₀ S U) (hUnz : ∀ x ∈ U, ∀ i, x i ≠ 0)
    (x : SortedAssignment (CanonicalSort O) (MixedVariables k (Fin k))) :
    x ∈ ObjectLift.carrier (setRVObject U hU hUnz) ↔ (x .vf, x .rv) ∈ idLiftPairs U :=
  (MuRVObject.mem_lift_iff (RVObject.withUnitForm (setRVObject U hU hUnz)) x).trans
    ⟨fun ⟨h, hl⟩ => ⟨h, hl.symm⟩, fun ⟨h, hl⟩ => ⟨h, hl.symm⟩⟩

/-- The map `(a, u) ↦ (F♯(a), Φ(u))` of lifts. -/
abbrev liftPairMap {k : ℕ} (Fs : (Fin k → K) → Fin k → K) (Φ : (Fin k → RV0 O) → Fin k → RV0 O) :
    (Fin k → K) × (Fin k → RV0 O) → (Fin k → K) × (Fin k → RV0 O) :=
  fun p => (Fs p.1, Φ p.2)

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem liftPairMap_injOn {k : ℕ} {U V : Set (Fin k → RV0 O)} {Fs : (Fin k → K) → Fin k → K}
    (Φ : (Fin k → RV0 O) → Fin k → RV0 O)
    (hbij : BijOn Fs {a | rv O ∘ a ∈ U} {b | rv O ∘ b ∈ V}) :
    InjOn (liftPairMap Fs Φ) (idLiftPairs U) := by
  rintro ⟨a, u⟩ ⟨hu, hau⟩ ⟨a', u'⟩ ⟨hu', hau'⟩ he
  have ha : a = a' := hbij.injOn (show rv O ∘ a ∈ U by rw [hau]; exact hu)
    (show rv O ∘ a' ∈ U by rw [hau']; exact hu') (congrArg Prod.fst he)
  subst ha
  exact Prod.ext rfl (hau.symm.trans hau')

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem liftPairMap_image {k : ℕ} {U V : Set (Fin k → RV0 O)} {Fs : (Fin k → K) → Fin k → K}
    {Φ : (Fin k → RV0 O) → Fin k → RV0 O}
    (hbij : BijOn Fs {a | rv O ∘ a ∈ U} {b | rv O ∘ b ∈ V})
    (hlift : ∀ a : Fin k → K, rv O ∘ a ∈ U → rv O ∘ Fs a = Φ (rv O ∘ a)) :
    liftPairMap Fs Φ '' idLiftPairs U = idLiftPairs V := by
  ext ⟨b, v⟩
  constructor
  · rintro ⟨⟨a, u⟩, ⟨hu, hau⟩, he⟩
    have hb : Fs a = b := congrArg Prod.fst he
    have hv : Φ u = v := congrArg Prod.snd he
    have hau' : rv O ∘ a = u := hau
    have haU : rv O ∘ a ∈ U := by rw [hau']; exact hu
    refine ⟨?_, ?_⟩
    · change v ∈ V
      rw [← hv, ← hau', ← hlift a haU]
      exact hbij.mapsTo haU
    · change rv O ∘ b = v
      rw [← hb, ← hv, ← hau']
      exact hlift a haU
  · rintro ⟨hv, hbv⟩
    obtain ⟨a, haU, rfl⟩ := hbij.surjOn (show rv O ∘ b ∈ V by rw [hbv]; exact hv)
    exact ⟨(a, rv O ∘ a), ⟨haU, rfl⟩, Prod.ext rfl ((hlift a haU).symm.trans hbv)⟩

theorem mixedPred_graph_liftPairMap {S : SortedSubstructure M₀} {k : ℕ} {U : Set (Fin k → RV0 O)}
    {Fs : (Fin k → K) → Fin k → K} {Φ : (Fin k → RV0 O) → Fin k → RV0 O}
    (hFs : MixedPred (O := O) (J := L) (P := P) S (I := Fin k ⊕ Fin k) (R := Empty)
      (fun v _ => v ∘ Sum.inr = Fs (v ∘ Sum.inl)))
    (hΦ : isRVSet M₀ S
      {w : Fin k ⊕ Fin k → RV0 O | w ∘ Sum.inl ∈ U ∧ w ∘ Sum.inr = Φ (w ∘ Sum.inl)}) :
    MixedPred (O := O) (J := L) (P := P) S (GraphOn (idLiftPairs U) (liftPairMap Fs Φ)) := by
  have hrv : MixedPred (O := O) (J := L) (P := P) S (I := Fin k ⊕ Fin k) (R := Fin k ⊕ Fin k)
      (fun v t => ∀ l, t (.inl l) = rv O (v (.inl l))) :=
    MixedPred.iInter fun l =>
      mixedPred_rv_eq (Sum.inl l : Fin k ⊕ Fin k) (Sum.inl l : Fin k ⊕ Fin k)
  have hF := hFs.comap (I' := Fin k ⊕ Fin k) (R' := Fin k ⊕ Fin k) id Empty.elim
  have hG := mixedPred_of_isRVSet (I := Fin k ⊕ Fin k) hΦ (id : Fin k ⊕ Fin k → Fin k ⊕ Fin k)
  refine ((hrv.and hF).and hG).congr fun v t => ?_
  constructor
  · rintro ⟨⟨hr, hv⟩, hU', ht⟩
    refine ⟨⟨hU', funext fun l => (hr l).symm⟩, Prod.ext hv.symm ht.symm⟩
  · rintro ⟨⟨hU', hr⟩, he⟩
    exact ⟨⟨fun l => (congrFun hr l).symm, (congrArg Prod.fst he).symm⟩, hU',
      (congrArg Prod.snd he).symm⟩

/-- **The essential bijection of lifts induced by a lift `F♯`**: `(a, u) ↦ (F♯(a), Φ(u))` from the
lift of `U` onto the lift of `V` (both with the identity labels). -/
@[expose]
def liftEssential {S : SortedSubstructure M₀} {k : ℕ} {U V : Set (Fin k → RV0 O)}
    (hU : isRVSet M₀ S U) (hV : isRVSet M₀ S V) (hUnz : ∀ x ∈ U, ∀ i, x i ≠ 0)
    (hVnz : ∀ x ∈ V, ∀ i, x i ≠ 0) {Fs : (Fin k → K) → Fin k → K}
    {Φ : (Fin k → RV0 O) → Fin k → RV0 O}
    (hFs : MixedPred (O := O) (J := L) (P := P) S (I := Fin k ⊕ Fin k) (R := Empty)
      (fun v _ => v ∘ Sum.inr = Fs (v ∘ Sum.inl)))
    (hΦ : isRVSet M₀ S
      {w : Fin k ⊕ Fin k → RV0 O | w ∘ Sum.inl ∈ U ∧ w ∘ Sum.inr = Φ (w ∘ Sum.inl)})
    (hbij : BijOn Fs {a | rv O ∘ a ∈ U} {b | rv O ∘ b ∈ V})
    (hlift : ∀ a : Fin k → K, rv O ∘ a ∈ U → rv O ∘ Fs a = Φ (rv O ∘ a)) :
    EssentialBijection (M := M₀) (S := S) k (ObjectLift.carrier (setRVObject U hU hUnz))
      (ObjectLift.carrier (setRVObject V hV hVnz)) :=
  EssentialBijection.ofInjOn (mem_idLift_iff hU hUnz) (mem_idLift_iff hV hVnz)
    (ObjectLift.definable _) (ObjectLift.definable _) (liftPairMap_injOn Φ hbij)
    (liftPairMap_image hbij hlift) (IntegrationTCVF.Section4.mixedPred_graph_liftPairMap hFs hΦ)

/-- The `VF`-Jacobian of a map at a point is unique. -/
theorem hasVFJacobianAt_unique {k : ℕ} {g : (Fin k → K) → Fin k → K} {a : Fin k → K} {J J' : K}
    (h : HasVFJacobianAt g a J) (h' : HasVFJacobianAt g a J') : J = J' := by
  obtain ⟨D, hD, rfl⟩ := h
  obtain ⟨D', hD', rfl⟩ := h'
  exact congrArg Matrix.det (Matrix.ext fun i j => (hD i j).unique (hD' i j))

theorem liftEssential_equiv_val {S : SortedSubstructure M₀} {k : ℕ} {U V : Set (Fin k → RV0 O)}
    (hU : isRVSet M₀ S U) (hV : isRVSet M₀ S V) (hUnz : ∀ x ∈ U, ∀ i, x i ≠ 0)
    (hVnz : ∀ x ∈ V, ∀ i, x i ≠ 0) {Fs : (Fin k → K) → Fin k → K}
    {Φ : (Fin k → RV0 O) → Fin k → RV0 O}
    (hFs : MixedPred (O := O) (J := L) (P := P) S (I := Fin k ⊕ Fin k) (R := Empty)
      (fun v _ => v ∘ Sum.inr = Fs (v ∘ Sum.inl)))
    (hΦ : isRVSet M₀ S
      {w : Fin k ⊕ Fin k → RV0 O | w ∘ Sum.inl ∈ U ∧ w ∘ Sum.inr = Φ (w ∘ Sum.inl)})
    (hbij : BijOn Fs {a | rv O ∘ a ∈ U} {b | rv O ∘ b ∈ V})
    (hlift : ∀ a : Fin k → K, rv O ∘ a ∈ U → rv O ∘ Fs a = Φ (rv O ∘ a))
    (x : (liftEssential hU hV hUnz hVnz hFs hΦ hbij hlift).domain) :
    ((liftEssential hU hV hUnz hVnz hFs hΦ hbij hlift).equiv x).val =
      mixedPoint (Fs (x.val .vf)) (Φ (x.val .rv)) :=
  rfl

/-- **`liftEssential` preserves volume forms** read through `χ`, outside its non-regular points
and a given set `N₀` of `VF`-dimension less than `k`: if every `VF`-Jacobian `J` of `F♯` at a
point `a ∈ u^♯` outside `N₀` satisfies `ω(u) = σ(Φ(u)) · χ(J)`. -/
theorem liftEssential_preserves {S : SortedSubstructure M₀} (I : MuVFInputs S) {k : ℕ}
    {U V : Set (Fin k → RV0 O)} (hU : isRVSet M₀ S U) (hV : isRVSet M₀ S V)
    (hUnz : ∀ x ∈ U, ∀ i, x i ≠ 0) (hVnz : ∀ x ∈ V, ∀ i, x i ≠ 0) {Fs : (Fin k → K) → Fin k → K}
    {Φ : (Fin k → RV0 O) → Fin k → RV0 O}
    (hFs : MixedPred (O := O) (J := L) (P := P) S (I := Fin k ⊕ Fin k) (R := Empty)
      (fun v _ => v ∘ Sum.inr = Fs (v ∘ Sum.inl)))
    (hΦ : isRVSet M₀ S
      {w : Fin k ⊕ Fin k → RV0 O | w ∘ Sum.inl ∈ U ∧ w ∘ Sum.inr = Φ (w ∘ Sum.inl)})
    (hbij : BijOn Fs {a | rv O ∘ a ∈ U} {b | rv O ∘ b ∈ V})
    (hlift : ∀ a : Fin k → K, rv O ∘ a ∈ U → rv O ∘ Fs a = Φ (rv O ∘ a))
    {W : Type*} [CommGroupWithZero W] (χ : K → W) (ω σ : (Fin k → RV0 O) → W)
    {N₀ : Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin k)))}
    (hN₀ : SortedDefinableOver M₀ S.carrier N₀) (hN₀k : VFDimLT N₀ k)
    (hjac : ∀ a : Fin k → K, rv O ∘ a ∈ U → mixedPoint a (rv O ∘ a) ∉ N₀ →
      ∀ J : K, HasVFJacobianAt Fs a J → ω (rv O ∘ a) = σ (Φ (rv O ∘ a)) * χ J) :
    (liftEssential hU hV hUnz hVnz hFs hΦ hbij hlift).Preserves χ (fun x => ω (x.val .rv))
      (fun y => σ (y.val .rv)) := by
  obtain ⟨N, hN, hNk, hreg⟩ := I.reg (liftEssential hU hV hUnz hVnz hFs hΦ hbij hlift)
  refine ⟨N ∪ N₀, hN.union hN₀, I.union hN hN₀ hNk hN₀k, fun x hx => ?_⟩
  obtain ⟨Dm, -, hJ₀⟩ := EssentialBijection.hasVFJacobian_of_isRegularAt _
    (hreg x fun h => hx (Or.inl h))
  have hxU : (x.val .vf, x.val .rv) ∈ idLiftPairs U := (mem_idLift_iff hU hUnz _).mp x.property
  have e : rv O ∘ x.val .vf = x.val .rv := hxU.2
  have haU : rv O ∘ x.val .vf ∈ U := by rw [e]; exact hxU.1
  -- the Jacobian of the essential bijection is that of `F♯`
  have hJFs : HasVFJacobianAt Fs (x.val .vf) Dm.det := by
    obtain ⟨U', g₀, hU', hxU', hval, D₀, hD₀, hdet⟩ := hJ₀
    have heq : EqOn g₀ Fs U' := fun a' ha' => by
      obtain ⟨h, -, hv⟩ := hval a' ha'
      rw [← hv, liftEssential_equiv_val]
      rfl
    exact ⟨D₀, fun i j => hasOrderDerivativeAt_partial_congr hU' hxU' heq (hD₀ i j), hdet⟩
  have hxN₀ : mixedPoint (x.val .vf) (rv O ∘ x.val .vf) ∉ N₀ := by
    have hm : mixedPoint (x.val .vf) (rv O ∘ x.val .vf) = x.val :=
      (congrArg (mixedPoint (x.val .vf)) e).trans (mixedPoint_eta x.val)
    rw [hm]
    exact fun h => hx (Or.inr h)
  have hω := hjac _ haU hxN₀ _ hJFs
  refine ⟨Dm.det, hJ₀, ?_⟩
  change ω (x.val .rv) = σ (((liftEssential hU hV hUnz hVnz hFs hΦ hbij hlift).equiv x).val .rv) *
    χ Dm.det
  rw [liftEssential_equiv_val]
  exact (congrArg (fun t : Fin k → RV0 O => ω t = σ (Φ t) * χ Dm.det) e).mp hω

/-- Preservation for forms on the RV coordinates is preservation for their tag pullbacks. -/
theorem preserves_liftTags {S : SortedSubstructure M₀} {k : ℕ} (U V : RVObject M₀ S k)
    {F : EssentialBijection (M := M₀) (S := S) k (ObjectLift.carrier U) (ObjectLift.carrier V)}
    {W : Type*} [CommGroupWithZero W] {χ : K → W}
    {ω : (Fin U.arity → RV0 O) → W} {σ : (Fin V.arity → RV0 O) → W}
    (h : F.Preserves χ (fun x => ω (x.val .rv)) (fun y => σ (y.val .rv))) :
    F.Preserves χ (fun x => ω (ObjectLift.tag U x).val) (fun y => σ (ObjectLift.tag V y).val) := by
  simpa only [EssentialBijection.Preserves, ObjectLift.tag_val] using h

/-- **A lift with the right Jacobians is a morphism of `μVF[k]`** between the lifts of objects with
the identity labels: if every `VF`-Jacobian `J` of `F♯` at a point `a ∈ u^♯` outside a set `N₀` of
`VF`-dimension less than `k` satisfies `ω(u) = σ(Φ(u)) · rv(J)`. -/
@[expose]
def liftHom {S : SortedSubstructure M₀} (I : MuVFInputs S) {k : ℕ}
    {U V : Set (Fin k → RV0 O)} (hU : isRVSet M₀ S U) (hV : isRVSet M₀ S V)
    (hUnz : ∀ x ∈ U, ∀ i, x i ≠ 0) (hVnz : ∀ x ∈ V, ∀ i, x i ≠ 0)
    {ω σ : (Fin k → RV0 O) → RV0 O} (hωnz : ∀ x ∈ U, ω x ≠ 0) (hσnz : ∀ x ∈ V, σ x ≠ 0)
    (hω : isRVSet M₀ S
      {w : Fin k ⊕ Fin 1 → RV0 O | w ∘ Sum.inl ∈ U ∧ w (.inr 0) = ω (w ∘ Sum.inl)})
    (hσ : isRVSet M₀ S
      {w : Fin k ⊕ Fin 1 → RV0 O | w ∘ Sum.inl ∈ V ∧ w (.inr 0) = σ (w ∘ Sum.inl)})
    {Fs : (Fin k → K) → Fin k → K} {Φ : (Fin k → RV0 O) → Fin k → RV0 O}
    (hFs : MixedPred (O := O) (J := L) (P := P) S (I := Fin k ⊕ Fin k) (R := Empty)
      (fun v _ => v ∘ Sum.inr = Fs (v ∘ Sum.inl)))
    (hΦ : isRVSet M₀ S
      {w : Fin k ⊕ Fin k → RV0 O | w ∘ Sum.inl ∈ U ∧ w ∘ Sum.inr = Φ (w ∘ Sum.inl)})
    (hbij : BijOn Fs {a | rv O ∘ a ∈ U} {b | rv O ∘ b ∈ V})
    (hlift : ∀ a : Fin k → K, rv O ∘ a ∈ U → rv O ∘ Fs a = Φ (rv O ∘ a))
    {N₀ : Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin k)))}
    (hN₀ : SortedDefinableOver M₀ S.carrier N₀) (hN₀k : VFDimLT N₀ k)
    (hjac : ∀ a : Fin k → K, rv O ∘ a ∈ U → mixedPoint a (rv O ∘ a) ∉ N₀ →
      ∀ J : K, HasVFJacobianAt Fs a J → ω (rv O ∘ a) = σ (Φ (rv O ∘ a)) * rv O J) :
    (MuRVObject.lift (MuRVObject.ofSet U hU hUnz ω hωnz hω)).Hom
      (MuRVObject.lift (MuRVObject.ofSet V hV hVnz σ hσnz hσ)) :=
  ⟨Section4.liftEssential hU hV hUnz hVnz hFs hΦ hbij hlift,
    Section4.preserves_liftTags (IntegrationTCVF.Section3.setRVObject U hU hUnz)
      (IntegrationTCVF.Section3.setRVObject V hV hVnz)
      (Section4.liftEssential_preserves I hU hV hUnz hVnz hFs hΦ hbij hlift
        (rv O) ω σ hN₀ hN₀k hjac)⟩

/-- A field-fixed essential bijection preserving the form values is a measured morphism. -/
@[expose] def MuVFObject.Hom.of_fieldFixed {S : SortedSubstructure M₀} (I : MuVFInputs S)
    {k : ℕ} {A B : MuVFObject M₀ S k}
    (F : EssentialBijection (M := M₀) (S := S) k A.carrier B.carrier)
    (hfix : ∀ x : F.domain, (F.equiv x).val .vf = x.val .vf)
    (hform : ∀ x : F.domain, A.form ⟨x.val, F.domain_subset x.property⟩ =
      B.form ⟨(F.equiv x).val, F.range_subset (F.equiv x).property⟩) : A.Hom B := by
  refine ⟨F, ?_⟩
  obtain ⟨N, hN, hk, hreg⟩ := I.reg F
  refine ⟨N, hN, hk, fun x hx => ⟨1, ?_, ?_⟩⟩
  · obtain ⟨U, hU, hxU, hval⟩ := (hreg x hx).1
    refine ⟨U, id, hU, hxU, fun a ha => ?_, 1, fun i j => ?_, Matrix.det_one⟩
    · obtain ⟨h, hrv⟩ := hval a ha
      exact ⟨h, hrv, hfix ⟨_, h⟩⟩
    · simpa only [id, Matrix.one_apply] using
        IntegrationTCVF.Section4.hasOrderDerivativeAt_update_coord (x.val .vf) i j
  · rw [map_one (rv O), mul_one]
    exact hform x

/-- A definable finite union of small sets is small. -/
private theorem vfDimLT_iUnion {S : SortedSubstructure M₀} (I : VFDimensionInputs S)
    {ι : Type} [Finite ι] {k r : ℕ}
    {D : ι → Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r)))}
    (hD : ∀ i, SortedDefinableOver M₀ S.carrier (D i)) (hs : ∀ i, VFDimLT (D i) k) :
    VFDimLT (⋃ i, D i) k := by
  classical
  let _ := Fintype.ofFinite ι
  have h (s : Finset ι) : VFDimLT (⋃ i : s, D i.val) k := by
    induction s using Finset.induction_on with
    | empty => simpa using (vfDimLT_empty (O := O) (n := k) (r := r) k)
    | @insert a s ha ih =>
      have he : (⋃ i : (insert a s : Finset ι), D i.val) = D a ∪ ⋃ i : s, D i.val := by
        ext x
        simp only [mem_iUnion, mem_union, Finset.mem_insert, Subtype.exists]
        aesop
      rw [he]
      exact I.union (hD a) (SortedDefinableOver.iUnion fun i : s => hD i.val) (hs a) ih
  have he : (⋃ i : (Finset.univ : Finset ι), D i.val) = ⋃ i, D i := by
    ext x
    simp [Subtype.exists]
  exact he ▸ h Finset.univ

/-- Glue morphisms on matching finite definable partitions. The glued map agrees with each
piece throughout its essential domain. -/
theorem MuVFObject.exists_gluedHom {S : SortedSubstructure M₀} (I : MuVFInputs S)
    {k : ℕ} {A B : MuVFObject M₀ S k} {ι : Type} [Finite ι]
    {D : ι → Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin A.rvArity)))}
    {E : ι → Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin B.rvArity)))}
    (hD : ∀ i, SortedDefinableOver M₀ S.carrier (D i))
    (hE : ∀ i, SortedDefinableOver M₀ S.carrier (E i))
    (hDA : ∀ i, D i ⊆ A.carrier) (hEB : ∀ i, E i ⊆ B.carrier)
    (hDd : Pairwise fun i j => Disjoint (D i) (D j))
    (hEd : Pairwise fun i j => Disjoint (E i) (E j))
    (hDc : (⋃ i, D i) = A.carrier) (hEc : (⋃ i, E i) = B.carrier)
    (F : ∀ i, (Section4.MuVFObject.restrict A (D i) (hD i) (hDA i)).Hom
      (Section4.MuVFObject.restrict B (E i) (hE i) (hEB i))) :
    ∃ G : A.Hom B, ∀ x : G.toEssential.domain, ∃ i,
      ∃ hx : x.val ∈ (F i).toEssential.domain,
        (G.toEssential.equiv x).val = ((F i).toEssential.equiv ⟨x.val, hx⟩).val := by
  classical
  let H := fun i => (F i).toEssential
  let dom : ι → Set (SortedAssignment (CanonicalSort O)
      (MixedVariables k (Fin A.rvArity))) := fun i => (H i).domain
  let ran : ι → Set (SortedAssignment (CanonicalSort O)
      (MixedVariables k (Fin B.rvArity))) := fun i => (H i).range
  let X := ⋃ i, dom i
  let Y := ⋃ i, ran i
  have hd : Pairwise fun i j => Disjoint (dom i) (dom j) :=
    fun i j hij => (hDd hij).mono (H i).domain_subset (H j).domain_subset
  have hr : Pairwise fun i j => Disjoint (ran i) (ran j) :=
    fun i j hij => (hEd hij).mono (H i).range_subset (H j).range_subset
  let ed := Set.unionEqSigmaOfDisjoint hd
  let er := Set.unionEqSigmaOfDisjoint hr
  let e : X ≃ Y := ed.trans ((Equiv.sigmaCongrRight fun i => (H i).equiv).trans er.symm)
  have he (i : ι) (x : X) (hx : x.val ∈ dom i) :
      (e x).val = ((H i).equiv ⟨x.val, hx⟩).val := by
    have hx' : ed.symm ⟨i, ⟨x.val, hx⟩⟩ = x := Subtype.ext rfl
    refine (congrArg (fun z : X => (e z).val) hx'.symm).trans ?_
    change (er.symm ((Equiv.sigmaCongrRight fun i => (H i).equiv)
      (ed (ed.symm ⟨i, ⟨x.val, hx⟩⟩)))).val = _
    rw [Equiv.apply_symm_apply]
    rfl
  have hgraph : DefinableRelation M₀ S.carrier
      (fun x y => ∃ hx : x ∈ X, (e ⟨x, hx⟩).val = y) := by
    let G (i : ι) : Set (SortedAssignment (CanonicalSort O)
        (SumVariables (MixedVariables k (Fin A.rvArity))
          (MixedVariables k (Fin B.rvArity)))) :=
      {w | ∃ h : (fun s => w s ∘ Sum.inl) ∈ dom i,
        ((H i).equiv ⟨fun s => w s ∘ Sum.inl, h⟩).val = (fun s => w s ∘ Sum.inr)}
    have hG (i : ι) : SortedDefinableOver M₀ S.carrier (G i) := (H i).definable
    unfold DefinableRelation
    convert SortedDefinableOver.iUnion hG using 1
    ext w
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨hx, eq⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact ⟨i, hi, (he i ⟨_, hx⟩ hi).symm.trans eq⟩
    · rintro ⟨i, hi, eq⟩
      exact ⟨mem_iUnion.mpr ⟨i, hi⟩, (he i ⟨_, _⟩ hi).trans eq⟩
  let H' : EssentialBijection (M := M₀) (S := S) k A.carrier B.carrier :=
    { domain := X
      range := Y
      domain_subset := iUnion_subset fun i => (H i).domain_subset.trans (hDA i)
      range_subset := iUnion_subset fun i => (H i).range_subset.trans (hEB i)
      domain_definable := SortedDefinableOver.iUnion fun i => (H i).domain_definable
      range_definable := SortedDefinableOver.iUnion fun i => (H i).range_definable
      domain_small := by
        apply (vfDimLT_iUnion I.toVFDimensionInputs
          (fun i => (hD i).inter (H i).domain_definable.compl) (fun i => (H i).domain_small)).mono
        rintro x ⟨hx, hn⟩
        obtain ⟨i, hi⟩ := mem_iUnion.mp (hDc.symm ▸ hx)
        exact mem_iUnion.mpr ⟨i, hi, fun h => hn (mem_iUnion.mpr ⟨i, h⟩)⟩
      range_small := by
        apply (vfDimLT_iUnion I.toVFDimensionInputs
          (fun i => (hE i).inter (H i).range_definable.compl) (fun i => (H i).range_small)).mono
        rintro y ⟨hy, hn⟩
        obtain ⟨i, hi⟩ := mem_iUnion.mp (hEc.symm ▸ hy)
        exact mem_iUnion.mpr ⟨i, hi, fun h => hn (mem_iUnion.mpr ⟨i, h⟩)⟩
      equiv := e
      definable := hgraph }
  choose N hN hNk hgen using fun i => (F i).generic
  have hpres : H'.Preserves (rv O) A.form B.form := by
    refine ⟨⋃ i, N i, SortedDefinableOver.iUnion hN,
      vfDimLT_iUnion I.toVFDimensionInputs hN hNk, ?_⟩
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp x.property
    obtain ⟨J, hJ, hω⟩ := hgen i ⟨x.val, hi⟩ (fun h => hx (mem_iUnion.mpr ⟨i, h⟩))
    refine ⟨J, ?_, ?_⟩
    · obtain ⟨W, g, hW, hxW, hloc, hg⟩ := hJ
      refine ⟨W, g, hW, hxW, fun a ha => ?_, hg⟩
      obtain ⟨h, hrv, hvf⟩ := hloc a ha
      let z : X := ⟨_, mem_iUnion.mpr ⟨i, h⟩⟩
      have hz := he i z h
      have hx' := he i x hi
      exact ⟨z.property,
        (congrFun hz .rv).trans (hrv.trans (congrFun hx'.symm .rv)),
        (congrFun hz .vf).trans hvf⟩
    · exact hω.trans (congrArg (fun y : B.carrier => B.form y * rv O J)
        (Subtype.ext (he i x hi).symm))
  refine ⟨⟨H', hpres⟩, fun x => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp x.property
  exact ⟨i, hi, he i x hi⟩

/-- Glue morphisms of lifted tag cuts with a common formula for the target tag. -/
theorem MuRVObject.exists_gluedLiftHom {S : SortedSubstructure M₀} (I : MuVFInputs S)
    {k : ℕ} {U V : MuRVObject M₀ S k} {ι : Type} [Finite ι]
    {D : ι → Set (Fin U.arity → RV0 O)} {E : ι → Set (Fin V.arity → RV0 O)}
    (hD : ∀ i, isRVSet M₀ S (D i)) (hE : ∀ i, isRVSet M₀ S (E i))
    (hDU : ∀ i, D i ⊆ U.carrier) (hEV : ∀ i, E i ⊆ V.carrier)
    (hDd : Pairwise fun i j => Disjoint (D i) (D j))
    (hEd : Pairwise fun i j => Disjoint (E i) (E j))
    (hDc : (⋃ i, D i) = U.carrier) (hEc : (⋃ i, E i) = V.carrier)
    (φ : (Fin U.arity → RV0 O) → Fin V.arity → RV0 O)
    (F : ∀ i, (Section4.MuRVObject.lift (U.restrict (D i) (hD i) (hDU i))).Hom
      (Section4.MuRVObject.lift (V.restrict (E i) (hE i) (hEV i))))
    (hF : ∀ i (x : (F i).toEssential.domain),
      ((F i).toEssential.equiv x).val .rv = φ (x.val .rv)) :
    ∃ G : (Section4.MuRVObject.lift U).Hom (Section4.MuRVObject.lift V),
      ∀ x : G.toEssential.domain, (G.toEssential.equiv x).val .rv = φ (x.val .rv) := by
  let A := Section4.MuRVObject.lift U
  let B := Section4.MuRVObject.lift V
  let D' := Section4.liftAbove U ∘ D
  let E' := Section4.liftAbove V ∘ E
  have hD' i := Section4.sortedDefinableOver_liftAbove U (hD i)
  have hE' i := Section4.sortedDefinableOver_liftAbove V (hE i)
  have hD'A (i : ι) : D' i ⊆ A.carrier := fun _ h => h.1
  have hE'B (i : ι) : E' i ⊆ B.carrier := fun _ h => h.1
  have hcover (W : MuRVObject M₀ S k) (Q : ι → Set (Fin W.arity → RV0 O))
      (hQ : (⋃ i, Q i) = W.carrier) :
      (⋃ i, Section4.liftAbove W (Q i)) = (Section4.MuRVObject.lift W).carrier := by
    ext x
    refine ⟨fun hx => by obtain ⟨i, hi⟩ := mem_iUnion.mp hx; exact hi.1, fun hx => ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hQ.symm ▸ ((Section4.MuRVObject.mem_lift_iff W x).mp hx).1)
    exact mem_iUnion.mpr ⟨i, hx, hi⟩
  have hform (W : MuRVObject M₀ S k) {Q : Set (Fin W.arity → RV0 O)}
      {hQ : isRVSet M₀ S Q} {hQW : Q ⊆ W.carrier}
      {x : SortedAssignment (CanonicalSort O) (MixedVariables k (Fin W.arity))}
      (hx : x ∈ (Section4.MuRVObject.lift W).carrier)
      (hy : x ∈ (Section4.MuRVObject.lift (W.restrict Q hQ hQW)).carrier) :
      (Section4.MuRVObject.lift W).form ⟨x, hx⟩ =
        (Section4.MuRVObject.lift (W.restrict Q hQ hQW)).form ⟨x, hy⟩ := by
    let t := ObjectLift.tag W.toRVObject ⟨x, hx⟩
    let s := ObjectLift.tag (W.restrict Q hQ hQW).toRVObject ⟨x, hy⟩
    change W.form t = W.form ⟨s.val, hQW s.property⟩
    exact congrArg W.form (Subtype.ext ((ObjectLift.tag_val _ _).trans
      (ObjectLift.tag_val (W.restrict Q hQ hQW).toRVObject ⟨x, hy⟩).symm))
  let H' (i : ι) : EssentialBijection (M := M₀) (S := S) k (D' i) (E' i) := by
    have hA := Section4.liftAbove_eq_restrictTags_carrier U.toRVObject (hD i) (hDU i)
    have hB := Section4.liftAbove_eq_restrictTags_carrier V.toRVObject (hE i) (hEV i)
    change D' i = (Section4.MuRVObject.lift (U.restrict (D i) (hD i) (hDU i))).carrier at hA
    change E' i = (Section4.MuRVObject.lift (V.restrict (E i) (hE i) (hEV i))).carrier at hB
    exact { (F i).toEssential with
      domain_subset := hA.symm ▸ (F i).toEssential.domain_subset
      range_subset := hB.symm ▸ (F i).toEssential.range_subset
      domain_small := hA.symm ▸ (F i).toEssential.domain_small
      range_small := hB.symm ▸ (F i).toEssential.range_small }
  let G (i : ι) : (Section4.MuVFObject.restrict A (D' i) (hD' i) (hD'A i)).Hom
      (Section4.MuVFObject.restrict B (E' i) (hE' i) (hE'B i)) := by
    refine ⟨H' i, ?_⟩
    obtain ⟨N, hN, hNk, h⟩ := (F i).generic
    refine ⟨N, hN, hNk, fun x hx => ?_⟩
    obtain ⟨J, hJ, hω⟩ := h x hx
    exact ⟨J, hJ, (hform U _ _).trans (hω.trans
      (congrArg (· * rv O J) (hform V _ _).symm))⟩
  obtain ⟨f, hf⟩ := Section4.MuVFObject.exists_gluedHom I hD' hE' hD'A hE'B
    (fun _ _ ne => disjoint_left.mpr fun _ hx hy => disjoint_left.mp (hDd ne) hx.2 hy.2)
    (fun _ _ ne => disjoint_left.mpr fun _ hx hy => disjoint_left.mp (hEd ne) hx.2 hy.2)
    (hcover U D hDc) (hcover V E hEc) G
  refine ⟨f, fun x => ?_⟩
  obtain ⟨i, hi, he⟩ := hf x
  exact (congrFun he .rv).trans (hF i ⟨x.val, hi⟩)

/-- **A lift with the right Jacobians is a morphism of `μΓVF[k]`** (the `Γ`-version of
`liftHom`, with the signed valuation of the Jacobian). -/
@[expose]
def liftGammaHom {S : SortedSubstructure M₀} (I : MuVFInputs S) {k : ℕ}
    {U V : Set (Fin k → RV0 O)} (hU : isRVSet M₀ S U) (hV : isRVSet M₀ S V)
    (hUnz : ∀ x ∈ U, ∀ i, x i ≠ 0) (hVnz : ∀ x ∈ V, ∀ i, x i ≠ 0)
    {ω σ : (Fin k → RV0 O) → SignedValueGroup O}
    (hω : isRVSet M₀ S {w : Fin k ⊕ Fin 1 → RV0 O | w ∘ Sum.inl ∈ U ∧
      signedValue O hO.out (w (.inr 0)) = ω (w ∘ Sum.inl)})
    (hσ : isRVSet M₀ S {w : Fin k ⊕ Fin 1 → RV0 O | w ∘ Sum.inl ∈ V ∧
      signedValue O hO.out (w (.inr 0)) = σ (w ∘ Sum.inl)})
    {Fs : (Fin k → K) → Fin k → K} {Φ : (Fin k → RV0 O) → Fin k → RV0 O}
    (hFs : MixedPred (O := O) (J := L) (P := P) S (I := Fin k ⊕ Fin k) (R := Empty)
      (fun v _ => v ∘ Sum.inr = Fs (v ∘ Sum.inl)))
    (hΦ : isRVSet M₀ S
      {w : Fin k ⊕ Fin k → RV0 O | w ∘ Sum.inl ∈ U ∧ w ∘ Sum.inr = Φ (w ∘ Sum.inl)})
    (hbij : BijOn Fs {a | rv O ∘ a ∈ U} {b | rv O ∘ b ∈ V})
    (hlift : ∀ a : Fin k → K, rv O ∘ a ∈ U → rv O ∘ Fs a = Φ (rv O ∘ a))
    {N₀ : Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin k)))}
    (hN₀ : SortedDefinableOver M₀ S.carrier N₀) (hN₀k : VFDimLT N₀ k)
    (hjac : ∀ a : Fin k → K, rv O ∘ a ∈ U → mixedPoint a (rv O ∘ a) ∉ N₀ →
      ∀ J : K, HasVFJacobianAt Fs a J → (ω (rv O ∘ a) : WithZero (SignedValueGroup O)) =
        σ (Φ (rv O ∘ a)) * signedValuation O hO.out J) :
    (MuGammaRVObject.lift (MuGammaRVObject.ofSet U hU hUnz ω hω)).Hom
      (MuGammaRVObject.lift (MuGammaRVObject.ofSet V hV hVnz σ hσ)) :=
  let F := Section4.liftEssential hU hV hUnz hVnz hFs hΦ hbij hlift
  let ω₀ (u : Fin k → RV0 O) : WithZero (SignedValueGroup O) := ω u
  let σ₀ (v : Fin k → RV0 O) : WithZero (SignedValueGroup O) := σ v
  ⟨F, Section4.preserves_liftTags (IntegrationTCVF.Section3.setRVObject U hU hUnz)
      (IntegrationTCVF.Section3.setRVObject V hV hVnz)
      (F := F) (χ := signedValuation O hO.out) (ω := ω₀) (σ := σ₀)
      (Section4.liftEssential_preserves I hU hV hUnz hVnz hFs hΦ hbij hlift
        (signedValuation O hO.out) ω₀ σ₀ hN₀ hN₀k hjac)⟩

/-- A total extension of the map of an RV morphism, with value zero off its carrier. -/
def rvHomMap {S : SortedSubstructure M₀} {k : ℕ} {U V : MuRVObject M₀ S k}
    (Φ : U.Hom V) (u : Fin U.arity → RV0 O) : Fin V.arity → RV0 O := by
  classical
  exact if hu : u ∈ U.carrier then (Φ.toEquiv ⟨u, hu⟩).val else 0

theorem rvHomMap_of_mem {S : SortedSubstructure M₀} {k : ℕ} {U V : MuRVObject M₀ S k}
    (Φ : U.Hom V) {u : Fin U.arity → RV0 O} (hu : u ∈ U.carrier) :
    rvHomMap Φ u = (Φ.toEquiv ⟨u, hu⟩).val := by
  classical
  exact dite_eq_left hu

theorem rvHomMap_bijOn {S : SortedSubstructure M₀} {k : ℕ} {U V : MuRVObject M₀ S k}
    (Φ : U.Hom V) : BijOn (rvHomMap Φ) U.carrier V.carrier := by
  refine ⟨fun _ hu => rvHomMap_of_mem Φ hu ▸ (Φ.toEquiv ⟨_, hu⟩).property, ?_, ?_⟩
  · intro u hu v hv he
    rw [rvHomMap_of_mem Φ hu, rvHomMap_of_mem Φ hv] at he
    exact congrArg Subtype.val (Φ.toEquiv.injective (Subtype.ext he))
  · intro v hv
    obtain ⟨u, he⟩ := Φ.toEquiv.surjective ⟨v, hv⟩
    exact ⟨u.val, u.property, (rvHomMap_of_mem Φ u.property).trans (congrArg Subtype.val he)⟩

theorem rvHomMap_graph {S : SortedSubstructure M₀} {k : ℕ} {U V : MuRVObject M₀ S k}
    (Φ : U.Hom V) : isRVSet M₀ S
      {t : Fin U.arity ⊕ Fin V.arity → RV0 O |
        t ∘ Sum.inl ∈ U.carrier ∧ t ∘ Sum.inr = rvHomMap Φ (t ∘ Sum.inl)} :=
  (IntegrationTCVF.Section4.definable_totalized_rvGraph (fun u => (Φ.toEquiv u).val)
    (rvHomMap Φ) (fun u => rvHomMap_of_mem Φ u.property)).mp Φ.definable

end IntegrationTCVF.Section4
