module

public import TCVFSection4.LiftFactorization
public import TCVFSection4.DiamondMorphisms
public import TCVFSection4.SimultaneousSpecial
import TCVFSection3.MonomialPieces

/-!
# Statements in the form of the paper

* After Remark 4.10: a special covariant bijection `f` from the points of `(A, ω)` onto those of
  `(B, σ)` represents a morphism of `μVF[k]` when `σ(f(x)) = ω(x)` outside a definable set of
  `VF`-dimension less than `k` (`IsSpecialCovariant.exists_hom_of_generic`).
* Lemma 4.20 for a definable bijection between sets in `RV^k` (no measure):
  `lemma_4_20_bijection`, outside a definable set of `RV`-dimension less than `k` the `RV`-Jacobian
  exists and every lift has a `VF`-Jacobian whose leading term is the `RV`-Jacobian.
* Lemma 4.30 for morphisms of `μΓVF^◇[k]` (composites of diamond steps): `lemma_4_30_hom`.
* Lemma 4.31 with the induced bijection of `RV`-polydisc labels: `lemma_4_31_labels`.
* After Definition 4.21: a morphism of `μVF[k]` that is piecewise a composite of relatively unary
  morphisms is a composite of relatively unary morphisms (`MuVFObject.UnaryChain.of_pieces`).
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

/-- **After Remark 4.10**: a special covariant bijection between the points of two objects of
`μVF[n + 1]` represents a morphism when the volume forms agree along it outside a definable set of
`VF`-dimension less than `n + 1`. -/
theorem IsSpecialCovariant.exists_hom_of_generic {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := K) F) {S : SortedSubstructure M₀} (I : MuVFInputs S)
    {kind : SpecialKind} {n : ℕ} {𝒜 ℬ : MuVFObject M₀ S (n + 1)}
    {f : (Fin (n + 1) → K) × (Fin 𝒜.rvArity → RV0 O) →
      (Fin (n + 1) → K) × (Fin ℬ.rvArity → RV0 O)}
    (h : IsSpecialCovariant S kind (fromSorted 𝒜.carrier) f)
    (himg : f '' fromSorted 𝒜.carrier = fromSorted ℬ.carrier)
    {N : Set (SortedAssignment (CanonicalSort O) (MixedVariables (n + 1) (Fin 𝒜.rvArity)))}
    (hN : SortedDefinableOver M₀ S.carrier N) (hNk : VFDimLT N (n + 1))
    (hform : ∀ x (hx : x ∈ 𝒜.carrier), x ∉ N → ∀ y (hy : y ∈ ℬ.carrier),
      mixedPoint (f (x .vf, x .rv)).1 (f (x .vf, x .rv)).2 = y →
        𝒜.form ⟨x, hx⟩ = ℬ.form ⟨y, hy⟩) :
    ∃ Φ : 𝒜.Hom ℬ, ∀ x (hx : x ∈ Φ.toEssential.domain),
      ((Φ.toEssential.equiv ⟨x, hx⟩).val .vf, (Φ.toEssential.equiv ⟨x, hx⟩).val .rv) =
        f (x .vf, x .rv) := by
  let G := IntegrationTCVF.Section4.EssentialBijection.ofInjOn
    IntegrationTCVF.Section4.mem_fromSorted_iff IntegrationTCVF.Section4.mem_fromSorted_iff
    𝒜.definable ℬ.definable (IntegrationTCVF.Section4.IsSpecialCovariant.injOn h) himg
    (IntegrationTCVF.Section4.IsSpecialCovariant.mixedPred_graph hF h
      (IntegrationTCVF.Section4.mixedPred_of_sorted
        IntegrationTCVF.Section4.mem_fromSorted_iff 𝒜.definable))
  have hG : IntegrationTCVF.Section4.EssentialBijection.JacobianOne G :=
    IntegrationTCVF.Section4.IsSpecialCovariant.jacobianOne hF I.toVFDimensionInputs I.reg h
      IntegrationTCVF.Section4.mem_fromSorted_iff IntegrationTCVF.Section4.mem_fromSorted_iff
      𝒜.definable ℬ.definable himg
  refine ⟨⟨G, ?_⟩, fun _ _ => rfl⟩
  obtain ⟨NJ, hNJ, hNJk, hJ⟩ := hG
  refine ⟨NJ ∪ N, hNJ.union hN, I.union hNJ hN hNJk hNk, fun x hx => ?_⟩
  obtain ⟨J, hJx, hJ1⟩ := hJ x fun hmem => hx (Or.inl hmem)
  have h1 : J = 1 := by simpa using hJ1.symm
  refine ⟨J, hJx, ?_⟩
  have hforms := hform x.val (G.domain_subset x.property)
    (fun hmem => hx (Or.inr hmem)) (G.equiv x).val
    (G.range_subset (G.equiv x).property) rfl
  have hrv : rv O J = 1 := (congrArg (rv O) h1).trans (map_one (rv O))
  exact hforms.trans ((mul_one _).symm.trans (congrArg (_ * ·) hrv.symm))

/-- **Lemma 4.20** for a definable bijection `Φ` between sets in `RV^k` with nonzero coordinates
and a lift `F♯`: outside a definable set of `RV`-dimension less than `k`, `Φ` has a normalized
`RV`-Jacobian at `u` and `F♯` has at every `a ∈ u^♯` a `VF`-Jacobian `J` with
`rv(J) = jcb_RV Φ(u)`. -/
theorem lemma_4_20_bijection {S : SortedSubstructure M₀}
    (laws : OrdinaryRVProjectionLaws M₀) (sat : RVCountableSaturation S)
    (tsmooth : TorsorGenericSmoothness O M₀) (T : RVValueSection O)
    (separate : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)), isRVSet M₀ S D →
      SeparatedSets (fun _ => True) (fun _ => True)
        {w : (I → O.ValueGroupˣ) × (I → Residue O) | (fun i => T.join (w.1 i) (w.2 i)) ∈ D})
    (rdi : ResidueDifferentialInputs (L := L) O P) (pure : ResidueUnaryCalculus (L := L) O)
    {F : OrderedFieldTerms L} (hF : InterpretsOrderedFieldTerms (A := K) F)
    {k : ℕ} {U : Set (Fin k → RV0 O)} (hU : isRVSet M₀ S U) (hUnz : ∀ u ∈ U, ∀ i, u i ≠ 0)
    (Φ : (Fin k → RV0 O) → Fin k → RV0 O)
    (hΦ : isRVSet M₀ S
      {w : Fin k ⊕ Fin k → RV0 O | w ∘ Sum.inl ∈ U ∧ w ∘ Sum.inr = Φ (w ∘ Sum.inl)})
    (hinj : InjOn Φ U) (hΦnz : ∀ u ∈ U, ∀ i, Φ u i ≠ 0)
    (Fs : (Fin k → K) → Fin k → K)
    (hFs : MixedPred (O := O) (J := L) (P := P) S (I := Fin k ⊕ Fin k) (R := Empty)
      (fun v _ => v ∘ Sum.inr = Fs (v ∘ Sum.inl)))
    (hlift : ∀ a : Fin k → K, rv O ∘ a ∈ U → rv O ∘ Fs a = Φ (rv O ∘ a)) :
    ∃ B : Set (Fin k → RV0 O), isRVSet M₀ S B ∧ RVDimLT O B k ∧
      ∀ u ∈ U, u ∉ B → ∃ Jr : Residue O,
        HasNormalizedJacobian O (range fun x : U => (x.val, Φ x.val)) u (Φ u) Jr ∧
        ∀ a : Fin k → K, rv O ∘ a = u →
          ∃ J : K, HasVFJacobianAt Fs a J ∧ rv O J = rvJacobian O u (Φ u) Jr := by
  classical
  let A := setRVObject U hU hUnz
  have hV : isRVSet M₀ S (Φ '' U) := by
    have hswap := isRVSet_precomp (Sum.swap : Fin k ⊕ Fin k → Fin k ⊕ Fin k) hΦ
    convert isRVSet_project hswap using 1
    ext v
    change (∃ u, u ∈ U ∧ Φ u = v) ↔ (∃ u, u ∈ U ∧ v = Φ u)
    exact exists_congr fun u => and_congr_right fun _ => eq_comm
  let V := setRVObject (Φ '' U) hV (by
    rintro v ⟨u, hu, rfl⟩
    exact hΦnz u hu)
  let e : A.carrier ≃ V.carrier := Equiv.Set.imageOfInjOn Φ U hinj
  have he : SortedDefinableOver M₀ S.carrier
      (rvGraph (X := CanonicalSort O) fun x => (e x).val) :=
    (IntegrationTCVF.Section4.definable_totalized_rvGraph (fun x : U => (e x).val) Φ
      (fun _ => rfl)).mpr hΦ
  let C := range fun x : U => (x.val, Φ x.val)
  have hC : isRVSet M₀ S {w : Fin k ⊕ Fin k → RV0 O |
      (w ∘ Sum.inl, w ∘ Sum.inr) ∈ C} := isRVSet_rvCorrespondence A V e he
  let R (u : Fin k → RV0 O) (r : RV0 O) :=
    r ≠ 0 ∧ ∃ p, IntegrationTCVF.Section4.NormalizedRVDet C u (Φ u) p ∧
      r = (p * ∏ i, Φ u i) / ∏ i, u i
  have hR : isRVSet M₀ S {w : Fin k ⊕ Fin 1 → RV0 O |
      w ∘ Sum.inl ∈ U ∧ R (w ∘ Sum.inl) (w (.inr 0))} := by
    let I := (Fin k ⊕ Fin 1) ⊕ (Fin k ⊕ Fin 4)
    let a (i : Fin k) : I := .inl (.inl i)
    let b (i : Fin k) : I := .inr (.inl i)
    let t (j : Fin 4) : I := .inr (.inr j)
    let r : I := .inl (.inr 0)
    have hG := isRVSet_precomp (Sum.elim a b) hΦ
    have hD := isRVSet_precomp (Sum.elim (Sum.elim a b) (fun _ => t 1))
      (IntegrationTCVF.Section4.isRVSet_normalizedRVDet hC hF)
    have h1 := isRVSet_eq_param (S := S) (t 0) 1 one_mem_base
    have h2 := isRVSet_mul_prod (S := S) k a (t 0) (t 2)
    have h3 := isRVSet_mul_prod (S := S) k b (t 1) (t 3)
    have h4 := isRVSet_div (S := S) (t 3) (t 2) r
    have hn := isRVSet_compl (isRVSet_eq_param (S := S) r 0 zero_mem_base)
    have h := isRVSet_project (isRVSet_inter hG
      (isRVSet_inter hD (isRVSet_inter h1
        (isRVSet_inter h2 (isRVSet_inter h3 (isRVSet_inter h4 hn))))))
    convert h using 1
    ext w
    constructor
    · rintro ⟨hw, hr, p, hp, he⟩
      let u := w ∘ Sum.inl
      refine ⟨Sum.elim (Φ u) ![1, p, ∏ i, u i, p * ∏ i, Φ u i], ?_⟩
      exact ⟨⟨hw, rfl⟩, hp, rfl, (one_mul (M := RV0 O) _).symm, rfl, he, hr⟩
    · rintro ⟨z, ⟨hw, hz⟩, hp, h1, h2, h3, h4, hn⟩
      change z ∘ Sum.inl = Φ (w ∘ Sum.inl) at hz
      change IntegrationTCVF.Section4.NormalizedRVDet C (w ∘ Sum.inl)
        (z ∘ Sum.inl) (z (.inr 1)) at hp
      change z (.inr 0) = 1 at h1
      change z (.inr 2) = z (.inr 0) * ∏ i, w (.inl i) at h2
      change z (.inr 3) = z (.inr 1) * ∏ i, z (.inl i) at h3
      change w (.inr 0) = z (.inr 3) / z (.inr 2) at h4
      refine ⟨hw, hn, z (.inr 1), hz ▸ hp, ?_⟩
      rw [h4, h2, h1, one_mul (M := RV0 O), h3, ← hz]
      rfl
  have hrescale (u : Fin k → RV0 O) (J : Residue O) :
      (residueRV O J * ∏ i, Φ u i) / ∏ i, u i = rvJacobian O u (Φ u) J := by
    rw [rvJacobian, div_eq_mul_inv (G := RV0 O)]
    simp only [mul_assoc (G := RV0 O), mul_comm (G := RV0 O)]
  have hd : SortedDefinableOver M₀ S.carrier
      (rvGraph (X := CanonicalSort O) fun x : V.carrier => (Equiv.refl V.carrier x).val) := V.graph
  let Bfail : Set (Fin k → RV0 O) := {u | u ∈ U ∧ ¬ ∃ r, R u r}
  have hBfail : isRVSet M₀ S Bfail := by
    let G : Set (Fin k → RV0 O) := {u | ∃ r : Fin 1 → RV0 O, u ∈ U ∧ R u (r 0)}
    have hG : isRVSet M₀ S G := isRVSet_project hR
    suffices Bfail = U ∩ Gᶜ from this ▸ isRVSet_inter hU (isRVSet_compl hG)
    ext u
    change (u ∈ U ∧ ¬ ∃ r, R u r) ↔
      (u ∈ U ∧ ¬ ∃ r : Fin 1 → RV0 O, u ∈ U ∧ R u (r 0))
    exact and_congr_right fun hu =>
      not_congr ⟨fun ⟨r, hr⟩ => ⟨fun _ => r, hu, hr⟩, fun ⟨r, _, hr⟩ => ⟨r 0, hr⟩⟩
  have hBfailk : RVDimLT O Bfail k := by
    apply IntegrationTCVF.Section4.rvDimLT_normalizedJacobianFailure laws sat tsmooth T
      separate rdi pure e (Equiv.refl V.carrier) he hd hBfail (fun _ h => h.1)
    intro x hx D _ hD _ _ hD0
    have hJ := (IntegrationTCVF.Section4.normalizedJacobian_iff_of_strict
      (hUnz x.val x.property) hD.continuous hD.center hD.localGraph hD.strict).mpr rfl
    have hp := (IntegrationTCVF.Section4.normalizedRVDet_iff_hasNormalizedJacobian
      (hUnz x.val x.property) (hΦnz x.val x.property) (show (x.val, Φ x.val) ∈ C from ⟨x, rfl⟩)
      hD.localGraph hD.continuous D.det).mpr hJ
    apply hx.2
    refine ⟨rvJacobian O x.val (Φ x.val) D.det, ?_, residueRV O D.det, hp, (hrescale _ _).symm⟩
    exact mul_ne_zero (mul_ne_zero
      (inv_ne_zero (G₀ := RV0 O)
        (Finset.prod_ne_zero_iff.mpr fun i _ => hUnz x.val x.property i))
      (Finset.prod_ne_zero_iff.mpr fun i _ => hΦnz x.val x.property i)) (residueRV_ne_zero hD0)
  obtain ⟨N, hN, hNk, hloc⟩ := rvCorrespondence_isLocalBijectionAt laws sat tsmooth T
    separate A V e he
  let B₀ := Bfail ∪ N
  have hB₀ : isRVSet M₀ S B₀ := hBfail.union hN
  have hB₀k : RVDimLT O B₀ k := rvDimLT_union laws hBfail hN hBfailk hNk
  have hgood (u : Fin k → RV0 O) (hu : u ∈ U) (hb : u ∉ B₀) :
      ∃ Jr, HasNormalizedJacobian O C u (Φ u) Jr ∧ R u (rvJacobian O u (Φ u) Jr) ∧
        ∀ r, R u r → r = rvJacobian O u (Φ u) Jr := by
    have hN' : u ∉ N := fun hn => hb (Or.inr hn)
    obtain ⟨X, Y, φ, _, hX, hY, huX, huY, hφ, _, _, hcont, _, hgraph⟩ :=
      hloc (⟨u, hu⟩ : A.carrier) hN'
    have hlocal : IsLocalFunctionAt O C u (Φ u) φ := ⟨X, Y, hX, hY, huX, huY, hφ, hgraph⟩
    have hcont := hcont.continuousAt (hX.mem_nhds huX)
    have hc : (u, Φ u) ∈ C := ⟨⟨u, hu⟩, rfl⟩
    have hdet := IntegrationTCVF.Section4.normalizedRVDet_iff_of_local
      (hUnz u hu) (hΦnz u hu) hc hlocal hcont
    obtain ⟨r, hr, p, hp, heq⟩ : ∃ r, R u r := by
      by_contra h
      exact hb (Or.inl ⟨hu, h⟩)
    obtain ⟨Jr, hpJr, hJr⟩ := (hdet p).mp hp
    have hrJr : r = rvJacobian O u (Φ u) Jr := heq.trans (hpJr ▸ hrescale u Jr)
    refine ⟨Jr, hJr, hrJr ▸ ⟨hr, p, hp, heq⟩, ?_⟩
    rintro r' ⟨_, p', hp', heq'⟩
    obtain ⟨D, hD, rfl⟩ := hp
    obtain ⟨D', hD', rfl⟩ := hp'
    have hDD' : D' = D := by
      ext i j
      have hs := IntegrationTCVF.Section4.normalizedRVSlope_iff_of_local
        (hUnz u hu) (hΦnz u hu) hc hlocal hcont i j
      exact ((hs _).mp (hD' i j)).unique ((hs _).mp (hD i j))
    exact (heq'.trans (congrArg (fun M : Matrix (Fin k) (Fin k) (Residue O) =>
      (residueRV O M.det * ∏ i, Φ u i) / ∏ i, u i) hDD')).trans (heq.symm.trans hrJr)
  obtain ⟨hB, hBk, hliftJac⟩ := IntegrationTCVF.Section4.lemma_4_20 laws tsmooth T separate
    rdi hF hU hUnz Φ hΦ hΦnz R hR (fun _ _ h => h.1 rfl) hB₀ hB₀k
    (fun u hu hb => let ⟨Jr, hJr, hR, _⟩ := hgood u hu hb; ⟨Jr, hJr, hR⟩) Fs hFs hlift
  refine ⟨B₀ ∪ IntegrationTCVF.Section4.jacobianBadSet U R Fs, hB₀.union hB,
    rvDimLT_union laws hB₀ hB hB₀k hBk, fun u hu hb => ?_⟩
  obtain ⟨Jr, hJr, _, huniq⟩ := hgood u hu fun h => hb (Or.inl h)
  refine ⟨Jr, hJr, fun a ha => ?_⟩
  obtain ⟨J, hJ, hr⟩ := hliftJac a (ha.symm ▸ hu) (fun h => hb (Or.inr (ha ▸ h)))
  exact ⟨J, hJ, huniq _ (ha ▸ hr)⟩

/-- **Lemma 4.30 for morphisms of `μΓVF^◇[k]`**: for a composite of diamond steps `f : A → B` of
`μΓVF[k]` and a proper invariant object `A*` of `μVF[k]` over `A`, there are a proper invariant
object `B*` over `B` and a morphism `A* → B*` of `μVF^◇[k]`. -/
theorem lemma_4_30_hom {F : OrderedFieldTerms L} (I : CovarianceInputs (L := L) O P F)
    {S : SortedSubstructure M₀} (Idim : MuVFInputs S) (pts : BaseVFPoints S) {k : ℕ}
    {𝒜 ℬ : MuGammaVFObject M₀ S k} (f : GammaDiamondHom 𝒜 ℬ)
    (𝒜' : MuVFObject M₀ S k) (h𝒜' : MuVFObject.IsProperInvariantObject 𝒜')
    (hover : MuVFObject.toGamma 𝒜' = 𝒜) :
    ∃ ℬ' : MuVFObject M₀ S k, MuVFObject.IsProperInvariantObject ℬ' ∧
      MuVFObject.toGamma ℬ' = ℬ ∧ Nonempty (DiamondHom 𝒜' ℬ') := by
  obtain ⟨_, chain⟩ := f
  induction chain generalizing 𝒜' with
  | refl =>
    exact ⟨𝒜', h𝒜', hover, ⟨IntegrationTCVF.Section4.DiamondHom.id 𝒜' h𝒜'⟩⟩
  | @cons A B C g hA step tail ih =>
    have hB : IntegrationTCVF.Section4.MuGammaVFObject.IsProperInvariantObject B := by
      cases tail <;> assumption
    obtain ⟨B', hB', hoverB, ⟨step'⟩⟩ :=
      IntegrationTCVF.Section4.lemma_4_30 I Idim pts hA hB step 𝒜' h𝒜' hover
    obtain ⟨C', hC', hoverC, ⟨tail'⟩⟩ := ih B' hB' hoverB
    let first : IntegrationTCVF.Section4.DiamondHom 𝒜' B' :=
      ⟨IntegrationTCVF.Section4.DiamondStep.map step',
        IntegrationTCVF.Section4.DiamondChain.cons h𝒜' step'
        (IntegrationTCVF.Section4.DiamondChain.refl B' hB')⟩
    exact ⟨C', hC', hoverC, ⟨IntegrationTCVF.Section4.DiamondHom.comp first tail'⟩⟩

/-- **Lemma 4.31 with the induced map of labels**: the special bijections `T_A`, `T_B` of
`lemma_4_31` come with a bijection between the `RV`-polydisc labels of `T_A(A)` and of `T_B(B)`
through which `f` acts on labels (`f^♭_↓` in the paper's diagram). -/
theorem lemma_4_31_labels {S : SortedSubstructure M₀}
    (Pin : PreparationInputs (L := L) (P := P) S)
    (charts : PositioningChartHypotheses S) {r r' : ℕ}
    {A : Set ((Fin 1 → K) × (Fin r → RV0 O))} {B : Set ((Fin 1 → K) × (Fin r' → RV0 O))}
    {f : (Fin 1 → K) × (Fin r → RV0 O) → (Fin 1 → K) × (Fin r' → RV0 O)} (hinj : InjOn f A)
    (himg : f '' A = B) (hf : MixedPred (O := O) (J := L) (P := P) S (GraphOn A f)) :
    ∃ (ra rb : ℕ) (TA : (Fin 1 → K) × (Fin r → RV0 O) → (Fin 1 → K) × (Fin ra → RV0 O))
      (TB : (Fin 1 → K) × (Fin r' → RV0 O) → (Fin 1 → K) × (Fin rb → RV0 O)),
      IsSpecialCovariant S .pseudo A TA ∧ IsSpecialCovariant S .pseudo B TB ∧
      rvHull O (TA '' A) = TA '' A ∧ rvHull O (TB '' B) = TB '' B ∧
      ∃ φ : polydiscRVMap O '' (TA '' A) ≃ polydiscRVMap O '' (TB '' B),
        ∀ x (hx : x ∈ A),
          (φ ⟨polydiscRVMap O (TA x), TA x, mem_image_of_mem TA hx, rfl⟩).val =
            polydiscRVMap O (TB (f x)) := by
  obtain ⟨ra, rb, TA, TB, hTA, hTB, hA, hB, hlabels⟩ :=
    IntegrationTCVF.Section4.lemma_4_31 Pin charts hinj himg hf
  refine ⟨ra, rb, TA, TB, hTA, hTB, hA, hB, ?_⟩
  let labelA (x : A) : polydiscRVMap O '' (TA '' A) :=
    ⟨polydiscRVMap O (TA x), TA x, mem_image_of_mem TA x.property, rfl⟩
  let labelB (x : A) : polydiscRVMap O '' (TB '' B) :=
    ⟨polydiscRVMap O (TB (f x)), TB (f x),
      mem_image_of_mem TB (himg ▸ mem_image_of_mem f x.property), rfl⟩
  have hsurjA : Function.Surjective labelA := by
    rintro ⟨_, _, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  have hsurjB : Function.Surjective labelB := by
    rintro ⟨_, _, ⟨y, hy, rfl⟩, rfl⟩
    obtain ⟨x, hx, rfl⟩ := himg.symm ▸ hy
    exact ⟨⟨x, hx⟩, rfl⟩
  let g (a : polydiscRVMap O '' (TA '' A)) := labelB (Classical.choose (hsurjA a))
  have hg (x : A) : g (labelA x) = labelB x := by
    let y := Classical.choose (hsurjA (labelA x))
    have he : labelA y = labelA x := Classical.choose_spec (hsurjA (labelA x))
    exact Subtype.ext ((hlabels y y.property x x.property).mp (congrArg Subtype.val he))
  have hinjg : Function.Injective g := by
    intro a a' h
    obtain ⟨x, rfl⟩ := hsurjA a
    obtain ⟨y, rfl⟩ := hsurjA a'
    rw [hg, hg] at h
    exact Subtype.ext ((hlabels x x.property y y.property).mpr (congrArg Subtype.val h))
  have hsurjg : Function.Surjective g := by
    intro b
    obtain ⟨x, rfl⟩ := hsurjB b
    exact ⟨labelA x, hg x⟩
  exact ⟨Equiv.ofBijective g ⟨hinjg, hsurjg⟩, fun x hx => congrArg Subtype.val (hg ⟨x, hx⟩)⟩

/-- Tag a finite partition and apply a unary chain on each piece. -/
private theorem MuVFObject.UnaryChain.exists_taggedPartition {S : SortedSubstructure M₀}
    (I : MuVFInputs S) {k : ℕ} {A : MuVFObject M₀ S k} {ι : Type} [Finite ι]
    (D : ι → Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin A.rvArity))))
    (hD : ∀ i, SortedDefinableOver M₀ S.carrier (D i)) (hDA : ∀ i, D i ⊆ A.carrier)
    (hdisj : Pairwise (Function.onFun Disjoint D)) (hcov : (⋃ i, D i) = A.carrier)
    (B : ι → MuVFObject M₀ S k)
    (f : ∀ i, (IntegrationTCVF.Section4.MuVFObject.restrict A (D i) (hD i) (hDA i)).Hom (B i))
    (hf : ∀ i, IntegrationTCVF.Section4.MuVFObject.UnaryChain I _ _ (f i))
    (R : SortedAssignment (CanonicalSort O) (MixedVariables k (Fin A.rvArity)) →
      (Fin k → K) → Prop)
    (hR : ∀ i (x : (f i).toEssential.domain), R x.val (((f i).toEssential.equiv x).val .vf)) :
    ∃ (W : MuVFObject M₀ S k) (g : A.Hom W),
      IntegrationTCVF.Section4.MuVFObject.UnaryChain I A W g ∧
      ∀ x : g.toEssential.domain, R x.val ((g.toEssential.equiv x).val .vf) := by
  classical
  revert A B
  induction ι using Finite.induction_empty_option with
  | of_equiv e ih =>
    intro A D hD hDA hdisj hcov B f hf R hR
    refine ih (A := A) (D ∘ e) (fun i => hD (e i)) (fun i => hDA (e i)) ?_ ?_ (B ∘ e)
      (fun i => f (e i)) (fun i => hf (e i)) R (fun i => hR (e i))
    · exact fun _ _ hij => hdisj (e.injective.ne hij)
    · rw [← hcov]
      ext x
      simp only [Set.mem_iUnion, Function.comp_apply]
      exact ⟨fun ⟨i, hi⟩ => ⟨e i, hi⟩, fun ⟨i, hi⟩ => ⟨e.symm i, by simpa using hi⟩⟩
  | h_empty =>
    intro A D _ _ _ hcov _ _ _ _ _
    let idA := MuVFObject.Hom.refl I A
    refine ⟨A, idA, IntegrationTCVF.Section4.MuVFObject.UnaryChain.step idA
      (Or.inr fun _ => rfl), fun x => ?_⟩
    have hx : x.val ∈ ⋃ i, D i := hcov.symm ▸ x.property
    obtain ⟨i, _⟩ := Set.mem_iUnion.mp hx
    exact i.elim
  | @h_option α _ ih =>
    intro A D hD hDA hdisj hcov B f hf R hR
    let C := ⋃ i : α, D (some i)
    have hC := SortedDefinableOver.iUnion fun i : α => hD (some i)
    have hCA : C ⊆ A.carrier := Set.iUnion_subset fun i => hDA (some i)
    let A₂ := IntegrationTCVF.Section4.MuVFObject.restrict A C hC hCA
    have hsub (i : α) : D (some i) ⊆ A₂.carrier :=
      Set.subset_iUnion (fun j : α => D (some j)) i
    have hf' (i : α) : IntegrationTCVF.Section4.MuVFObject.UnaryChain I
        (IntegrationTCVF.Section4.MuVFObject.restrict A₂ (D (some i)) (hD (some i)) (hsub i))
        (B (some i)) (f (some i)) := hf (some i)
    obtain ⟨W₂, g₂, hg₂, hR₂⟩ := ih (A := A₂) (D ∘ some) (fun i => hD (some i)) hsub
      (fun _ _ hij => hdisj (Option.some_injective _ |>.ne hij)) rfl (B ∘ some)
      (fun i => f (some i)) hf' R (fun i => hR (some i))
    have hsplit : Disjoint (D none) C := by
      rw [Set.disjoint_left]
      intro x hx hx'
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx'
      exact Set.disjoint_left.mp (hdisj (show none ≠ some i by simp)) hx hi
    have hcover : D none ∪ C = A.carrier := by
      rw [← hcov]
      ext x
      simp only [Set.mem_union, Set.mem_iUnion, C]
      exact ⟨fun h => h.elim (fun hx => ⟨none, hx⟩) (fun ⟨i, hi⟩ => ⟨some i, hi⟩),
        fun ⟨i, hi⟩ => by
          cases i with
          | none => exact Or.inl hi
          | some j => exact Or.inr ⟨j, hi⟩⟩
    obtain ⟨W, g, hg, h⟩ := IntegrationTCVF.Section4.MuVFObject.UnaryChain.exists_gluedPair I
      (hD none) hC (hDA none) hCA hsplit hcover
      (f none) g₂ (hf none) hg₂
    refine ⟨W, g, hg, fun x => ?_⟩
    rcases h x with ⟨hx, he⟩ | ⟨hx, he⟩
    · exact he.symm ▸ hR none ⟨x.val, hx⟩
    · exact he.symm ▸ hR₂ ⟨x.val, hx⟩

/-- **After Definition 4.21**: a morphism of `μVF[k]` that is, on the pieces of a finite definable
partition of its source, a composite of relatively unary morphisms onto the corresponding pieces of
its target is a composite of relatively unary morphisms (the pieces kept apart by tags and glued,
up to the congruence of Remark 3.5). -/
theorem MuVFObject.UnaryChain.of_pieces {S : SortedSubstructure M₀} (I : MuVFInputs S) {k : ℕ}
    {𝒜 ℬ : MuVFObject M₀ S k} (Φ : 𝒜.Hom ℬ) {ι : Type} [Finite ι]
    (D : ι → Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin 𝒜.rvArity))))
    (hD : ∀ i, SortedDefinableOver M₀ S.carrier (D i)) (hDA : ∀ i, D i ⊆ 𝒜.carrier)
    (hdisj : Pairwise (Function.onFun Disjoint D)) (hcov : (⋃ i, D i) = 𝒜.carrier)
    (D' : ι → Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin ℬ.rvArity))))
    (hD' : ∀ i, SortedDefinableOver M₀ S.carrier (D' i)) (hDB : ∀ i, D' i ⊆ ℬ.carrier)
    (Φi : ∀ i, (MuVFObject.restrict 𝒜 (D i) (hD i) (hDA i)).Hom
      (MuVFObject.restrict ℬ (D' i) (hD' i) (hDB i)))
    (hΦi : ∀ i, IntegrationTCVF.Section4.MuVFObject.UnaryChain I _ _ (Φi i))
    (hagree : ∀ i x (hx : x ∈ (Φi i).toEssential.domain) (hx' : x ∈ Φ.toEssential.domain),
      ((Φi i).toEssential.equiv ⟨x, hx⟩).val = (Φ.toEssential.equiv ⟨x, hx'⟩).val) :
    IntegrationTCVF.Section4.MuVFObject.UnaryChain I 𝒜 ℬ Φ := by
  obtain ⟨W, G, hchain, hG⟩ :=
    IntegrationTCVF.Section4.MuVFObject.UnaryChain.exists_taggedPartition I
      D hD hDA hdisj hcov
      (fun i => IntegrationTCVF.Section4.MuVFObject.restrict ℬ (D' i) (hD' i) (hDB i))
      Φi hΦi (fun x v => ∃ i, ∃ hx : x ∈ (Φi i).toEssential.domain,
        v = ((Φi i).toEssential.equiv ⟨x, hx⟩).val .vf)
      (fun i x => ⟨i, x.property, rfl⟩)
  -- The tagged chains compute the field coordinates of Φ. Recover its RV coordinates using Φ.
  let erase := MuVFObject.Hom.comp I (MuVFObject.Hom.symm I G) Φ
  have hIsFixed : IntegrationTCVF.Section4.EssentialBijection.IsRelativelyUnary
      erase.toEssential := Or.inr fun z => by
    obtain ⟨z, hz, hx⟩ := z
    let x := G.toEssential.equiv.symm ⟨z, hz⟩
    obtain ⟨i, hi, he⟩ := hG x
    have hz' : (G.toEssential.equiv x).val = z :=
      congrArg Subtype.val (G.toEssential.equiv.apply_symm_apply ⟨z, hz⟩)
    exact (congrFun (hagree i x.val hi hx).symm .vf).trans
      (he.symm.trans (congrFun hz' .vf))
  refine IntegrationTCVF.Section4.MuVFObject.UnaryChain.congr
    (IntegrationTCVF.Section4.MuVFObject.UnaryChain.comp hchain
      (IntegrationTCVF.Section4.MuVFObject.UnaryChain.step erase hIsFixed)) ?_
  refine ⟨∅, IntegrationTCVF.Section4.sortedDefinableOver_empty, vfDimLT_empty k, ?_⟩
  rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy -
  change x = y at hxy
  subst y
  have hxG : x ∈ G.toEssential.domain := hx.1
  have he : G.toEssential.equiv.symm (G.toEssential.equiv ⟨x, hxG⟩) = ⟨x, hxG⟩ :=
    G.toEssential.equiv.symm_apply_apply _
  change (Φ.toEssential.equiv ⟨(G.toEssential.equiv.symm
    (G.toEssential.equiv ⟨x, hxG⟩)).val, hx.2.2⟩).val = _
  exact congrArg (fun x : Φ.toEssential.domain => (Φ.toEssential.equiv x).val)
    (Subtype.ext (congrArg (fun z : G.toEssential.domain => z.val) he))

end IntegrationTCVF.Section4
