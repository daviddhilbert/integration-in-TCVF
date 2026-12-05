module

public import TCVFSection3.GenericContinuity
public import TCVFSection3.LocalBijection
public import TCVFSection3.Relabel
public import TCVFSection3.Restriction
public import Section4.GlueRVEquivalences

/-!
# Morphisms of `μRV[k]`: identity, restriction and gluing

Basic operations on the morphisms of `μRV[k]` (Definition 3.10) used throughout Section 5:
the identity, the restriction of a morphism to a definable subset and its image (the `RV`-valued
counterpart of Section 3's `MuGammaRVObject.isomorphic_restrict`), and the gluing of two morphisms
defined on the two parts of a cut.

The hypotheses are those of Section 3's restriction theorem, bundled in `RVRegularityInputs`.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5
  IntegrationTCVF.Section2 IntegrationTCVF.Section3 FirstOrder Set

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language} [L.Structure K] [L.Structure (Residue O)]
  {E : Type*} {P : E → RV0 O → RV0 O} {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

variable (S) in
/-- The hypotheses of Section 3's restriction of isomorphisms (`MuGammaRVObject.isomorphic_restrict`):
the dimension laws of `RV`, countable saturation over `S`, generic smoothness in residue-torsor
charts, a section of the value map and the separation of `Γ` and the residue field over it. -/
structure RVRegularityInputs where
  laws : OrdinaryRVProjectionLaws M₀
  sat : RVCountableSaturation S
  tsmooth : TorsorGenericSmoothness O M₀
  section_ : RVValueSection O
  separate : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)), isRVSet M₀ S D →
    SeparatedSets (fun _ => True) (fun _ => True)
      {w : (I → O.ValueGroupˣ) × (I → Residue O) | (fun i => section_.join (w.1 i) (w.2 i)) ∈ D}


/-- The identity morphism of an object of `μRV[k]`. -/
theorem muRV_isomorphic_refl {k : ℕ} (laws : OrdinaryRVProjectionLaws M₀)
    (sat : RVCountableSaturation S) (U : MuRVObject M₀ S k) : U.Isomorphic U :=
  U.isomorphic_refl laws sat

/-- The image `F(A)` of a subset under a morphism of `μRV[k]`. -/
@[expose]
def rvHomImage {k : ℕ} {U V : MuRVObject M₀ S k} (F : U.Hom V) (A : Set (Fin U.arity → RV0 O)) :
    Set (Fin V.arity → RV0 O) :=
  {y | ∃ x : U.carrier, x.val ∈ A ∧ (F.toEquiv x).val = y}

theorem rvHomImage_subset {k : ℕ} {U V : MuRVObject M₀ S k} (F : U.Hom V) (A : Set (Fin U.arity → RV0 O)) :
    rvHomImage F A ⊆ V.carrier := by
  rintro _ ⟨x, -, rfl⟩
  exact (F.toEquiv x).property

theorem isRVSet_rvHomImage {k : ℕ} {U V : MuRVObject M₀ S k} (F : U.Hom V) {A : Set (Fin U.arity → RV0 O)}
    (hA : isRVSet M₀ S A) : isRVSet M₀ S (rvHomImage F A) := by
  have hFg : isRVSet M₀ S {w : Fin U.arity ⊕ Fin V.arity → RV0 O | ∃ x : U.carrier,
      x.val = w ∘ Sum.inl ∧ (F.toEquiv x).val = w ∘ Sum.inr} := F.definable
  have hD := isRVSet_inter (isRVSet_precomp (M := M₀) (S := S)
      (Sum.swap : Fin U.arity ⊕ Fin V.arity → Fin V.arity ⊕ Fin U.arity) hFg)
    (isRVSet_precomp (M := M₀) (S := S) (Sum.inr : Fin U.arity → Fin V.arity ⊕ Fin U.arity) hA)
  convert isRVSet_project (M := M₀) (S := S) hD using 1
  ext y
  constructor
  · rintro ⟨x, hxA, rfl⟩
    exact ⟨x.val, ⟨x, rfl, rfl⟩, hxA⟩
  · rintro ⟨z, ⟨x, hx, hFx⟩, hzA⟩
    have he : x.val = z := hx
    exact ⟨x, he.symm ▸ hzA, hFx⟩

open Filter Topology

/-- The correspondence has a continuous local branch at each pair outside a small exceptional set. -/
private theorem exists_rvHom_localFunction {k : ℕ} (I : RVRegularityInputs S)
    (U V : RVObject M₀ S k) (F : U.carrier → V.carrier)
    (hF : SortedDefinableOver M₀ S.carrier
      (rvGraph (X := CanonicalSort O) fun x : U.carrier => (F x).val)) :
    ∃ B : Set (Fin U.arity → RV0 O), isRVSet M₀ S B ∧ RVDimLT O B k ∧
      ∀ x : U.carrier, x.val ∉ B → ∃ ψ : (Fin k → RV0 O) → Fin k → RV0 O,
        IsLocalFunctionAt O (rvCorrespondence U V F) (U.label x) (V.label (F x)) ψ ∧
          ContinuousAt ψ (U.label x) := by
  obtain ⟨B, hB, hBk, hbox⟩ := exists_small_set_mem_interior_boxLocus
    I.laws I.sat I.tsmooth I.section_ I.separate U V F hF
  refine ⟨B, hB, hBk, fun x hx => ?_⟩
  obtain ⟨U₀, V₀, ψ, hU₀, hV₀, hu, hv, hmaps, hcont, hiff⟩ :=
    exists_localFunction_of_mem_interior (hbox x hx)
      (show (U.label x, V.label (F x)) ∈ rvCorrespondence U V F from ⟨x, rfl⟩)
  exact ⟨ψ, ⟨U₀, V₀, hU₀, hV₀, hu, hv, hmaps, hiff⟩, hcont.continuousAt (hU₀.mem_nhds hu)⟩

/-- Nested correspondences with these local functions have the same germ at `(u, v)`. -/
private theorem normalizedJacobian_iff_of_subset {k : ℕ}
    {C D : Set ((Fin k → RV0 O) × (Fin k → RV0 O))} {u v : Fin k → RV0 O} {J : Residue O}
    (hCD : C ⊆ D) (huv : (u, v) ∈ C) {ψ χ : (Fin k → RV0 O) → Fin k → RV0 O}
    (hC : IsLocalFunctionAt O C u v ψ) (hψ : ContinuousAt ψ u)
    (hD : IsLocalFunctionAt O D u v χ) :
    HasNormalizedJacobian O C u v J ↔ HasNormalizedJacobian O D u v J := by
  obtain ⟨U₁, V₁, hU₁, hV₁, hu₁, hv₁, _, hiff₁⟩ := hC
  obtain ⟨U₂, V₂, hU₂, hV₂, hu₂, hv₂, _, hiff₂⟩ := hD
  have hvψ : v = ψ u := (hiff₁ u hu₁ v hv₁).mp huv
  have hV : IsOpen (V₁ ∩ V₂) := hV₁.inter hV₂
  have hv : v ∈ V₁ ∩ V₂ := ⟨hv₁, hv₂⟩
  have hN : U₁ ∩ U₂ ∩ ψ ⁻¹' (V₁ ∩ V₂) ∈ 𝓝 u :=
    inter_mem ((hU₁.inter hU₂).mem_nhds ⟨hu₁, hu₂⟩)
      (hψ.preimage_mem_nhds (hV.mem_nhds (hvψ ▸ hv)))
  obtain ⟨N, hNsub, hNopen, huN⟩ := mem_nhds_iff.mp hN
  have hCψ (a) (ha : a ∈ N) (b) (hb : b ∈ V₁ ∩ V₂) : (a, b) ∈ C ↔ b = ψ a :=
    hiff₁ a (hNsub ha).1.1 b hb.1
  have hDψ (a) (ha : a ∈ N) (b) (hb : b ∈ V₁ ∩ V₂) : (a, b) ∈ D ↔ b = ψ a := by
    have haχ := (hiff₂ a (hNsub ha).1.2 (ψ a) (hNsub ha).2.2).mp
      (hCD ((hCψ a ha (ψ a) (hNsub ha).2).mpr rfl))
    rw [hiff₂ a (hNsub ha).1.2 b hb.2, ← haχ]
  have transport {X Y : Set ((Fin k → RV0 O) × (Fin k → RV0 O))}
      (hX : ∀ a ∈ N, ∀ b ∈ V₁ ∩ V₂, (a, b) ∈ X ↔ b = ψ a)
      (hY : ∀ a ∈ N, ∀ b ∈ V₁ ∩ V₂, (a, b) ∈ Y ↔ b = ψ a)
      (hJ : HasNormalizedJacobian O X u v J) : HasNormalizedJacobian O Y u v J := by
    obtain ⟨φ, D₀, ⟨U₀, V₀, hU₀, hV₀, hu₀, hv₀, _, hiff₀⟩, hpart, hdet⟩ := hJ
    have hW : U₀ ∩ N ∩ ψ ⁻¹' V₀ ∈ 𝓝 u :=
      inter_mem ((hU₀.inter hNopen).mem_nhds ⟨hu₀, huN⟩)
        (hψ.preimage_mem_nhds (hV₀.mem_nhds (hvψ ▸ hv₀)))
    obtain ⟨W, hWsub, hWopen, huW⟩ := mem_nhds_iff.mp hW
    refine ⟨φ, D₀, ⟨W, V₀ ∩ (V₁ ∩ V₂), hWopen, hV₀.inter hV, huW, ⟨hv₀, hv⟩,
      ?_, ?_⟩, hpart, hdet⟩
    · intro a ha
      obtain ⟨⟨ha₀, haN⟩, hψ₀⟩ := hWsub ha
      have hψV := (hNsub haN).2
      have he := (hiff₀ a ha₀ (ψ a) hψ₀).mp ((hX a haN (ψ a) hψV).mpr rfl)
      exact he ▸ ⟨hψ₀, hψV⟩
    · intro a ha b hb
      obtain ⟨⟨ha₀, haN⟩, _⟩ := hWsub ha
      exact (hY a haN b hb.2).trans ((hX a haN b hb.2).symm.trans (hiff₀ a ha₀ b hb.1))
  exact ⟨transport hCψ hDψ, transport hDψ hCψ⟩

/-- **Restriction of morphisms.** A morphism `F : U → V` of `μRV[k]` restricts to a morphism from
`U` restricted to a definable `A ⊆ U` onto `V` restricted to `F(A)`, with the same map. -/
theorem exists_restrict_rvHom {k : ℕ} {U V : MuRVObject M₀ S k} (I : RVRegularityInputs S)
    (F : U.Hom V)
    (A : Set (Fin U.arity → RV0 O)) (hA : isRVSet M₀ S A) (hAU : A ⊆ U.carrier) :
    ∃ G : (U.restrict A hA hAU).Hom
        (V.restrict (rvHomImage F A) (isRVSet_rvHomImage F hA)
          (rvHomImage_subset F A)),
      ∀ x : A, (G.toEquiv x).val = (F.toEquiv ⟨x.val, hAU x.property⟩).val := by
  let U' := U.restrict A hA hAU
  let V' := V.restrict (rvHomImage F A) (isRVSet_rvHomImage F hA) (rvHomImage_subset F A)
  have hInv : ∀ y : V.carrier, y.val ∈ rvHomImage F A → (F.toEquiv.symm y).val ∈ A := by
    rintro y ⟨x, hx, he⟩
    have h : F.toEquiv.symm y = x :=
      (Equiv.symm_apply_eq F.toEquiv).mpr (Subtype.ext he.symm)
    exact h.symm ▸ hx
  let G : A ≃ rvHomImage F A :=
    { toFun := fun x => ⟨(F.toEquiv ⟨x.val, hAU x.property⟩).val, ⟨_, x.property, rfl⟩⟩
      invFun := fun y => ⟨(F.toEquiv.symm ⟨y.val, rvHomImage_subset F A y.property⟩).val,
        hInv _ y.property⟩
      left_inv := fun x => Subtype.ext (congrArg (fun z : U.carrier => z.val)
        (F.toEquiv.symm_apply_apply ⟨x.val, hAU x.property⟩))
      right_inv := fun y => Subtype.ext (congrArg (fun z : V.carrier => z.val)
        (F.toEquiv.apply_symm_apply ⟨y.val, rvHomImage_subset F A y.property⟩)) }
  have hG : SortedDefinableOver M₀ S.carrier
      (rvGraph (X := CanonicalSort O) fun x : A => (G x).val) :=
    rvGraph_restrict hAU (fun x : U.carrier => (F.toEquiv x).val) F.definable hA
  have hsub : U'.data.correspondence V'.data G ⊆ U.data.correspondence V.data F.toEquiv := by
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨x.val, hAU x.property⟩, rfl⟩
  obtain ⟨B₀, hB₀, hB₀k, hgen⟩ := F.generic
  obtain ⟨B₁, hB₁, hB₁k, hlocal⟩ :=
    exists_rvHom_localFunction I U'.toRVObject V'.toRVObject G hG
  refine ⟨⟨G, hG, ⟨B₀ ∪ B₁, SortedDefinableOver.union hB₀ hB₁,
    rvDimLT_union I.laws hB₀ hB₁ hB₀k hB₁k, fun x hx => ?_⟩,
    fun x => F.everywhere ⟨x.val, hAU x.property⟩⟩, fun _ => rfl⟩
  let x' : U.carrier := ⟨x.val, hAU x.property⟩
  obtain ⟨J, hJ, hform⟩ := hgen x' (fun h => hx (Or.inl h))
  obtain ⟨ψ, hψ, hψc⟩ := hlocal x (fun h => hx (Or.inr h))
  obtain ⟨χ, D, hχ, hpart, hdet⟩ := hJ
  have hmem : (U.label x', V.label (F.toEquiv x')) ∈ U'.data.correspondence V'.data G := ⟨x, rfl⟩
  have hψ' : IsLocalFunctionAt O (U'.data.correspondence V'.data G)
      (U.label x') (V.label (F.toEquiv x')) ψ := hψ
  exact ⟨J, (normalizedJacobian_iff_of_subset hsub hmem hψ' hψc hχ).mpr
    ⟨χ, D, hχ, hpart, hdet⟩, hform⟩

/-- The Jacobian identity from a piece survives in the full correspondence wherever the latter
is locally a function, outside a definable set of small dimension. -/
private theorem exists_glue_rvHom_piece {k : ℕ} {U V : MuRVObject M₀ S k}
    (I : RVRegularityInputs S)
    {A : Set (Fin U.arity → RV0 O)} (hA : isRVSet M₀ S A) (hAU : A ⊆ U.carrier)
    {A' : Set (Fin V.arity → RV0 O)} (hA' : isRVSet M₀ S A') (hA'V : A' ⊆ V.carrier)
    (F : (U.restrict A hA hAU).Hom (V.restrict A' hA' hA'V))
    (e : U.carrier → V.carrier)
    (he : ∀ x : A, (e ⟨x.val, hAU x.property⟩).val = (F.toEquiv x).val) :
    ∃ X : Set (Fin U.arity → RV0 O), isRVSet M₀ S X ∧ RVDimLT O X k ∧
      ∀ x : A, x.val ∉ X →
        let x₀ : U.carrier := ⟨x.val, hAU x.property⟩
        (∃ χ, IsLocalFunctionAt O (U.data.correspondence V.data e)
          (U.label x₀) (V.label (e x₀)) χ) →
        ∃ J : Residue O, HasNormalizedJacobian O (U.data.correspondence V.data e)
          (U.label x₀) (V.label (e x₀)) J ∧
          U.form x₀ = V.form (e x₀) * rvJacobian O (U.label x₀) (V.label (e x₀)) J := by
  have he' (x : A) : e ⟨x.val, hAU x.property⟩ =
      ⟨(F.toEquiv x).val, hA'V (F.toEquiv x).property⟩ := Subtype.ext (he x)
  have hsub : (U.restrict A hA hAU).data.correspondence
      (V.restrict A' hA' hA'V).data F.toEquiv ⊆ U.data.correspondence V.data e := by
    rintro p ⟨z, hz⟩
    refine ⟨⟨z.val, hAU z.property⟩, ?_⟩
    change (U.label ⟨z.val, hAU z.property⟩, V.label (e ⟨z.val, hAU z.property⟩)) = p
    rw [he' z]
    exact hz
  obtain ⟨B, hB, hBk, hgen⟩ := F.generic
  obtain ⟨D, hD, hDk, hsmall⟩ := exists_rvHom_localFunction I
    (U.restrict A hA hAU).toRVObject (V.restrict A' hA' hA'V).toRVObject F.toEquiv F.definable
  refine ⟨B ∪ D, SortedDefinableOver.union hB hD, rvDimLT_union I.laws hB hD hBk hDk, ?_⟩
  intro x hx
  dsimp only
  rintro ⟨χ, hχ⟩
  obtain ⟨J, hJ, hform⟩ := hgen x (fun h => hx (Or.inl h))
  obtain ⟨ψ, hψ, hψc⟩ := hsmall x (fun h => hx (Or.inr h))
  rw [he' x] at hχ ⊢
  have hmem : (U.label ⟨x.val, hAU x.property⟩,
      V.label ⟨(F.toEquiv x).val, hA'V (F.toEquiv x).property⟩) ∈
      (U.restrict A hA hAU).data.correspondence (V.restrict A' hA' hA'V).data F.toEquiv :=
    ⟨x, rfl⟩
  exact ⟨J, (normalizedJacobian_iff_of_subset hsub hmem hψ hψc hχ).mp hJ, hform⟩

/-- **Gluing of morphisms.** Let `U` be cut into definable `A`, `B` and `V` into definable
`A'`, `B'`. Morphisms `U|A → V|A'` and `U|B → V|B'` of `μRV[k]` glue to a morphism `U → V`
that agrees with them on `A` and on `B`. -/
theorem exists_glue_rvHom {k : ℕ} {U V : MuRVObject M₀ S k} (I : RVRegularityInputs S)
    {A B : Set (Fin U.arity → RV0 O)} (hA : isRVSet M₀ S A) (hB : isRVSet M₀ S B)
    (hAU : A ⊆ U.carrier) (hBU : B ⊆ U.carrier) (hAB : Disjoint A B) (hU : A ∪ B = U.carrier)
    {A' B' : Set (Fin V.arity → RV0 O)} (hA' : isRVSet M₀ S A') (hB' : isRVSet M₀ S B')
    (hA'V : A' ⊆ V.carrier) (hB'V : B' ⊆ V.carrier) (hAB' : Disjoint A' B')
    (hV : A' ∪ B' = V.carrier)
    (F : (U.restrict A hA hAU).Hom (V.restrict A' hA' hA'V))
    (G : (U.restrict B hB hBU).Hom (V.restrict B' hB' hB'V)) :
    ∃ H : U.Hom V,
      (∀ x : A, (H.toEquiv ⟨x.val, hAU x.property⟩).val = (F.toEquiv x).val) ∧
      (∀ x : B, (H.toEquiv ⟨x.val, hBU x.property⟩).val = (G.toEquiv x).val) := by
  classical
  let C : Fin 2 → Set (Fin U.arity → RV0 O) := ![A, B]
  let D : Fin 2 → Set (Fin V.arity → RV0 O) := ![A', B']
  let f : ∀ i : Fin 2, C i ≃ D i :=
    Fin.cases F.toEquiv (Fin.cases G.toEquiv (fun i => i.elim0))
  have hC : (⋃ i, C i) = U.carrier := by
    rw [← hU]
    ext
    simp [C, Fin.exists_fin_two]
  have hD : (⋃ i, D i) = V.carrier := by
    rw [← hV]
    ext
    simp [D, Fin.exists_fin_two]
  have disjoint_pair {n : ℕ} {s t : Set (Fin n → RV0 O)} (h : Disjoint s t) :
      Pairwise fun i j : Fin 2 => Disjoint (![s, t] i) (![s, t] j) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact h
    · exact h.symm
    · exact (hij rfl).elim
  have hf (i : Fin 2) : SortedDefinableOver M₀ S.carrier
      (rvGraph (X := CanonicalSort O) fun x => (f i x).val) := by
    fin_cases i
    · exact F.definable
    · exact G.definable
  obtain ⟨e, he, heq⟩ :=
    glue_rv_equivalences (M := M₀) (S := S) C D hC hD (disjoint_pair hAB) (disjoint_pair hAB') f hf
  have hFA (x : A) : (e ⟨x.val, hAU x.property⟩).val = (F.toEquiv x).val :=
    heq 0 x ⟨x.val, hAU x.property⟩ rfl
  have hGB (x : B) : (e ⟨x.val, hBU x.property⟩).val = (G.toEquiv x).val :=
    heq 1 x ⟨x.val, hBU x.property⟩ rfl
  refine ⟨⟨e, he, ?_, ?_⟩, hFA, hGB⟩
  · obtain ⟨X, hX, hXk, hlocal⟩ := exists_rvHom_localFunction I U.toRVObject V.toRVObject e he
    obtain ⟨XA, hXA, hXAk, hgenA⟩ := exists_glue_rvHom_piece I hA hAU hA' hA'V F e hFA
    obtain ⟨XB, hXB, hXBk, hgenB⟩ := exists_glue_rvHom_piece I hB hBU hB' hB'V G e hGB
    refine ⟨X ∪ (XA ∪ XB), hX.union (hXA.union hXB),
      rvDimLT_union I.laws hX (hXA.union hXB) hXk (rvDimLT_union I.laws hXA hXB hXAk hXBk),
      fun x hx => ?_⟩
    obtain ⟨χ, hχ, _⟩ := hlocal x (fun h => hx (Or.inl h))
    rcases hU.ge x.property with ha | hb
    · exact hgenA ⟨x.val, ha⟩ (fun h => hx (Or.inr (Or.inl h))) ⟨χ, hχ⟩
    · exact hgenB ⟨x.val, hb⟩ (fun h => hx (Or.inr (Or.inr h))) ⟨χ, hχ⟩
  · intro x
    change unsignedValue O (U.form x) =
      unsignedValue O (V.form (e x)) * absGammaJacobian O (U.label x) (V.label (e x))
    rcases hU.ge x.property with hx | hx
    · let a : A := ⟨x.val, hx⟩
      have hey : e x = ⟨(F.toEquiv a).val, hA'V (F.toEquiv a).property⟩ :=
        Subtype.ext (hFA a)
      rw [hey]
      exact F.everywhere a
    · let b : B := ⟨x.val, hx⟩
      have hey : e x = ⟨(G.toEquiv b).val, hB'V (G.toEquiv b).property⟩ :=
        Subtype.ext (hGB b)
      rw [hey]
      exact G.everywhere b

end IntegrationTCVF.Section5
