module

public import TCVFSection3.Exchange
public import TCVFSection3.OrderDerivatives

/-!
# Objects given by definable sets with the identity label

Many objects of this section are definable sets `A ⊆ (RV^×)^n` with the identity label and a
definable volume form; `MuGammaRVObject.ofSet` builds them. A definable partition of the set
cuts the class (`cls_ofSet_union`), the product of two such objects has the identity label
(`prod_setRVObject_label`, proved in `TCVFSection3.Remark324`), and the normalized partial
derivatives of a map can be computed from a function of the residue field that agrees with it
near `1` (`hasNormalizedPartials_of_eventually`).
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5 FirstOrder Set
open Filter Topology

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]

/-- The order topology of the residue field. -/
@[instance_reducible]
scoped instance residueTopology : TopologicalSpace (Residue O) := Preorder.topology _

scoped instance residueOrderTopology : OrderTopology (Residue O) := ⟨rfl⟩

/-- The normalized partial derivatives of `φ` at `a` are the derivatives at `1` of residue
functions that agree with the normalized coordinate functions near `1`. -/
theorem hasNormalizedPartials_of_eventually {m n : ℕ} (φ : (Fin n → RV0 O) → Fin m → RV0 O)
    (a : Fin n → RV0 O) (g : Fin m → Fin n → Residue O → Residue O)
    (hg : ∀ i j, ∀ᶠ s in 𝓝 (1 : Residue O),
      rvResidue O (φ (normalizedChart O a (Function.update 1 j s)) i / φ a i) = g i j s)
    (D : Matrix (Fin m) (Fin n) (Residue O))
    (hd : ∀ i j, IntegrationTCVF.Section2.HasOrderDerivAt (g i j) (D i j) 1) :
    HasNormalizedPartials O φ a D := fun i j =>
  hasOrderDerivativeAt_of_hasOrderDerivAt
    (hasOrderDerivAt_congr_nhds (hd i j) ((hg i j).mono fun _ h => h.symm))

/-! ### Jacobians in terms of the signed values of the labels -/

section JacobianValues

/-- For labels with nonzero coordinates, the `Γ`-Jacobian is the Jacobian of their signed
values. -/
theorem gammaJacobian_eq_valueJacobian {k : ℕ} {a b : Fin k → RV0 O} (ha : ∀ i, a i ≠ 0)
    (hb : ∀ i, b i ≠ 0) :
    gammaJacobian O hO.out a b = (valueJacobian O (fun i => signedLabel O hO.out (a i))
      (fun i => signedLabel O hO.out (b i)) : WithZero (SignedValueGroup O)) := by
  have hprod : ∀ c : Fin k → RV0 O, (∀ i, c i ≠ 0) →
      ∏ i, signedValue O hO.out (c i) =
        ((∏ i, signedLabel O hO.out (c i) : SignedValueGroup O) : WithZero (SignedValueGroup O)) :=
    fun c hc => by
      rw [show ((∏ i, signedLabel O hO.out (c i) : SignedValueGroup O) :
          WithZero (SignedValueGroup O)) = WithZero.coeMonoidHom (∏ i, signedLabel O hO.out (c i))
          from rfl, map_prod]
      exact Finset.prod_congr rfl fun i _ => (signedLabel_coe O hO.out (hc i)).symm
  rw [gammaJacobian, valueJacobian, hprod a ha, hprod b hb, WithZero.coe_mul, WithZero.coe_inv]

theorem signedLabel_snd {t : RV0 O} (ht : t ≠ 0) :
    (((signedLabel O hO.out t).2 : O.ValueGroupˣ) : O.ValueGroup) = unsignedValue O t := by
  obtain ⟨x, rfl⟩ := rv_surjective O t
  have hx : x ≠ 0 := fun h => ht (by rw [h, map_zero])
  have h := signedLabel_coe O hO.out ht
  rw [signedValue_rv_of_ne_zero O hO.out hx, WithZero.coe_inj] at h
  rw [h, unsignedValue_rv]
  rfl

/-- For labels with nonzero coordinates, the `|Γ|`-Jacobian is the absolute value of the
Jacobian of their signed values. -/
theorem absGammaJacobian_eq_valueJacobian {k : ℕ} {a b : Fin k → RV0 O} (ha : ∀ i, a i ≠ 0)
    (hb : ∀ i, b i ≠ 0) :
    absGammaJacobian O a b = (((valueJacobian O
      (fun i => signedLabel O hO.out (a i)) (fun i => signedLabel O hO.out (b i))).2 :
        O.ValueGroupˣ) : O.ValueGroup) := by
  simp only [absGammaJacobian, valueJacobian, Prod.snd_mul, Prod.snd_inv, Prod.snd_prod,
    Units.val_mul, Units.val_inv_eq_inv_val, Units.coe_prod, signedLabel_snd (ha _),
    signedLabel_snd (hb _)]

end JacobianValues

section Canonical

variable {L : Language} [L.Structure K] [L.Structure (Residue O)] {E : Type*}
  {P : E → RV0 O → RV0 O} {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

/-- A definable set `A ⊆ (RV^×)^n` with the identity label, an object of `RV[n]`. -/
@[expose]
def setRVObject {n : ℕ} (A : Set (Fin n → RV0 O)) (hA : isRVSet M₀ S A)
    (hnz : ∀ x ∈ A, ∀ i, x i ≠ 0) : RVObject M₀ S n where
  arity := n
  carrier := A
  definable := hA
  label x := x.val
  graph := definable_identity_label M₀ S hA
  nonzero x i := hnz x.val x.property i
  finiteFibers y := (Set.finite_singleton y).preimage Subtype.val_injective.injOn

/-- The volume form of an object with the identity label is definable when its graph is. -/
theorem definable_setForm {n : ℕ} {A : Set (Fin n → RV0 O)} (ω : (Fin n → RV0 O) → SignedValueGroup O)
    (hω : isRVSet M₀ S {w : Fin n ⊕ Fin 1 → RV0 O | w ∘ Sum.inl ∈ A ∧
      signedValue O hO.out (w (.inr 0)) = ω (w ∘ Sum.inl)}) :
    SortedDefinableOver M₀ S.carrier (gammaGraph (D := A) fun x => ω x.val) := by
  unfold isRVSet at hω
  convert hω using 1
  ext a
  change (∃ x : A, x.val = a .rv ∘ Sum.inl ∧ signedValue O hO.out (a .rv (.inr 0)) = ω x.val) ↔
    (a .rv ∘ Sum.inl ∈ A ∧ signedValue O hO.out (a .rv (.inr 0)) = ω (a .rv ∘ Sum.inl))
  constructor
  · rintro ⟨x, hx, h⟩
    exact ⟨hx ▸ x.property, hx ▸ h⟩
  · rintro ⟨h, h'⟩
    exact ⟨⟨_, h⟩, rfl, h'⟩

/-- A definable set `A ⊆ (RV^×)^n` with the identity label and a definable volume form `ω`, an
object of `μΓRV[n]`. -/
@[expose]
def MuGammaRVObject.ofSet {n : ℕ} (A : Set (Fin n → RV0 O)) (hA : isRVSet M₀ S A)
    (hnz : ∀ x ∈ A, ∀ i, x i ≠ 0) (ω : (Fin n → RV0 O) → SignedValueGroup O)
    (hω : isRVSet M₀ S {w : Fin n ⊕ Fin 1 → RV0 O | w ∘ Sum.inl ∈ A ∧
      signedValue O hO.out (w (.inr 0)) = ω (w ∘ Sum.inl)}) : MuGammaRVObject M₀ S n where
  toRVObject := setRVObject A hA hnz
  form x := ω x.val
  form_graph := definable_setForm ω hω

/-- The constant volume form `vrv(t)`, for `t` over the base, is definable on a definable set. -/
theorem isRVSet_constForm {n : ℕ} {A : Set (Fin n → RV0 O)} (hA : isRVSet M₀ S A) {t : RV0 O}
    (ht : t ∈ S.carrier .rv) (ht0 : t ≠ 0) :
    isRVSet M₀ S {w : Fin n ⊕ Fin 1 → RV0 O | w ∘ Sum.inl ∈ A ∧
      signedValue O hO.out (w (.inr 0)) = signedLabel O hO.out t} := by
  have h := isRVSet_inter (isRVSet_precomp (M := M₀) (S := S) Sum.inl hA)
    (isRVSet_signedValue_eq_param (S := S) (I := Fin n ⊕ Fin 1) (.inr 0) t ht)
  convert h using 1
  ext w
  simp only [mem_ofPred_eq, mem_inter_iff, signedLabel_coe O hO.out ht0]

/-- A definable partition of the set of an object with the identity label cuts its class. -/
theorem cls_ofSet_union (laws : OrdinaryRVProjectionLaws M₀) (sat : RVCountableSaturation S)
    {n : ℕ} {A B C : Set (Fin n → RV0 O)} (hA : isRVSet M₀ S A) (hB : isRVSet M₀ S B)
    (hC : isRVSet M₀ S C) (hnz : ∀ x ∈ A, ∀ i, x i ≠ 0) (hBC : Disjoint B C) (hcover : B ∪ C = A)
    (ω : (Fin n → RV0 O) → SignedValueGroup O)
    (hωA : isRVSet M₀ S {w : Fin n ⊕ Fin 1 → RV0 O | w ∘ Sum.inl ∈ A ∧
      signedValue O hO.out (w (.inr 0)) = ω (w ∘ Sum.inl)})
    (hωB : isRVSet M₀ S {w : Fin n ⊕ Fin 1 → RV0 O | w ∘ Sum.inl ∈ B ∧
      signedValue O hO.out (w (.inr 0)) = ω (w ∘ Sum.inl)})
    (hωC : isRVSet M₀ S {w : Fin n ⊕ Fin 1 → RV0 O | w ∘ Sum.inl ∈ C ∧
      signedValue O hO.out (w (.inr 0)) = ω (w ∘ Sum.inl)}) :
    (muGammaRV M₀ S).cls (MuGammaRVObject.ofSet A hA hnz ω hωA) =
      (muGammaRV M₀ S).cls (MuGammaRVObject.ofSet B hB
        (fun x hx => hnz x (hcover ▸ Or.inl hx)) ω hωB) +
      (muGammaRV M₀ S).cls (MuGammaRVObject.ofSet C hC
        (fun x hx => hnz x (hcover ▸ Or.inr hx)) ω hωC) := by
  have hBA : B ⊆ A := fun x hx => hcover ▸ Or.inl hx
  have hCA : C ⊆ A := fun x hx => hcover ▸ Or.inr hx
  apply GradedScissors.cls_eq_add (C := muGammaRV M₀ S)
  refine ⟨B, C, hB, hC, hBA, hCA, hBC, hcover, ?_, ?_⟩
  · exact MuGammaRVObject.isomorphic_of_reindex laws sat _ _ (Equiv.refl _) (fun _ => Iff.rfl) 1
      (fun _ => rfl) (fun _ => by simp; rfl)
  · exact MuGammaRVObject.isomorphic_of_reindex laws sat _ _ (Equiv.refl _) (fun _ => Iff.rfl) 1
      (fun _ => rfl) (fun _ => by simp; rfl)

/-- A definable bijection whose labels move by a map `φ` is an isomorphism of `μΓRV[k]` as soon as
`φ` has normalized partial derivatives off the label boundary, whose determinant has sign `s`,
and the volume forms satisfy `ω = σ ∘ F · jcb_Γ · s` everywhere (the identity of total weights in
`|Γ|` follows from it). -/
theorem MuGammaRVObject.isomorphic_of_graph (laws : OrdinaryRVProjectionLaws M₀)
    (sat : RVCountableSaturation S) {k : ℕ} (U V : MuGammaRVObject M₀ S k)
    (F : U.carrier ≃ V.carrier)
    (hF : SortedDefinableOver M₀ S.carrier
      (rvGraph (X := CanonicalSort O) fun x : U.carrier => (F x).val))
    (φ : (Fin k → RV0 O) → Fin k → RV0 O)
    (hlabel : ∀ x, (V.label (F x) : Fin k → RV0 O) = φ (U.label x))
    (D : U.carrier → Matrix (Fin k) (Fin k) (Residue O)) (s : U.carrier → ℤˣ)
    (hD : ∀ x : U.carrier, x.val ∉ labelBoundary U.toRVObject →
      HasNormalizedPartials O φ (U.label x) (D x))
    (hdet : ∀ x : U.carrier, x.val ∉ labelBoundary U.toRVObject →
      signedValue O hO.out (residueRV O (D x).det) = signElement O (s x))
    (hω : ∀ x : U.carrier, U.form x = V.form (F x) *
      valueJacobian O (fun i => signedLabel O hO.out (U.label x i))
        (fun i => signedLabel O hO.out (V.label (F x) i)) * signElement O (s x)) :
    U.Isomorphic V := by
  refine gammaHom_of_graph laws sat U V F hF φ hlabel D hD (fun x hx => ?_) (fun x => ?_)
  · rw [← hlabel x, signedValue_rvJacobian, gammaJacobian_eq_valueJacobian
      (label_ne_zero U.toRVObject x) (label_ne_zero V.toRVObject (F x)), hdet x hx, hω x,
      WithZero.coe_mul, WithZero.coe_mul, mul_assoc]
  · rw [← hlabel x, absGammaJacobian_eq_valueJacobian (label_ne_zero U.toRVObject x)
      (label_ne_zero V.toRVObject (F x)), hω x, Prod.snd_mul, Prod.snd_mul, signElement_snd,
      mul_one, Units.val_mul]

end Canonical

end IntegrationTCVF.Section3
