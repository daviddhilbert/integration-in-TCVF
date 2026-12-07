module

public import TCVFSection2.Standing
public import TCVFSection2.SignedValueQuotient
public import Section2.ResidueCells
public import Section2.RVMonomials
public import Section4.ResidueFamilyEuler
public import Section5.FixedBaseResidueCalculus

/-!
# Remark 2.11: geometric Euler characteristic on finite-value RV sets

The ordinary o-minimal Euler weight of a residue normal form is the sum of the weights of
the translated signed fibres. All choices of translating points give the same sum.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section2

open FirstOrder Set
open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4 GeneralizedEuler.Section5
open scoped BigOperators

set_option linter.style.haveILetI false

section Fibres

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  (O : ValuationSubring K) (hO : IsOrderConvex O)

/-- The fibre of a set of RV tuples above a tuple of signed values in Remark 2.11. -/
@[expose] def rvSignedFiber {I : Type} (U : Set (I → RV0 O))
    (γ : I → WithZero (SignedValueGroup O)) : Set (I → RV0 O) :=
  {x ∈ U | signedValue O hO ∘ x = γ}

/-- A finite signed value image has a finite unsigned value image. -/
theorem rvUnsignedValues_finite {n : ℕ} {U : Set (Fin n → RV0 O)}
    (fin : (range fun x : U => signedValue O hO ∘ x.val).Finite) :
    Finite (range fun x : U => unsignedValue O ∘ x.val) := by
  have eq : (range fun x : U => unsignedValue O ∘ x.val) =
      (fun γ : Fin n → WithZero (SignedValueGroup O) => signedToUnsignedWithZero O ∘ γ) ''
        (range fun x : U => signedValue O hO ∘ x.val) := by
    rw [← Set.range_comp]
    congr 1
    funext x i
    exact (signedToUnsigned_signedValue O hO (x.val i)).symm
  exact eq.symm ▸ fin.image _

variable {L : Language} [L.Structure K] [L.Structure (Residue O)] {E : Type*}
  (p : E → RV0 O → RV0 O)

local notation "M" => canonicalStructure (L := L) O hO p

private theorem rvSignedFiber_definable_univ {n : ℕ} {U : Set (Fin n → RV0 O)}
    (hU : SortedDefinableOver M (fun _ => univ)
      {a : ∀ s, RVVariables (Fin n) s → CanonicalSort O s | a .rv ∈ U})
    {γ : Fin n → WithZero (SignedValueGroup O)} {x : Fin n → RV0 O}
    (hx : x ∈ rvSignedFiber O hO U γ) :
    SortedDefinableOver M (fun _ => univ)
      {a : ∀ s, RVVariables (Fin n) s → CanonicalSort O s | a .rv ∈ rvSignedFiber O hO U γ} := by
  let X := ∀ s, RVVariables (Fin n) s → CanonicalSort O s
  let A : TCsort → Type _ := fun s =>
    (univ : Set (CanonicalSort O s)) ⊕ RVVariables (Fin n) s
  have hcoord (i : Fin n) : SortedDefinableOver M (fun _ => univ)
      {a : X | signedValue O hO (a .rv i) = signedValue O hO (x i)} := by
    let left : SortedTerm L E A .rv := .var (.inr i)
    let right : SortedTerm L E A .rv := .var (.inl ⟨x i, mem_univ _⟩)
    refine ⟨rvSameSignedValueFormula left right, fun a => ?_⟩
    change signedValue O hO (a .rv i) = signedValue O hO (x i) ↔ _
    simpa only [left, right, SortedTerm.realize, Sum.elim_inl,
      Sum.elim_inr] using (realize_rvSameSignedValueFormula O hO p left right
        (fun s => Sum.elim Subtype.val (a s))).symm
  have hd := hU.inter (SortedDefinableOver.iInter hcoord)
  convert hd using 1
  ext a
  simp only [rvSignedFiber, mem_ofPred_eq, mem_inter_iff, mem_iInter]
  rw [← hx.2, funext_iff]
  rfl

end Fibres

section OrdinaryWeight

variable {R : Type*} {L : Language} [L.Structure R] {B : Set R}
  (euler : OrdinaryResidueEuler L B)

private theorem ordinaryWeight_iso {I J : Type} [Finite I] [Finite J]
    {D : Set (I → R)} {C : Set (J → R)} (dD : B.Definable L D) (dC : B.Definable L C)
    (e : D ≃ C)
    (graph : B.Definable L {w : I ⊕ J → R | ∃ x : D,
      x.val = w ∘ Sum.inl ∧ (e x).val = w ∘ Sum.inr}) :
    euler.weight D dD = euler.weight C dC := by
  let f : (Σ _ : PUnit, D) ≃ (Σ _ : PUnit, C) := Equiv.sigmaCongrRight fun _ => e
  have hf (a c : PUnit) : B.Definable L {w : I ⊕ J → R | ∃ x : D, ∃ y : C,
      x.val = w ∘ Sum.inl ∧ y.val = w ∘ Sum.inr ∧ f ⟨a, x⟩ = ⟨c, y⟩} := by
    cases a
    cases c
    convert graph using 1
    ext w
    simp [f, eq_comm]
  have law := euler.iso (fun _ => D) (fun _ => C) (fun _ => dD) (fun _ => dC) f hf
  simpa using law

private theorem ordinaryWeight_congr {I : Type} [Finite I] {D C : Set (I → R)}
    (eq : D = C) (dD : B.Definable L D) (dC : B.Definable L C) :
    euler.weight D dD = euler.weight C dC := by
  subst C
  rfl

private theorem ordinaryWeight_iUnion {I : Type} {J : Type*} [Finite I] [Fintype J]
    (D : J → Set (I → R)) (dD : ∀ j, B.Definable L (D j))
    (disj : Pairwise (fun i j => Disjoint (D i) (D j))) :
    euler.weight (⋃ j, D j) (definable_iUnion_of_finite dD) = ∑ j, euler.weight (D j) (dD j) := by
  classical
  have sum_on (s : Finset J) : euler.weight (⋃ j ∈ s, D j)
      (definable_biUnion_finset dD s) = ∑ j ∈ s, euler.weight (D j) (dD j) := by
    induction s using Finset.induction_on with
    | empty =>
      simpa using euler.empty I
    | insert j s hj ih =>
      have hd : Disjoint (D j) (⋃ k ∈ s, D k) := by
        refine disjoint_left.mpr ?_
        intro x hx hy
        obtain ⟨k, hk⟩ := mem_iUnion.mp hy
        obtain ⟨hks, hky⟩ := mem_iUnion.mp hk
        exact disjoint_left.mp (disj (fun e : j = k => hj (e.symm ▸ hks))) hx hky
      have eq : (⋃ k ∈ insert j s, D k) = D j ∪ ⋃ k ∈ s, D k := by
        ext x
        simp only [mem_iUnion, Finset.mem_insert, mem_union]
        exact ⟨fun ⟨k, h, hx⟩ => h.elim (fun e => .inl (e ▸ hx))
          (fun hs => .inr ⟨k, hs, hx⟩),
          fun h => h.elim (fun hx => ⟨j, .inl rfl, hx⟩)
            (fun ⟨k, hs, hx⟩ => ⟨k, .inr hs, hx⟩)⟩
      rw [Finset.sum_insert hj, ← ih]
      have cut := euler.cut (D j) (⋃ k ∈ s, D k) (dD j) (definable_biUnion_finset dD s) hd
      exact (ordinaryWeight_congr euler eq _ _).trans cut
  simpa using sum_on Finset.univ

end OrdinaryWeight

section NormalForms

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {L : Language.{u, u}} [L.Structure K] (O : ValuationSubring K) [L.Structure (Residue O)]
  (hO : IsOrderConvex O) {E : Type u} (p : E → RV0 O → RV0 O)

local notation "M" => canonicalStructure (L := L) O hO p

private theorem ordinaryDefinable_of_embedded {I : Type} [Finite I]
    (hA : HasInducedResidueDefinability O M) {R : Set (I → Residue O)}
    (hR : SortedDefinableOver M (fun _ => univ)
      {a : ∀ s, RVVariables I s → CanonicalSort O s | a .rv ∈ embeddedResidueSet O R}) :
    (univ : Set (Residue O)).Definable L R :=
  ResidueDefinableOver.toDefinable
    (S := ⟨fun _ => univ, fun _ _ _ => mem_univ _⟩) (Q := fun x => x ∈ R) hA hR

private def residueEmbedding {I : Type} (R : Set (I → Residue O)) :
    R ≃ embeddedResidueSet O R :=
  (Equiv.ofInjective (fun r : R => residueRV O ∘ r.val) (fun _ _ h =>
    Subtype.ext (funext fun i => residueRV_injective O (congrFun h i)))).trans
    (Equiv.subtypeEquivProp (congrArg (fun S : Set (I → RV0 O) => (· ∈ S)) (by
      rw [embeddedResidueSet_eq_image]
      exact (Set.range_comp' (fun r : (I → Residue O) => residueRV O ∘ r)
        (fun r : R => r.val)).trans (by rw [Subtype.range_coe]))))

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem residueEmbedding_val {I : Type} (R : Set (I → Residue O)) (r : R) :
    (residueEmbedding O R r).val = residueRV O ∘ r.val := rfl

private theorem normalForm_restrict {I J : Type} [Finite I] [Finite J]
    (hA : HasInducedResidueDefinability (L := L) O M)
    {U D : Set (I → RV0 O)} {R : Set (J → Residue O)}
    (sub : D ⊆ U) (hD : SortedDefinableOver M (fun _ => univ)
      {a : ∀ s, RVVariables I s → CanonicalSort O s | a .rv ∈ D})
    (e : U ≃ embeddedResidueSet O R)
    (he : SortedDefinableOver M (fun _ => univ) (rvGraph (fun x => (e x).val))) :
    let C : Set (J → Residue O) :=
      {r | ∃ x : D, (e ⟨x.val, sub x.property⟩).val = residueRV O ∘ r}
    (univ : Set (Residue O)).Definable L C ∧
      RVDefinablyEquivalent M (fun _ => univ) D (embeddedResidueSet O C) := by
  let f (x : D) : J → RV0 O := (e ⟨x.val, sub x.property⟩).val
  let C : Set (J → Residue O) := {r | residueRV O ∘ r ∈ range f}
  have hf : Function.Injective f := fun _ _ h => Subtype.ext
    (congrArg (fun t : U => t.val) (e.injective (Subtype.ext h)))
  have heq : embeddedResidueSet O C = range f := by
    ext y
    rw [mem_embeddedResidueSet_iff]
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact hr
    · rintro ⟨x, rfl⟩
      obtain ⟨r, _, hr⟩ := (mem_embeddedResidueSet_iff O).mp
        (e ⟨x.val, sub x.property⟩).property
      exact ⟨r, ⟨x, hr.symm⟩, hr⟩
  have hg : SortedDefinableOver M (fun _ => univ) (rvGraph f) := by
    have hd := hD.pullback_relabel (W := RVVariables (I ⊕ J)) (fun s => match s with
      | .vf => id
      | .rv => Sum.inl)
    convert he.inter hd using 1
    ext a
    constructor
    · rintro ⟨x, hx, hfx⟩
      refine ⟨⟨⟨x.val, sub x.property⟩, hx, hfx⟩, ?_⟩
      change a .rv ∘ Sum.inl ∈ D
      exact hx ▸ x.property
    · rintro ⟨⟨x, hx, hfx⟩, hm⟩
      change a .rv ∘ Sum.inl ∈ D at hm
      exact ⟨⟨x.val, hx.symm ▸ hm⟩, hx, hfx⟩
  have dC : (univ : Set (Residue O)).Definable L C := by
    apply ordinaryDefinable_of_embedded O hO p hA
    rw [heq]
    exact definable_range_of_rvGraph (X := CanonicalSort O) f hg
  let eqv := (Equiv.ofInjective f hf).trans
    (Equiv.subtypeEquivProp (congrArg (fun S : Set (J → RV0 O) => (· ∈ S)) heq.symm))
  exact ⟨dC, eqv, hg⟩

private theorem normalForm_weight_eq (euler : OrdinaryResidueEuler L (univ : Set (Residue O)))
    (hA : HasInducedResidueDefinability O M)
    {I J : Type} [Finite I] [Finite J] {R : Set (I → Residue O)} {C : Set (J → Residue O)}
    (dR : (univ : Set (Residue O)).Definable L R)
    (dC : (univ : Set (Residue O)).Definable L C)
    (h : RVDefinablyEquivalent M (fun _ => univ) (embeddedResidueSet O R) (embeddedResidueSet O C)) :
    euler.weight R dR = euler.weight C dC := by
  obtain ⟨f, hf⟩ := h
  let e := (residueEmbedding O R).trans (f.trans (residueEmbedding O C).symm)
  have transport (x : R) : (residueEmbedding O C (e x)).val =
      (f (residueEmbedding O R x)).val :=
    congrArg Subtype.val ((residueEmbedding O C).apply_symm_apply _)
  apply ordinaryWeight_iso euler dR dC e
  apply ordinaryDefinable_of_embedded O hO p hA
  convert hf using 1
  ext a
  rw [Set.mem_ofPred_eq, mem_embeddedResidueSet_iff]
  change (∃ w, (∃ x : R, x.val = w ∘ Sum.inl ∧ (e x).val = w ∘ Sum.inr) ∧
      residueRV O ∘ w = a .rv) ↔ _
  constructor
  · rintro ⟨w, ⟨x, hx, he⟩, hw⟩
    refine ⟨residueEmbedding O R x, ?_, ?_⟩
    · rw [residueEmbedding_val, hx, ← hw]
      rfl
    · change (f (residueEmbedding O R x)).val = _
      rw [← transport, residueEmbedding_val, he, ← hw]
      rfl
  · rintro ⟨x, hx, hf'⟩
    let y := (residueEmbedding O R).symm x
    have hy := (residueEmbedding O R).apply_symm_apply x
    refine ⟨Sum.elim y.val (e y).val, ⟨y, rfl, rfl⟩, funext fun i => ?_⟩
    cases i with
    | inl j =>
      have heq := congrArg Subtype.val hy
      rw [residueEmbedding_val] at heq
      exact congrFun (heq.trans hx) j
    | inr j =>
      have heq := transport y
      rw [residueEmbedding_val, hy] at heq
      exact congrFun (heq.trans hf') j

private theorem rvSignedFiber_normalForm {n : ℕ} {U₀ : Set (Fin n → RV0 O)}
    (hA : HasInducedResidueDefinability O M)
    (hU : SortedDefinableOver M (fun _ => univ)
      {a : ∀ s, RVVariables (Fin n) s → CanonicalSort O s | a .rv ∈ U₀})
    {γ : Fin n → WithZero (SignedValueGroup O)} {u₀ : Fin n → RV0 O}
    (hu₀ : u₀ ∈ rvSignedFiber O hO U₀ γ) :
    let U := rvSignedFiber O hO U₀ γ
    let R := rvNormalize O U u₀
    (univ : Set (Residue O)).Definable L R ∧
      RVDefinablyEquivalent M (fun _ => univ) U (embeddedResidueSet O R) := by
  let U := rvSignedFiber O hO U₀ γ
  let u := u₀
  have hu : u ∈ U := hu₀
  have hUdef := rvSignedFiber_definable_univ (L := L) O hO p hU hu₀
  have value (x y : Fin n → RV0 O) (hx : x ∈ U) (hy : y ∈ U) (i : Fin n) :
      unsignedValue O (x i) = unsignedValue O (y i) :=
    ((signedValue_eq_iff O hO (x i) (y i)).mp (congrFun (hx.2.trans hy.2.symm) i)).1
  let g (t : U) : Fin n → RV0 O := fun j => t.val j / u j
  have hres (t : U) : residueRV O ∘ (fun j => rvResidue O (t.val j / u j)) = g t :=
    funext fun j => residueRV_rvResidue_of_mem_range O
      (div_mem_residueRV_of_equal_unsignedValue O (value t.val u t.property hu j))
  have hrange : Set.range g = embeddedResidueSet O (rvNormalize O U u) := by
    rw [embeddedResidueSet_eq_image, rvNormalize, Set.image_image]
    ext y
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t.val, t.property, hres t⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, ht⟩, (hres ⟨t, ht⟩).symm⟩
  have hinj : Function.Injective g := by
    intro s t h
    apply Subtype.ext
    funext j
    have hj := congrFun h j
    change s.val j / u j = t.val j / u j at hj
    by_cases hu0 : u j = 0
    · have zero (x : U) : x.val j = 0 := by
        have hv := value x.val u x.property hu j
        rw [hu0, map_zero] at hv
        obtain ⟨a, ha⟩ := rv_surjective O (x.val j)
        rw [← ha, unsignedValue_rv] at hv
        rw [← ha, rv_eq_zero_iff]
        exact (map_eq_zero O.valuation).mp hv
      rw [zero s, zero t]
    · rw [← div_mul_cancel₀ (s.val j) hu0, hj, div_mul_cancel₀ (t.val j) hu0]
  have hgraph : SortedDefinableOver M (fun _ => Set.univ) (rvGraph g) := by
    let Domain := ∀ s, RVVariables (Fin n ⊕ Fin n) s → CanonicalSort O s
    let In : Set Domain := {a | (fun j => a .rv (.inl j)) ∈ U}
    let Divide (j : Fin n) : Set Domain := {a | a .rv (.inr j) = a .rv (.inl j) / u j}
    have hIn : SortedDefinableOver M (fun _ => Set.univ) In :=
      hUdef.pullback_relabel (W := RVVariables (Fin n ⊕ Fin n)) (fun s => match s with
        | .vf => id
        | .rv => Sum.inl)
    have hDivide (j : Fin n) : SortedDefinableOver M (fun _ => Set.univ) (Divide j) :=
      definable_rv_division_coordinate (L := L) (Var := RVVariables (Fin n ⊕ Fin n)) O hO p
        (A := fun _ => Set.univ) ⟨u j, Set.mem_univ _⟩ (.inl j) (.inr j)
    have h := hIn.inter (SortedDefinableOver.iInter hDivide)
    convert h using 1
    ext a
    rw [Set.mem_inter_iff, Set.mem_iInter]
    change (∃ x : U, x.val = a .rv ∘ Sum.inl ∧ g x = a .rv ∘ Sum.inr) ↔
      ((fun j => a .rv (.inl j)) ∈ U ∧ ∀ j, a .rv (.inr j) = a .rv (.inl j) / u j)
    constructor
    · rintro ⟨x, hx, hgx⟩
      have hx' : (fun j => a .rv (.inl j)) = x.val := hx.symm
      refine ⟨hx' ▸ x.property, fun j => ?_⟩
      have h1 := congrFun hgx j
      have h2 := congrFun hx j
      change x.val j / u j = a .rv (.inr j) at h1
      change x.val j = a .rv (.inl j) at h2
      rw [← h1, h2]
    · rintro ⟨ha, hdiv⟩
      refine ⟨⟨_, ha⟩, rfl, ?_⟩
      funext j
      exact (hdiv j).symm
  let e : U ≃ embeddedResidueSet O (rvNormalize O U u) :=
    (Equiv.ofInjective g hinj).trans
      (Equiv.subtypeEquivProp (congrArg (fun S : Set (Fin n → RV0 O) => (· ∈ S)) hrange))
  refine ⟨ordinaryDefinable_of_embedded O hO p hA ?_, e, hgraph⟩
  have h := definable_range_of_rvGraph (X := CanonicalSort O) (I := Fin n) (J := Fin n) g hgraph
  exact hrange ▸ h

end NormalForms

section Canonical

universe u

variable {L : Language.{u, u}} {E : Type u} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {K : Type u} {T : L.Theory} [T.IsUniversal] {Tv : (convexLanguage L).Theory}
  {F : OrderedFieldTerms L} {powerGraph : E → L.Formula (Fin 2)}
  {d : CanonicalQEModel T Tv F powerGraph K}

local notation "O" => d.ring
local notation "M" => d.structureOn
local notation "Full" => (fun _ => Set.univ)
local notation "DefRV[" A "]" U:arg => SortedDefinableOver M A
  (Set.ofPred (fun a : ∀ s, RVVariables _ s → CanonicalSort O s => a TCsort.rv ∈ U))

/-- The geometric Euler characteristic of a finite-value RV set in Remark 2.11, computed
with the ordinary geometric weight of its residue normal form. The RV set can be defined using
names from both sorts of the base. -/
@[expose] def geometricRVEuler (_std : Section2Standing d) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    ∀ (_euler : OrdinaryResidueEuler.{u} L (univ : Set (Residue O)))
      (_hA : HasInducedResidueDefinability (L := L) O M)
      {A : ∀ s, Set (CanonicalSort O s)} {n : ℕ} {U : Set (Fin n → RV0 O)},
      DefRV[A] U → (range fun x : U => signedValue O d.convex ∘ x.val).Finite → ℤ := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  intro euler hA A n U hU fin
  letI := rvUnsignedValues_finite O d.convex fin
  let existsForm := exists_internal_residue_normalization O d.convex d.rvPowers.pow U hA
    (hU.mono fun _ => subset_univ _)
  exact euler.weight existsForm.choose existsForm.choose_spec.1

omit [IsStrictOrderedRing E] in
/-- In Remark 2.11, every residue normal form of the RV set computes the same geometric
Euler characteristic. -/
theorem geometricRVEuler_eq_normalForm (std : Section2Standing d) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    ∀ (euler : OrdinaryResidueEuler.{u} L (univ : Set (Residue O)))
      (hA : HasInducedResidueDefinability (L := L) O M)
      {A : ∀ s, Set (CanonicalSort O s)} {n : ℕ} {U : Set (Fin n → RV0 O)}
      (hU : DefRV[A] U) (fin : (range fun x : U => signedValue O d.convex ∘ x.val).Finite)
      {J : Type} [Finite J] {R : Set (J → Residue O)}
      (dR : (univ : Set (Residue O)).Definable L R)
      (_hR : RVDefinablyEquivalent M Full U (embeddedResidueSet O R)),
      geometricRVEuler std euler hA hU fin = euler.weight R dR := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  intro euler hA A n U hU fin J hJ R dR hR
  letI := rvUnsignedValues_finite O d.convex fin
  let existsForm := exists_internal_residue_normalization O d.convex d.rvPowers.pow U hA
    (hU.mono fun _ => subset_univ _)
  exact normalForm_weight_eq O d.convex d.rvPowers.pow euler hA existsForm.choose_spec.1 dR
    (existsForm.choose_spec.2.symm.trans hR)

omit [IsStrictOrderedRing E] in
/-- The translated signed fibre in Remark 2.11 is definable in the ordinary residue language. -/
theorem rvNormalize_signedFiber_definable (_std : Section2Standing d) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    ∀ (_hA : HasInducedResidueDefinability (L := L) O M)
      {A : ∀ s, Set (CanonicalSort O s)} {n : ℕ} {U : Set (Fin n → RV0 O)}
      (_hU : DefRV[A] U) {γ : Fin n → WithZero (SignedValueGroup O)} {x : Fin n → RV0 O},
      x ∈ rvSignedFiber O d.convex U γ →
      (univ : Set (Residue O)).Definable L (rvNormalize O (rvSignedFiber O d.convex U γ) x) := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  intro hA A n U hU γ x hx
  exact (rvSignedFiber_normalForm O d.convex d.rvPowers.pow hA
    (hU.mono fun _ => subset_univ _) hx).1

omit [IsStrictOrderedRing E] in
/-- The ordinary geometric weight of a translated signed fibre is independent of the point
chosen for the translation in Remark 2.11. -/
theorem rvNormalize_signedFiber_weight_eq (std : Section2Standing d) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    ∀ (euler : OrdinaryResidueEuler.{u} L (univ : Set (Residue O)))
      (hA : HasInducedResidueDefinability O M)
      {A : ∀ s, Set (CanonicalSort O s)} {n : ℕ} {U : Set (Fin n → RV0 O)}
      (hU : DefRV[A] U) {γ : Fin n → WithZero (SignedValueGroup O)} {x y : Fin n → RV0 O}
      (hx : x ∈ rvSignedFiber O d.convex U γ) (hy : y ∈ rvSignedFiber O d.convex U γ),
      euler.weight (rvNormalize O (rvSignedFiber O d.convex U γ) x)
        (rvNormalize_signedFiber_definable std hA hU hx) =
      euler.weight (rvNormalize O (rvSignedFiber O d.convex U γ) y)
        (rvNormalize_signedFiber_definable std hA hU hy) := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  intro euler hA A n U hU γ x y hx hy
  have fx := rvSignedFiber_normalForm O d.convex d.rvPowers.pow hA
    (hU.mono fun _ => subset_univ _) hx
  have fy := rvSignedFiber_normalForm O d.convex d.rvPowers.pow hA
    (hU.mono fun _ => subset_univ _) hy
  exact normalForm_weight_eq O d.convex d.rvPowers.pow euler hA fx.1 fy.1 (fx.2.symm.trans fy.2)

omit [IsStrictOrderedRing E] in
/-- Remark 2.11. The Euler characteristic is the sum of the ordinary geometric weights of
the signed fibres translated by any choice of a point in each fibre. -/
theorem geometricRVEuler_eq_sum (std : Section2Standing d) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    ∀ (euler : OrdinaryResidueEuler.{u} L (univ : Set (Residue O)))
      (hA : HasInducedResidueDefinability (L := L) O M)
      {A : ∀ s, Set (CanonicalSort O s)} {n : ℕ} {U : Set (Fin n → RV0 O)}
      (hU : DefRV[A] U) (fin : (range fun x : U => signedValue O d.convex ∘ x.val).Finite)
      (point : range (fun x : U => signedValue O d.convex ∘ x.val) → Fin n → RV0 O)
      (hp : ∀ γ, point γ ∈ rvSignedFiber O d.convex U γ.val),
      letI := fin.fintype
      geometricRVEuler std euler hA hU fin =
        ∑ γ, euler.weight (rvNormalize O (rvSignedFiber O d.convex U γ.val) (point γ))
          (rvNormalize_signedFiber_definable std hA hU (hp γ)) := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  intro euler hA A n U hU fin point hp
  letI := fin.fintype
  letI := rvUnsignedValues_finite O d.convex fin
  have hU' : DefRV[Full] U := hU.mono fun _ => subset_univ _
  obtain ⟨R, dR, e, he⟩ :=
    exists_internal_residue_normalization O d.convex d.rvPowers.pow U hA hU'
  let D (γ : range (fun x : U => signedValue O d.convex ∘ x.val)) :=
    rvSignedFiber O d.convex U γ.val
  let incl (γ) : D γ → U := fun x => ⟨x.val, x.property.1⟩
  let C (γ) : Set ((Fin n ⊕ Unit) → Residue O) :=
    {r | ∃ x : D γ, (e (incl γ x)).val = residueRV O ∘ r}
  have hC (γ) : (univ : Set (Residue O)).Definable L (C γ) ∧
      RVDefinablyEquivalent M Full (D γ) (embeddedResidueSet O (C γ)) :=
    normalForm_restrict O d.convex d.rvPowers.pow hA (fun _ hx => hx.1)
      (rvSignedFiber_definable_univ O d.convex d.rvPowers.pow hU' (hp γ)) e he
  have sub (γ) : C γ ⊆ R := by
    rintro r ⟨x, hx⟩
    have hm := (e (incl γ x)).property
    rw [hx, mem_embeddedResidueSet_iff] at hm
    obtain ⟨r', hr', eq⟩ := hm
    exact (funext fun i => residueRV_injective O (congrFun eq i) : r' = r) ▸ hr'
  have cover : (⋃ γ, C γ) = R := by
    refine subset_antisymm (iUnion_subset sub) ?_
    intro r hr
    let x := e.symm (residueEmbedding O R ⟨r, hr⟩)
    let γ : range (fun x : U => signedValue O d.convex ∘ x.val) := ⟨_, ⟨x, rfl⟩⟩
    exact mem_iUnion.mpr ⟨γ, ⟨⟨x.val, x.property, rfl⟩,
      (congrArg Subtype.val (e.apply_symm_apply _)).trans (residueEmbedding_val O R _)⟩⟩
  have disj : Pairwise (fun i j => Disjoint (C i) (C j)) := by
    intro γ δ ne
    refine disjoint_left.mpr ?_
    rintro r ⟨x, hx⟩ ⟨y, hy⟩
    have eq := congrArg Subtype.val (e.injective (Subtype.ext (hx.trans hy.symm)))
    exact ne (Subtype.ext (x.property.2.symm.trans (eq ▸ y.property.2)))
  calc
    geometricRVEuler std euler hA hU fin = euler.weight R dR :=
      geometricRVEuler_eq_normalForm std euler hA hU fin dR ⟨e, he⟩
    _ = ∑ γ, euler.weight (C γ) (hC γ).1 := by
      have hs := ordinaryWeight_iUnion euler C (fun γ => (hC γ).1) disj
      exact (ordinaryWeight_congr euler cover.symm _ _).trans hs
    _ = _ := Finset.sum_congr rfl fun γ _ =>
      let hN := rvSignedFiber_normalForm O d.convex d.rvPowers.pow hA hU' (hp γ)
      normalForm_weight_eq O d.convex d.rvPowers.pow euler hA (hC γ).1 hN.1
        ((hC γ).2.symm.trans hN.2)

end Canonical

section Mixed

open Set

variable {K₀ : Type*} [Field K₀] [LinearOrder K₀] [IsStrictOrderedRing K₀]
  (O : ValuationSubring K₀) (hO : IsOrderConvex O) {n m : ℕ}

/-- The two-sorted presentation of a set in `RVⁿ × Γᵐ` pulls it back along the
signed value map in the last block of coordinates. -/
@[expose] def rvGammaPullback
    (U : Set ((Fin n → RV0 O) × (Fin m → SignedValueGroup O))) :
    Set (∀ s, (RVVariables (Fin n) s ⊕ RVVariables (Fin m) s) → CanonicalSort O s) :=
  {a | ∃ δ : Fin m → SignedValueGroup O,
    (a .rv ∘ Sum.inl, δ) ∈ U ∧ ∀ j, signedValue O hO (a .rv (.inr j)) = ↑(δ j)}

/-- The signed value image of a mixed set applies `vrv` to its RV coordinates
and retains its value coordinates. -/
@[expose] def rvGammaSignedValues
    (U : Set ((Fin n → RV0 O) × (Fin m → SignedValueGroup O))) :
    Set ((Fin n → WithZero (SignedValueGroup O)) × (Fin m → SignedValueGroup O)) :=
  Set.range fun x : U => (signedValue O hO ∘ x.val.1, x.val.2)

/-- The RV section of a mixed set at a specified tuple of value coordinates. -/
@[expose] def rvGammaFiber
    (U : Set ((Fin n → RV0 O) × (Fin m → SignedValueGroup O)))
    (δ : Fin m → SignedValueGroup O) : Set (Fin n → RV0 O) :=
  {x | (x, δ) ∈ U}

/-- The value coordinates of a mixed set with finite signed value image have finite support. -/
theorem rvGammaValues_finite
    {U : Set ((Fin n → RV0 O) × (Fin m → SignedValueGroup O))}
    (fin : (rvGammaSignedValues O hO U).Finite) :
    (Prod.snd '' U).Finite := by
  refine (fin.image Prod.snd).subset ?_
  rintro δ ⟨x, hx, rfl⟩
  exact ⟨(signedValue O hO ∘ x.1, x.2), ⟨⟨x, hx⟩, rfl⟩, rfl⟩

/-- A value section of a mixed set with finite signed value image has finitely many signed values. -/
theorem rvGammaFiber_signedValues_finite
    {U : Set ((Fin n → RV0 O) × (Fin m → SignedValueGroup O))}
    (fin : (rvGammaSignedValues O hO U).Finite) (δ : Fin m → SignedValueGroup O) :
    (Set.range fun x : rvGammaFiber O U δ => signedValue O hO ∘ x.val).Finite := by
  refine (fin.image Prod.fst).subset ?_
  rintro γ ⟨⟨x, hx⟩, rfl⟩
  exact ⟨(signedValue O hO ∘ x, δ), ⟨⟨(x, δ), hx⟩, rfl⟩, rfl⟩

end Mixed

section CanonicalMixed

open Set

variable {L : FirstOrder.Language.{u, u}} {E : Type u}
  [Field E] [LinearOrder E] [IsStrictOrderedRing E] {K : Type u}
  {T : L.Theory} [T.IsUniversal] {Tv : (convexLanguage L).Theory} {F : OrderedFieldTerms L}
  {powerGraph : E → L.Formula (Fin 2)} {d : CanonicalQEModel T Tv F powerGraph K}

omit [LinearOrder E] [IsStrictOrderedRing E] [T.IsUniversal] in
/-- A section at fixed value coordinates is a definable RV set after naming
representatives of those coordinates. -/
theorem rvGammaFiber_definable (d : CanonicalQEModel T Tv F powerGraph K) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    ∀ {n m : ℕ}
    {A : ∀ s, Set (CanonicalSort d.ring s)}
    {U : Set ((Fin n → RV0 d.ring) × (Fin m → SignedValueGroup d.ring))},
    SortedDefinableOver d.structureOn A (rvGammaPullback d.ring d.convex U) →
    ∀ δ : Fin m → SignedValueGroup d.ring,
    SortedDefinableOver d.structureOn (fun _ => Set.univ)
      {a : ∀ s, RVVariables (Fin n) s → CanonicalSort d.ring s |
        a .rv ∈ rvGammaFiber d.ring U δ} := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  intro n m A U hU δ
  have representatives (j : Fin m) :
      ∃ t : RV0 d.ring, signedValue d.ring d.convex t = ↑(δ j) := by
    obtain ⟨t, ht⟩ := signedValueUnit_surjective d.ring d.convex (δ j)
    exact ⟨(t : RV0 d.ring), by rw [signedValue_coe_unit d.ring d.convex t, ht]⟩
  choose t ht using representatives
  let y : ∀ s, RVVariables (Fin m) s → CanonicalSort d.ring s
    | .vf => fun i => i.elim
    | .rv => t
  have fixed := (hU.fix_right y).mono (fun _ => Set.subset_univ _)
  convert fixed using 1
  ext a
  change (a .rv, δ) ∈ U ↔
    ∃ η : Fin m → SignedValueGroup d.ring, (a .rv, η) ∈ U ∧
      ∀ j, signedValue d.ring d.convex (t j) = ↑(η j)
  constructor
  · exact fun ha => ⟨δ, ha, ht⟩
  · rintro ⟨η, ha, hη⟩
    have eq : η = δ := funext fun j =>
      WithZero.coe_injective ((hη j).symm.trans (ht j))
    exact eq ▸ ha

/-- The geometric Euler characteristic of a mixed set with finite signed value
image is the sum of the geometric RV characteristics of its value sections. -/
@[expose] def geometricRVGammaEuler (std : Section2Standing d) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    ∀ (_euler : OrdinaryResidueEuler.{u} L (Set.univ : Set (Residue d.ring)))
    (_hA : HasInducedResidueDefinability d.ring d.structureOn)
    {A : ∀ s, Set (CanonicalSort d.ring s)} {n m : ℕ}
    {U : Set ((Fin n → RV0 d.ring) × (Fin m → SignedValueGroup d.ring))},
    SortedDefinableOver d.structureOn A (rvGammaPullback d.ring d.convex U) →
    (rvGammaSignedValues d.ring d.convex U).Finite → ℤ := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  intro euler hA A n m U hU fin
  letI := (rvGammaValues_finite d.ring d.convex fin).fintype
  exact ∑ δ : Prod.snd '' U,
    geometricRVEuler std euler hA (rvGammaFiber_definable d hU δ.val)
      (rvGammaFiber_signedValues_finite d.ring d.convex fin δ.val)

omit [IsStrictOrderedRing E] in
/-- The mixed Euler characteristic sums the ordinary geometric residue Euler
characteristics of the normalized signed fibres at each value tuple. -/
theorem geometricRVGammaEuler_eq_sum (std : Section2Standing d) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    ∀ (euler : OrdinaryResidueEuler.{u} L (Set.univ : Set (Residue d.ring)))
    (hA : HasInducedResidueDefinability d.ring d.structureOn)
    {A : ∀ s, Set (CanonicalSort d.ring s)} {n m : ℕ}
    {U : Set ((Fin n → RV0 d.ring) × (Fin m → SignedValueGroup d.ring))}
    (hU : SortedDefinableOver d.structureOn A (rvGammaPullback d.ring d.convex U))
    (fin : (rvGammaSignedValues d.ring d.convex U).Finite)
    (point : ∀ (δ : Prod.snd '' U)
      (_γ : Set.range fun x : rvGammaFiber d.ring U δ.val =>
        signedValue d.ring d.convex ∘ x.val),
      Fin n → RV0 d.ring)
    (mem : ∀ δ γ, point δ γ ∈ rvSignedFiber d.ring d.convex (rvGammaFiber d.ring U δ.val) γ.val),
    letI := (rvGammaValues_finite d.ring d.convex fin).fintype
    geometricRVGammaEuler std euler hA hU fin =
      ∑ δ : Prod.snd '' U,
        letI := (rvGammaFiber_signedValues_finite d.ring d.convex fin δ.val).fintype
        ∑ γ : Set.range (fun x : rvGammaFiber d.ring U δ.val =>
          signedValue d.ring d.convex ∘ x.val),
          euler.weight _ (rvNormalize_signedFiber_definable std hA
            (rvGammaFiber_definable d hU δ.val) (mem δ γ)) := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  intro euler hA A n m U hU fin point mem
  letI := (rvGammaValues_finite d.ring d.convex fin).fintype
  unfold geometricRVGammaEuler
  exact Finset.sum_congr rfl fun δ _ =>
    geometricRVEuler_eq_sum std euler hA (rvGammaFiber_definable d hU δ.val)
      (rvGammaFiber_signedValues_finite d.ring d.convex fin δ.val)
      (point δ) (mem δ)

/-- The geometric Euler characteristic of a finite tagged union of mixed sets
is the sum of the geometric characteristics of its components. -/
@[expose] def geometricTaggedRVEuler (std : Section2Standing d) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    ∀ (_euler : OrdinaryResidueEuler.{u} L (Set.univ : Set (Residue d.ring)))
    (_hA : HasInducedResidueDefinability d.ring d.structureOn)
    {A : ∀ s, Set (CanonicalSort d.ring s)} {n m : ℕ}
    {I : Type*} [Fintype I]
    (U : I → Set ((Fin n → RV0 d.ring) × (Fin m → SignedValueGroup d.ring)))
    (_hU : ∀ i, SortedDefinableOver d.structureOn A (rvGammaPullback d.ring d.convex (U i)))
    (_fin : ∀ i, (rvGammaSignedValues d.ring d.convex (U i)).Finite), ℤ := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  intro euler hA A n m I _ U hU fin
  exact ∑ i, geometricRVGammaEuler std euler hA (hU i) (fin i)

omit [IsStrictOrderedRing E] in
/-- The geometric Euler characteristic is additive under the disjoint union of
two finite tagged families. -/
theorem geometricTaggedRVEuler_append (std : Section2Standing d) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    ∀ (euler : OrdinaryResidueEuler.{u} L (Set.univ : Set (Residue d.ring)))
    (hA : HasInducedResidueDefinability d.ring d.structureOn)
    {A : ∀ s, Set (CanonicalSort d.ring s)} {n m : ℕ}
    {I J : Type*} [Fintype I] [Fintype J]
    (U : I → Set ((Fin n → RV0 d.ring) × (Fin m → SignedValueGroup d.ring)))
    (V : J → Set ((Fin n → RV0 d.ring) × (Fin m → SignedValueGroup d.ring)))
    (hU : ∀ i, SortedDefinableOver d.structureOn A (rvGammaPullback d.ring d.convex (U i)))
    (hV : ∀ j, SortedDefinableOver d.structureOn A (rvGammaPullback d.ring d.convex (V j)))
    (fU : ∀ i, (rvGammaSignedValues d.ring d.convex (U i)).Finite)
    (fV : ∀ j, (rvGammaSignedValues d.ring d.convex (V j)).Finite),
    geometricTaggedRVEuler std euler hA (Sum.elim U V)
      (fun i => Sum.recOn i hU hV) (fun i => Sum.recOn i fU fV) =
      geometricTaggedRVEuler std euler hA U hU fU +
        geometricTaggedRVEuler std euler hA V hV fV := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  intro euler hA A n m I J _ _ U V hU hV fU fV
  dsimp only [geometricTaggedRVEuler]
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

end CanonicalMixed

end IntegrationTCVF.Section2
