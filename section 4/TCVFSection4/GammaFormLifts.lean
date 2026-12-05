module

public import TCVFSection4.GammaLevels
import TCVFSection3.DegreeZeroCategories
import all Section4.PiecewiseValueLift
import all Section4.ValuePullback

/-! The forgetful map from `RV`-volume forms to signed value-group forms is surjective. -/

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
local notation "lab" => signedLabel O hO.out
local notation "sv" => signedValue O hO.out
local notation "sh" => sharp M₀ lab

attribute [local instance] Preorder.topology

set_option backward.isDefEq.respectTransparency false

local instance gammaLiftAdditiveStructure {JG : Language.{u, u}}
    [JG.Structure O.ValueGroupˣ] : JG.Structure (Additive O.ValueGroupˣ) :=
  inferInstanceAs (JG.Structure O.ValueGroupˣ)

local instance gammaLiftSignedStructure {JS : Language.{u, u}}
    [JS.Structure (SignedValueGroup O)] : JS.Structure (SignTypeˣ × Additive O.ValueGroupˣ) :=
  inferInstanceAs (JS.Structure (SignedValueGroup O))

/-- The hypotheses on the coordinate data used to decompose and lift a signed form. -/
structure GammaLiftHypotheses {S : SortedSubstructure M₀} [Field E]
    [Module E (Additive (PositiveRV O))] [Module E (Additive O.ValueGroupˣ)]
    {JG JS JH : Language.{u, u}} [JG.Structure O.ValueGroupˣ]
    [JS.Structure (SignedValueGroup O)] [JH.Structure (Residue O)]
    (v : Additive (PositiveRV O) →ₗ[E] Additive O.ValueGroupˣ)
    (s : Additive O.ValueGroupˣ →ₗ[E] Additive (PositiveRV O))
    (G : Submodule E (Additive O.ValueGroupˣ)) (A : Set (SignedValueGroup O))
    (B : Set (Residue O)) (g : E → PositiveField K →* PositiveField K) : Prop where
  /-- The value-map identity of Section 3's `lemma_3_17_monomial`. -/
  hv : ∀ x, v x = Additive.ofMul (positiveValueMap O x.toMul)
  /-- The section identity of Section 3's `lemma_3_17_monomial`. -/
  hs : v.comp s = LinearMap.id
  /-- The compatibility of RV powers and scalars in Section 3's `lemma_3_17_monomial`. -/
  powers : ∀ e (x : Additive (PositiveRV O)), positiveRVToRV0 O (e • x).toMul =
    P e (positiveRVToRV0 O x.toMul)
  /-- The base representatives of Section 3's `lemma_3_17_monomial`. -/
  reps : ∀ γ : G, positiveRVToRV0 O (s γ.val).toMul ∈ S.carrier .rv
  /-- The signed interpretation of Section 3's `definable_of_isRVSet_sharp`. -/
  interpret : ValueObject.SignedInterpretation (J := JG) (H := JS)
    (G : Set (Additive O.ValueGroupˣ)) A
  /-- The definability of signed pullbacks required by the first paper's `lemma_4_12`. -/
  defSharp : ∀ {k} {D : Set (Fin k → SignedValueGroup O)},
    A.Definable JS D → isRVSet M₀ S (sh D)
  /-- The RV base witnesses required by the first paper's `lemma_4_12`. -/
  witness : ∀ {n} (D : Set (Fin n → RV0 O)),
    isRVSet M₀ S D → D.Nonempty → ∃ x ∈ D, ∀ i, x i ∈ S.carrier .rv
  /-- The signed affine partitions required by the first paper's `lemma_4_12_tagged`. -/
  affine : HasSignedAffinePartitions (JG := JG) (JS := JS) G A
  /-- The agreement of field powers with RV powers in Section 3's `lemma_3_17_monomial`. -/
  agrees : ∀ e, AgreesWithFieldPower O (g e) (P e)
  /-- Preservation of positive units by field powers in Section 3's `lemma_3_17_monomial`. -/
  units : ∀ e (x : PositiveField K), O.valuation (x : K) = 1 → O.valuation (g e x : K) = 1
  /-- The vanishing of RV powers on nonpositive inputs in Section 3's `lemma_3_17_monomial`. -/
  clamp : ∀ e t, ¬ IsPositiveRV O t → P e t = 0
  /-- The definable coordinate operations of Section 3's `lemma_3_17_monomial`. -/
  primitives : RVCoordinateDefinability (L := L) (JG := JG) (JH := JH) hO.out
    (G : Set (Additive O.ValueGroupˣ)) B (fun e γ => (e • Additive.ofMul γ).toMul) P
  /-- The base-coordinate condition of Section 3's `lemma_3_17_monomial`. -/
  base : ∀ t : S.carrier .rv,
    ((linearValueSection v hv s hs).encode t.val).1 ∈ (G : Set (Additive O.ValueGroupˣ)) ∧
    ((linearValueSection v hv s hs).encode t.val).2 ∈ B
  /-- Quantifier elimination for RV formulas as in Section 3's `lemma_3_17_monomial`. -/
  qe : ∀ {n} (φ : SortedFormula L E (FullRVVariables S (Fin n))),
    ∃ q : SortedFormula L E (FullRVVariables S (Fin n)), q.IsQF ∧
      ∀ x, q.realize M₀ x ↔ φ.realize M₀ x
  /-- The value-sort saturation hypothesis of Section 3's `lemma_3_17_monomial`. -/
  gsat : ∀ m (Δ : Set (JG[[(G : Set (Additive O.ValueGroupˣ))]].Formula (Fin m))),
    (∀ t : Finset (JG[[(G : Set (Additive O.ValueGroupˣ))]].Formula (Fin m)),
      (↑t : Set _) ⊆ Δ →
        ∃ x : Fin m → Additive O.ValueGroupˣ, ∀ φ ∈ t, φ.Realize x) →
    ∃ x : Fin m → Additive O.ValueGroupˣ, ∀ φ ∈ Δ, φ.Realize x
  /-- The definability of positive pullbacks in Section 3's `lemma_3_17_monomial`. -/
  pull : ∀ {r} {D : Set (Fin r → Additive O.ValueGroupˣ)},
    (G : Set (Additive O.ValueGroupˣ)).Definable JG D → isRVSet M₀ S (positiveSharp O v D)

/-- The primitive hypotheses for lifting signed volume forms to RV. -/
structure GammaLiftInputs (S : SortedSubstructure M₀) : Prop where
  /-- Shared data for Section 3's `lemma_3_17_monomial` and `definable_of_isRVSet_sharp`,
  and for the first paper's `lemma_4_12_tagged`. -/
  coordinates : ∃ (field : Field E), letI := field
    ∃ (rvModule : Module E (Additive (PositiveRV O)))
      (valueModule : Module E (Additive O.ValueGroupˣ)),
    letI := rvModule
    letI := valueModule
    ∃ (JG JS JH : Language.{u, u}) (valueStructure : JG.Structure O.ValueGroupˣ)
      (signedStructure : JS.Structure (SignedValueGroup O))
      (residueStructure : JH.Structure (Residue O)),
    letI := valueStructure
    letI := signedStructure
    letI := residueStructure
    ∃ (v : Additive (PositiveRV O) →ₗ[E] Additive O.ValueGroupˣ)
      (s : Additive O.ValueGroupˣ →ₗ[E] Additive (PositiveRV O))
      (G : Submodule E (Additive O.ValueGroupˣ)) (A : Set (SignedValueGroup O))
      (B : Set (Residue O)) (g : E → PositiveField K →* PositiveField K),
      GammaLiftHypotheses (S := S) (JG := JG) (JS := JS) (JH := JH) v s G A B g
  /-- The hypothesis `neg` of Section 3's `lemma_3_17_monomial`. -/
  neg : rv O (-1) ∈ S.carrier .rv

/-- A definable relation with one output on each point of `D` defines a form on `D`. -/
private theorem rvForm_of_relation {S : SortedSubstructure M₀} {n : ℕ}
    {D : Set (Fin n → RV0 O)} {ω : D → SignedValueGroup O}
    {Q : Set (Fin n ⊕ Fin 1 → RV0 O)} (hQ : isRVSet M₀ S Q)
    (hex : ∀ x : D, ∃! r : RV0 O, Sum.elim x.val (fun _ => r) ∈ Q)
    (hl : ∀ x : D, ∀ r, Sum.elim x.val (fun _ => r) ∈ Q → r ≠ 0 ∧ lab r = ω x)
    (hD : isRVSet M₀ S D) :
    ∃ ω' : D → RV0 O, (∀ x, ω' x ≠ 0) ∧ (∀ x, lab (ω' x) = ω x) ∧
      SortedDefinableOver M₀ S.carrier
        (rvGraph (fun x : D => fun _ : Fin 1 => (ω' x : CanonicalSort O .rv))) := by
  classical
  let f (x : D) := (hex x).choose
  have hf (x : D) : Sum.elim x.val (fun _ => f x) ∈ Q := (hex x).choose_spec.1
  refine ⟨f, fun x => (hl x _ (hf x)).1, fun x => (hl x _ (hf x)).2, ?_⟩
  have h := isRVSet_inter (isRVSet_precomp Sum.inl hD) hQ
  unfold isRVSet at h
  convert h using 1
  ext a
  let w := a .rv
  have hw : Sum.elim (w ∘ Sum.inl) (fun _ : Fin 1 => w (.inr 0)) = w := by
    funext j
    cases j with
    | inl j => rfl
    | inr j => rw [Fin.fin_one_eq_zero j]; rfl
  change (∃ x : D, x.val = w ∘ Sum.inl ∧ (fun _ : Fin 1 => f x) = w ∘ Sum.inr) ↔
    w ∘ Sum.inl ∈ D ∧ w ∈ Q
  constructor
  · rintro ⟨x, hx, hr⟩
    have hfx : f x = w (.inr 0) := congrFun hr 0
    exact ⟨hx ▸ x.property, by simpa only [hx, hfx, hw] using hf x⟩
  · rintro ⟨hx, hwQ⟩
    let x : D := ⟨_, hx⟩
    have hr : w (.inr 0) = f x := (hex x).choose_spec.2 _ (hw ▸ hwQ : _)
    exact ⟨x, rfl, funext fun j => by rw [Fin.fin_one_eq_zero j]; exact hr.symm⟩

/-- The graph of the form is a definable RV-pullback, written with a total extension of the form. -/
private theorem isRVSet_gammaForm {S : SortedSubstructure M₀} {n : ℕ}
    {D : Set (Fin n → RV0 O)} {ω : D → SignedValueGroup O}
    (hω : SortedDefinableOver M₀ S.carrier (gammaGraph ω))
    (f : (Fin n → RV0 O) → SignedValueGroup O) (hf : ∀ x : D, f x.val = ω x) :
    isRVSet M₀ S {w : Fin n ⊕ Fin 1 → RV0 O |
      w ∘ Sum.inl ∈ D ∧ signedValue O hO.out (w (.inr 0)) = f (w ∘ Sum.inl)} := by
  rw [IntegrationTCVF.Section3.DegreeZero.gammaGraph_eq] at hω
  unfold isRVSet
  convert hω using 1
  ext a
  exact ⟨fun ⟨h, he⟩ => ⟨h, he.trans (congrArg WithZero.coe (hf ⟨_, h⟩))⟩,
    fun ⟨h, he⟩ => ⟨h, he.trans (congrArg WithZero.coe (hf ⟨_, h⟩).symm)⟩⟩

/-- Definable choices on disjoint images of the fibered pieces give a definable lift on `D`. -/
private theorem rvForm_of_fiberedChoices {S : SortedSubstructure M₀} {n N : ℕ}
    {D : Set (Fin n → RV0 O)} {ω : D → SignedValueGroup O}
    {f : (Fin n → RV0 O) → SignedValueGroup O} (hf : ∀ x : D, f x.val = ω x)
    (hD : isRVSet M₀ S D) (B : Fin N → Set (Fin n → RV0 O))
    (hdj : Pairwise fun i j => Disjoint (B i) (B j)) (hcover : (⋃ i, B i) = D)
    (hQ : ∀ i, ∃ Q : Set (Fin n ⊕ Fin 1 → RV0 O), isRVSet M₀ S Q ∧
      (∀ t ∈ B i, ∃! r : RV0 O, Sum.elim t (fun _ => r) ∈ Q) ∧
      ∀ t r, Sum.elim t (fun _ => r) ∈ Q → t ∈ B i ∧ r ≠ 0 ∧ lab r = f t) :
    ∃ ω' : D → RV0 O, (∀ x, ω' x ≠ 0) ∧ (∀ x, lab (ω' x) = ω x) ∧
      SortedDefinableOver M₀ S.carrier
        (rvGraph (fun x : D => fun _ : Fin 1 => (ω' x : CanonicalSort O .rv))) := by
  classical
  choose Q hdef hex hl using hQ
  refine rvForm_of_relation (isRVSet_iUnion hdef) (fun x => ?_) (fun x r hr => ?_) hD
  · have hx : x.val ∈ ⋃ i, B i := hcover.symm ▸ x.property
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    obtain ⟨r, hr, hu⟩ := hex i x.val hi
    refine ⟨r, mem_iUnion.mpr ⟨i, hr⟩, fun s hs => ?_⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp hs
    have hij : i = j := by
      by_contra hne
      exact Set.disjoint_left.mp (hdj hne) hi (hl j _ _ hj).1
    subst j
    exact hu s hj
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hr
    exact ⟨(hl i _ _ hi).2.1, (hl i _ _ hi).2.2.trans (hf x)⟩

/-- Appending a single constant coordinate is `Fin.snoc`. -/
private theorem combine_one_eq_snoc {α : Type*} {m : ℕ} (z : Fin m → α) (r : α) :
    combine z (fun _ : Fin 1 => r) = Fin.snoc z r := by
  funext i
  let q : Fin (m + 1) → α := Fin.snoc z r
  change combine z (fun _ : Fin 1 => r) i = q i
  refine Fin.lastCases (motive := fun j => combine z (fun _ : Fin 1 => r) j = q j)
    ?_ (fun j => ?_) i
  all_goals dsimp only [q]
  · rw [Fin.snoc_last]
    exact combine_natAdd z (fun _ : Fin 1 => r) (0 : Fin 1)
  · rw [Fin.snoc_castSucc]
    exact combine_castAdd z (fun _ : Fin 1 => r) j

/-- The value factor on a nonempty piece of a volume-form graph is itself a graph. -/
private theorem fiberedPiece_value_injOn {S : SortedSubstructure M₀} {n : ℕ}
    {V : Set (Fin n → RV0 O)} {ω : (Fin n → RV0 O) → SignedValueGroup O}
    (p : FiberedPiece S (IntegrationTCVF.Section3.formGraph V ω)) (hne : p.domain.Nonempty)
    (himg : p.map '' p.domain ⊆ V) : Set.InjOn Fin.init p.valueSet := by
  obtain ⟨t, ht⟩ := hne
  intro a ha b hb he
  choose z hnz hz using fun j => signedLabel_rep O hO.out (Fin.init a j)
  have last (v : Fin (p.valueDim + 1) → SignedValueGroup O) (hv : v ∈ p.valueSet)
      (hinit : Fin.init v = Fin.init a) :
      v (Fin.last _) = ω (p.map (combine (p.upart t) z ∘ Fin.cast p.dim_eq.symm)) := by
    obtain ⟨r, hr, hl⟩ := signedLabel_rep O hO.out (v (Fin.last _))
    let q : Fin (p.valueDim + 1) → RV0 O := Fin.snoc z r
    have hrep : lab ∘ combine z (fun _ : Fin 1 => r) = v := by
      rw [combine_one_eq_snoc]
      funext i
      change lab (q i) = v i
      refine Fin.lastCases (motive := fun i => lab (q i) = v i) ?_ (fun j => ?_) i
      · simpa only [q, Fin.snoc_last] using hl
      · dsimp only [q]
        rw [Fin.snoc_castSucc, hz, ← hinit]
        rfl
    have hv' : combine z (fun _ : Fin 1 => r) ∈ valuePullback p.valueSet := by
      refine ⟨fun i => ?_, hrep.symm ▸ hv⟩
      rw [combine_one_eq_snoc]
      change q i ≠ 0
      exact Fin.lastCases (motive := fun i => q i ≠ 0)
        (by simpa only [q, Fin.snoc_last] using hr)
        (fun j => by simpa only [q, Fin.snoc_castSucc] using hnz j) i
    exact hl.symm.trans ((p.product _ z _).mpr ⟨p.upart_mem himg ht, hv'⟩).2.2.2
  funext i
  exact Fin.lastCases (motive := fun i => a i = b i)
    ((last a ha rfl).trans (last b hb he.symm).symm) (congrFun he) i

/-- Pull a choice of representatives on the value factor back along the piece's parametrization. -/
private theorem exists_fiberedChoice {S : SortedSubstructure M₀} {n : ℕ}
    {V : Set (Fin n → RV0 O)} {ω : (Fin n → RV0 O) → SignedValueGroup O}
    (p : FiberedPiece S (IntegrationTCVF.Section3.formGraph V ω)) (himg : p.map '' p.domain ⊆ V)
    (Q : Set (Fin p.valueDim ⊕ Fin 1 → RV0 O)) (hQ : isRVSet M₀ S Q)
    (hmem : ∀ z r, Sum.elim z (fun _ => r) ∈ Q → Fin.snoc z r ∈ sh p.valueSet)
    (hchoice : ∀ z, (∃ r, Fin.snoc z r ∈ sh p.valueSet) →
      ∃! r, Sum.elim z (fun _ => r) ∈ Q) :
    ∃ R : Set (Fin n ⊕ Fin 1 → RV0 O), isRVSet M₀ S R ∧
      (∀ x ∈ p.map '' p.domain, ∃! r, Sum.elim x (fun _ => r) ∈ R) ∧
      ∀ x r, Sum.elim x (fun _ => r) ∈ R →
        x ∈ p.map '' p.domain ∧ r ≠ 0 ∧ lab r = ω x := by
  let R : Set (Fin n ⊕ Fin 1 → RV0 O) := {w | ∃ t ∈ p.domain, p.map t = w ∘ Sum.inl ∧
    Sum.elim (p.zpart t) (fun _ => w (.inr 0)) ∈ Q}
  refine ⟨R, ?_, ?_, ?_⟩
  · let I := (Fin n ⊕ Fin 1) ⊕ Fin n
    let f : Fin n ⊕ Fin n → I := Sum.elim Sum.inr (Sum.inl ∘ Sum.inl)
    let c := Fin.cast p.dim_eq ∘ Fin.natAdd p.residueDim
    let g : Fin p.valueDim ⊕ Fin 1 → I := Sum.elim (Sum.inr ∘ c) (Sum.inl ∘ Sum.inr)
    have h := isRVSet_project (M := M₀) (S := S)
      (isRVSet_inter (isRVSet_precomp (M := M₀) (S := S) f p.map_definable)
        (isRVSet_precomp (M := M₀) (S := S) g hQ))
    convert h using 1
    ext w
    apply exists_congr
    intro t
    have hg : Sum.elim w t ∘ g = Sum.elim (p.zpart t) (fun _ => w (.inr 0)) := by
      funext i
      cases i with
      | inl i => rfl
      | inr i => rw [Fin.fin_one_eq_zero i]; rfl
    rw [Set.mem_inter_iff]
    change (_ ∧ _ ∧ _) ↔
      ((t ∈ p.domain ∧ w ∘ Sum.inl = p.map t) ∧ Sum.elim w t ∘ g ∈ Q)
    rw [hg, eq_comm (a := w ∘ Sum.inl), and_assoc]
  · rintro x ⟨t, ht, rfl⟩
    obtain ⟨r, hr, hl⟩ := signedLabel_rep O hO.out (ω (p.map t))
    have hP := (p.mem_of_domain himg ht hr hl).2
    rw [combine_one_eq_snoc] at hP
    obtain ⟨a, ha, hu⟩ := hchoice (p.zpart t) ⟨r, hP⟩
    refine ⟨a, ⟨t, ht, rfl, ha⟩, ?_⟩
    rintro b ⟨t', ht', hmap, hb⟩
    have e := p.injOn ht' ht hmap
    subst t'
    exact hu b hb
  · rintro x r ⟨t, ht, hmap, hQ'⟩
    have hP := hmem (p.zpart t) r hQ'
    change Fin.snoc (p.zpart t) r ∈ valuePullback p.valueSet at hP
    rw [← combine_one_eq_snoc] at hP
    have hF := (p.product (p.upart t) (p.zpart t) (fun _ => r)).mpr
      ⟨p.upart_mem himg ht, hP⟩
    rw [p.combine_upart_zpart] at hF
    exact ⟨⟨t, ht, hmap⟩, hF.2.1 0, hF.2.2.2.trans (congrArg ω hmap)⟩

/-- A signed value relation with an injective initial projection has a definable RV choice
of the last coordinate over each tuple in its RV projection. -/
private theorem exists_valueChoice {S : SortedSubstructure M₀}
    (Gin : GammaLiftInputs S)
    {k : ℕ} {C : Set (Fin (k + 1) → SignedValueGroup O)} (hC : isRVSet M₀ S (sh C))
    (hinj : Set.InjOn Fin.init C) :
    ∃ Q : Set (Fin k ⊕ Fin 1 → RV0 O), isRVSet M₀ S Q ∧
      (∀ z, (∃ r, Fin.snoc z r ∈ sh C) → ∃! r, Sum.elim z (fun _ => r) ∈ Q) ∧
      ∀ z r, Sum.elim z (fun _ => r) ∈ Q → Fin.snoc z r ∈ sh C := by
  classical
  obtain ⟨field, mr, mg, JG, JS, JH, vg, vs, vh, v, s, G, A, B₀, g, h⟩ := Gin.coordinates
  let := field
  let := mr
  let := mg
  let := vg
  let := vs
  let := vh
  have reflect {j} {T : Set (Fin j → SignedValueGroup O)} (hT : isRVSet M₀ S (sh T)) :
      A.Definable JS T :=
    definable_of_isRVSet_sharp h.hv h.hs h.powers h.interpret B₀ g h.agrees h.units h.clamp
      h.primitives h.base h.qe hT
  let d (c : Fin (k + 1) → SignedValueGroup O) := Fin.snoc (Fin.init c) 1
  let D := d '' C
  have hinjd : Set.InjOn d C := fun x hx y hy h =>
    hinj hx hy (by simpa only [d, Fin.init_snoc] using congrArg Fin.init h)
  let e : D ≃ C := (Equiv.Set.imageOfInjOn d C hinjd).symm
  have ed (x : D) : d (e x).val = x.val :=
    congrArg Subtype.val ((Equiv.Set.imageOfInjOn d C hinjd).apply_symm_apply x)
  have ematch {x : D} {y : C} (h : x.val = d y.val) : e x = y := by
    apply Subtype.ext
    apply hinjd (e x).property y.property
    exact (ed x).trans h
  have source {x y : Fin (k + 1) → RV0 O} (hy : y ∈ sh C) :
      (sv (x (Fin.last k)) = sv 1 ∧
        ∀ i : Fin k, sv (x i.castSucc) = sv (y i.castSucc)) ↔
      (∀ j, x j ≠ 0) ∧ lab ∘ x = d (lab ∘ y) := by
    rw [signedValue_eq_iff_label rv_one_ne_zero, signedLabel_one]
    simp_rw [signedValue_eq_iff_label (hy.1 _)]
    constructor
    · rintro ⟨⟨hl₀, hl⟩, hi⟩
      refine ⟨fun j => Fin.lastCases hl₀ (fun i => (hi i).1) j, ?_⟩
      funext j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa [d, Function.comp_def] using hl
      · simpa [d, Fin.init, Function.comp_def] using (hi i).2
    · rintro ⟨hn, he⟩
      exact ⟨⟨hn _, by simpa [d, Function.comp_def] using congrFun he (Fin.last k)⟩,
        fun i => ⟨hn _, by
          simpa [d, Fin.init, Function.comp_def] using congrFun he i.castSucc⟩⟩
  let H : Set (Fin (k + 1) ⊕ Fin (k + 1) → RV0 O) :=
    {w | sv (w (.inl (Fin.last k))) = sv 1 ∧
      w ∘ Sum.inr ∈ sh C ∧
      ∀ i : Fin k, sv (w (.inl i.castSucc)) = sv (w (.inr i.castSucc))}
  have hH : isRVSet M₀ S H := by
    have hh := isRVSet_inter
      (IntegrationTCVF.Section3.isRVSet_signedValue_eq_param (S := S)
        (Sum.inl (Fin.last k)) 1 one_mem_base)
      (isRVSet_inter (isRVSet_precomp Sum.inr hC) (isRVSet_iInter fun i : Fin k =>
        IntegrationTCVF.Section3.isRVSet_signedValue_eq (S := S)
          (Sum.inl i.castSucc) (Sum.inr i.castSucc)))
    convert hh using 1
    ext w
    simp only [H, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
  let B : Set (Fin (k + 1) ⊕ Fin (k + 1) → SignedValueGroup O) :=
    {w | ∃ a : D, a.val = w ∘ Sum.inl ∧ (e a).val = w ∘ Sum.inr}
  have hB : A.Definable JS B := by
    let η : Fin (k + 1) ⊕ Fin (k + 1) ≃ Fin (k + 1 + (k + 1)) := finSumFinEquiv
    let B' : Set (Fin (k + 1 + (k + 1)) → SignedValueGroup O) := {w | w ∘ η ∈ B}
    suffices hh : isRVSet M₀ S (sh B') by
      have hd := (reflect hh).preimage_comp η.symm
      convert hd using 1
      ext w
      simp [B', Function.comp_assoc]
    have hb : isRVSet M₀ S {w | w ∘ η ∈ H} := isRVSet_precomp η hH
    convert hb using 1
    ext w
    change ((∀ j, w j ≠ 0) ∧ ((lab ∘ w) ∘ η) ∈ B) ↔ w ∘ η ∈ H
    let x := w ∘ η ∘ Sum.inl
    let y := w ∘ η ∘ Sum.inr
    change ((∀ j, w j ≠ 0) ∧ ∃ a : D, a.val = lab ∘ x ∧ (e a).val = lab ∘ y) ↔
      sv (x (Fin.last k)) = sv 1 ∧ y ∈ sh C ∧
        ∀ i : Fin k, sv (x i.castSucc) = sv (y i.castSucc)
    constructor
    · rintro ⟨hnz, a, ha, he⟩
      have hy : y ∈ sh C := ⟨fun _ => hnz _, he ▸ (e a).property⟩
      have hd : lab ∘ x = d (lab ∘ y) := by rw [← ha, ← he, ed]
      obtain ⟨hl, hi⟩ := (source hy).mpr ⟨fun _ => hnz _, hd⟩
      exact ⟨hl, hy, hi⟩
    · rintro ⟨hl, hy, hi⟩
      obtain ⟨hn, hd⟩ := (source hy).mp ⟨hl, hi⟩
      let a : D := ⟨lab ∘ x, _, hy.2, hd.symm⟩
      refine ⟨fun j => ?_, a, rfl, congrArg Subtype.val (ematch (y := ⟨_, hy.2⟩) hd)⟩
      obtain ⟨i, rfl⟩ := η.surjective j
      cases i with
      | inl i => exact hn i
      | inr i => exact hy.1 i
  have hD : A.Definable JS D := by
    convert hB.image_comp Sum.inl using 1
    ext x
    exact ⟨fun hx => ⟨Sum.elim x (e ⟨x, hx⟩).val, ⟨⟨x, hx⟩, rfl, rfl⟩, rfl⟩,
      fun ⟨_, ⟨a, ha, _⟩, hx⟩ => (ha.trans hx) ▸ a.property⟩
  obtain ⟨p⟩ := h.affine D C hD (reflect hC) e hB
  obtain ⟨f, hf, hlabel⟩ := lemma_4_12 O hO.out P S v h.hv s h.hs h.powers G A h.reps
    h.interpret @h.defSharp @h.witness e p
  let Q : Set (Fin k ⊕ Fin 1 → RV0 O) :=
    {w | ∃ x : sh D, x.val = Fin.snoc (w ∘ Sum.inl) 1 ∧ (f x).val (Fin.last k) = w (.inr 0)}
  have hQ : isRVSet M₀ S Q := by
    let J := (Fin k ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin k)
    let p : Fin (k + 1) ⊕ Fin (k + 1) → J :=
      Sum.elim
        (Fin.lastCases (.inr (.inl 0)) fun i => .inl (.inl i))
        (Fin.lastCases (.inl (.inr 0)) fun i => .inr (.inr i))
    have hg : isRVSet M₀ S {w | ∃ x : sh D, x.val = w ∘ Sum.inl ∧
        (f x).val = w ∘ Sum.inr} := hf
    have h := isRVSet_inter (isRVSet_eq_param (S := S) (.inr (.inl 0) : J) 1 one_mem_base)
      (isRVSet_precomp p hg)
    convert isRVSet_project h using 1
    ext w
    change (∃ x : sh D, x.val = Fin.snoc (w ∘ Sum.inl) 1 ∧
      (f x).val (Fin.last k) = w (.inr 0)) ↔
      ∃ y : Fin 1 ⊕ Fin k → RV0 O, y (.inl 0) = 1 ∧
        ∃ x : sh D, x.val = (Sum.elim w y ∘ p) ∘ Sum.inl ∧
          (f x).val = (Sum.elim w y ∘ p) ∘ Sum.inr
    constructor
    · rintro ⟨x, hx, hfx⟩
      refine ⟨Sum.elim (fun _ => 1) (Fin.init (f x).val), rfl, x, ?_, ?_⟩
      · rw [hx]
        funext j
        refine Fin.lastCases ?_ (fun i => ?_) j <;> simp [p, Function.comp_def]
      · funext j
        refine Fin.lastCases ?_ (fun i => ?_) j <;> simp [p, Fin.init, Function.comp_def, hfx]
    · rintro ⟨y, hy, x, hx, hfx⟩
      refine ⟨x, ?_, ?_⟩
      · rw [hx]
        funext j
        refine Fin.lastCases ?_ (fun i => ?_) j <;> simp [p, Function.comp_def, hy]
      · simpa [p, Function.comp_def] using congrFun hfx (Fin.last k)
  refine ⟨Q, hQ, ?_, ?_⟩
  · rintro z ⟨r, hr⟩
    obtain ⟨hn, hd⟩ := (source (x := Fin.snoc z 1) hr).mp
      ⟨by rw [Fin.snoc_last], fun i => by simp⟩
    have hx : Fin.snoc z 1 ∈ sh D := ⟨hn, _, hr.2, hd.symm⟩
    let x : sh D := ⟨Fin.snoc z 1, hx⟩
    refine ⟨(f x).val (Fin.last k), ⟨x, by simp [x], rfl⟩, ?_⟩
    rintro r' ⟨x', hx', hfx'⟩
    have he : x' = x := Subtype.ext (by simpa [x] using hx')
    simpa [he] using hfx'.symm
  · rintro z r ⟨x, hx, hfx⟩
    have fx := (f x).property
    change x.val = Fin.snoc z 1 at hx
    change (f x).val (Fin.last k) = r at hfx
    have hw (i : Fin k) : lab (z i) = lab ((f x).val i.castSucc) := by
      have he := congrFun (ed ⟨lab ∘ x.val, x.property.2⟩) i.castSucc
      rw [← hlabel x] at he
      simpa [d, Fin.init, Function.comp_def, hx] using he.symm
    have hz (i : Fin k) : z i ≠ 0 := by
      have h : x.val i.castSucc ≠ 0 := x.property.1 i.castSucc
      simpa [hx] using h
    have hr : r ≠ 0 := hfx ▸ fx.1 (Fin.last k)
    change (∀ j, Fin.snoc (α := fun _ => RV0 O) z r j ≠ 0) ∧ lab ∘ Fin.snoc z r ∈ C
    refine ⟨fun j => Fin.lastCases
      (motive := fun j => Fin.snoc (α := fun _ => RV0 O) z r j ≠ 0)
      (by simpa using hr) (fun i => by simpa using hz i) j, ?_⟩
    have hEq : lab ∘ Fin.snoc z r = lab ∘ (f x).val := by
      funext j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa [Function.comp_def] using congrArg lab hfx.symm
      · simpa [Function.comp_def] using hw i
    rw [hEq]
    exact fx.2

/-- A signed volume form on a definable set of nonzero tuples lifts to an RV-volume form. -/
private theorem exists_rvForm_of_gammaForm_nonzero {S : SortedSubstructure M₀}
    (Gin : GammaLiftInputs S) {n : ℕ} (D : Set (Fin n → RV0 O))
    (ω : D → SignedValueGroup O) (hD : isRVSet M₀ S D) (hnz : ∀ x ∈ D, ∀ i, x i ≠ 0)
    (hω : SortedDefinableOver M₀ S.carrier (gammaGraph ω)) :
    ∃ ω' : D → RV0 O, (∀ x, ω' x ≠ 0) ∧ (∀ x, lab (ω' x) = ω x) ∧
      SortedDefinableOver M₀ S.carrier
        (rvGraph (fun x : D => fun _ : Fin 1 => (ω' x : CanonicalSort O .rv))) := by
  classical
  let f (x : Fin n → RV0 O) := if h : x ∈ D then ω ⟨x, h⟩ else 1
  have hf (x : D) : f x.val = ω x := dite_eq_left x.property
  obtain ⟨field, mr, mg, JG, JS, JH, vg, vs, vh, v, s, G, A, B, g, h⟩ := Gin.coordinates
  let := field
  let := mr
  let := mg
  let := vg
  let := vs
  let := vh
  obtain ⟨N, p, -, hdj, hcover⟩ := lemma_3_17_monomial v h.hv s h.hs P S B g h.agrees
    h.units h.clamp h.powers h.primitives h.base h.reps h.qe h.gsat h.pull Gin.neg
    (IntegrationTCVF.Section3.formGraph D f)
    (by rw [mixedValuePullback_formGraph]; exact isRVSet_gammaForm hω f hf)
    (fun q hq => hnz q.1 hq.1)
  rw [formGraph_projection] at hcover
  refine rvForm_of_fiberedChoices hf hD (fun i => (p i).map '' (p i).domain) hdj hcover ?_
  intro i
  have himg : (p i).map '' (p i).domain ⊆ D := fun _ hx =>
    hcover.le (mem_iUnion.mpr ⟨i, hx⟩)
  by_cases hne : (p i).domain.Nonempty
  · obtain ⟨Q, hQ, hex, hl⟩ := exists_valueChoice Gin (p i).valueSet_definable
      (fiberedPiece_value_injOn (p i) hne himg)
    exact exists_fiberedChoice (p i) himg Q hQ hl hex
  · refine ⟨∅, isRVSet_empty', ?_, by simp⟩
    simp [Set.not_nonempty_iff_eq_empty.mp hne]

/-- A definable signed value-group form has a definable nonzero RV lift. -/
theorem exists_rvForm_of_gammaForm {S : SortedSubstructure M₀} (Gin : GammaLiftInputs S) {n : ℕ}
    (D : Set (Fin n → RV0 O)) (ω : D → SignedValueGroup O) (hD : isRVSet M₀ S D)
    (hω : SortedDefinableOver M₀ S.carrier (gammaGraph ω)) :
    ∃ ω' : D → RV0 O, (∀ x, ω' x ≠ 0) ∧ (∀ x, signedLabel O hO.out (ω' x) = ω x) ∧
      SortedDefinableOver M₀ S.carrier
        (rvGraph (fun x : D => fun _ : Fin 1 => (ω' x : CanonicalSort O .rv))) := by
  classical
  -- The second half of each tuple records where the first half replaced zero by one.
  let code (x : Fin n → RV0 O) : Fin (n + n) → RV0 O :=
    Fin.addCases (fun j => if x j = 0 then 1 else x j)
      (fun j => if x j = 0 then rv O (-1) else 1)
  have hneg1 : rv O (-1) ≠ (1 : RV0 O) := by
    intro h
    apply not_pos_rv_neg_one_mul (isPositiveRV_one O)
    rw [h, one_mul (M := RV0 O) 1]
    exact isPositiveRV_one O
  have hcode : Function.Injective code := by
    intro x y e
    funext j
    have h₁ := congrFun e (Fin.castAdd n j)
    have h₂ := congrFun e (Fin.natAdd n j)
    simp only [code, Fin.addCases_left] at h₁
    simp only [code, Fin.addCases_right] at h₂
    by_cases hx : x j = 0 <;> by_cases hy : y j = 0
    · exact hx.trans hy.symm
    · exact (hneg1 (by simpa only [hx, hy, ite_true, ite_false] using h₂)).elim
    · exact (hneg1 (by simpa only [hx, hy, ite_true, ite_false] using h₂.symm)).elim
    · simpa only [hx, hy, ite_false] using h₁
  let C := code '' D
  let e : D ≃ C := Equiv.Set.imageOfInjOn code D hcode.injOn
  have ec (x : D) : (e x).val = code x.val := rfl
  have he : SortedDefinableOver M₀ S.carrier (rvGraph fun x => (e x).val) := by
    let left (j : Fin n) : Fin n ⊕ Fin (n + n) := .inr (Fin.castAdd n j)
    let right (j : Fin n) : Fin n ⊕ Fin (n + n) := .inr (Fin.natAdd n j)
    have heq (j : Fin n) : isRVSet M₀ S {w : Fin n ⊕ Fin (n + n) → RV0 O |
        (w (.inl j) = 0 ∧ w (left j) = 1 ∧ w (right j) = rv O (-1)) ∨
        (w (.inl j) ≠ 0 ∧ w (left j) = w (.inl j) ∧ w (right j) = 1)} := by
      have hz := isRVSet_eq_param (S := S) (Sum.inl j : Fin n ⊕ Fin (n + n)) 0 zero_mem_base
      have hl := isRVSet_eq_param (S := S) (left j) 1 one_mem_base
      have hr := isRVSet_eq_param (S := S) (right j) _ Gin.neg
      have hx := isRVSet_eq (S := S) (left j) (.inl j)
      have hy := isRVSet_eq_param (S := S) (right j) 1 one_mem_base
      exact (hz.inter (hl.inter hr)).union (hz.compl.inter (hx.inter hy))
    have h := isRVSet_inter (isRVSet_precomp Sum.inl hD) (isRVSet_iInter heq)
    change isRVSet M₀ S {w : Fin n ⊕ Fin (n + n) → RV0 O |
      ∃ x : D, x.val = w ∘ Sum.inl ∧ (e x).val = w ∘ Sum.inr}
    convert h using 1
    ext w
    simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨x, hx⟩, rfl, h⟩
      refine ⟨hx, fun j => ?_⟩
      have h₁ : w (left j) = (if w (.inl j) = 0 then 1 else w (.inl j)) := by
        simpa only [ec, code, Fin.addCases_left, Function.comp_apply, left] using
          (congrFun h (Fin.castAdd n j)).symm
      have h₂ : w (right j) = (if w (.inl j) = 0 then rv O (-1) else 1) := by
        simpa only [ec, code, Fin.addCases_right, Function.comp_apply, right] using
          (congrFun h (Fin.natAdd n j)).symm
      by_cases h0 : w (.inl j) = 0 <;> simp [h0, h₁, h₂]
    · rintro ⟨hw, hj⟩
      refine ⟨⟨_, hw⟩, rfl, funext (Fin.addCases (fun j => ?_) (fun j => ?_))⟩
      · rcases hj j with ⟨h0, h1, _⟩ | ⟨h0, h1, _⟩ <;>
          simpa only [ec, code, Fin.addCases_left, h0, ite_true, ite_false, left,
            Function.comp_apply] using h1.symm
      · rcases hj j with ⟨h0, _, h1⟩ | ⟨h0, _, h1⟩ <;>
          simpa only [ec, code, Fin.addCases_right, h0, ite_true, ite_false, right,
            Function.comp_apply] using h1.symm
  have hC : isRVSet M₀ S C := by
    have hr : Set.range (fun x : D => (e x).val) = C := by
      ext a
      constructor
      · rintro ⟨x, rfl⟩
        exact (e x).property
      · intro ha
        exact ⟨e.symm ⟨_, ha⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩
    have h := definable_range_of_rvGraph (M := M₀) (fun x : D => (e x).val) he
    rwa [hr] at h
  have hCn : ∀ y ∈ C, ∀ j, y j ≠ 0 := by
    rintro _ ⟨x, _, rfl⟩
    refine Fin.addCases (fun j => ?_) (fun j => ?_)
    · simp only [code, Fin.addCases_left]
      split_ifs with h
      · exact rv_one_ne_zero
      · exact h
    · simp only [code, Fin.addCases_right]
      split_ifs
      · exact rv_neg_one_ne_zero
      · exact rv_one_ne_zero
  let ωC : C → SignedValueGroup O := ω ∘ e.symm
  have hωC : SortedDefinableOver M₀ S.carrier (gammaGraph ωC) := by
    let T := (Fin (n + n) ⊕ Fin 1) ⊕ Fin n
    have he' : isRVSet M₀ S {w : Fin n ⊕ Fin (n + n) → RV0 O |
        ∃ x : D, x.val = w ∘ Sum.inl ∧ (e x).val = w ∘ Sum.inr} := he
    have hω' : isRVSet M₀ S {w : Fin n ⊕ Fin 1 → RV0 O | ∃ x : D, x.val = w ∘ Sum.inl ∧
        signedValue O hO.out (w (.inr 0)) = (ω x : WithZero (SignedValueGroup O))} := hω
    have h₁ := isRVSet_precomp (Sum.elim Sum.inr (Sum.inl ∘ Sum.inl) : _ → T) he'
    have h₂ := isRVSet_precomp (Sum.elim Sum.inr (Sum.inl ∘ Sum.inr) : _ → T) hω'
    have h := isRVSet_project (isRVSet_inter h₁ h₂)
    change isRVSet M₀ S {w : Fin (n + n) ⊕ Fin 1 → RV0 O | ∃ y : C,
      y.val = w ∘ Sum.inl ∧ signedValue O hO.out (w (.inr 0)) =
        (ωC y : WithZero (SignedValueGroup O))}
    convert h using 1
    ext w
    constructor
    · rintro ⟨y, hy, hωy⟩
      exact ⟨(e.symm y).val, ⟨e.symm y, rfl,
        (congrArg Subtype.val (e.apply_symm_apply _)).trans hy⟩, e.symm y, rfl, hωy⟩
    · rintro ⟨_, ⟨x, hx, heq⟩, z, hz, hωz⟩
      have hxz : x = z := Subtype.ext (hx.trans hz.symm)
      subst z
      refine ⟨e x, heq, ?_⟩
      simpa [ωC] using hωz
  obtain ⟨f, hf0, hfl, hfg⟩ :=
    exists_rvForm_of_gammaForm_nonzero Gin C ωC hC hCn hωC
  let g (y : C) : (Set.univ : Set (Fin 1 → RV0 O)) := ⟨fun _ => f y, mem_univ _⟩
  refine ⟨f ∘ e, fun x => hf0 _, fun x => ?_,
    definable_rvGraph_comp (M := M₀) (A := S.carrier) (⇑e) g he hfg⟩
  simpa [ωC] using hfl (e x)

/-- Each signed value-group RV object is the image of an object carrying an RV-volume form. -/
theorem MuGammaRVObject.exists_toGamma_eq {S : SortedSubstructure M₀} (Gin : GammaLiftInputs S)
    {k : ℕ} (U : MuGammaRVObject M₀ S k) :
    ∃ U' : MuRVObject M₀ S k, MuRVObject.toGamma U' = U := by
  obtain ⟨f, hne, hl, hg⟩ :=
    exists_rvForm_of_gammaForm Gin U.carrier U.form U.definable U.form_graph
  refine ⟨⟨U.toRVObject, f, hne, hg⟩, ?_⟩
  obtain ⟨U₀, ω, hω⟩ := U
  change MuGammaRVObject.mk U₀ (fun x => lab (f x)) _ = MuGammaRVObject.mk U₀ ω hω
  congr 1
  exact funext hl

/-- The forgetful map is surjective on the degree-wise Grothendieck semigroups. -/
theorem muRVToGammaLevel_surjective
    (S : SortedSubstructure M₀) (Gin : GammaLiftInputs S) (k : ℕ) :
    Function.Surjective (muRVToGammaLevel S k) := by
  apply levelPlus_surjective
  intro U
  obtain ⟨U', hU'⟩ := MuGammaRVObject.exists_toGamma_eq Gin U
  exact ⟨GradedScissors.lpcls U', (muRVToGammaLevel_lpcls S U').trans
    (congrArg (GradedScissors.lpcls (C := muGammaRV M₀ S)) hU')⟩

end IntegrationTCVF.Section4
