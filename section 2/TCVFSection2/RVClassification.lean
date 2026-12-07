module

public import TCVFSection2.RVEuler
public import TCVFSection2.Unfoldings
public import Section4.FixedBaseResidueNormalForm
public import Section5.CanonicalTensorPresentation
public import Section5.CanonicalSmallBase

/-!
# Theorem 2.12: classification over the original RV base

Finite-value definable sets can be compared in the ordinary residue field, with
parameters from the residue part of the original base.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section2

open FirstOrder FirstOrder.Language Set Cardinal
open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4 GeneralizedEuler.Section5

set_option linter.style.haveILetI false

private theorem smul_mem_of_definable_over_zero {E V I : Type*}
    [Field E] [LinearOrder E] [IsStrictOrderedRing E] [AddCommGroup V] [LinearOrder V]
    [IsOrderedAddMonoid V] [Module E V] [IsStrictOrderedModule E V]
    {A : Set V} (hA : ∀ a ∈ A, a = 0) {D : Set (I → V)}
    (hD : A.Definable (orderedValueLanguage E) D) {c : E} (hc : 0 < c)
    {x : I → V} (hx : x ∈ D) : (fun i => c • x i) ∈ D := by
  let e : V ≃[orderedValueLanguage E] V :=
    { toEquiv := (LinearEquiv.smulOfNeZero E V c hc.ne').toEquiv
      map_fun' := by
        intro n f x
        change ValueFunction E n at f
        cases f with
        | zero => exact smul_zero c
        | add => exact smul_add c (x 0) (x 1)
        | neg => exact smul_neg c (x 0)
        | smul a => exact smul_comm c a (x 0)
      map_rel' := by
        intro n r x
        change ValueRelation n at r
        cases r
        change c • x 0 < c • x 1 ↔ x 0 < x 1
        exact smul_lt_smul_iff_of_pos_left hc }
  obtain ⟨φ, rfl⟩ := Set.definable_iff_exists_formula_sum.mp hD
  change φ.Realize (Sum.elim Subtype.val x) at hx
  change φ.Realize (Sum.elim Subtype.val (fun i => c • x i))
  have hassign : e ∘ Sum.elim (Subtype.val : A → V) x = Sum.elim Subtype.val (fun i => c • x i) := by
    funext i
    rcases i with a | i
    · change c • a.val = a.val
      rw [hA _ a.property, smul_zero]
    · rfl
  rw [← hassign]
  exact (StrongHomClass.realize_formula e φ).mpr hx

private theorem separated_value_smul_mem {E V R I : Type*}
    [Field E] [LinearOrder E] [IsStrictOrderedRing E] [AddCommGroup V] [LinearOrder V]
    [IsOrderedAddMonoid V] [Module E V] [IsStrictOrderedModule E V]
    {L : Language} [L.Structure R] {A : Set V} {B : Set R}
    (hA : ∀ a ∈ A, a = 0) {D : Set ((I → V) × (I → R))}
    (hD : SplitDefinable (orderedValueLanguage E) L A B D) {c : E} (hc : 0 < c)
    {x : I → V} {r : I → R} (hx : (x, r) ∈ D) : (fun i => c • x i, r) ∈ D := by
  induction hD with
  | empty => exact hx.elim
  | insert hU hV hrest ih =>
    exact hx.elim (fun h => Or.inl ⟨smul_mem_of_definable_over_zero hA hU hc h.1, h.2⟩)
      (fun h => Or.inr (ih h))

private theorem separated_residue_slice {G R I : Type*} {J L : Language}
    [J.Structure G] [L.Structure R] {A : Set G} {B : Set R}
    {D : Set ((I → G) × (I → R))} (hD : SplitDefinable J L A B D) (v : I → G) :
    B.Definable L ((fun r => (v, r)) ⁻¹' D) := by
  induction hD with
  | empty => exact Set.definable_empty
  | @insert U W D hU hW hD ih =>
    rw [Set.preimage_union]
    by_cases h : v ∈ U
    · rw [Set.mk_preimage_prod_right h]
      exact hW.union ih
    · rw [Set.mk_preimage_prod_right_eq_empty h, Set.empty_union]
      exact ih

universe u

variable {L : Language.{u, u}} {E : Type u} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {K : Type u} {T : L.Theory} {Tv : (convexLanguage L).Theory} {F : OrderedFieldTerms L}
  {powerGraph : E → L.Formula (Fin 2)} [T.IsUniversal]
  {d : CanonicalQEModel T Tv F powerGraph K}

set_option maxHeartbeats 1000000 in
/-- The fixed-base residue trace and the support of finite-value sets over a trivially
valued base, used to normalize RV sets for Theorem 2.12. -/
private theorem fixedBaseResidueData (std : Section2Standing d) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    ∀ S : SortedSubstructure d.structureOn,
      (∀ {I : Type} [Finite I] (D : Set (I → RV0 d.ring)), isRVSet d.structureOn S D →
        (residueRV d.ring ⁻¹' S.carrier .rv).Definable L (residueTrace d.ring D)) ∧
      (∀ {I : Type} [Finite I] (D : Set (I → RV0 d.ring)), isRVSet d.structureOn S D →
        (residueRV d.ring ⁻¹' S.carrier .rv).Definable L {r | residueRV d.ring ∘ r ∈ D}) ∧
      (∀ {n : ℕ} (D : Set (Fin n → RV0 d.ring)), isRVSet d.structureOn S D →
        (range fun x : D => signedValue d.ring d.convex ∘ x.val).Finite →
        (∀ t : S.carrier .rv, t.val ≠ 0 → unsignedValue d.ring t.val = 1) →
        ∀ x ∈ D, ∀ i, x i ∈ range (residueRV d.ring)) := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := Preorder.topology K
  letI : OrderTopology K := ⟨rfl⟩
  letI := residueLinearOrder d.ring d.convex
  letI := residue_isOrderedRing d.ring d.convex
  letI := Preorder.topology (Residue d.ring)
  intro S
  classical
  let O := d.ring
  let M := d.structureOn
  let g := d.powers
  let P := d.rvPowers
  letI := positiveRVModule O g.pow P.pow P.agrees g.zero g.one g.add g.mul
  letI := unsignedValueModule O g.pow P.pow P.agrees g.zero g.one g.add g.mul P.units
  letI := CanonicalQEModel.unsignedValueModule_isStrictOrderedModule std.valueGroup.powerMono d
  let v := positiveValueLinearMap O g.pow P.pow P.agrees g.zero g.one g.add g.mul P.units
  have hv := positiveValueLinearMap_apply O g.pow P.pow P.agrees g.zero g.one g.add g.mul P.units
  let pw := positiveRVToRV0_smul O g.pow P.pow P.agrees g.zero g.one g.add g.mul
  let A := fixedBaseValueSubmodule O S v pw
  let A' : Set O.ValueGroupˣ := (A : Set (Additive O.ValueGroupˣ))
  let B := fixedBaseResidueParameters O S
  let Tc := interpretedValuedTheory (std.presentation.interpretation powerGraph) F.minusOne Tv
  obtain ⟨_, _, _, models⟩ := d.realizes_interpretedTheory std.tcvf std.presentation
  have qe {W : TCsort → Type u} (φ : SortedFormula L E W) :
      ∃ ψ : SortedFormula L E W, ψ.IsQF ∧ ∀ w, ψ.realize M w ↔ φ.realize M w := by
    obtain ⟨ψ, q, eq⟩ := exists_qf_equivalent_of_proper_tconvex_inputs std.qe std.qeConvex
      std.omin std.presentation std.pair std.residueModel std.powers std.pullback std.wilkie
      std.exchange φ
    exact ⟨ψ, q, fun w => (eq (⟨_, M, w, fun s => by cases s <;> exact ⟨0⟩, models⟩ :
      Tc.PointedModel W)).symm⟩
  have continuous : ∀ e, Continuous (fun x : PositiveField K => (g.pow e x : K)) := by
    obtain ⟨q, hq⟩ := std.powers K d.orderedTerms d.models
    intro e
    have eq (x : PositiveField K) : (g.pow e x : K) = q.pow e x := by
      let a : Fin 2 → K := ![x.val, (q.pow e x : K)]
      have h := (g.defines e a).mp ((q.defines e a).mpr (totalFieldPower_positive _ x))
      exact (totalFieldPower_positive _ x).symm.trans h
    rw [funext eq]
    exact hq e
  have terms := d.residueOrderedTerms std.tcvf
  obtain ⟨q, _⟩ := std.powers (Residue O) terms std.tcvf.1.residueModel
  have primitives := fixedBaseNativeCoordinateDefinability (S := S) v pw d.orderedTerms g P rfl
    continuous std.tcvf.1.matching q terms
  have neg : rv O (-1) ∈ S.carrier .rv := by
    let D := vfReductOfSortedSubstructure O d.convex P.pow S
    have mem : (-1 : K) ∈ S.carrier .vf :=
      (mem_subfieldOfFieldSubstructure F d.orderedTerms D _).mp (neg_mem (one_mem _))
    rw [← canonicalStructure_rvMap O d.convex P.pow (L := L)]
    exact S.rvMap_mem mem
  obtain ⟨s, hs, _, params⟩ := exists_fixedBase_linearValueSection O S v hv pw neg
  let σ := linearValueSection v hv s hs
  have kernelZero : kernelResidue v (0 : v.ker) = 1 := by
    apply residueRV_injective O
    rw [residueRV_one]
    have h := kernelResidue_join v hv s hs (0 : Additive O.ValueGroupˣ) (0 : v.ker)
    simp only [Submodule.coe_zero, map_zero, add_zero] at h
    change σ.join 1 (kernelResidue v 0) = positiveRVToRV0 O 1 at h
    rwa [σ.join_one, positiveRVToRV0_one] at h
  have rep (a : O.ValueGroupˣ) : σ.representative a = positiveRVToRV0 O (s (Additive.ofMul a)).toMul := by
    have val : RVValueSection.valueCoordinate (σ.representative a) = a := by
      apply Units.ext
      rw [RVValueSection.coe_valueCoordinate (σ.representative_ne_zero a), σ.unsignedValue_representative]
    have res : σ.residueCoordinate (σ.representative a) = 1 := by
      rw [RVValueSection.residueCoordinate, val, div_eq_mul_inv (G := RV0 O),
        mul_inv_cancel₀ (G₀ := RV0 O) (σ.representative_ne_zero a),
        ← residueRV_one O, rvResidue_residueRV]
    have join := σ.join_coordinates (σ.representative a)
    rw [val, res] at join
    rw [← join]
    simpa only [σ, toMul_ofMul, kernelZero, Submodule.coe_zero, add_zero] using
      kernelResidue_join v hv s hs (Additive.ofMul a) (0 : v.ker)
  have commutes (e : E) (a : O.ValueGroupˣ) :
      P.pow e (σ.representative a) = σ.representative (e • Additive.ofMul a).toMul := by
    rw [rep, rep, ← pw, ← s.map_smul]
    rfl
  have split {I : Type} [Finite I] (D : Set (I → RV0 O)) (defD : isRVSet M S D) :
      SplitDefinable (orderedValueLanguage E) L A' B
        {x : SplitAssignment O.ValueGroupˣ (Residue O) I | (fun i => σ.join (x.1 i) (x.2 i)) ∈ D} := by
    let coords := σ.canonicalCoordinatePresentation primitives g.pow P.agrees P.offPositive P.units commutes
    have henc (t : RV0 O) : coords.encode t = σ.encode t :=
      congrFun (canonicalCoordinatePresentation_encode σ primitives g.pow P.agrees P.offPositive
        P.units commutes) t
    have hdec (x : O.ValueGroupˣ × Residue O) : coords.decode x = σ.join x.1 x.2 :=
      canonicalCoordinatePresentation_decode σ primitives g.pow P.agrees P.offPositive P.units commutes x
    have hinput (i : I) : SplitDefinable (orderedValueLanguage E) L A' B
        (splitTermGraph (fun x : SplitAssignment O.ValueGroupˣ (Residue O) I =>
          coords.encode (coords.decode (x.1 i, x.2 i)))) := by
      simp only [henc, hdec]
      exact σ.separated_decoded_coordinate_graph primitives i
    have hs := coords.separated_rv_pullback S defD (fun φ => qe φ)
      (fun t => by rw [henc]; exact params t) hinput
    simpa only [hdec] using hs
  refine ⟨?_, ?_, ?_⟩
  · intro I _ D defD
    exact residue_trace_definable O d.convex P.pow S B _ σ _ primitives g.pow P.agrees P.offPositive
      P.units commutes (fun φ => qe φ) params D defD
  · intro I _ D defD
    have htrace := separated_residue_slice (split D defD) (fun _ => (1 : O.ValueGroupˣ))
    have eq : ((fun r : I → Residue O => ((fun _ : I => (1 : O.ValueGroupˣ)), r)) ⁻¹'
        {x : SplitAssignment O.ValueGroupˣ (Residue O) I | (fun i => σ.join (x.1 i) (x.2 i)) ∈ D}) =
        {r : I → Residue O | residueRV O ∘ r ∈ D} := by
      ext r
      change (fun i => σ.join 1 (r i)) ∈ D ↔ residueRV O ∘ r ∈ D
      simp only [σ.join_one, Function.comp_def]
    exact eq ▸ htrace
  · intro n D defD fin trivial x hx i
    have oldZero : ∀ a ∈ (A : Set (Additive O.ValueGroupˣ)), a = 0 := by
      rintro a ⟨z, hz, rfl⟩
      have old : positiveRVToRV0 O z.toMul ∈ S.carrier .rv := hz
      have hval := trivial ⟨_, old⟩ ((positiveRVToRV0_pos O z.toMul).ne_zero O)
      rw [hv]
      apply congrArg Additive.ofMul
      apply Units.ext
      rw [positiveValueMap_coe, Units.val_one]
      exact hval
    let values := RVValueSection.valueCoordinate ∘ x
    let residues := σ.residueCoordinate ∘ x
    have belongs : (values, residues) ∈
        {z : SplitAssignment O.ValueGroupˣ (Residue O) (Fin n) |
          (fun j => σ.join (z.1 j) (z.2 j)) ∈ D} := by
      change (fun j => σ.join (RVValueSection.valueCoordinate (x j)) (σ.residueCoordinate (x j))) ∈ D
      simpa only [σ.join_coordinates] using hx
    suffices values i = 1 by
      exact ⟨residues i, (σ.join_one _).symm.trans
        ((congrArg (fun a => σ.join a (residues i)) this).symm.trans (σ.join_coordinates (x i)))⟩
    by_contra outside
    have hri : residues i ≠ 0 := by
      intro zero
      have hx0 := σ.residueCoordinate_eq_zero.mp zero
      exact outside (by simp only [values, Function.comp_apply, hx0, RVValueSection.valueCoordinate_zero])
    let scaled (j : ℕ) : Additive O.ValueGroupˣ := ((j : E) + 1) • Additive.ofMul (values i)
    have hi : Function.Injective (fun j => (scaled j).toMul.val) := by
      intro a b same
      have hs : scaled a = scaled b := congrArg Additive.ofMul (Units.ext same)
      exact Nat.cast_injective (add_right_cancel (smul_left_injective E outside hs))
    haveI := rvUnsignedValues_finite O d.convex fin
    have finite : ((fun y : Fin n → O.ValueGroup => y i) ''
        (range fun x : D => unsignedValue O ∘ x.val)).Finite := (Set.toFinite _).image _
    have sub : (range fun j => (scaled j).toMul.val) ⊆
        (fun y : Fin n → O.ValueGroup => y i) '' (range fun x : D => unsignedValue O ∘ x.val) := by
      rintro _ ⟨j, rfl⟩
      let c : E := (j : E) + 1
      have hc : 0 < c := by dsimp [c]; positivity
      have scaledMem := separated_value_smul_mem oldZero (split D defD) hc belongs
      let y : Fin n → RV0 O := fun k => σ.join ((c • Additive.ofMul (values k)).toMul) (residues k)
      have hy : y ∈ D := scaledMem
      refine ⟨unsignedValue O ∘ y, ⟨⟨y, hy⟩, rfl⟩, ?_⟩
      change unsignedValue O (y i) = (scaled j).toMul.val
      rw [← RVValueSection.coe_valueCoordinate (σ.join_ne_zero (scaled j).toMul hri),
        σ.valueCoordinate_join _ hri]
    exact (Set.infinite_range_of_injective hi).not_finite (finite.subset sub)

section Normalization

omit [IsStrictOrderedRing E] in
private theorem nontrivialBase_rvPoint (std : Section2Standing d) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    ∀ (S : SortedSubstructure d.structureOn),
      #(TaggedVar (fun s => (S.carrier s : Type u))) < #K →
      (∃ t : S.carrier .rv, t.val ≠ 0 ∧ unsignedValue d.ring t.val ≠ 1) →
      ∀ {n : ℕ} (D : Set (Fin n → RV0 d.ring)),
        isRVSet d.structureOn S D → D.Nonempty → ∃ x ∈ D, ∀ i, x i ∈ S.carrier .rv := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := convexStructure d.ring L
  letI := std.universal
  intro S hsmall hnontrivial
  let μ := max ℵ₀ #(TaggedVar (fun s => (S.carrier s : Type u)))
  have hμ : μ < #K := max_lt (std.aleph0_le.trans_lt std.small) hsmall
  obtain ⟨_, rv, _⟩ := canonical_small_base_rv_inputs_of_saturation d std.tcvf std.qe std.qeConvex
    std.universalPart std.axioms std.omin std.presentation std.pair std.residueModel std.powers
    std.pullback std.wilkie std.exchange (μ := μ) (le_max_left _ _)
    (fun _ h => std.saturatedModel.realizesFieldTypes (h.trans_lt hμ))
    S (le_max_right _ _) hnontrivial
  intro n D hD nonempty
  exact rv.rvPoint D hD nonempty

private theorem finiteLegacySignedValues {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (O : ValuationSubring K) (hO : IsOrderConvex O) {n : ℕ} {D : Set (Fin n → RV0 O)}
    (fin : (range fun x : D => signedValue O hO ∘ x.val).Finite) :
    (range fun x : D => signedLabel O hO ∘ x.val).Finite := by
  classical
  let A := range fun x : D => signedValue O hO ∘ x.val
  have sameLabel {x y : RV0 O} (eq : signedValue O hO x = signedValue O hO y) :
      signedLabel O hO x = signedLabel O hO y := by
    have zero {a b : RV0 O} (eq : signedValue O hO a = signedValue O hO b)
        (ha : a = 0) : b = 0 := by
      by_contra hb
      apply WithZero.coe_ne_zero (a := signedLabel O hO b)
      rw [signedLabel_coe O hO hb, ← eq, ha, map_zero]
    by_cases h : x = 0
    · rw [h, zero eq h]
    · have hy : y ≠ 0 := fun h' => h (zero eq.symm h')
      exact WithZero.coe_injective
        ((signedLabel_coe O hO h).trans (eq.trans (signedLabel_coe O hO hy).symm))
  have exists_rep (γ : A) : ∃ x : D, signedValue O hO ∘ x.val = γ.val := γ.property
  choose rep hrep using exists_rep
  letI : Finite A := fin
  refine (finite_range (fun γ : A => signedLabel O hO ∘ (rep γ).val)).subset ?_
  rintro _ ⟨x, rfl⟩
  let γ : A := ⟨signedValue O hO ∘ x.val, ⟨x, rfl⟩⟩
  exact ⟨γ, funext fun i => sameLabel (congrFun (hrep γ) i)⟩

omit [IsStrictOrderedRing E] in
private theorem oldPoint_of_residueTrace (std : Section2Standing d) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    ∀ {S : SortedSubstructure d.structureOn} {n : ℕ} {D : Set (Fin n → RV0 d.ring)},
      (residueRV d.ring ⁻¹' S.carrier .rv).Definable L
        {r | residueRV d.ring ∘ r ∈ D} →
      (∀ x ∈ D, ∀ i, x i ∈ range (residueRV d.ring)) →
      D.Nonempty → ∃ x ∈ D, ∀ i, x i ∈ S.carrier .rv := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := residueLinearOrder d.ring d.convex
  letI := Preorder.topology K
  letI := Preorder.topology (Residue d.ring)
  letI : Residue d.ring ⊨ T := std.tcvf.1.residueModel
  intro S n D hd embedded ⟨x, hx⟩
  let B := rvResidueSubstructure d.ring d.convex d.rvPowers.pow S
  haveI : Nonempty B := by
    refine ⟨⟨0, ?_⟩⟩
    change residueRV d.ring 0 ∈ S.carrier .rv
    rw [residueRV_zero]
    exact S.closed .rvZero (fun i => i.elim0) (fun i => i.elim0)
  let e : B ↪ₑ[L] Residue d.ring := elementaryEmbeddingOfQE std.qe B.subtype
  choose r hr using embedded x hx
  have eq : residueRV d.ring ∘ r = x := funext hr
  have hmem : residueRV d.ring ∘ r ∈ D := eq.symm ▸ hx
  change (B : Set (Residue d.ring)).Definable L _ at hd
  obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.mp hd
  have realizes (s : Fin n → Residue d.ring) :
      residueRV d.ring ∘ s ∈ D ↔ φ.Realize (Sum.elim (fun z : B => z.val) s) :=
    Iff.of_eq (congrArg (fun R => s ∈ R) hφ)
  have φr : φ.Realize (Sum.elim (fun z : B => z.val) r) := (realizes r).mp hmem
  have φe : (φ.iExs (Fin n)).Realize (e ∘ id) :=
    Formula.realize_iExs.mpr ⟨r, φr⟩
  obtain ⟨b, hb⟩ := Formula.realize_iExs.mp ((e.map_formula (φ.iExs (Fin n)) id).mp φe)
  have h : φ.Realize (e ∘ Sum.elim (id : B → B) b) :=
    (e.map_formula φ (Sum.elim id b)).mpr hb
  have heq : e ∘ Sum.elim id b = Sum.elim (fun z : B => z.val) (fun i => (b i).val) := by
    funext i
    cases i <;> rfl
  exact ⟨_, (realizes _).mpr (Eq.mp (congrArg (fun a => φ.Realize a) heq) h),
    fun i => (b i).property⟩

/-- A nonempty definable RV set of finite signed value image has a point named by its small
base. When the base value group is trivial, the point comes from the residue substructure. -/
theorem finiteValueRV_has_base_point (std : Section2Standing d) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    ∀ (S : SortedSubstructure d.structureOn),
      #(TaggedVar (fun s => (S.carrier s : Type u))) < #K →
      ∀ {n : ℕ} (D : Set (Fin n → RV0 d.ring)), isRVSet d.structureOn S D →
      (range fun x : D => signedValue d.ring d.convex ∘ x.val).Finite →
      D.Nonempty → ∃ x ∈ D, ∀ i, x i ∈ S.carrier .rv := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  intro S hS n D hD fin nonempty
  by_cases hn : ∃ t : S.carrier .rv, t.val ≠ 0 ∧ unsignedValue d.ring t.val ≠ 1
  · exact nontrivialBase_rvPoint std S hS hn D hD nonempty
  · have trivial (t : S.carrier .rv) (ht : t.val ≠ 0) : unsignedValue d.ring t.val = 1 := by
      by_contra hv
      exact hn ⟨t, ht, hv⟩
    have data := fixedBaseResidueData std S
    exact oldPoint_of_residueTrace std (data.2.1 D hD) (data.2.2 D hD fin trivial) nonempty

/-- A finite-value RV set admits a residue normal form over the residue part of its original
small base. The normalization is a definable bijection over that base. -/
theorem fixedBaseGeometricResidueNormalForm (std : Section2Standing d) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    ∀ (S : SortedSubstructure d.structureOn),
      #(TaggedVar (fun s => (S.carrier s : Type u))) < #K →
      ∀ {n : ℕ} (D : Set (Fin n → RV0 d.ring)), isRVSet d.structureOn S D →
      (range fun x : D => signedValue d.ring d.convex ∘ x.val).Finite →
      ∃ (J : Type) (_ : Finite J) (R : Set (J → Residue d.ring)),
        (residueRV d.ring ⁻¹' S.carrier .rv).Definable L R ∧
          RVDefinablyEquivalent d.structureOn S.carrier D (embeddedResidueSet d.ring R) := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  intro S hS n D hD fin
  by_cases hn : ∃ t : S.carrier .rv, t.val ≠ 0 ∧ unsignedValue d.ring t.val ≠ 1
  · obtain ⟨R, hR, _, hIso⟩ :=
      exists_fixedBase_residue_normal_form d.ring d.convex d.rvPowers.pow S
        (fun A => nontrivialBase_rvPoint std S hS hn A)
        (fun A => (fixedBaseResidueData std S).1 A) D hD
        (finiteLegacySignedValues d.ring d.convex fin) (d.residueOrderedTerms std.tcvf)
    exact ⟨Fin n ⊕ Unit, inferInstance, R, hR, hIso⟩
  · have trivial (t : S.carrier .rv) (ht : t.val ≠ 0) : unsignedValue d.ring t.val = 1 := by
      by_contra hv
      exact hn ⟨t, ht, hv⟩
    have data := fixedBaseResidueData std S
    have htrace := data.2.1 D hD
    have embedded := data.2.2 D hD fin trivial
    let R : Set (Fin n → Residue d.ring) := {r | residueRV d.ring ∘ r ∈ D}
    refine ⟨Fin n, inferInstance, R, htrace, ?_⟩
    have eq : embeddedResidueSet d.ring R = D := by
      ext x
      rw [mem_embeddedResidueSet_iff]
      constructor
      · rintro ⟨r, hr, rfl⟩
        exact hr
      · intro hx
        choose r hr using embedded x hx
        have er : residueRV d.ring ∘ r = x := funext hr
        refine ⟨r, ?_, er⟩
        change residueRV d.ring ∘ r ∈ D
        exact er.symm ▸ hx
    rw [eq]
    exact ⟨Equiv.refl D, definable_identity_label d.structureOn S hD⟩

end Normalization

section Classification

local notation "O" => d.ring
local notation "M" => d.structureOn
local notation "Full" => (fun _ => Set.univ)

set_option linter.style.haveILetI false in
/-- Theorem 2.12. Two finite-value RV sets definable over a small sorted base have a definable bijection
over that base exactly when their RV projection dimensions and geometric Euler characteristics
agree. The ordinary classification of van den Dries, *Tame Topology*, (8.2.11), is applied over
the residue parameters named by the base, with the ordinary Euler weight of Remark 2.11. -/
theorem rvDefinablyEquivalent_iff_geometricRVEuler (std : Section2Standing d) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    ∀ (euler : OrdinaryResidueEuler.{u} L (univ : Set (Residue O)))
      (hA : HasInducedResidueDefinability (L := L) O M)
      (_hRVdim :
        letI := rvOrderTopology O d.convex
        ∀ {I J : Type} [Finite I] [Finite J] {D : Set (I → RV0 O)} {C : Set (J → RV0 O)},
          RVDefinablyEquivalent M Full D C →
            finiteTupleProjectionDimension D = finiteTupleProjectionDimension C),
    letI := rvOrderTopology O d.convex
    ∀ (S : SortedSubstructure M) (_small : #(TaggedVar (fun s => (S.carrier s : Type u))) < #K)
      (_hbook :
        letI := residueOrderTopology O d.convex
        let B : Set (Residue O) := residueRV O ⁻¹' S.carrier .rv
        ∀ {I J : Type} [Finite I] [Finite J] {R : Set (I → Residue O)} {Q : Set (J → Residue O)}
          (dR : B.Definable L R) (dQ : B.Definable L Q),
          finiteTupleProjectionDimension R = finiteTupleProjectionDimension Q →
          euler.weight R (dR.mono (subset_univ _)) = euler.weight Q (dQ.mono (subset_univ _)) →
          ∃ e : R ≃ Q, B.Definable L (residueGraph O (fun x => (e x).val)))
      {n m : ℕ} {U : Set (Fin n → RV0 O)} {V : Set (Fin m → RV0 O)}
      (hU : isRVSet M S U) (hV : isRVSet M S V)
      (finU : (range fun x : U => signedValue O d.convex ∘ x.val).Finite)
      (finV : (range fun x : V => signedValue O d.convex ∘ x.val).Finite),
      RVDefinablyEquivalent M S.carrier U V ↔
        projectionDimension U = projectionDimension V ∧
          geometricRVEuler std euler hA hU finU = geometricRVEuler std euler hA hV finV := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  intro euler hA hRVdim
  letI := rvOrderTopology O d.convex
  letI := residueOrderTopology O d.convex
  letI := residueLinearOrder O d.convex
  letI := Preorder.topology K
  letI : Residue O ⊨ T := by
    letI := Preorder.topology (Residue O)
    exact std.tcvf.1.residueModel
  intro S small hbook n m U V hU hV finU finV
  have allNames {I J : Type} {D : Set (I → RV0 O)} {C : Set (J → RV0 O)}
      (h : RVDefinablyEquivalent M S.carrier D C) : RVDefinablyEquivalent M Full D C := by
    obtain ⟨e, he⟩ := h
    exact ⟨e, he.mono fun _ => subset_univ _⟩
  obtain ⟨I, hI, R, dR, eR⟩ := fixedBaseGeometricResidueNormalForm std S small U hU finU
  letI := hI
  have dR' : (univ : Set (Residue O)).Definable L R := dR.mono (subset_univ _)
  have eulerU : geometricRVEuler std euler hA hU finU = euler.weight R dR' :=
    geometricRVEuler_eq_normalForm std euler hA hU finU dR' (allNames eR)
  constructor
  · intro e
    refine ⟨(finiteTupleProjectionDimension_fin U).symm.trans
      ((hRVdim (allNames e)).trans (finiteTupleProjectionDimension_fin V)), ?_⟩
    exact eulerU.trans (geometricRVEuler_eq_normalForm std euler hA hV finV dR'
      (allNames (e.symm.trans eR))).symm
  · rintro ⟨dimension, weight⟩
    obtain ⟨J, hJ, Q, dQ, eQ⟩ := fixedBaseGeometricResidueNormalForm std S small V hV finV
    letI := hJ
    have dQ' : (univ : Set (Residue O)).Definable L Q := dQ.mono (subset_univ _)
    have eulerV : geometricRVEuler std euler hA hV finV = euler.weight Q dQ' :=
      geometricRVEuler_eq_normalForm std euler hA hV finV dQ' (allNames eQ)
    have residueDimension {j : ℕ} {H : Type} [Finite H] {A : Set (Fin j → RV0 O)}
        {C : Set (H → Residue O)} (h : RVDefinablyEquivalent M S.carrier A (embeddedResidueSet O C)) :
        projectionDimension A = finiteTupleProjectionDimension C :=
      (finiteTupleProjectionDimension_fin A).symm.trans
        ((hRVdim (allNames h)).trans (embeddedResidueSet_projectionDimension O d.convex C))
    obtain ⟨e, he⟩ := hbook dR dQ ((residueDimension eR).symm.trans
      (dimension.trans (residueDimension eQ))) (eulerU.symm.trans (weight.trans eulerV))
    have middle : RVDefinablyEquivalent M S.carrier (embeddedResidueSet O R) (embeddedResidueSet O Q) :=
      fixedBase_embedded_residue_iso O d.convex d.rvPowers.pow std.qe S std.only
        (residueRV O ⁻¹' S.carrier .rv) (fun _ h => h) e he (d.residueOrderedTerms std.tcvf)
    exact (eR.trans middle).trans eQ.symm

end Classification

end IntegrationTCVF.Section2
