module

public import TCVFSection3.Scaling
public import TCVFSection3.GradedPresentation
public import TCVFSection3.Remark312
public import TCVFSection3.GenericContinuity
public import TCVFSection3.LevelSemigroups

/-!
# Remark 3.12 · `K₊ μΓRES[k] ≅ K₊ vΓRES[k]` for `k > 0`

For `k > 0` the inclusion `vΓRES[k] → μΓRES[k]` induces an isomorphism of the Grothendieck
semigroups of the categories, `K₊ vΓRES[k] ≅ K₊ μΓRES[k]` (`remark_3_12_semigroup`, with the
semigroups `GradedScissors.LevelPlus` of module `LevelSemigroups`), and of their Grothendieck
groups, `K vΓRES[k] ≅ K μΓRES[k]` (`remark_3_12`). The inverse sends the class of `(U, ω)` to the
sum of the classes of the translates `(t_i U_i, 1)`, where `(U_i)` is a definable partition of `U`
on whose pieces `ω` is constant, equal to `vrv(t_i)` (`FormPartition`). The sum does not depend on
the partition (`FormPartition.valueWith_eq`): on a common refinement, two translates of the same
piece by points with the same `vrv` are isomorphic (`Scaling`). It is invariant under isomorphisms:
an isomorphism restricts to the pieces (`MuGammaRVObject.isomorphic_restrict`, module
`GenericContinuity`) and then translates. These arguments only add classes, so they are written
for any invariant of `vΓRES[k]` with values in a commutative monoid (`GradedScissors.LevelInvariant`,
`resValueWith`) and give both statements. The hypotheses are those of `remark_3_12_surjective`
(the first paper's Lemma 4.17) and the first paper's generic smoothness of maps of residue torsors
(`TorsorGenericSmoothness`, for the generic continuity used by the restriction).
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5 FirstOrder Set

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]

section Canonical

variable {L : Language} [L.Structure K] [L.Structure (Residue O)] {E : Type*}
  {P : E → RV0 O → RV0 O} {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

/-! ### Finite partitions in a full subcategory -/

section Full

variable (Pred : ∀ {k : ℕ}, MuGammaRVObject (canonicalStructure (L := L) O hO.out P) S k → Prop)
  (hPred : ∀ {k : ℕ} (U : MuGammaRVObject (canonicalStructure (L := L) O hO.out P) S k)
    (A : Set (Fin U.arity → RV0 O)) (hA : isRVSet (canonicalStructure (L := L) O hO.out P) S A)
    (hAU : A ⊆ U.carrier), Pred U → Pred (U.restrict A hA hAU))

include hPred in
/-- An invariant of a full subcategory of `μΓRV` closed under restriction, on an object, is the
sum of its values on the pieces of a definable finite partition. -/
theorem invariant_full_partition (laws : OrdinaryRVProjectionLaws M₀)
    (sat : RVCountableSaturation S) {k : ℕ} {G : Type*} [AddCommMonoid G]
    (c : ((muGammaRV M₀ S).full Pred).LevelInvariant k G) : ∀ (n : ℕ) (U : MuGammaRVObject M₀ S k)
    (hU : Pred U) (Q : Fin n → Set (Fin U.arity → RV0 O)) (hQ : ∀ i, isRVSet M₀ S (Q i))
    (_ : Pairwise fun i j => Disjoint (Q i) (Q j)) (hQU : ∀ i, Q i ⊆ U.carrier)
    (_ : ⋃ i, Q i = U.carrier),
    c.val (⟨U, hU⟩ : ((muGammaRV M₀ S).full Pred).Obj k) =
      ∑ i, c.val
        (⟨U.restrict (Q i) (hQ i) (hQU i), hPred U _ _ _ hU⟩ : ((muGammaRV M₀ S).full Pred).Obj k)
  | 0, U, hU, Q, hQ, _, hQU, hcover => by
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    apply c.empty
    change U.carrier = ∅
    rw [← hcover]
    exact iUnion_of_empty Q
  | n + 1, U, hU, Q, hQ, hdisj, hQU, hcover => by
    let B := ⋃ i : Fin n, Q i.succ
    have hB : isRVSet M₀ S B := isRVSet_iUnion fun i => hQ i.succ
    have hsplit : Q 0 ∪ B = U.carrier := by
      rw [← hcover]
      ext x
      simp only [mem_union, mem_iUnion, B]
      constructor
      · rintro (h | ⟨i, h⟩)
        exacts [⟨0, h⟩, ⟨i.succ, h⟩]
      · rintro ⟨i, h⟩
        revert h
        refine Fin.cases (fun h => Or.inl h) (fun i h => Or.inr ⟨i, h⟩) i
    have hBU : B ⊆ U.carrier := by
      rw [← hsplit]
      exact subset_union_right
    have hdisjB : Disjoint (Q 0) B := by
      rw [Set.disjoint_iUnion_right]
      intro i
      exact hdisj (Fin.succ_ne_zero i).symm
    rw [c.cut
      (U := ⟨U, hU⟩) (V := ⟨U.restrict (Q 0) (hQ 0) (hQU 0), hPred U _ _ _ hU⟩)
      (W := ⟨U.restrict B hB hBU, hPred U _ _ _ hU⟩)
      ⟨Q 0, B, hQ 0, hB, hQU 0, hBU, hdisjB, hsplit,
        MuGammaRVObject.isomorphic_refl laws sat _, MuGammaRVObject.isomorphic_refl laws sat _⟩,
      Fin.sum_univ_succ]
    congr 1
    exact invariant_full_partition laws sat c n (U.restrict B hB hBU) (hPred U _ _ _ hU)
      (fun i => Q i.succ) (fun i => hQ i.succ)
      (fun i j hij => hdisj fun h => hij (Fin.succ_injective _ h)) (fun i _ hx => mem_iUnion.mpr ⟨i, hx⟩) rfl

include hPred in
/-- The class in `K C[k]` of an object of a full subcategory of `μΓRV` closed under restriction
is the sum of the classes of the pieces of a definable finite partition. -/
theorem lcls_full_partition (laws : OrdinaryRVProjectionLaws M₀)
    (sat : RVCountableSaturation S) {k : ℕ} (n : ℕ) (U : MuGammaRVObject M₀ S k)
    (hU : Pred U) (Q : Fin n → Set (Fin U.arity → RV0 O)) (hQ : ∀ i, isRVSet M₀ S (Q i))
    (hdisj : Pairwise fun i j => Disjoint (Q i) (Q j)) (hQU : ∀ i, Q i ⊆ U.carrier)
    (hcover : ⋃ i, Q i = U.carrier) :
    GradedScissors.lcls (C := (muGammaRV M₀ S).full Pred) (⟨U, hU⟩ : ((muGammaRV M₀ S).full Pred).Obj k) =
      ∑ i, GradedScissors.lcls (C := (muGammaRV M₀ S).full Pred)
        (⟨U.restrict (Q i) (hQ i) (hQU i), hPred U _ _ _ hU⟩ : ((muGammaRV M₀ S).full Pred).Obj k) :=
  invariant_full_partition Pred hPred laws sat (GradedScissors.lclsInvariant _ k) n U hU Q hQ hdisj
    hQU hcover

end Full

theorem MuGammaRVObject.restrict_hasUnitForm {k : ℕ} {U : MuGammaRVObject M₀ S k}
    (hU : U.HasUnitForm) (A : Set (Fin U.arity → RV0 O)) (hA : isRVSet M₀ S A)
    (hAU : A ⊆ U.carrier) : (U.restrict A hA hAU).HasUnitForm := fun _ => hU _

/-! ### Preimages under a morphism -/

/-- The preimage `F⁻¹(Q)` of a definable set under a morphism. -/
@[expose]
def homPreimage {k : ℕ} {U V : MuGammaRVObject M₀ S k} (F : FormedSet.GammaHom M₀ S U.data V.data)
    (Q : Set (Fin V.arity → RV0 O)) : Set (Fin U.arity → RV0 O) :=
  {x | ∃ h : x ∈ U.carrier, (F.toEquiv ⟨x, h⟩).val ∈ Q}

theorem isRVSet_homPreimage {k : ℕ} {U V : MuGammaRVObject M₀ S k}
    (F : FormedSet.GammaHom M₀ S U.data V.data) {Q : Set (Fin V.arity → RV0 O)}
    (hQ : isRVSet M₀ S Q) : isRVSet M₀ S (homPreimage F Q) := by
  have hFg : isRVSet M₀ S {w : Fin U.arity ⊕ Fin V.arity → RV0 O | ∃ x : U.carrier,
      x.val = w ∘ Sum.inl ∧ (F.toEquiv x).val = w ∘ Sum.inr} := F.definable
  have h := isRVSet_project (M := M₀) (S := S)
    (isRVSet_inter hFg (isRVSet_precomp (M := M₀) (S := S) Sum.inr hQ))
  convert h using 1
  ext x
  constructor
  · rintro ⟨hx, hQx⟩
    exact ⟨(F.toEquiv ⟨x, hx⟩).val, ⟨⟨x, hx⟩, rfl, rfl⟩, hQx⟩
  · rintro ⟨y, ⟨z, hz, hzy⟩, hyQ⟩
    change z.val = x at hz
    change (F.toEquiv z).val = y at hzy
    subst hz
    refine ⟨z.property, ?_⟩
    show (F.toEquiv z).val ∈ Q
    rw [hzy]
    exact hyQ

/-! ### Partitions into pieces of constant volume form -/

/-- A definable finite partition of an object of `μΓRV[k + 1]` on whose pieces the volume form is
constant, equal to `vrv(t_i)` for a nonzero point `t_i` over the base. -/
structure FormPartition {k : ℕ} (U : MuGammaRVObject M₀ S (k + 1)) where
  n : ℕ
  piece : Fin n → Set (Fin U.arity → RV0 O)
  definable : ∀ i, isRVSet M₀ S (piece i)
  disjoint : Pairwise fun i j => Disjoint (piece i) (piece j)
  cover : ⋃ i, piece i = U.carrier
  base : Fin n → RV0 O
  base_mem : ∀ i, base i ∈ S.carrier .rv
  base_ne : ∀ i, base i ≠ 0
  form_eq : ∀ i (x : U.carrier), x.val ∈ piece i → U.form x = signedLabel O hO.out (base i)

namespace FormPartition

variable {k : ℕ} {U : MuGammaRVObject (canonicalStructure (L := L) O hO.out P) S (k + 1)}

theorem piece_subset (π : FormPartition U) (i : Fin π.n) : π.piece i ⊆ U.carrier := by
  rw [← π.cover]
  exact subset_iUnion π.piece i

/-- The translate of a piece, an object of `vΓRES[k + 1]`. -/
@[expose]
def translatePiece (π : FormPartition U) (hU : U.IsResidue) (i : Fin π.n) :
    (volGammaRES M₀ S).Obj (k + 1) :=
  ⟨(U.restrict (π.piece i) (π.definable i) (π.piece_subset i)).translate (π.base i)
      (π.base_mem i) (π.base_ne i),
    MuGammaRVObject.translate_isResidue (MuGammaRVObject.restrict_isResidue hU _ _ _) _ _,
    fun _ => rfl⟩

/-- The value of an invariant `c` of `vΓRES[k + 1]` attached to a partition: the sum of its values
on the translates of the pieces. -/
@[expose]
def valueWith {G : Type*} [AddCommMonoid G] (c : (volGammaRES M₀ S).LevelInvariant (k + 1) G)
    (π : FormPartition U) (hU : U.IsResidue) : G :=
  ∑ i, c.val (π.translatePiece hU i)

/-- The class in `K vΓRES[k + 1]` attached to a partition: the sum of the classes of the
translates of the pieces. -/
@[expose]
def value (π : FormPartition U) (hU : U.IsResidue) : (volGammaRES M₀ S).Level (k + 1) :=
  π.valueWith (GradedScissors.lclsInvariant _ _) hU

end FormPartition

/-! ### The value does not depend on the partition -/

/-- The restriction property of `vΓRES`. -/
theorem volRES_restrict {k : ℕ} (U : MuGammaRVObject M₀ S k) (A : Set (Fin U.arity → RV0 O))
    (hA : isRVSet M₀ S A) (hAU : A ⊆ U.carrier) (h : U.IsResidue ∧ U.HasUnitForm) :
    (U.restrict A hA hAU).IsResidue ∧ (U.restrict A hA hAU).HasUnitForm :=
  ⟨MuGammaRVObject.restrict_isResidue h.1 _ _ _, MuGammaRVObject.restrict_hasUnitForm h.2 _ _ _⟩

namespace FormPartition

variable {k : ℕ} {U : MuGammaRVObject (canonicalStructure (L := L) O hO.out P) S (k + 1)}

/-- Two partitions give the same value of an invariant. -/
theorem valueWith_eq (laws : OrdinaryRVProjectionLaws M₀) (sat : RVCountableSaturation S)
    {G : Type*} [AddCommMonoid G] (c : (volGammaRES M₀ S).LevelInvariant (k + 1) G)
    (hU : U.IsResidue) (π π' : FormPartition U) : π.valueWith c hU = π'.valueWith c hU := by
  let R (i : Fin π.n) (j : Fin π'.n) : Set (Fin U.arity → RV0 O) := π.piece i ∩ π'.piece j
  have hR (i : Fin π.n) (j : Fin π'.n) : isRVSet M₀ S (R i j) :=
    isRVSet_inter (π.definable i) (π'.definable j)
  have hRU (i : Fin π.n) (j : Fin π'.n) : R i j ⊆ U.carrier := fun _ hx => π.piece_subset i hx.1
  -- the translate of `R i j` by a point `t`
  let Y (i : Fin π.n) (j : Fin π'.n) (t : RV0 O) (ht : t ∈ S.carrier .rv) (ht0 : t ≠ 0) :
      (volGammaRES M₀ S).Obj (k + 1) :=
    ⟨(U.restrict (R i j) (hR i j) (hRU i j)).translate t ht ht0,
      MuGammaRVObject.translate_isResidue (MuGammaRVObject.restrict_isResidue hU _ _ _) _ _,
      fun _ => rfl⟩
  have h1 (i : Fin π.n) : c.val (π.translatePiece hU i) =
      ∑ j, c.val (Y i j (π.base i) (π.base_mem i) (π.base_ne i)) := by
    refine invariant_full_partition (fun U => U.IsResidue ∧ U.HasUnitForm) volRES_restrict laws sat
      c π'.n (π.translatePiece hU i).1 (π.translatePiece hU i).2 (fun j => R i j) (hR i)
      (fun j j' hjj' => ?_) (fun j _ hx => hx.1) ?_
    · exact Set.disjoint_of_subset inter_subset_right inter_subset_right (π'.disjoint hjj')
    · change ⋃ j, π.piece i ∩ π'.piece j = π.piece i
      rw [← inter_iUnion, π'.cover]
      exact inter_eq_left.mpr (π.piece_subset i)
  have h2 (j : Fin π'.n) : c.val (π'.translatePiece hU j) =
      ∑ i, c.val (Y i j (π'.base j) (π'.base_mem j) (π'.base_ne j)) := by
    refine invariant_full_partition (fun U => U.IsResidue ∧ U.HasUnitForm) volRES_restrict laws sat
      c π.n (π'.translatePiece hU j).1 (π'.translatePiece hU j).2 (fun i => R i j)
      (fun i => hR i j) (fun i i' hii' => ?_) (fun i _ hx => hx.2) ?_
    · exact Set.disjoint_of_subset inter_subset_left inter_subset_left (π.disjoint hii')
    · change ⋃ i, π.piece i ∩ π'.piece j = π'.piece j
      rw [← iUnion_inter, π.cover]
      exact inter_eq_right.mpr (π'.piece_subset j)
  have h3 (i : Fin π.n) (j : Fin π'.n) :
      c.val (Y i j (π.base i) (π.base_mem i) (π.base_ne i)) =
        c.val (Y i j (π'.base j) (π'.base_mem j) (π'.base_ne j)) := by
    apply c.iso
    obtain ⟨Frefl⟩ := MuGammaRVObject.isomorphic_refl laws sat (U.restrict (R i j) (hR i j) (hRU i j))
    exact MuGammaRVObject.translate_isomorphic Frefl _ _ _ _
      (fun x => π.form_eq i ⟨x.val, hRU i j x.property⟩ x.property.1)
      (fun x => π'.form_eq j ⟨x.val, hRU i j x.property⟩ x.property.2)
  change ∑ i, c.val (π.translatePiece hU i) = ∑ j, c.val (π'.translatePiece hU j)
  simp only [h1, h2, h3]
  exact Finset.sum_comm

/-- Two partitions give the same value. -/
theorem value_eq (laws : OrdinaryRVProjectionLaws M₀) (sat : RVCountableSaturation S)
    (hU : U.IsResidue) (π π' : FormPartition U) : π.value hU = π'.value hU :=
  π.valueWith_eq laws sat _ hU π'

end FormPartition

/-! ### The inverse map -/

section Inverse

variable (T : RVValueSection O)
  (separate : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)),
    isRVSet (canonicalStructure (L := L) O hO.out P) S D →
    SeparatedSets (fun _ => True) (fun _ => True)
      {w : (I → O.ValueGroupˣ) × (I → Residue O) | (fun i => T.join (w.1 i) (w.2 i)) ∈ D})
  (witness : ∀ {n} (D : Set (Fin n → RV0 O)),
    isRVSet (canonicalStructure (L := L) O hO.out P) S D → D.Nonempty →
    ∃ x ∈ D, ∀ i, x i ∈ S.carrier .rv)

include separate witness in
/-- Every object of `μΓRES[k + 1]` has a partition into pieces of constant volume form. -/
theorem FormPartition.nonempty {k : ℕ} (U : MuGammaRVObject M₀ S (k + 1)) (hU : U.IsResidue) :
    Nonempty (FormPartition U) := by
  obtain ⟨n, Q, hQ, hdisj, hcover, hconst⟩ :=
    exists_constant_form_partition T separate witness U hU
  have hQU (i : Fin n) : Q i ⊆ U.carrier := hcover ▸ subset_iUnion Q i
  have hbase (i : Fin n) : ∃ t : RV0 O, t ∈ S.carrier .rv ∧ t ≠ 0 ∧
      ∀ x : U.carrier, x.val ∈ Q i → U.form x = signedLabel O hO.out t := by
    rcases (Q i).eq_empty_or_nonempty with hne | ⟨x0, hx0⟩
    · refine ⟨1, one_mem_base, rv_one_ne_zero, fun x hx => ?_⟩
      rw [hne] at hx
      exact absurd hx (notMem_empty _)
    · have hG : isRVSet M₀ S {w : Fin U.arity ⊕ Fin 1 → RV0 O | ∃ x : U.carrier,
          x.val = w ∘ Sum.inl ∧ signedValue O hO.out (w (.inr 0)) = U.form x} := U.form_graph
      have hE := isRVSet_inter (isRVSet_precomp (M := M₀) (S := S)
        (Sum.swap : Fin U.arity ⊕ Fin 1 → Fin 1 ⊕ Fin U.arity) hG)
        (isRVSet_precomp (M := M₀) (S := S) (Sum.inr : Fin U.arity → Fin 1 ⊕ Fin U.arity) (hQ i))
      have hD := isRVSet_project (M := M₀) (S := S) hE
      obtain ⟨s0, hs0⟩ := exists_signedValue_eq (O := O) (U.form ⟨x0, hQU i hx0⟩)
      obtain ⟨w, ⟨y, ⟨x, hxy, hv⟩, hyQ⟩, hw⟩ := witness _ hD
        ⟨fun _ => s0, x0, ⟨⟨x0, hQU i hx0⟩, rfl, hs0⟩, hx0⟩
      change x.val = y at hxy
      change y ∈ Q i at hyQ
      change signedValue O hO.out (w 0) = (U.form x : WithZero (SignedValueGroup O)) at hv
      have ht0 : w 0 ≠ 0 := by
        intro h0
        rw [h0, map_zero] at hv
        exact WithZero.zero_ne_coe hv
      refine ⟨w 0, hw 0, ht0, fun z hz => ?_⟩
      apply WithZero.coe_injective
      rw [signedLabel_coe O hO.out ht0, hv]
      exact congrArg _ (hconst i z x hz (hxy ▸ hyQ))
  choose t ht ht0 hform using hbase
  exact ⟨⟨n, Q, hQ, hdisj, hcover, t, ht, ht0, hform⟩⟩

/-- The value of an invariant `c` of `vΓRES[k + 1]` attached to an object of `μΓRES[k + 1]`. -/
@[expose]
def resValueWith {k : ℕ} {G : Type*} [AddCommMonoid G]
    (c : (volGammaRES M₀ S).LevelInvariant (k + 1) G) (U : MuGammaRVObject M₀ S (k + 1))
    (hU : U.IsResidue) : G :=
  (FormPartition.nonempty T separate witness U hU).some.valueWith c hU

/-- The class in `K vΓRES[k + 1]` attached to an object of `μΓRES[k + 1]`. -/
@[expose]
def resValue {k : ℕ} (U : MuGammaRVObject M₀ S (k + 1)) (hU : U.IsResidue) :
    (volGammaRES M₀ S).Level (k + 1) :=
  resValueWith T separate witness (GradedScissors.lclsInvariant _ _) U hU

theorem resValueWith_eq (laws : OrdinaryRVProjectionLaws M₀) (sat : RVCountableSaturation S)
    {k : ℕ} {G : Type*} [AddCommMonoid G] (c : (volGammaRES M₀ S).LevelInvariant (k + 1) G)
    {U : MuGammaRVObject M₀ S (k + 1)} (hU : U.IsResidue) (π : FormPartition U) :
    resValueWith T separate witness c U hU = π.valueWith c hU :=
  FormPartition.valueWith_eq laws sat c hU _ π

theorem resValue_eq (laws : OrdinaryRVProjectionLaws M₀) (sat : RVCountableSaturation S)
    {k : ℕ} {U : MuGammaRVObject M₀ S (k + 1)} (hU : U.IsResidue) (π : FormPartition U) :
    resValue T separate witness U hU = π.value hU :=
  resValueWith_eq T separate witness laws sat _ hU π

/-- The value of an invariant is invariant under isomorphisms. -/
theorem resValueWith_iso (laws : OrdinaryRVProjectionLaws M₀) (sat : RVCountableSaturation S)
    (tsmooth : TorsorGenericSmoothness O M₀) {k : ℕ} {G : Type*} [AddCommMonoid G]
    (c : (volGammaRES M₀ S).LevelInvariant (k + 1) G) {U V : MuGammaRVObject M₀ S (k + 1)}
    (hU : U.IsResidue) (hV : V.IsResidue) (F : FormedSet.GammaHom M₀ S U.data V.data) :
    resValueWith T separate witness c U hU = resValueWith T separate witness c V hV := by
  obtain ⟨π⟩ := FormPartition.nonempty T separate witness U hU
  obtain ⟨ρ⟩ := FormPartition.nonempty T separate witness V hV
  let idx (m : Fin (π.n * ρ.n)) : Fin π.n × Fin ρ.n := finProdFinEquiv.symm m
  let R (m : Fin (π.n * ρ.n)) : Set (Fin U.arity → RV0 O) :=
    π.piece (idx m).1 ∩ homPreimage F (ρ.piece (idx m).2)
  have hR (m : Fin (π.n * ρ.n)) : isRVSet M₀ S (R m) :=
    isRVSet_inter (π.definable _) (isRVSet_homPreimage F (ρ.definable _))
  have hRU (m : Fin (π.n * ρ.n)) : R m ⊆ U.carrier := fun _ hx => π.piece_subset _ hx.1
  have hRdisj : Pairwise fun m m' => Disjoint (R m) (R m') := by
    intro m m' hmm'
    have hne : idx m ≠ idx m' := fun h => hmm' (finProdFinEquiv.symm.injective h)
    rcases Prod.ext_iff.not.mp hne |> not_and_or.mp with h | h
    · exact Set.disjoint_of_subset inter_subset_left inter_subset_left (π.disjoint h)
    · refine Set.disjoint_left.mpr fun x hx hx' => ?_
      obtain ⟨h1, hq1⟩ := hx.2
      obtain ⟨h2, hq2⟩ := hx'.2
      exact Set.disjoint_left.mp (ρ.disjoint h) hq1 hq2
  have hRcover : ⋃ m, R m = U.carrier := by
    apply Set.Subset.antisymm (iUnion_subset hRU)
    intro x hx
    have hx1 : x ∈ ⋃ i, π.piece i := π.cover ▸ hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx1
    have hy : (F.toEquiv ⟨x, hx⟩).val ∈ ⋃ j, ρ.piece j := ρ.cover ▸ (F.toEquiv ⟨x, hx⟩).property
    obtain ⟨j, hj⟩ := mem_iUnion.mp hy
    refine mem_iUnion.mpr ⟨finProdFinEquiv (i, j), ?_⟩
    change x ∈ π.piece (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1 ∩
      homPreimage F (ρ.piece (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2)
    rw [Equiv.symm_apply_apply]
    exact ⟨hi, hx, hj⟩
  let σ : FormPartition U :=
    ⟨π.n * ρ.n, R, hR, hRdisj, hRcover, fun m => π.base (idx m).1, fun m => π.base_mem _,
      fun m => π.base_ne _, fun m x hx => π.form_eq _ x hx.1⟩
  let R' (m : Fin (π.n * ρ.n)) : Set (Fin V.arity → RV0 O) := homImage F (R m)
  have hR'disj : Pairwise fun m m' => Disjoint (R' m) (R' m') := by
    intro m m' hmm'
    refine Set.disjoint_left.mpr fun y hy hy' => ?_
    obtain ⟨x, hxR, rfl⟩ := hy
    obtain ⟨x', hx'R, hxx'⟩ := hy'
    have : x' = x := F.toEquiv.injective (Subtype.ext hxx')
    subst this
    exact Set.disjoint_left.mp (hRdisj hmm') hxR hx'R
  have hR'cover : ⋃ m, R' m = V.carrier := by
    apply Set.Subset.antisymm (iUnion_subset fun m => homImage_subset F (R m))
    intro y hy
    let x := F.toEquiv.symm ⟨y, hy⟩
    have hx : x.val ∈ ⋃ m, R m := hRcover ▸ x.property
    obtain ⟨m, hm⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨m, x, hm, congrArg Subtype.val (F.toEquiv.apply_symm_apply ⟨y, hy⟩)⟩
  let σ' : FormPartition V :=
    ⟨π.n * ρ.n, R', fun m => isRVSet_homImage F (hR m), hR'disj, hR'cover,
      fun m => ρ.base (idx m).2, fun m => ρ.base_mem _, fun m => ρ.base_ne _,
      fun m y hy => by
        obtain ⟨x, hxR, hxy⟩ := hy
        obtain ⟨h, hq⟩ := hxR.2
        have e : (⟨x.val, h⟩ : U.carrier) = x := rfl
        have hy' : y.val ∈ ρ.piece (idx m).2 := by
          rw [← hxy]
          exact hq
        exact ρ.form_eq _ y hy'⟩
  rw [resValueWith_eq T separate witness laws sat c hU σ,
    resValueWith_eq T separate witness laws sat c hV σ']
  refine Finset.sum_congr rfl fun m _ => c.iso ?_
  obtain ⟨G⟩ := MuGammaRVObject.isomorphic_restrict laws sat tsmooth T separate F (R m) (hR m) (hRU m)
  exact MuGammaRVObject.translate_isomorphic G _ _ _ _
    (fun x => π.form_eq _ ⟨x.val, hRU m x.property⟩ x.property.1)
    (fun y => σ'.form_eq m ⟨y.val, homImage_subset F (R m) y.property⟩ y.property)

/-- `resValue` is invariant under isomorphisms. -/
theorem resValue_iso (laws : OrdinaryRVProjectionLaws M₀) (sat : RVCountableSaturation S)
    (tsmooth : TorsorGenericSmoothness O M₀) {k : ℕ} {U V : MuGammaRVObject M₀ S (k + 1)}
    (hU : U.IsResidue) (hV : V.IsResidue) (F : FormedSet.GammaHom M₀ S U.data V.data) :
    resValue T separate witness U hU = resValue T separate witness V hV :=
  resValueWith_iso T separate witness laws sat tsmooth _ hU hV F

/-- The value of an invariant adds up over cuts. -/
theorem resValueWith_cut (laws : OrdinaryRVProjectionLaws M₀) (sat : RVCountableSaturation S)
    (tsmooth : TorsorGenericSmoothness O M₀) {k : ℕ} {G : Type*} [AddCommMonoid G]
    (c : (volGammaRES M₀ S).LevelInvariant (k + 1) G) {U V W : MuGammaRVObject M₀ S (k + 1)}
    (hU : U.IsResidue) (hV : V.IsResidue) (hW : W.IsResidue) (h : (muGammaRV M₀ S).IsCut U V W) :
    resValueWith T separate witness c U hU =
      resValueWith T separate witness c V hV + resValueWith T separate witness c W hW := by
  obtain ⟨A, B, hA, hB, hAU, hBU, hAB, hcov, ⟨FA⟩, ⟨FB⟩⟩ := h
  rw [← resValueWith_iso T separate witness laws sat tsmooth c
      (MuGammaRVObject.restrict_isResidue hU A hA hAU) hV FA,
    ← resValueWith_iso T separate witness laws sat tsmooth c
      (MuGammaRVObject.restrict_isResidue hU B hB hBU) hW FB]
  obtain ⟨π⟩ := FormPartition.nonempty T separate witness U hU
  let πA : FormPartition (U.restrict A hA hAU) :=
    ⟨π.n, fun i => π.piece i ∩ A, fun i => isRVSet_inter (π.definable i) hA,
      fun i j hij => Set.disjoint_of_subset inter_subset_left inter_subset_left (π.disjoint hij),
      by
        change ⋃ i, π.piece i ∩ A = A
        rw [← iUnion_inter, π.cover]
        exact inter_eq_right.mpr hAU,
      π.base, π.base_mem, π.base_ne, fun i x hx => π.form_eq i ⟨x.val, hAU x.property⟩ hx.1⟩
  let πB : FormPartition (U.restrict B hB hBU) :=
    ⟨π.n, fun i => π.piece i ∩ B, fun i => isRVSet_inter (π.definable i) hB,
      fun i j hij => Set.disjoint_of_subset inter_subset_left inter_subset_left (π.disjoint hij),
      by
        change ⋃ i, π.piece i ∩ B = B
        rw [← iUnion_inter, π.cover]
        exact inter_eq_right.mpr hBU,
      π.base, π.base_mem, π.base_ne, fun i x hx => π.form_eq i ⟨x.val, hBU x.property⟩ hx.1⟩
  rw [resValueWith_eq T separate witness laws sat c hU π,
    resValueWith_eq T separate witness laws sat c _ πA,
    resValueWith_eq T separate witness laws sat c _ πB]
  change ∑ i, c.val (π.translatePiece hU i) =
    ∑ i, c.val (πA.translatePiece _ i) + ∑ i, c.val (πB.translatePiece _ i)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => c.cut ?_
  refine ⟨π.piece i ∩ A, π.piece i ∩ B, isRVSet_inter (π.definable i) hA,
    isRVSet_inter (π.definable i) hB, inter_subset_left, inter_subset_left,
    Set.disjoint_of_subset inter_subset_right inter_subset_right hAB, ?_,
    MuGammaRVObject.isomorphic_refl laws sat _, MuGammaRVObject.isomorphic_refl laws sat _⟩
  change π.piece i ∩ A ∪ π.piece i ∩ B = π.piece i
  rw [← inter_union_distrib_left, hcov]
  exact inter_eq_left.mpr (π.piece_subset i)

/-- `resValue` adds up over cuts. -/
theorem resValue_cut (laws : OrdinaryRVProjectionLaws M₀) (sat : RVCountableSaturation S)
    (tsmooth : TorsorGenericSmoothness O M₀) {k : ℕ} {U V W : MuGammaRVObject M₀ S (k + 1)}
    (hU : U.IsResidue) (hV : V.IsResidue) (hW : W.IsResidue) (h : (muGammaRV M₀ S).IsCut U V W) :
    resValue T separate witness U hU =
      resValue T separate witness V hV + resValue T separate witness W hW :=
  resValueWith_cut T separate witness laws sat tsmooth _ hU hV hW h

/-- The value of an invariant vanishes on empty objects. -/
theorem resValueWith_empty (laws : OrdinaryRVProjectionLaws M₀) (sat : RVCountableSaturation S)
    {k : ℕ} {G : Type*} [AddCommMonoid G] (c : (volGammaRES M₀ S).LevelInvariant (k + 1) G)
    {U : MuGammaRVObject M₀ S (k + 1)} (hU : U.IsResidue) (h : U.carrier = ∅) :
    resValueWith T separate witness c U hU = 0 := by
  obtain ⟨π⟩ := FormPartition.nonempty T separate witness U hU
  rw [resValueWith_eq T separate witness laws sat c hU π]
  refine Finset.sum_eq_zero fun i _ => c.empty ?_
  change π.piece i = ∅
  exact eq_empty_of_subset_empty (h ▸ π.piece_subset i)

/-- `resValue` vanishes on empty objects. -/
theorem resValue_empty (laws : OrdinaryRVProjectionLaws M₀) (sat : RVCountableSaturation S)
    {k : ℕ} {U : MuGammaRVObject M₀ S (k + 1)} (hU : U.IsResidue) (h : U.carrier = ∅) :
    resValue T separate witness U hU = 0 :=
  resValueWith_empty T separate witness laws sat _ hU h

/-! ### The isomorphism -/

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem translateLabel_one {k : ℕ} (y : Fin (k + 1) → RV0 O) : translateLabel 1 y = y := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [translateLabel, Function.update_self]
    exact one_mul (y 0)
  · simp only [translateLabel, Function.update_of_ne (Fin.succ_ne_zero i)]

/-- The map `K vΓRES[k] → K μΓRES[k]` induced by the inclusion. -/
@[expose]
def volToMuLevel (k : ℕ) : (volGammaRES M₀ S).Level k →+ (muGammaRES M₀ S).Level k :=
  GradedScissors.levelMap (muGammaRES M₀ S) (fun U => ⟨U.1, U.2.1⟩) (fun _ _ h => h)
    (fun _ _ _ h => h) (fun _ h => h)

/-- The map `K μΓRES[k + 1] → K vΓRES[k + 1]` given by `resValue`. -/
@[expose]
def muToVolLevel (laws : OrdinaryRVProjectionLaws M₀) (sat : RVCountableSaturation S)
    (tsmooth : TorsorGenericSmoothness O M₀) (k : ℕ) :
    (muGammaRES M₀ S).Level (k + 1) →+ (volGammaRES M₀ S).Level (k + 1) :=
  GradedScissors.Level.lift (fun U => resValue T separate witness U.1 U.2)
    (fun _ _ h => by
      obtain ⟨F⟩ := h
      exact resValue_iso T separate witness laws sat tsmooth _ _ F)
    (fun U V W h => resValue_cut T separate witness laws sat tsmooth U.2 V.2 W.2 h)
    (fun U h => resValue_empty T separate witness laws sat U.2 h)

theorem volToMuLevel_lcls {k : ℕ} (V : (volGammaRES M₀ S).Obj k) :
    volToMuLevel k (GradedScissors.lcls V) =
      GradedScissors.lcls (C := muGammaRES M₀ S) ⟨V.1, V.2.1⟩ :=
  GradedScissors.levelMap_lcls _ _ _ _ _ V

theorem muToVolLevel_lcls (laws : OrdinaryRVProjectionLaws M₀) (sat : RVCountableSaturation S)
    (tsmooth : TorsorGenericSmoothness O M₀) {k : ℕ} (U : (muGammaRES M₀ S).Obj (k + 1)) :
    muToVolLevel T separate witness laws sat tsmooth k (GradedScissors.lcls U) =
      resValue T separate witness U.1 U.2 :=
  GradedScissors.Level.lift_lcls _ _ _ _ U

include separate witness in
theorem remark_3_12_left_inv (laws : OrdinaryRVProjectionLaws M₀) (sat : RVCountableSaturation S)
    (tsmooth : TorsorGenericSmoothness O M₀) (k : ℕ) :
    (muToVolLevel T separate witness laws sat tsmooth k).comp (volToMuLevel (k + 1)) =
      AddMonoidHom.id _ := by
  refine GradedScissors.Level.addHom_ext fun V => ?_
  change muToVolLevel T separate witness laws sat tsmooth k
    (volToMuLevel (k + 1) (GradedScissors.lcls V)) = GradedScissors.lcls V
  rw [volToMuLevel_lcls]
  refine (muToVolLevel_lcls T separate witness laws sat tsmooth _).trans ?_
  let π : FormPartition V.1 :=
    ⟨1, fun _ => V.1.carrier, fun _ => V.1.definable,
      fun i j hij => absurd (Subsingleton.elim i j) hij, iUnion_const _,
      fun _ => 1, fun _ => one_mem_base, fun _ => rv_one_ne_zero,
      fun _ x _ => (V.2.2 x).trans signedLabel_one.symm⟩
  rw [resValue_eq T separate witness laws sat V.2.1 π]
  change ∑ i, GradedScissors.lcls (π.translatePiece V.2.1 i) = _
  rw [Fin.sum_univ_one]
  apply GradedScissors.lcls_eq_of_iso
  refine MuGammaRVObject.isomorphic_of_reindex laws sat _ _ (Equiv.refl _) (fun _ => Iff.rfl) 1
    (fun x => ?_) (fun x => ?_)
  · exact (translateLabel_one _).symm
  · rw [Equiv.Perm.sign_one, map_one, mul_one]
    exact (V.2.2 _).symm

include separate witness in
theorem remark_3_12_right_inv (laws : OrdinaryRVProjectionLaws M₀) (sat : RVCountableSaturation S)
    (tsmooth : TorsorGenericSmoothness O M₀) (k : ℕ) :
    (volToMuLevel (k + 1)).comp (muToVolLevel T separate witness laws sat tsmooth k) =
      AddMonoidHom.id _ := by
  refine GradedScissors.Level.addHom_ext fun U => ?_
  obtain ⟨U0, hU0⟩ := U
  change volToMuLevel (k + 1) (muToVolLevel T separate witness laws sat tsmooth k
    (GradedScissors.lcls (⟨U0, hU0⟩ : (muGammaRES M₀ S).Obj (k + 1)))) =
      GradedScissors.lcls (⟨U0, hU0⟩ : (muGammaRES M₀ S).Obj (k + 1))
  refine (congrArg (volToMuLevel (k + 1))
    (muToVolLevel_lcls T separate witness laws sat tsmooth (k := k)
      (⟨U0, hU0⟩ : (muGammaRES M₀ S).Obj (k + 1)))).trans ?_
  obtain ⟨π⟩ := FormPartition.nonempty T separate witness U0 hU0
  rw [resValue_eq T separate witness laws sat hU0 π]
  change volToMuLevel (k + 1) (∑ i, GradedScissors.lcls (π.translatePiece hU0 i)) = _
  rw [map_sum]
  simp only [volToMuLevel_lcls]
  refine Eq.trans ?_ (lcls_full_partition (fun U => U.IsResidue)
    (fun U A hA hAU h => MuGammaRVObject.restrict_isResidue h A hA hAU) laws sat π.n U0 hU0
    π.piece π.definable π.disjoint π.piece_subset π.cover).symm
  refine Finset.sum_congr rfl fun i _ => (GradedScissors.lcls_eq_of_iso ?_).symm
  exact remark_3_12_isomorphic laws sat _ (π.base_mem i) (π.base_ne i)
    (fun x => π.form_eq i ⟨x.val, π.piece_subset i x.property⟩ x.property)

include separate witness in
/-- **Remark 3.12.** For `k > 0`, the map `K vΓRES[k] → K μΓRES[k]` induced by the inclusion of
categories is an isomorphism of the Grothendieck groups. -/
theorem remark_3_12 (laws : OrdinaryRVProjectionLaws M₀) (sat : RVCountableSaturation S)
    (tsmooth : TorsorGenericSmoothness O M₀) (k : ℕ) :
    Function.Bijective (volToMuLevel (S := S) (k + 1)) :=
  ⟨Function.LeftInverse.injective (g := muToVolLevel T separate witness laws sat tsmooth k)
      fun x => DFunLike.congr_fun (remark_3_12_left_inv T separate witness laws sat tsmooth k) x,
    Function.RightInverse.surjective (g := muToVolLevel T separate witness laws sat tsmooth k)
      fun y => DFunLike.congr_fun (remark_3_12_right_inv T separate witness laws sat tsmooth k) y⟩

/-! ### The isomorphism of Grothendieck semigroups -/

/-- The map `K₊ vΓRES[k] → K₊ μΓRES[k]` induced by the inclusion. -/
@[expose]
def volToMuLevelPlus (k : ℕ) : (volGammaRES M₀ S).LevelPlus k →+ (muGammaRES M₀ S).LevelPlus k :=
  GradedScissors.levelPlusMap (muGammaRES M₀ S) (fun U => ⟨U.1, U.2.1⟩) (fun _ _ h => h)
    (fun _ _ _ h => h) (fun _ h => h)

/-- The map `K₊ μΓRES[k + 1] → K₊ vΓRES[k + 1]`: the sum of the classes of the translates of the
pieces of a partition into pieces of constant volume form. -/
@[expose]
def muToVolLevelPlus (laws : OrdinaryRVProjectionLaws M₀) (sat : RVCountableSaturation S)
    (tsmooth : TorsorGenericSmoothness O M₀) (k : ℕ) :
    (muGammaRES M₀ S).LevelPlus (k + 1) →+ (volGammaRES M₀ S).LevelPlus (k + 1) :=
  GradedScissors.LevelPlus.lift
    (fun U => resValueWith T separate witness (GradedScissors.lpclsInvariant _ _) U.1 U.2)
    (fun _ _ h => by
      obtain ⟨F⟩ := h
      exact resValueWith_iso T separate witness laws sat tsmooth _ _ _ F)
    (fun U V W h => resValueWith_cut T separate witness laws sat tsmooth _ U.2 V.2 W.2 h)
    (fun U h => resValueWith_empty T separate witness laws sat _ U.2 h)

theorem volToMuLevelPlus_lpcls {k : ℕ} (V : (volGammaRES M₀ S).Obj k) :
    volToMuLevelPlus k (GradedScissors.lpcls V) =
      GradedScissors.lpcls (C := muGammaRES M₀ S) ⟨V.1, V.2.1⟩ :=
  GradedScissors.levelPlusMap_lpcls _ _ _ _ _ V

include separate witness in
theorem remark_3_12_semigroup_left_inv (laws : OrdinaryRVProjectionLaws M₀)
    (sat : RVCountableSaturation S) (tsmooth : TorsorGenericSmoothness O M₀) (k : ℕ) :
    (muToVolLevelPlus T separate witness laws sat tsmooth k).comp (volToMuLevelPlus (k + 1)) =
      AddMonoidHom.id _ := by
  refine GradedScissors.LevelPlus.addHom_ext fun V => ?_
  change muToVolLevelPlus T separate witness laws sat tsmooth k
    (volToMuLevelPlus (k + 1) (GradedScissors.lpcls V)) = GradedScissors.lpcls V
  rw [volToMuLevelPlus_lpcls]
  refine (GradedScissors.LevelPlus.lift_lpcls _ _ _ _ _).trans ?_
  let π : FormPartition V.1 :=
    ⟨1, fun _ => V.1.carrier, fun _ => V.1.definable,
      fun i j hij => absurd (Subsingleton.elim i j) hij, iUnion_const _,
      fun _ => 1, fun _ => one_mem_base, fun _ => rv_one_ne_zero,
      fun _ x _ => (V.2.2 x).trans signedLabel_one.symm⟩
  rw [resValueWith_eq T separate witness laws sat _ V.2.1 π]
  change ∑ i, GradedScissors.lpcls (π.translatePiece V.2.1 i) = _
  rw [Fin.sum_univ_one]
  apply GradedScissors.lpcls_eq_of_iso
  refine MuGammaRVObject.isomorphic_of_reindex laws sat _ _ (Equiv.refl _) (fun _ => Iff.rfl) 1
    (fun x => ?_) (fun x => ?_)
  · exact (translateLabel_one _).symm
  · rw [Equiv.Perm.sign_one, map_one, mul_one]
    exact (V.2.2 _).symm

include separate witness in
theorem remark_3_12_semigroup_right_inv (laws : OrdinaryRVProjectionLaws M₀)
    (sat : RVCountableSaturation S) (tsmooth : TorsorGenericSmoothness O M₀) (k : ℕ) :
    (volToMuLevelPlus (k + 1)).comp (muToVolLevelPlus T separate witness laws sat tsmooth k) =
      AddMonoidHom.id _ := by
  refine GradedScissors.LevelPlus.addHom_ext fun U => ?_
  obtain ⟨U0, hU0⟩ := U
  change volToMuLevelPlus (k + 1) (muToVolLevelPlus T separate witness laws sat tsmooth k
    (GradedScissors.lpcls (⟨U0, hU0⟩ : (muGammaRES M₀ S).Obj (k + 1)))) =
      GradedScissors.lpcls (⟨U0, hU0⟩ : (muGammaRES M₀ S).Obj (k + 1))
  refine (congrArg (volToMuLevelPlus (k + 1))
    (GradedScissors.LevelPlus.lift_lpcls (C := muGammaRES M₀ S) _ _ _ _
      (⟨U0, hU0⟩ : (muGammaRES M₀ S).Obj (k + 1)))).trans ?_
  obtain ⟨π⟩ := FormPartition.nonempty T separate witness U0 hU0
  rw [resValueWith_eq T separate witness laws sat _ hU0 π]
  change volToMuLevelPlus (k + 1) (∑ i, GradedScissors.lpcls (π.translatePiece hU0 i)) = _
  rw [map_sum]
  simp only [volToMuLevelPlus_lpcls]
  refine Eq.trans ?_ (invariant_full_partition (fun U => U.IsResidue)
    (fun U A hA hAU h => MuGammaRVObject.restrict_isResidue h A hA hAU) laws sat
    (GradedScissors.lpclsInvariant _ _) π.n U0 hU0
    π.piece π.definable π.disjoint π.piece_subset π.cover).symm
  refine Finset.sum_congr rfl fun i _ => (GradedScissors.lpcls_eq_of_iso ?_).symm
  exact remark_3_12_isomorphic laws sat _ (π.base_mem i) (π.base_ne i)
    (fun x => π.form_eq i ⟨x.val, π.piece_subset i x.property⟩ x.property)

include separate witness in
/-- **Remark 3.12 for the Grothendieck semigroups.** For `k > 0`, the map
`K₊ vΓRES[k] → K₊ μΓRES[k]` induced by the inclusion of categories is an isomorphism. -/
theorem remark_3_12_semigroup (laws : OrdinaryRVProjectionLaws M₀) (sat : RVCountableSaturation S)
    (tsmooth : TorsorGenericSmoothness O M₀) (k : ℕ) :
    Function.Bijective (volToMuLevelPlus (S := S) (k + 1)) :=
  ⟨Function.LeftInverse.injective (g := muToVolLevelPlus T separate witness laws sat tsmooth k)
      fun x => DFunLike.congr_fun
        (remark_3_12_semigroup_left_inv T separate witness laws sat tsmooth k) x,
    Function.RightInverse.surjective (g := muToVolLevelPlus T separate witness laws sat tsmooth k)
      fun y => DFunLike.congr_fun
        (remark_3_12_semigroup_right_inv T separate witness laws sat tsmooth k) y⟩

end Inverse

end Canonical

/-! ### With the inputs of the first paper, in one universe -/

section Induced

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

/-- **Remark 3.12 from the first paper's inputs**: when the structure lives in one universe, the
generic smoothness of maps of residue torsors follows from the induced structure on the residue
field and its o-minimal generic smoothness (`torsorGenericSmoothness_of_induced`). -/
theorem remark_3_12_of_induced (T : RVValueSection O)
    (separate : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)), isRVSet M₀ S D →
      SeparatedSets (fun _ => True) (fun _ => True)
        {w : (I → O.ValueGroupˣ) × (I → Residue O) | (fun i => T.join (w.1 i) (w.2 i)) ∈ D})
    (witness : ∀ {n} (D : Set (Fin n → RV0 O)), isRVSet M₀ S D → D.Nonempty →
      ∃ x ∈ D, ∀ i, x i ∈ S.carrier .rv)
    (laws : OrdinaryRVProjectionLaws M₀) (sat : RVCountableSaturation S)
    (induced : HasInducedResidueDefinability O M₀)
    (smooth : GeneralizedEuler.Section3.HasOMinimalGenericSmoothness L (Residue O)) (k : ℕ) :
    Function.Bijective (volToMuLevel (S := S) (k + 1)) :=
  remark_3_12 T separate witness laws sat (torsorGenericSmoothness_of_induced induced smooth) k

/-- **Remark 3.12 for the Grothendieck semigroups, from the first paper's inputs**, in one universe
(`torsorGenericSmoothness_of_induced`). -/
theorem remark_3_12_semigroup_of_induced (T : RVValueSection O)
    (separate : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)), isRVSet M₀ S D →
      SeparatedSets (fun _ => True) (fun _ => True)
        {w : (I → O.ValueGroupˣ) × (I → Residue O) | (fun i => T.join (w.1 i) (w.2 i)) ∈ D})
    (witness : ∀ {n} (D : Set (Fin n → RV0 O)), isRVSet M₀ S D → D.Nonempty →
      ∃ x ∈ D, ∀ i, x i ∈ S.carrier .rv)
    (laws : OrdinaryRVProjectionLaws M₀) (sat : RVCountableSaturation S)
    (induced : HasInducedResidueDefinability O M₀)
    (smooth : GeneralizedEuler.Section3.HasOMinimalGenericSmoothness L (Residue O)) (k : ℕ) :
    Function.Bijective (volToMuLevelPlus (S := S) (k + 1)) :=
  remark_3_12_semigroup T separate witness laws sat
    (torsorGenericSmoothness_of_induced induced smooth) k

end Induced

end IntegrationTCVF.Section3
