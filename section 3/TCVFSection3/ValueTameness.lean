module

public import TCVFSection3.ValueLinearParts
public import TCVFSection3.ValuePieces
import all Section4.SignedValueGeneration
import all Section4.LinearSignTransfer
import all Section4.AffineLifts
import all Section4.PiecewiseValueLift

/-!
# Remark 3.5 for `μΓ[k]` · Small definable sets in `Γ^k`

A definable set in `Γ^k` is small, `GammaDimLT O X k`, exactly when it has empty interior for the
topology of `Γ` (discrete on the signs, the order topology on `|Γ|`), and exactly when each of its
sign strata has empty interior in `|Γ|^k` (`gammaDimLT_iff_interior`, `gammaDimLT_iff_strata`).
With the semilinearity of the sets definable in `|Γ|` (van den Dries, Theorem B, as
`SemilinearOver`), a definable set lies in its interior together with finitely many closed
hyperplanes, whose union has empty interior (`exists_value_hull`). This gives the facts about small
sets that the morphisms of `μΓ[k]` need:

* a finite union of small definable sets is small (`gammaDimLT_iUnion`, `GammaDimLT.union`);
* the points of a definable set that are not interior to it lie in a small definable set
  (`exists_small_boundary`);
* the image of a small definable set under a definable bijection is small
  (`GammaDimLT.imageSet`): by Lemma 2.29 (the first paper's Lemma 4.12, `HasSignedAffinePartitions`)
  the bijection is piecewise an affine map with an invertible matrix and fixed signs, which is
  continuous and injective on its sign stratum, so a nonempty open subset of the image would come
  from a nonempty open subset of the set.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section4.Polyhedral
open ValueObject FirstOrder Set Topology

set_option backward.isDefEq.respectTransparency false

/-! ### Finite unions of closed sets with empty interior -/

/-- A finite union of closed sets with empty interior is closed with empty interior. -/
theorem isClosed_interior_biUnion_eq_empty {X ι : Type*} [TopologicalSpace X] (H : ι → Set X)
    (hc : ∀ i, IsClosed (H i)) (hi : ∀ i, interior (H i) = ∅) (s : Finset ι) :
    IsClosed (⋃ i ∈ s, H i) ∧ interior (⋃ i ∈ s, H i) = ∅ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact ⟨(hc i).union ih.1, by rw [interior_union_isClosed_of_interior_empty (hc i) ih.2, hi i]⟩

/-- A finite union of closed sets with empty interior is closed with empty interior. -/
theorem isClosed_interior_iUnion_eq_empty {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    (H : ι → Set X) (hc : ∀ i, IsClosed (H i)) (hi : ∀ i, interior (H i) = ∅) :
    IsClosed (⋃ i, H i) ∧ interior (⋃ i, H i) = ∅ := by
  simpa using isClosed_interior_biUnion_eq_empty H hc hi Finset.univ

/-! ### Hyperplanes -/

section Ordered

variable {F V : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [AddCommGroup V] [LinearOrder V] [IsOrderedAddMonoid V] [Module F V] [IsStrictOrderedModule F V]
  [TopologicalSpace V] [OrderTopology V] [DenselyOrdered V] [Nontrivial V]

omit [IsStrictOrderedRing F] [IsStrictOrderedModule F V] in
/-- A hyperplane `a·y + b = 0` with `a ≠ 0` has empty interior. -/
theorem interior_hyperplane_eq_empty {k : ℕ} {a : Fin k → F} (ha : a ≠ 0) (b : V) :
    interior {y : Fin k → V | linearTest a y + b = 0} = ∅ := by
  classical
  by_contra hne
  obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.mpr hne
  obtain ⟨j, hj⟩ : ∃ j, a j ≠ 0 := by
    by_contra h
    push Not at h
    exact ha (funext h)
  let φ : V → Fin k → V := fun t => y + Pi.single j t
  have hφ : Continuous φ :=
    continuous_const.add (continuous_pi fun i => by
      by_cases hi : i = j
      · subst hi
        simpa using continuous_id'
      · simpa [Pi.single_apply, hi] using continuous_const)
  have hmem : φ ⁻¹' interior {y : Fin k → V | linearTest a y + b = 0} ∈ 𝓝 (0 : V) :=
    (isOpen_interior.preimage hφ).mem_nhds (by simpa [φ] using hy)
  have hy0 : linearTest a y + b = 0 :=
    interior_subset (s := {y : Fin k → V | linearTest a y + b = 0}) hy
  obtain ⟨t, ht, ht0⟩ : ∃ t ∈ φ ⁻¹' interior {y : Fin k → V | linearTest a y + b = 0}, t ≠ 0 := by
    have hev : ∀ᶠ t in 𝓝[≠] (0 : V),
        t ∈ φ ⁻¹' interior {y : Fin k → V | linearTest a y + b = 0} ∧ t ≠ 0 :=
      (eventually_nhdsWithin_of_eventually_nhds hmem).and self_mem_nhdsWithin
    exact hev.exists
  have h1 : linearTest a (φ t) + b = 0 :=
    interior_subset (s := {y : Fin k → V | linearTest a y + b = 0}) ht
  have h2 : linearTest a (φ t) = linearTest a y + a j • t := by
    simp only [φ, linearTest, Pi.add_apply, smul_add, Finset.sum_add_distrib, Pi.single_apply,
      smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [h2, add_right_comm, hy0, zero_add] at h1
  exact ht0 ((smul_eq_zero.mp h1).resolve_left hj)

end Ordered

/-! ### Small sets in `Γ^k` -/

section Gamma

variable {K F : Type*} [Field K] {O : ValuationSubring K}
  [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [Module F (Additive O.ValueGroupˣ)] [IsStrictOrderedModule F (Additive O.ValueGroupˣ)]
  {JG JS : Language} [JG.Structure O.ValueGroupˣ] [JS.Structure (SignedValueGroup O)]
  {G : Submodule F (Additive O.ValueGroupˣ)} {A : Set (SignedValueGroup O)}

local instance tamenessAdditiveStructure : JG.Structure (Additive O.ValueGroupˣ) :=
  inferInstanceAs (JG.Structure O.ValueGroupˣ)

local instance tamenessSignedStructure : JS.Structure (SignTypeˣ × Additive O.ValueGroupˣ) :=
  inferInstanceAs (JS.Structure (SignedValueGroup O))

/-- The interior in `|Γ|^k`, for the order topology. -/
local notation "intV" => @interior _ (@Pi.topologicalSpace _ _ fun _ =>
  Preorder.topology (Additive O.ValueGroupˣ))

/-- The interior in `Γ^k`, for the topology of `Γ`. -/
local notation "intΓ" => @interior _ (@Pi.topologicalSpace _ _ fun _ => gammaTopology O)

omit [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Module F (Additive O.ValueGroupˣ)]
  [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] in
/-- A point of `Γ^k` is its tuple of values with its own signs inserted. -/
theorem signInsert_signs_values {k : ℕ} (α : Fin k → SignedValueGroup O) :
    (signInsert (V := Additive O.ValueGroupˣ) (fun i => (α i).1)
      (fun i => Additive.ofMul (α i).2) : Fin k → SignedValueGroup O) = α :=
  funext fun _ => rfl

omit [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Module F (Additive O.ValueGroupˣ)]
  [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] in
/-- An interior point of a sign stratum of `X` is an interior point of `X`. -/
theorem signInsert_mem_interior {k : ℕ} {X : Set (Fin k → SignedValueGroup O)}
    {b : Fin k → SignTypeˣ} {z : Fin k → Additive O.ValueGroupˣ}
    (hz : z ∈ intV ((fun w : Fin k → Additive O.ValueGroupˣ =>
      (signInsert (V := Additive O.ValueGroupˣ) b w : Fin k → SignedValueGroup O)) ⁻¹' X)) :
    (signInsert (V := Additive O.ValueGroupˣ) b z : Fin k → SignedValueGroup O) ∈ intΓ X := by
  let _ : TopologicalSpace (Additive O.ValueGroupˣ) := Preorder.topology _
  let _ : TopologicalSpace SignTypeˣ := ⊥
  have _ : DiscreteTopology SignTypeˣ := ⟨rfl⟩
  let _ : TopologicalSpace O.ValueGroupˣ := Preorder.topology _
  let _ : TopologicalSpace (SignedValueGroup O) := gammaTopology O
  let W := interior ((fun w : Fin k → Additive O.ValueGroupˣ =>
    (signInsert (V := Additive O.ValueGroupˣ) b w : Fin k → SignedValueGroup O)) ⁻¹' X)
  let val := fun (α : Fin k → SignedValueGroup O) (i : Fin k) => Additive.ofMul (α i).2
  let S : Set (Fin k → SignedValueGroup O) := (⋂ i, (fun α => (α i).1) ⁻¹' {b i}) ∩ val ⁻¹' W
  have hS : IsOpen S :=
    (isOpen_iInter_of_finite fun i =>
      (isOpen_discrete {b i}).preimage (continuous_fst.comp (continuous_apply i))).inter
      (isOpen_interior.preimage continuous_values)
  have hSX : S ⊆ X := by
    intro α ⟨hs, hw⟩
    have hα : α = (signInsert (V := Additive O.ValueGroupˣ) b (val α) :
        Fin k → SignedValueGroup O) :=
      funext fun i => Prod.ext (mem_iInter.mp hs i) rfl
    have h := interior_subset hw
    rw [hα]
    exact h
  exact mem_interior.mpr ⟨S, hSX, hS, mem_iInter.mpr fun i => rfl, hz⟩

omit [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Module F (Additive O.ValueGroupˣ)]
  [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] in
/-- **Small means empty interior**: a set in `Γ^k` has `Γ`-dimension less than `k` exactly when its
interior is empty. -/
theorem gammaDimLT_iff_interior {k : ℕ} {X : Set (Fin k → SignedValueGroup O)} :
    GammaDimLT O X k ↔ intΓ X = ∅ :=
  (@GeneralizedEuler.Section3.dimensionWithBot_lt_arity_iff _ (gammaTopology O) _ X)

omit [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Module F (Additive O.ValueGroupˣ)]
  [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] in
/-- **Small means small in every sign stratum**: a set in `Γ^k` has `Γ`-dimension less than `k`
exactly when each of its sign strata has empty interior in `|Γ|^k`. -/
theorem gammaDimLT_iff_strata {k : ℕ} {X : Set (Fin k → SignedValueGroup O)} :
    GammaDimLT O X k ↔ ∀ b : Fin k → SignTypeˣ, intV ((fun w : Fin k → Additive O.ValueGroupˣ =>
      (signInsert (V := Additive O.ValueGroupˣ) b w : Fin k → SignedValueGroup O)) ⁻¹' X) = ∅ := by
  refine ⟨fun h b => interior_signInsert_preimage_eq_empty h b, fun h => ?_⟩
  refine gammaDimLT_iff_interior.mpr (Set.eq_empty_iff_forall_notMem.mpr fun α hα => ?_)
  let _ : TopologicalSpace (Additive O.ValueGroupˣ) := Preorder.topology _
  let b : Fin k → SignTypeˣ := fun i => (α i).1
  let z : Fin k → Additive O.ValueGroupˣ := fun i => Additive.ofMul (α i).2
  have hzα : (signInsert (V := Additive O.ValueGroupˣ) b z : Fin k → SignedValueGroup O) = α :=
    signInsert_signs_values α
  let _ : TopologicalSpace (Fin k → SignedValueGroup O) :=
    @Pi.topologicalSpace _ _ fun _ => gammaTopology O
  have hopen : IsOpen ((fun w : Fin k → Additive O.ValueGroupˣ =>
      (signInsert (V := Additive O.ValueGroupˣ) b w : Fin k → SignedValueGroup O)) ⁻¹'
        intΓ X) :=
    (continuous_signInsert (O := O) b).isOpen_preimage _
      (@isOpen_interior _ (@Pi.topologicalSpace _ _ fun _ => gammaTopology O) X)
  have hsub : (fun w : Fin k → Additive O.ValueGroupˣ =>
      (signInsert (V := Additive O.ValueGroupˣ) b w : Fin k → SignedValueGroup O)) ⁻¹' intΓ X ⊆
      (fun w : Fin k → Additive O.ValueGroupˣ =>
        (signInsert (V := Additive O.ValueGroupˣ) b w : Fin k → SignedValueGroup O)) ⁻¹' X :=
    preimage_mono (@interior_subset _ (@Pi.topologicalSpace _ _ fun _ => gammaTopology O) X)
  have hmem : z ∈ (fun w : Fin k → Additive O.ValueGroupˣ =>
      (signInsert (V := Additive O.ValueGroupˣ) b w : Fin k → SignedValueGroup O)) ⁻¹' intΓ X := by
    change (signInsert (V := Additive O.ValueGroupˣ) b z : Fin k → SignedValueGroup O) ∈ intΓ X
    rw [hzα]
    exact hα
  have hz : z ∈ interior ((fun w : Fin k → Additive O.ValueGroupˣ =>
      (signInsert (V := Additive O.ValueGroupˣ) b w : Fin k → SignedValueGroup O)) ⁻¹' X) :=
    interior_maximal hsub hopen hmem
  have := h b
  rw [this] at hz
  exact hz

omit [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Module F (Additive O.ValueGroupˣ)]
  [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] in
/-- A subset of a small set is small. -/
theorem GammaDimLT.mono {k : ℕ} {X Y : Set (Fin k → SignedValueGroup O)} (hY : GammaDimLT O Y k)
    (h : X ⊆ Y) : GammaDimLT O X k := by
  refine gammaDimLT_iff_interior.mpr (Set.eq_empty_iff_forall_notMem.mpr fun α hα => ?_)
  let _ : TopologicalSpace (SignedValueGroup O) := gammaTopology O
  have := gammaDimLT_iff_interior.mp hY
  have hα' : α ∈ interior Y := interior_mono h hα
  rw [this] at hα'
  exact hα'

variable [DenselyOrdered O.ValueGroupˣ] [Nontrivial O.ValueGroupˣ]

/-- **The hyperplane hull** of a definable set in `|Γ|^k`: it lies in its interior together with a
closed definable set with empty interior, a finite union of hyperplanes `a·y + b = 0`, `a ≠ 0`,
`b` in the value group of the base, from its semilinear description. -/
theorem exists_value_hull (lang : ValueLanguage (J := JG) G)
    (semi : ∀ {k} (D : Set (Fin k → Additive O.ValueGroupˣ)),
      (G : Set (Additive O.ValueGroupˣ)).Definable JG D → SemilinearOver G D)
    {k : ℕ} {Z : Set (Fin k → Additive O.ValueGroupˣ)}
    (hZ : (G : Set (Additive O.ValueGroupˣ)).Definable JG Z) :
    ∃ H : Set (Fin k → Additive O.ValueGroupˣ), (G : Set (Additive O.ValueGroupˣ)).Definable JG H ∧
      @IsClosed _ (@Pi.topologicalSpace _ _ fun _ => Preorder.topology (Additive O.ValueGroupˣ)) H ∧
      intV H = ∅ ∧ Z ⊆ intV Z ∪ H := by
  classical
  let _ : TopologicalSpace (Additive O.ValueGroupˣ) := Preorder.topology _
  have _ : OrderTopology (Additive O.ValueGroupˣ) := ⟨rfl⟩
  have _ : DenselyOrdered (Additive O.ValueGroupˣ) := inferInstanceAs (DenselyOrdered O.ValueGroupˣ)
  have _ : Nontrivial (Additive O.ValueGroupˣ) := inferInstanceAs (Nontrivial O.ValueGroupˣ)
  obtain ⟨n, a, b, acc, law⟩ := (semi _ hZ).affine_tests
  let hyp (h : Fin n) : Set (Fin k → Additive O.ValueGroupˣ) :=
    {y | a h ≠ 0 ∧ linearTest (a h) y + (b h : Additive O.ValueGroupˣ) = 0}
  have hyp_eq (h : Fin n) (h0 : a h ≠ 0) :
      hyp h = {y | linearTest (a h) y + (b h : Additive O.ValueGroupˣ) = 0} := by
    ext y
    simp [hyp, h0]
  have hyp_empty (h : Fin n) (h0 : a h = 0) : hyp h = ∅ := by
    ext y
    simp [hyp, h0]
  have hcl (h : Fin n) : IsClosed (hyp h) := by
    by_cases h0 : a h = 0
    · rw [hyp_empty h h0]
      exact isClosed_empty
    · rw [hyp_eq h h0]
      exact isClosed_eq ((continuous_linearTest (a h)).add continuous_const) continuous_const
  have hint (h : Fin n) : interior (hyp h) = ∅ := by
    by_cases h0 : a h = 0
    · rw [hyp_empty h h0]
      exact interior_empty
    · rw [hyp_eq h h0]
      exact interior_hyperplane_eq_empty h0 _
  have hhyp (h : Fin n) : (G : Set (Additive O.ValueGroupˣ)).Definable JG (hyp h) := by
    by_cases h0 : a h = 0
    · rw [hyp_empty h h0]
      exact Set.definable_empty
    · have hf := (lang.addFun (lang.row (a h))
        (JG.definableFun_const (Fin k) (b h).property)).ofPred_eq_const G.zero_mem
      convert hf using 1
      ext y
      simp only [hyp, mem_ofPred_eq, h0, ne_eq, not_false_eq_true, true_and]
      rfl
  obtain ⟨hHc, hHi⟩ := isClosed_interior_iUnion_eq_empty hyp hcl hint
  refine ⟨⋃ h, hyp h, definable_iUnion_of_finite hhyp, hHc, hHi, fun x hx => ?_⟩
  by_cases hoff : ∀ h, a h ≠ 0 → linearTest (a h) x + (b h : Additive O.ValueGroupˣ) ≠ 0
  · exact Or.inl (mem_interior_of_tests a (fun h => (b h : Additive O.ValueGroupˣ)) acc law hx hoff)
  · push Not at hoff
    obtain ⟨h, h0, hx0⟩ := hoff
    exact Or.inr (mem_iUnion.mpr ⟨h, h0, hx0⟩)

/-- **A finite union of small definable sets is small.** -/
theorem gammaDimLT_iUnion
    (interpret : SignedInterpretation (J := JG) (H := JS) (G : Set (Additive O.ValueGroupˣ)) A)
    (lang : ValueLanguage (J := JG) G)
    (semi : ∀ {k} (D : Set (Fin k → Additive O.ValueGroupˣ)),
      (G : Set (Additive O.ValueGroupˣ)).Definable JG D → SemilinearOver G D)
    {ι : Type*} [Fintype ι] {k : ℕ} {X : ι → Set (Fin k → SignedValueGroup O)}
    (hX : ∀ i, A.Definable JS (X i)) (hXs : ∀ i, GammaDimLT O (X i) k) :
    GammaDimLT O (⋃ i, X i) k := by
  refine gammaDimLT_iff_strata.mpr fun b => ?_
  let _ : TopologicalSpace (Additive O.ValueGroupˣ) := Preorder.topology _
  let ins := fun w : Fin k → Additive O.ValueGroupˣ =>
    (signInsert (V := Additive O.ValueGroupˣ) b w : Fin k → SignedValueGroup O)
  choose H _ hHc hHi hsub using fun i => exists_value_hull lang semi ((interpret (X i)).mp (hX i) b)
  have hZ (i : ι) : ins ⁻¹' X i ⊆ H i := by
    intro z hz
    rcases hsub i hz with h | h
    · rw [gammaDimLT_iff_strata.mp (hXs i) b] at h
      exact absurd h (Set.notMem_empty z)
    · exact h
  obtain ⟨-, hU⟩ := isClosed_interior_iUnion_eq_empty H hHc hHi
  rw [preimage_iUnion]
  exact Set.eq_empty_of_subset_empty (hU ▸ interior_mono (iUnion_mono hZ))

/-- **The union of two small definable sets is small.** -/
theorem GammaDimLT.union
    (interpret : SignedInterpretation (J := JG) (H := JS) (G : Set (Additive O.ValueGroupˣ)) A)
    (lang : ValueLanguage (J := JG) G)
    (semi : ∀ {k} (D : Set (Fin k → Additive O.ValueGroupˣ)),
      (G : Set (Additive O.ValueGroupˣ)).Definable JG D → SemilinearOver G D)
    {k : ℕ} {X Y : Set (Fin k → SignedValueGroup O)} (hX : A.Definable JS X)
    (hY : A.Definable JS Y) (hXs : GammaDimLT O X k) (hYs : GammaDimLT O Y k) :
    GammaDimLT O (X ∪ Y) k := by
  rw [Set.union_eq_iUnion]
  exact gammaDimLT_iUnion interpret lang semi (fun b => by cases b <;> assumption)
    (fun b => by cases b <;> assumption)

/-- **The non-interior points of a definable set lie in a small definable set.** -/
theorem exists_small_boundary
    (interpret : SignedInterpretation (J := JG) (H := JS) (G : Set (Additive O.ValueGroupˣ)) A)
    (lang : ValueLanguage (J := JG) G)
    (semi : ∀ {k} (D : Set (Fin k → Additive O.ValueGroupˣ)),
      (G : Set (Additive O.ValueGroupˣ)).Definable JG D → SemilinearOver G D)
    {k : ℕ} {Y : Set (Fin k → SignedValueGroup O)} (hY : A.Definable JS Y) :
    ∃ B : Set (Fin k → SignedValueGroup O), A.Definable JS B ∧ GammaDimLT O B k ∧
      Y ⊆ intΓ Y ∪ B := by
  let _ : TopologicalSpace (Additive O.ValueGroupˣ) := Preorder.topology _
  choose H hHdef _ hHi hsub using fun b : Fin k → SignTypeˣ =>
    exists_value_hull lang semi ((interpret Y).mp hY b)
  let B : Set (Fin k → SignedValueGroup O) :=
    ⋃ b, (fun w : Fin k → Additive O.ValueGroupˣ =>
      (signInsert (V := Additive O.ValueGroupˣ) b w : Fin k → SignedValueGroup O)) '' H b
  have hstratum (c : Fin k → SignTypeˣ) : (fun w : Fin k → Additive O.ValueGroupˣ =>
      (signInsert (V := Additive O.ValueGroupˣ) c w : Fin k → SignedValueGroup O)) ⁻¹' B = H c := by
    ext z
    constructor
    · intro hz
      obtain ⟨b, w, hw, hwz⟩ := mem_iUnion.mp hz
      have hbc : b = c := funext fun i => congrArg Prod.fst (congrFun hwz i)
      subst hbc
      have : w = z := signInsert_inj (V := Additive O.ValueGroupˣ) b hwz
      rw [← this]
      exact hw
    · intro hz
      exact mem_iUnion.mpr ⟨c, z, hz, rfl⟩
  refine ⟨B, definable_iUnion_of_finite fun b => signed_stratum_definable _ _ interpret b (H b)
    (hHdef b), gammaDimLT_iff_strata.mpr fun c => by rw [hstratum c]; exact hHi c,
    fun α hα => ?_⟩
  let b : Fin k → SignTypeˣ := fun i => (α i).1
  let z : Fin k → Additive O.ValueGroupˣ := fun i => Additive.ofMul (α i).2
  have hzα : (signInsert (V := Additive O.ValueGroupˣ) b z : Fin k → SignedValueGroup O) = α :=
    signInsert_signs_values α
  have hz : z ∈ (fun w : Fin k → Additive O.ValueGroupˣ =>
      (signInsert (V := Additive O.ValueGroupˣ) b w : Fin k → SignedValueGroup O)) ⁻¹' Y := by
    change (signInsert (V := Additive O.ValueGroupˣ) b z : Fin k → SignedValueGroup O) ∈ Y
    rw [hzα]
    exact hα
  rcases hsub b hz with h | h
  · left
    rw [← hzα]
    exact signInsert_mem_interior h
  · right
    rw [← hzα]
    exact mem_iUnion.mpr ⟨b, z, h, rfl⟩

omit [DenselyOrdered O.ValueGroupˣ] [Nontrivial O.ValueGroupˣ] in
/-- The affine map of a piece of a signed affine partition, with its output signs, is continuous
for the topology of `Γ`. -/
theorem continuous_signedAffineLift {k : ℕ} (b : Fin k → SignTypeˣ)
    (M : (Matrix (Fin k) (Fin k) F)ˣ) (u : Fin k → Additive O.ValueGroupˣ) :
    @Continuous _ _ (@Pi.topologicalSpace (Fin k) _ fun _ => gammaTopology O)
      (@Pi.topologicalSpace (Fin k) _ fun _ => gammaTopology O)
      (fun α : Fin k → SignedValueGroup O => (signInsert (V := Additive O.ValueGroupˣ) b
        (affineLift M u (fun i => Additive.ofMul (α i).2)) : Fin k → SignedValueGroup O)) := by
  let _ : TopologicalSpace (Additive O.ValueGroupˣ) := Preorder.topology _
  have _ : OrderTopology (Additive O.ValueGroupˣ) := ⟨rfl⟩
  have h2 : Continuous (fun z : Fin k → Additive O.ValueGroupˣ => affineLift M u z) := by
    change Continuous (fun z : Fin k → Additive O.ValueGroupˣ => actRows M.val z + u)
    refine Continuous.add (continuous_pi fun r => ?_) continuous_const
    exact continuous_finsetSum _ fun c _ =>
      (continuous_const_smul_order (F := F) (M.val r c)).comp (continuous_apply c)
  let _ : TopologicalSpace (SignedValueGroup O) := gammaTopology O
  exact (continuous_signInsert (O := O) b).comp (h2.comp (continuous_values (O := O)))

/-- **The image of a small definable set under a definable bijection is small** (the invariance of
`Γ`-dimension). By Lemma 2.29 the bijection is piecewise affine with invertible matrices. -/
theorem GammaDimLT.imageSet
    (interpret : SignedInterpretation (J := JG) (H := JS) (G : Set (Additive O.ValueGroupˣ)) A)
    (lang : ValueLanguage (J := JG) G)
    (semi : ∀ {k} (D : Set (Fin k → Additive O.ValueGroupˣ)),
      (G : Set (Additive O.ValueGroupˣ)).Definable JG D → SemilinearOver G D)
    (affine : HasSignedAffinePartitions (JG := JG) (JS := JS) G A)
    {k : ℕ} {D C : Set (Fin k → SignedValueGroup O)} (hD : A.Definable JS D)
    (hC : A.Definable JS C) (e : D ≃ C)
    (he : A.Definable JS {w : Fin k ⊕ Fin k → SignedValueGroup O |
      ∃ x : D, x.val = w ∘ Sum.inl ∧ (e x).val = w ∘ Sum.inr})
    {X : Set (Fin k → SignedValueGroup O)} (hX : A.Definable JS X) (hXs : GammaDimLT O X k) :
    GammaDimLT O (IntegrationTCVF.Section3.imageSet e X) k := by
  classical
  obtain ⟨p⟩ := affine D C hD hC e he
  let P (i : Fin p.count) : Set (Fin k → SignedValueGroup O) :=
    (fun w : Fin k → Additive O.ValueGroupˣ =>
      (signInsert (V := Additive O.ValueGroupˣ) (p.inputSign i) w : Fin k → SignedValueGroup O)) ''
        p.domain i
  let Y (i : Fin p.count) := IntegrationTCVF.Section3.imageSet e (X ∩ P i)
  have hYdef (i : Fin p.count) : A.Definable JS (Y i) :=
    imageSet_definable e he (hX.inter (signed_stratum_definable _ _ interpret _ _ (p.definable i)))
  have hcover : IntegrationTCVF.Section3.imageSet e X ⊆ ⋃ i, Y i := by
    rintro _ ⟨x, hx, rfl⟩
    have hxD : x.val ∈ ⋃ i, P i := p.cover.symm.subset x.property
    obtain ⟨i, hi⟩ := mem_iUnion.mp hxD
    exact mem_iUnion.mpr ⟨i, x, ⟨hx, hi⟩, rfl⟩
  have hXi := gammaDimLT_iff_interior.mp hXs
  have hYs (i : Fin p.count) : GammaDimLT O (Y i) k := by
    refine gammaDimLT_iff_interior.mpr (Set.eq_empty_iff_forall_notMem.mpr fun α hα => ?_)
    let _ : TopologicalSpace (SignedValueGroup O) := gammaTopology O
    let _ : TopologicalSpace SignTypeˣ := ⊥
    have _ : DiscreteTopology SignTypeˣ := ⟨rfl⟩
    let _ : TopologicalSpace O.ValueGroupˣ := Preorder.topology _
    let Φ := fun β : Fin k → SignedValueGroup O =>
      (signInsert (V := Additive O.ValueGroupˣ) (p.outputSign i)
        (affineLift (p.matrix i) (Subtype.val ∘ p.intercept i) (fun j => Additive.ofMul (β j).2)) :
        Fin k → SignedValueGroup O)
    have hΦc : Continuous Φ := continuous_signedAffineLift _ _ _
    have hΦe (x' : D) (hx' : x'.val ∈ P i) : (e x').val = Φ x'.val := by
      obtain ⟨a, ha, hax⟩ := hx'
      rw [p.action i a ha x' hax, ← hax]
      rfl
    obtain ⟨x, ⟨hxX, hxP⟩, hxα⟩ := interior_subset hα
    let T : Set (Fin k → SignedValueGroup O) :=
      (⋂ j, (fun β => (β j).1) ⁻¹' {p.inputSign i j}) ∩ Φ ⁻¹' interior (Y i)
    have hT : IsOpen T :=
      (isOpen_iInter_of_finite fun j =>
        (isOpen_discrete {p.inputSign i j}).preimage (continuous_fst.comp (continuous_apply j))).inter
        (isOpen_interior.preimage hΦc)
    have hsigns {β : Fin k → SignedValueGroup O} (hβ : β ∈ P i) (j : Fin k) :
        (β j).1 = p.inputSign i j := by
      obtain ⟨a, -, rfl⟩ := hβ
      rfl
    have hxT : x.val ∈ T := ⟨mem_iInter.mpr fun j => hsigns hxP j, by
      change Φ x.val ∈ interior (Y i)
      rw [← hΦe x hxP, hxα]
      exact hα⟩
    have hTX : T ⊆ X := by
      intro z ⟨hzs, hzY⟩
      obtain ⟨x', ⟨hx'X, hx'P⟩, hx'z⟩ := interior_subset hzY
      rw [hΦe x' hx'P] at hx'z
      have hzs' : ∀ j, (z j).1 = p.inputSign i j := fun j => mem_iInter.mp hzs j
      have hz : z = (signInsert (V := Additive O.ValueGroupˣ) (p.inputSign i)
          (fun j => Additive.ofMul (z j).2) : Fin k → SignedValueGroup O) :=
        funext fun j => Prod.ext (hzs' j) rfl
      obtain ⟨a', -, ha'⟩ := hx'P
      have ha'' : (signInsert (V := Additive O.ValueGroupˣ) (p.inputSign i) a' :
          Fin k → SignedValueGroup O) = x'.val := ha'
      have hval : (fun j => Additive.ofMul (x'.val j).2) = a' := by
        rw [← ha'']
        rfl
      have h1 := signInsert_inj (V := Additive O.ValueGroupˣ) (p.outputSign i) hx'z
      have h2 := (affineLift (p.matrix i) (Subtype.val ∘ p.intercept i)).injective h1
      have hzx : z = x'.val := by
        rw [hz, ← h2, hval, ha'']
      rw [hzx]
      exact hx'X
    have : x.val ∈ intΓ X := mem_interior.mpr ⟨T, hTX, hT, hxT⟩
    rw [hXi] at this
    exact this
  exact (gammaDimLT_iUnion interpret lang semi hYdef hYs).mono hcover

end Gamma

end IntegrationTCVF.Section3
