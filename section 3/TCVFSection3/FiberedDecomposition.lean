module

public import TCVFSection3.CanonicalDefinability
public import TCVFSection3.Remark324Forcing
public import TCVFSection3.ProductHoms
public import TCVFSection3.ResidueRays
public import TCVFSection3.Unfoldings

/-!
# Definable maps between sets in `RV`

Graphs of maps `RV^I → RV^J`, on all of `RV^I` (`mapGraph`) or on a set (`restrictedGraph`):
preimages of definable sets under maps with definable graphs are definable, and so are graphs of
composites. `signFlip ε` multiplies the coordinates in `ε` by `rv(-1)`; it is an involution with
definable graph when `rv(-1)` is in the base.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 FirstOrder Set

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]

/-- The graph of a map `RV^I → RV^J`. -/
@[expose]
def mapGraph {I J : Type} (f : (I → RV0 O) → J → RV0 O) : Set (I ⊕ J → RV0 O) :=
  {w | w ∘ Sum.inr = f (w ∘ Sum.inl)}

/-- The graph of a map `RV^I → RV^J` on a set `V`. -/
@[expose]
def restrictedGraph {I J : Type} (V : Set (I → RV0 O)) (f : (I → RV0 O) → J → RV0 O) :
    Set (I ⊕ J → RV0 O) :=
  {w | w ∘ Sum.inl ∈ V ∧ w ∘ Sum.inr = f (w ∘ Sum.inl)}

/-- Multiplying the coordinates in `ε` by `rv(-1)`. -/
@[expose]
def signFlip {I : Type} (ε : I → Bool) (t : I → RV0 O) : I → RV0 O :=
  fun i => if ε i then rv O (-1) * t i else t i

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem signFlip_signFlip {I : Type} (ε : I → Bool) (t : I → RV0 O) :
    signFlip ε (signFlip ε t) = t := by
  funext i
  unfold signFlip
  by_cases h : ε i
  · simp only [h, ite_true]
    exact rv_neg_one_mul_mul (t i)
  · simp only [h]
    rfl

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem signFlip_injective {I : Type} (ε : I → Bool) :
    Function.Injective (signFlip (O := O) ε) :=
  Function.LeftInverse.injective (signFlip_signFlip ε)

omit hO in
theorem signFlip_ne_zero {I : Type} (ε : I → Bool) {t : I → RV0 O} (ht : ∀ i, t i ≠ 0) (i : I) :
    signFlip ε t i ≠ 0 := by
  unfold signFlip
  split_ifs
  · exact mul_ne_zero rv_neg_one_ne_zero (ht i)
  · exact ht i

open Classical in
/-- The flip that makes a tuple of nonzero elements positive. -/
@[expose]
def negativePattern {I : Type} (t : I → RV0 O) : I → Bool :=
  fun i => decide (¬ IsPositiveRV O (t i))

omit [IsStrictOrderedRing K] hO in
theorem negativePattern_eq_true {I : Type} {t : I → RV0 O} {i : I} :
    negativePattern t i = true ↔ ¬ IsPositiveRV O (t i) := by
  classical
  unfold negativePattern
  exact decide_eq_true_iff

theorem signFlip_negativePattern_pos {I : Type} {t : I → RV0 O} (ht : ∀ i, t i ≠ 0) (i : I) :
    IsPositiveRV O (signFlip (negativePattern t) t i) := by
  unfold signFlip
  by_cases h : IsPositiveRV O (t i)
  · have e : negativePattern t i = false := by
      rw [← Bool.not_eq_true, negativePattern_eq_true, not_not]
      exact h
    simp only [e, Bool.false_eq_true, ↓reduceIte]
    exact h
  · have e : negativePattern t i = true := negativePattern_eq_true.mpr h
    simp only [e, ↓reduceIte]
    exact rv_neg_one_mul_pos (ht i) h

/-- A flip of a positive tuple determines the pattern. -/
theorem negativePattern_signFlip {I : Type} (ε : I → Bool) {t : I → RV0 O}
    (ht : ∀ i, IsPositiveRV O (t i)) : negativePattern (signFlip ε t) = ε := by
  funext i
  by_cases h : ε i = true
  · rw [h, negativePattern_eq_true]
    unfold signFlip
    simp only [h, ↓reduceIte]
    exact not_pos_rv_neg_one_mul (ht i)
  · rw [Bool.not_eq_true] at h
    rw [h, ← Bool.not_eq_true, negativePattern_eq_true, not_not]
    unfold signFlip
    simp only [h, Bool.false_eq_true, ↓reduceIte]
    exact ht i

section Canonical

variable {L : Language} [L.Structure K] [L.Structure (Residue O)] {E : Type*}
  {P : E → RV0 O → RV0 O} {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

/-- Preimages of definable sets under maps with definable graphs are definable. -/
theorem isRVSet_preimage {I J : Type} [Finite J] {f : (I → RV0 O) → J → RV0 O}
    (hf : isRVSet M₀ S (mapGraph f)) {X : Set (J → RV0 O)} (hX : isRVSet M₀ S X) :
    isRVSet M₀ S (f ⁻¹' X) := by
  have h := isRVSet_project (M := M₀) (S := S)
    (isRVSet_inter hf (isRVSet_precomp (M := M₀) (S := S) Sum.inr hX))
  convert h using 1
  ext x
  constructor
  · intro hx
    exact ⟨f x, rfl, hx⟩
  · rintro ⟨y, hy, hyX⟩
    change y = f x at hy
    change y ∈ X at hyX
    show f x ∈ X
    rw [← hy]
    exact hyX

/-- The graph of a composite of a map with definable graph on a set and a map with definable
graph is definable. -/
theorem isRVSet_restrictedGraph_comp {I J M : Type} [Finite J] [Finite M]
    {V : Set (I → RV0 O)} {f : (I → RV0 O) → J → RV0 O} {g : (J → RV0 O) → M → RV0 O}
    (hf : isRVSet M₀ S (restrictedGraph V f)) (hg : isRVSet M₀ S (mapGraph g)) :
    isRVSet M₀ S (restrictedGraph V (g ∘ f)) := by
  have hD : isRVSet M₀ S
      ({u : (I ⊕ M) ⊕ J → RV0 O | u ∘ Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr ∈ restrictedGraph V f} ∩
        {u : (I ⊕ M) ⊕ J → RV0 O | u ∘ Sum.elim Sum.inr (Sum.inl ∘ Sum.inr) ∈ mapGraph g}) :=
    isRVSet_inter (isRVSet_precomp (M := M₀) (S := S) _ hf)
      (isRVSet_precomp (M := M₀) (S := S) _ hg)
  have h := isRVSet_project (M := M₀) (S := S) hD
  convert h using 1
  ext w
  constructor
  · rintro ⟨hV, hw⟩
    refine ⟨f (w ∘ Sum.inl), ⟨hV, rfl⟩, ?_⟩
    exact hw
  · rintro ⟨y, ⟨hV, hy⟩, hg'⟩
    change y = f (w ∘ Sum.inl) at hy
    change w ∘ Sum.inr = g y at hg'
    exact ⟨hV, by rw [hg', hy]; rfl⟩

/-- The graph of `signFlip ε` is definable when `rv(-1)` is in the base. -/
theorem isRVSet_mapGraph_signFlip (neg : rv O (-1) ∈ S.carrier .rv) {I : Type} [Finite I]
    (ε : I → Bool) : isRVSet M₀ S (mapGraph (signFlip (O := O) ε)) := by
  let D : I → Set ((I ⊕ I) ⊕ Fin 1 → RV0 O) := fun i =>
    if ε i then {u | u (.inl (.inr i)) = u (.inr 0) * u (.inl (.inl i))}
    else {u | u (.inl (.inr i)) = u (.inl (.inl i))}
  have hD : isRVSet M₀ S ({u : (I ⊕ I) ⊕ Fin 1 → RV0 O | u (.inr 0) = rv O (-1)} ∩ ⋂ i, D i) := by
    refine isRVSet_inter (isRVSet_eq_param (S := S) _ _ neg) (isRVSet_iInter fun i => ?_)
    by_cases h : ε i
    · simp only [D, h, ite_true]
      exact isRVSet_mul (S := S) _ _ _
    · simp only [D, h, Bool.false_eq_true, ite_false]
      exact isRVSet_eq (S := S) _ _
  have h := isRVSet_project (M := M₀) (S := S) hD
  convert h using 1
  ext w
  constructor
  · intro hw
    refine ⟨fun _ => rv O (-1), rfl, mem_iInter.mpr fun i => ?_⟩
    have hwi := congrFun hw i
    change w (.inr i) = signFlip ε (w ∘ Sum.inl) i at hwi
    unfold signFlip at hwi
    by_cases h : ε i
    · simp only [D, h, ite_true] at hwi ⊢
      exact hwi
    · simp only [D, h, Bool.false_eq_true, ite_false] at hwi ⊢
      exact hwi
  · rintro ⟨y, hy, hD'⟩
    change y 0 = rv O (-1) at hy
    funext i
    have hi := mem_iInter.mp hD' i
    change w (.inr i) = signFlip ε (w ∘ Sum.inl) i
    unfold signFlip
    by_cases h : ε i
    · simp only [D, h, ite_true] at hi ⊢
      change w (.inr i) = y 0 * w (.inl i) at hi
      rw [hi, hy]
      rfl
    · simp only [D, h, Bool.false_eq_true, ite_false] at hi ⊢
      exact hi

end Canonical

end IntegrationTCVF.Section3

/-!
# The statement of Lemma 3.17

For a set `A ⊆ RV^k × Γ^l` with projection `U ⊆ RV^k`, Lemma 3.17 gives finitely many definable
injections `ρ_i : V_i → U` whose images partition `U`, such that each set
`⋃_{t ∈ V_i} t × A^♯_{ρ_i(t)}` is a product `U_i × I_i^♯` of a set `U_i` in `(K^+)^{k_i}` and the
pullback of a set `I_i` in `Γ^{l_i}`, with `k_i + l_i = k + l` and `k_i ≤ k`. A piece of such a
decomposition is a `FiberedPiece`: its first `k_i` coordinates in `RV^k` are the residue
coordinates of `U_i`, and the other `k - k_i` coordinates followed by the `l` coordinates of the
fibers are the coordinates of `I_i^♯`.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 FirstOrder Set

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]

/-- The positive part `K^+` of the residue field, in `RV`. -/
@[expose]
def positiveResidues : Set (RV0 O) := {x | ∃ r : Residue O, 0 < r ∧ residueRV O r = x}

/-- The pullback `I^♯ ⊆ RV^m` of a set `I ⊆ Γ^m`. -/
@[expose]
def valuePullback {m : ℕ} (I : Set (Fin m → SignedValueGroup O)) : Set (Fin m → RV0 O) :=
  {x | (∀ j, x j ≠ 0) ∧ signedLabel O hO.out ∘ x ∈ I}

/-- The set `⋃_{t ∈ V} t × A^♯_{ρ(t)}` for `A ⊆ RV^k × Γ^l`, `V ⊆ RV^k` and a map `ρ`. -/
@[expose]
def fiberedPullback {k l : ℕ} (A : Set ((Fin k → RV0 O) × (Fin l → SignedValueGroup O)))
    (V : Set (Fin k → RV0 O)) (ρ : (Fin k → RV0 O) → Fin k → RV0 O) :
    Set ((Fin k → RV0 O) × (Fin l → RV0 O)) :=
  {p | p.1 ∈ V ∧ (∀ j, p.2 j ≠ 0) ∧ (ρ p.1, signedLabel O hO.out ∘ p.2) ∈ A}

section Canonical

variable {L : Language} [L.Structure K] [L.Structure (Residue O)] {E : Type*}
  {P : E → RV0 O → RV0 O} (S : SortedSubstructure (canonicalStructure (L := L) O hO.out P))

local notation "M₀" => canonicalStructure (L := L) O hO.out P

/-- A piece of the decomposition of Lemma 3.17 for `A ⊆ RV^k × Γ^l`: a definable injection
`ρ : V → RV^k` such that `⋃_{t ∈ V} t × A^♯_{ρ(t)} = U' × I^♯`, with `U' ⊆ (K^+)^{k'}` in the first
`k'` coordinates of `RV^k` and `I ⊆ Γ^{(k - k') + l}` in the others. -/
structure FiberedPiece {k l : ℕ} (A : Set ((Fin k → RV0 O) × (Fin l → SignedValueGroup O))) where
  /-- The domain `V`. -/
  domain : Set (Fin k → RV0 O)
  domain_definable : isRVSet M₀ S domain
  /-- The injection `ρ`. -/
  map : (Fin k → RV0 O) → Fin k → RV0 O
  map_definable : isRVSet M₀ S
    {w : Fin k ⊕ Fin k → RV0 O | w ∘ Sum.inl ∈ domain ∧ w ∘ Sum.inr = map (w ∘ Sum.inl)}
  injOn : Set.InjOn map domain
  /-- The number `k'` of residue coordinates. -/
  residueDim : ℕ
  /-- The number `k - k'` of value coordinates of `RV^k`. -/
  valueDim : ℕ
  dim_eq : residueDim + valueDim = k
  /-- The residue factor `U' ⊆ (K^+)^{k'}`. -/
  residueSet : Set (Fin residueDim → RV0 O)
  residueSet_definable : isRVSet M₀ S residueSet
  residueSet_pos : ∀ u ∈ residueSet, ∀ j, u j ∈ positiveResidues
  /-- The value factor `I ⊆ Γ^{(k - k') + l}`. -/
  valueSet : Set (Fin (valueDim + l) → SignedValueGroup O)
  valueSet_definable : isRVSet M₀ S (valuePullback valueSet)
  /-- `⋃_{t ∈ V} t × A^♯_{ρ(t)} = U' × I^♯`. -/
  product : ∀ (u : Fin residueDim → RV0 O) (z : Fin valueDim → RV0 O) (y : Fin l → RV0 O),
    (combine u z ∘ Fin.cast dim_eq.symm, y) ∈ fiberedPullback A domain map ↔
      u ∈ residueSet ∧ combine z y ∈ valuePullback valueSet

/-- The conclusion of Lemma 3.17 for `A ⊆ RV^k × Γ^l`: finitely many pieces whose images
`ρ_i(V_i)` partition the projection of `A` to `RV^k`. -/
@[expose]
def HasFiberedDecomposition {k l : ℕ}
    (A : Set ((Fin k → RV0 O) × (Fin l → SignedValueGroup O))) : Prop :=
  ∃ (n : ℕ) (p : Fin n → FiberedPiece S A),
    Pairwise (fun i j => Disjoint ((p i).map '' (p i).domain) ((p j).map '' (p j).domain)) ∧
      (⋃ i, (p i).map '' (p i).domain) = {t | ∃ γ, (t, γ) ∈ A}

variable [Field E] in
/-- On `V` the map `ρ` is the monomial map `t ↦ (c_i Π_j P(M_ij)(t_j))_i`, with nonzero constants
`c_i` over the base and an invertible matrix `M` of exponents, and the points of `V` are positive.
This is the form of the injections of Lemma 3.17 built from the first paper's charts. -/
@[expose]
def MonomialOn {k : ℕ} (V : Set (Fin k → RV0 O)) (ρ : (Fin k → RV0 O) → Fin k → RV0 O) : Prop :=
  (∀ t ∈ V, ∀ i, IsPositiveRV O (t i)) ∧
    ∃ (M : Matrix (Fin k) (Fin k) E) (c : Fin k → RV0 O), M.det ≠ 0 ∧
      (∀ i, c i ∈ S.carrier .rv) ∧ (∀ i, c i ≠ 0) ∧
        ∀ t ∈ V, ρ t = fun i => c i * ∏ j, P (M i j) (t j)

/-- The conclusion of Lemma 3.17 with a property `Q` of the domains and injections of the
pieces. -/
@[expose]
def HasFiberedDecompositionWith {k l : ℕ}
    (A : Set ((Fin k → RV0 O) × (Fin l → SignedValueGroup O)))
    (Q : Set (Fin k → RV0 O) → ((Fin k → RV0 O) → Fin k → RV0 O) → Prop) : Prop :=
  ∃ (n : ℕ) (p : Fin n → FiberedPiece S A), (∀ i, Q (p i).domain (p i).map) ∧
    Pairwise (fun i j => Disjoint ((p i).map '' (p i).domain) ((p j).map '' (p j).domain)) ∧
      (⋃ i, (p i).map '' (p i).domain) = {t | ∃ γ, (t, γ) ∈ A}

theorem HasFiberedDecompositionWith.hasFiberedDecomposition {k l : ℕ}
    {A : Set ((Fin k → RV0 O) × (Fin l → SignedValueGroup O))}
    {Q : Set (Fin k → RV0 O) → ((Fin k → RV0 O) → Fin k → RV0 O) → Prop}
    (h : HasFiberedDecompositionWith S A Q) : HasFiberedDecomposition S A := by
  obtain ⟨n, p, -, hdisj, hcover⟩ := h
  exact ⟨n, p, hdisj, hcover⟩

variable [Field E] in
/-- Changing the signs of the values of a monomial map gives a monomial map. -/
theorem MonomialOn.signFlip (neg : rv O (-1) ∈ S.carrier .rv) {k : ℕ} {V : Set (Fin k → RV0 O)}
    {ρ : (Fin k → RV0 O) → Fin k → RV0 O} (h : MonomialOn S V ρ) (ε : Fin k → Bool) :
    MonomialOn S V (signFlip ε ∘ ρ) := by
  obtain ⟨hpos, M, c, hdet, hc, hc0, hρ⟩ := h
  refine ⟨hpos, M, fun i => if ε i then rv O (-1) * c i else c i, hdet, fun i => ?_,
    fun i => ?_, fun t ht => ?_⟩
  · by_cases h : ε i
    · simp only [h, ↓reduceIte]
      exact mul_mem_base neg (hc i)
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      exact hc i
  · by_cases h : ε i
    · simp only [h, ↓reduceIte]
      exact mul_ne_zero rv_neg_one_ne_zero (hc0 i)
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      exact hc0 i
  · funext i
    change IntegrationTCVF.Section3.signFlip ε (ρ t) i = _
    rw [hρ t ht]
    unfold IntegrationTCVF.Section3.signFlip
    by_cases h : ε i
    · simp only [h, ↓reduceIte]
      exact (mul_assoc (G := RV0 O) _ _ _).symm
    · simp only [h, Bool.false_eq_true, ↓reduceIte]

variable {S}

/-- Moving the signs of the first factor: the set of `(t', γ)` with `t'` positive and
`(ε t', γ) ∈ A`. -/
@[expose]
def signedPart {k l : ℕ} (A : Set ((Fin k → RV0 O) × (Fin l → SignedValueGroup O)))
    (ε : Fin k → Bool) : Set ((Fin k → RV0 O) × (Fin l → SignedValueGroup O)) :=
  {p | (∀ i, IsPositiveRV O (p.1 i)) ∧ (signFlip ε p.1, p.2) ∈ A}

theorem mixedValuePullback_signedPart {k l : ℕ}
    (A : Set ((Fin k → RV0 O) × (Fin l → SignedValueGroup O))) (ε : Fin k → Bool) :
    mixedValuePullback O hO.out (signedPart A ε) =
      {w | ∀ i, IsPositiveRV O (w (.inl i))} ∩
        signFlip (Sum.elim ε fun _ => false) ⁻¹' mixedValuePullback O hO.out A := by
  ext w
  have hl : signFlip (O := O) (Sum.elim ε fun _ => false) w ∘ Sum.inl = signFlip ε (w ∘ Sum.inl) :=
    rfl
  have hr : signFlip (O := O) (Sum.elim ε fun _ => false) w ∘ Sum.inr = w ∘ Sum.inr := by
    funext j
    simp [signFlip]
  rw [mem_mixedValuePullback_iff]
  change _ ↔ (∀ i, IsPositiveRV O (w (.inl i))) ∧
    signFlip (Sum.elim ε fun _ => false) w ∈ mixedValuePullback O hO.out A
  rw [mem_mixedValuePullback_iff, hl, hr]
  constructor
  · rintro ⟨hnz, hpos, hA⟩
    exact ⟨hpos, fun j => by simpa [signFlip] using hnz j, hA⟩
  · rintro ⟨hpos, hnz, hA⟩
    exact ⟨fun j => by simpa [signFlip] using hnz j, hpos, hA⟩

/-- **Reduction of Lemma 3.17 to positive coordinates.** If every set whose first factor is
positive has a decomposition, then so does every set whose first factor has nonzero
coordinates: on the part with the signs `ε`, compose the injections with the change of signs. -/
theorem hasFiberedDecompositionWith_of_pos (neg : rv O (-1) ∈ S.carrier .rv) {k l : ℕ}
    (Q : Set (Fin k → RV0 O) → ((Fin k → RV0 O) → Fin k → RV0 O) → Prop)
    (hQ : ∀ V ρ (ε : Fin k → Bool), Q V ρ → Q V (signFlip ε ∘ ρ))
    (hpos : ∀ A' : Set ((Fin k → RV0 O) × (Fin l → SignedValueGroup O)),
      isRVSet M₀ S (mixedValuePullback O hO.out A') →
        (∀ p ∈ A', ∀ i, IsPositiveRV O (p.1 i)) → HasFiberedDecompositionWith S A' Q)
    (A : Set ((Fin k → RV0 O) × (Fin l → SignedValueGroup O)))
    (hA : isRVSet M₀ S (mixedValuePullback O hO.out A)) (hnz : ∀ p ∈ A, ∀ i, p.1 i ≠ 0) :
    HasFiberedDecompositionWith S A Q := by
  classical
  have hdef (ε : Fin k → Bool) :
      isRVSet M₀ S (mixedValuePullback O hO.out (signedPart A ε)) := by
    rw [mixedValuePullback_signedPart]
    have hp : isRVSet M₀ S {w : Fin k ⊕ Fin l → RV0 O | ∀ i, IsPositiveRV O (w (.inl i))} := by
      have h := isRVSet_iInter (S := S) fun i : Fin k =>
        isRVSet_pos (S := S) (I := Fin k ⊕ Fin l) (Sum.inl i)
      convert h using 1
      ext w
      simp
    exact isRVSet_inter hp (isRVSet_preimage (isRVSet_mapGraph_signFlip neg _) hA)
  choose n p hQp hdisj hcover using fun ε => hpos (signedPart A ε) (hdef ε) (fun q hq => hq.1)
  -- the images of the pieces of the signed parts are positive
  have himpos (ε : Fin k → Bool) (i : Fin (n ε)) {t : Fin k → RV0 O}
      (ht : t ∈ (p ε i).domain) : (∀ j, IsPositiveRV O ((p ε i).map t j)) ∧
        ∃ γ, ((p ε i).map t, γ) ∈ signedPart A ε := by
    have hmem : (p ε i).map t ∈ ⋃ j, (p ε j).map '' (p ε j).domain :=
      mem_iUnion.mpr ⟨i, t, ht, rfl⟩
    rw [hcover ε] at hmem
    obtain ⟨γ, hγ⟩ := hmem
    exact ⟨hγ.1, γ, hγ⟩
  let q (x : Σ ε : Fin k → Bool, Fin (n ε)) : FiberedPiece S A :=
    { domain := (p x.1 x.2).domain
      domain_definable := (p x.1 x.2).domain_definable
      map := signFlip x.1 ∘ (p x.1 x.2).map
      map_definable := isRVSet_restrictedGraph_comp (p x.1 x.2).map_definable
        (isRVSet_mapGraph_signFlip neg x.1)
      injOn := (signFlip_injective x.1).comp_injOn (p x.1 x.2).injOn
      residueDim := (p x.1 x.2).residueDim
      valueDim := (p x.1 x.2).valueDim
      dim_eq := (p x.1 x.2).dim_eq
      residueSet := (p x.1 x.2).residueSet
      residueSet_definable := (p x.1 x.2).residueSet_definable
      residueSet_pos := (p x.1 x.2).residueSet_pos
      valueSet := (p x.1 x.2).valueSet
      valueSet_definable := (p x.1 x.2).valueSet_definable
      product := fun u z y => by
        rw [← (p x.1 x.2).product u z y]
        constructor
        · rintro ⟨ht, hy, hA'⟩
          exact ⟨ht, hy, (himpos x.1 x.2 ht).1, hA'⟩
        · rintro ⟨ht, hy, -, hA'⟩
          exact ⟨ht, hy, hA'⟩ }
  have himage (x : Σ ε : Fin k → Bool, Fin (n ε)) :
      (q x).map '' (q x).domain = signFlip x.1 '' ((p x.1 x.2).map '' (p x.1 x.2).domain) := by
    rw [Set.image_image]
    rfl
  let e := Fintype.equivFin (Σ ε : Fin k → Bool, Fin (n ε))
  refine ⟨Fintype.card (Σ ε : Fin k → Bool, Fin (n ε)), fun i => q (e.symm i),
    fun i => hQ _ _ _ (hQp (e.symm i).1 (e.symm i).2), ?_, ?_⟩
  · intro i j hij
    have hne : e.symm i ≠ e.symm j := fun h => hij (e.symm.injective h)
    change Disjoint ((q (e.symm i)).map '' (q (e.symm i)).domain)
      ((q (e.symm j)).map '' (q (e.symm j)).domain)
    generalize e.symm i = x at hne
    generalize e.symm j = y at hne
    rw [himage, himage]
    obtain ⟨ε, a⟩ := x
    obtain ⟨ε', b⟩ := y
    by_cases hε : ε = ε'
    · subst hε
      have hab : a ≠ b := fun h => hne (by rw [h])
      exact (Set.disjoint_image_iff (signFlip_injective ε)).mpr (hdisj ε hab)
    · refine Set.disjoint_left.mpr ?_
      rintro _ ⟨t, ⟨t', ht', rfl⟩, rfl⟩ ⟨s, ⟨s', hs', rfl⟩, hts⟩
      have h1 := negativePattern_signFlip ε (himpos ε a ht').1
      have h2 := negativePattern_signFlip ε' (himpos ε' b hs').1
      rw [hts] at h2
      exact hε (h1.symm.trans h2)
  · ext t
    rw [mem_iUnion]
    constructor
    · rintro ⟨i, s, hs, rfl⟩
      obtain ⟨-, γ, -, hγ⟩ := himpos (e.symm i).1 (e.symm i).2 hs
      exact ⟨γ, hγ⟩
    · rintro ⟨γ, hγ⟩
      let ε := negativePattern t
      have hpos' : ∀ j, IsPositiveRV O (signFlip ε t j) :=
        signFlip_negativePattern_pos (hnz _ hγ)
      have hmem : signFlip ε t ∈ {t | ∃ γ, (t, γ) ∈ signedPart A ε} :=
        ⟨γ, hpos', by rw [signFlip_signFlip]; exact hγ⟩
      rw [← hcover ε, mem_iUnion] at hmem
      obtain ⟨a, s, hs, hsa⟩ := hmem
      refine ⟨e ⟨ε, a⟩, s, ?_, ?_⟩
      · change s ∈ (q (e.symm (e ⟨ε, a⟩))).domain
        rw [Equiv.symm_apply_apply]
        exact hs
      · change (q (e.symm (e ⟨ε, a⟩))).map s = t
        rw [Equiv.symm_apply_apply]
        change signFlip ε ((p ε a).map s) = t
        rw [hsa, signFlip_signFlip]

/-- **Reduction of Lemma 3.17 to positive coordinates.** -/
theorem hasFiberedDecomposition_of_pos (neg : rv O (-1) ∈ S.carrier .rv) {k l : ℕ}
    (hpos : ∀ A' : Set ((Fin k → RV0 O) × (Fin l → SignedValueGroup O)),
      isRVSet M₀ S (mixedValuePullback O hO.out A') →
        (∀ p ∈ A', ∀ i, IsPositiveRV O (p.1 i)) → HasFiberedDecomposition S A')
    (A : Set ((Fin k → RV0 O) × (Fin l → SignedValueGroup O)))
    (hA : isRVSet M₀ S (mixedValuePullback O hO.out A)) (hnz : ∀ p ∈ A, ∀ i, p.1 i ≠ 0) :
    HasFiberedDecomposition S A :=
  (hasFiberedDecompositionWith_of_pos neg (fun _ _ => True) (fun _ _ _ _ => trivial)
    (fun A' hA' hpos' => by
      obtain ⟨n, p, hd, hc⟩ := hpos A' hA' hpos'
      exact ⟨n, p, fun _ => trivial, hd, hc⟩) A hA hnz).hasFiberedDecomposition

end Canonical

end IntegrationTCVF.Section3
