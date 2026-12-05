module

public import TCVFSection4.GammaJacobian
public import TCVFSection4.BijectionLift
import all TCVFSection4.BijectionLift
import all TCVFSection4.LiftMorphisms
import all Section5.LiftDimensionInduction
public import TCVFSection4.LabelReduction
import all TCVFSection4.LabelReduction

/-!
# Lemma 4.24 · Lifting isomorphisms of `μRV[k]`, and Corollary 4.28

* `MuRVObject.lpcls_lift_eq_ofSet`: isomorphic objects of `μRV[k]` with the identity labels have
  lifts with the same class in `K₊ μVF[k]` (the construction in the paper's proof of Lemma 4.24,
  without its relatively unary and proper parts, by induction on the `RV`-dimension).
* `MuRVObject.lpcls_lift_eq`: the same for all objects (`LabelReduction`).
* `corollary_4_28`: the lifting map induces a surjective homomorphism `K₊ μRV[k] → K₊ μVF[k]`.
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

/-- An existentially quantified assignment on a sum splits into its two assignments. -/
private theorem exists_sum_assignment {α β γ : Type*} {P : (α ⊕ β → γ) → Prop} :
    (∃ z, P z) ↔ ∃ x y, P (Sum.elim x y) :=
  (Equiv.sumArrowEquivProdArrow α β γ).symm.surjective.exists.trans
    ⟨fun ⟨⟨x, y⟩, h⟩ => ⟨x, y, h⟩, fun ⟨x, y, h⟩ => ⟨(x, y), h⟩⟩

/-- A graph on a subtype is definable exactly when its tuple presentation is definable. -/
theorem definable_tuple_graph {S : SortedSubstructure M₀} {d m : ℕ}
    {A : Set (Fin d → RV0 O)} (f : A → Fin m → RV0 O)
    (g : (Fin d → RV0 O) → Fin m → RV0 O) (hg : ∀ x : A, g x.val = f x) :
    SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) f) ↔
      isRVSet M₀ S {w : Fin d ⊕ Fin m → RV0 O |
        w ∘ Sum.inl ∈ A ∧ w ∘ Sum.inr = g (w ∘ Sum.inl)} :=
  Section4.definable_totalized_rvGraph f g hg

/-- Restrict a definable predicate that is already supported on a tuple domain. -/
private theorem restrict_graph {S : SortedSubstructure M₀} {I J : Type}
    {A C : Set (I → RV0 O)} {R : (I ⊕ J → RV0 O) → Prop}
    (h : isRVSet M₀ S {w | w ∘ Sum.inl ∈ A ∧ R w})
    (hC : isRVSet M₀ S C) (hCA : C ⊆ A) :
    isRVSet M₀ S {w | w ∘ Sum.inl ∈ C ∧ R w} := by
  convert isRVSet_inter h (isRVSet_precomp Sum.inl hC) using 1
  ext w
  exact ⟨fun ⟨hc, hR⟩ => ⟨⟨hCA hc, hR⟩, hc⟩, fun ⟨⟨_, hR⟩, hc⟩ => ⟨hc, hR⟩⟩

/-- Intersecting the domain with a definable subset restricts a definable tuple graph. -/
theorem restrict_tuple_graph {S : SortedSubstructure M₀} {d m : ℕ}
    {A C : Set (Fin d → RV0 O)} {f : (Fin d → RV0 O) → Fin m → RV0 O}
    (hf : isRVSet M₀ S {w : Fin d ⊕ Fin m → RV0 O |
      w ∘ Sum.inl ∈ A ∧ w ∘ Sum.inr = f (w ∘ Sum.inl)})
    (hC : isRVSet M₀ S C) (hCA : C ⊆ A) :
    isRVSet M₀ S {w : Fin d ⊕ Fin m → RV0 O |
      w ∘ Sum.inl ∈ C ∧ w ∘ Sum.inr = f (w ∘ Sum.inl)} :=
  restrict_graph hf hC hCA

/-- The graph of a volume form remains definable on a definable subset. -/
theorem restrict_volume_graph {S : SortedSubstructure M₀} {k : ℕ}
    {A C : Set (Fin k → RV0 O)} {ω : (Fin k → RV0 O) → RV0 O}
    (hω : isRVSet M₀ S {w : Fin k ⊕ Fin 1 → RV0 O |
      w ∘ Sum.inl ∈ A ∧ w (.inr 0) = ω (w ∘ Sum.inl)})
    (hC : isRVSet M₀ S C) (hCA : C ⊆ A) :
    isRVSet M₀ S {w : Fin k ⊕ Fin 1 → RV0 O |
      w ∘ Sum.inl ∈ C ∧ w (.inr 0) = ω (w ∘ Sum.inl)} :=
  restrict_graph hω hC hCA

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- A definable bijection stays a bijection on lifts when restricted to a subset and its image. -/
theorem bijOn_lift_image {k : ℕ} {U V C : Set (Fin k → RV0 O)}
    {Φ : (Fin k → RV0 O) → Fin k → RV0 O} {g : (Fin k → K) → Fin k → K}
    (hΦ : BijOn Φ U V) (hg : BijOn g {a | rv O ∘ a ∈ U} {b | rv O ∘ b ∈ V})
    (hrv : ∀ a, rv O ∘ a ∈ U → rv O ∘ g a = Φ (rv O ∘ a)) (hC : C ⊆ U) :
    BijOn g {a | rv O ∘ a ∈ C} {b | rv O ∘ b ∈ Φ '' C} := by
  refine ⟨fun a ha => ⟨rv O ∘ a, ha, (hrv a (hC ha)).symm⟩,
    hg.injOn.mono (fun _ h => hC h), ?_⟩
  rintro b ⟨u, hu, he⟩
  obtain ⟨a, ha, rfl⟩ := hg.surjOn (show rv O ∘ b ∈ V from he ▸ hΦ.mapsTo (hC hu))
  have e := hΦ.injOn (hC hu) ha (he.trans (hrv a ha))
  exact ⟨a, show rv O ∘ a ∈ C from e ▸ hu, rfl⟩

/-- The image of a cut by a bijection is a cut of its target. -/
theorem image_cut {α β : Type*} {A C D : Set α} {B : Set β} {f : α → β}
    (hf : BijOn f A B) (hC : C ⊆ A) (hD : D ⊆ A) (hd : Disjoint C D)
    (hc : C ∪ D = A) :
    Disjoint (f '' C) (f '' D) ∧ f '' C ∪ f '' D = B :=
  ⟨hd.image hf.injOn hC hD, by rw [← Set.image_union, hc, hf.image_eq]⟩

/-- A map given by a base map and independent affine maps in the complementary coordinates. -/
def affineLift {d m k : ℕ} (e f : Fin d ⊕ Fin m ≃ Fin k)
    (g : (Fin d → K) → Fin d → K) (c b : (Fin d → K) → Fin m → K)
    (a : Fin k → K) : Fin k → K :=
  (Sum.elim (g (a ∘ e ∘ Sum.inl))
    (fun j => b (a ∘ e ∘ Sum.inl) j + c (a ∘ e ∘ Sum.inl) j * a (e (.inr j)))) ∘ f.symm

/-- A Jacobian of the affine lift is the base Jacobian times the slopes and permutation sign. -/
theorem hasVFJacobianAt_affineLift {d m k : ℕ} (e f : Fin d ⊕ Fin m ≃ Fin k)
    (g : (Fin d → K) → Fin d → K) (c b : (Fin d → K) → Fin m → K)
    (a : Fin k → K) {J : K} (hJ : HasVFJacobianAt (affineLift e f g c b) a J) :
    ∃ j, HasVFJacobianAt g (a ∘ e ∘ Sum.inl) j ∧
      J = ((Equiv.Perm.sign (f.symm.trans e) : ℤ) : K) *
        (j * ∏ i, c (a ∘ e ∘ Sum.inl) i) := by
  classical
  obtain ⟨D, hD, rfl⟩ := hJ
  let p : Fin d → Fin k := e ∘ Sum.inl
  let q : Fin m → Fin k := e ∘ Sum.inr
  let A := D.submatrix (f ∘ Sum.inl) p
  let B := D.submatrix (f ∘ Sum.inr) p
  let C := Matrix.diagonal (c (a ∘ p))
  have hp : Function.Injective p := e.injective.comp Sum.inl_injective
  have hq : Function.Injective q := e.injective.comp Sum.inr_injective
  have heq (j : Fin m) (x : K) : Function.update a (q j) x ∘ p = a ∘ p :=
    Function.update_comp_eq_of_notMem_range a x fun ⟨i, hi⟩ =>
      Sum.inl_ne_inr (e.injective hi)
  have hl (v : Fin k → K) (i : Fin d) : affineLift e f g c b v (f (.inl i)) =
      g (v ∘ p) i := by simp [affineLift, p]
  have hr (v : Fin k → K) (i : Fin m) : affineLift e f g c b v (f (.inr i)) =
      b (v ∘ p) i + c (v ∘ p) i * v (q i) := by simp [affineLift, p, q]
  refine ⟨A.det, ⟨A, fun i j => ?_, rfl⟩, ?_⟩
  · change HasOrderDerivativeAt (fun x => g (Function.update (a ∘ p) j x) i) (a (p j)) _
    simpa only [hl, Function.update_comp_eq_of_injective a hp, A, Matrix.submatrix_apply,
      Function.comp_apply] using hD (f (.inl i)) (p j)
  have htop (i : Fin d) (j : Fin m) : D (f (.inl i)) (q j) = 0 := by
    refine (hD (f (.inl i)) (q j)).unique ?_
    simpa only [hl, heq] using hasOrderDerivativeAt_const (g (a ∘ p) i) (a (q j))
  have hdiag (i j : Fin m) : D (f (.inr i)) (q j) = C i j := by
    refine (hD (f (.inr i)) (q j)).unique ?_
    simp only [hr, heq, C, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst j
      simp only [Function.update_self, ite_true]
      rw [IntegrationTCVF.Section2.hasOrderDerivativeAt_iff]
      intro ε hε
      refine ⟨1, one_pos, fun h hne _ => ?_⟩
      rw [show (b (a ∘ p) i + c (a ∘ p) i * (a (q i) + h) -
        (b (a ∘ p) i + c (a ∘ p) i * a (q i))) / h - c (a ∘ p) i = 0 by
          field_simp; ring, abs_zero]
      exact hε
    · simp only [hij, ite_false, Function.update_of_ne (hq.ne hij)]
      exact hasOrderDerivativeAt_const _ _
  have hb : D.submatrix f e = Matrix.fromBlocks A 0 B C := by
    ext (i | i) (j | j) <;> first | rfl | exact htop i j | exact hdiag i j
  let ρ : Equiv.Perm (Fin k) := f.symm.trans e
  have hD' : D = ((D.submatrix f e).submatrix e.symm e.symm).submatrix ρ id := by
    ext i j
    simp [ρ]
  conv_lhs => rw [hD']
  rw [Matrix.det_permute, Matrix.det_submatrix_equiv_self, hb,
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_diagonal]

/-- Equality between a field coordinate and a field term is a mixed predicate. -/
private theorem mixedPred_vfTerm_eq {S : SortedSubstructure M₀} {I R : Type}
    (i : I) (τ : SortedTerm L E (fun s => (S.carrier s : Type u) ⊕ VRVars I R s) .vf) :
    MixedPred (O := O) (J := L) (P := P) S (fun v t =>
      v i = τ.realize M₀ (fun s => Sum.elim Subtype.val (vrPoint v t s))) := by
  unfold MixedPred
  convert SortedDefinableOver.coordinate_eq_term (M := M₀) (A := S.carrier)
    (Var := VRVars I R) .vf i τ using 1
  exact Set.ext fun x => by
    change (x .vf i = τ.realize M₀ (fun s => Sum.elim Subtype.val (vrPoint (x .vf) (x .rv) s))) ↔ _
    rw [vrPoint_eta]
    rfl

/-- The field equation `y = b + c * x` is definable over the base. -/
theorem mixedPred_affine_eq {S : SortedSubstructure M₀} {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := K) F) {I R : Type} (y b c x : I) :
    MixedPred (O := O) (J := L) (P := P) S
      (fun (v : I → K) (_ : R → RV0 O) => v y = v b + v c * v x) := by
  let t (i : I) : SortedTerm L E (fun s => (S.carrier s : Type u) ⊕ VRVars I R s) .vf :=
    .var (.inr i)
  exact (mixedPred_vfTerm_eq y (vfAddTerm F (t b) (vfMulTerm F (t c) (t x)))).congr
    fun _ _ => by rw [realize_vfAddTerm O hO.out P hF, realize_vfMulTerm O hO.out P hF]; rfl

local notation "VFGraph" => fun S g =>
  MixedPred S (fun v (_ : Empty → RV0 O) => v ∘ Sum.inr = g (v ∘ Sum.inl))

/-- The graph of an affine lift of definable maps is definable. -/
private theorem mixedPred_affineLift {S : SortedSubstructure M₀} {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := K) F) {d m k : ℕ}
    (e f : Fin d ⊕ Fin m ≃ Fin k) {g : (Fin d → K) → Fin d → K}
    {c b : (Fin d → K) → Fin m → K}
    (hg : VFGraph S g) (hc : VFGraph S c) (hb : VFGraph S b) :
    VFGraph S (affineLift e f g c b) := by
  let I := (Fin k ⊕ Fin k) ⊕ (Fin m ⊕ Fin m)
  let p (i : Fin d) : I := .inl (.inl (e (.inl i)))
  let q (i : Fin d) : I := .inl (.inr (f (.inl i)))
  let l (j : Fin m) : I := .inl (.inl (e (.inr j)))
  let r (j : Fin m) : I := .inl (.inr (f (.inr j)))
  let xc (j : Fin m) : I := .inr (.inl j)
  let xb (j : Fin m) : I := .inr (.inr j)
  have ha := MixedPred.iInter (S := S) (R := Empty) fun j =>
    mixedPred_affine_eq (S := S) (R := Empty) hF (r j) (xb j) (xc j) (l j)
  refine ((((hg.comap (Sum.elim p q) id).and (hc.comap (Sum.elim p xc) id)).and
    (hb.comap (Sum.elim p xb) id)).and ha).exists_vf.congr fun v _ => ?_
  change (∃ z : Fin m ⊕ Fin m → K, _) ↔ _
  rw [exists_sum_assignment]
  let a := v ∘ Sum.inl ∘ e ∘ Sum.inl
  change (∃ x y, ((v ∘ Sum.inr ∘ f ∘ Sum.inl = g a ∧ x = c a) ∧ y = b a) ∧
    ∀ j, v (.inr (f (.inr j))) = y j + x j * v (.inl (e (.inr j)))) ↔ _
  simp only [and_assoc, exists_and_left, exists_eq_left]
  simp only [funext_iff]
  rw [f.surjective.forall]
  simp [Sum.forall, affineLift, a, Function.comp_def]

omit hO in
/-- Affine maps on the complementary leading-term balls lift a bijection on projected labels. -/
theorem affineLift_bijOn {d m k : ℕ} (e f : Fin d ⊕ Fin m ≃ Fin k)
    {U V : Set (Fin k → RV0 O)} {A B : Set (Fin d → RV0 O)}
    (hA : (fun u => u ∘ e ∘ Sum.inl) '' U = A)
    (hB : (fun v => v ∘ f ∘ Sum.inl) '' V = B)
    (hV : InjOn (fun v => v ∘ f ∘ Sum.inl) V)
    (hUnz : ∀ u ∈ U, ∀ i, u i ≠ 0) (hVnz : ∀ v ∈ V, ∀ i, v i ≠ 0)
    {Φ : (Fin k → RV0 O) → Fin k → RV0 O} (hΦ : MapsTo Φ U V)
    {g : (Fin d → K) → Fin d → K} (hg : BijOn g {a | rv O ∘ a ∈ A} {b | rv O ∘ b ∈ B})
    (hgl : ∀ (x : Fin d → K) u, u ∈ U → rv O ∘ x = u ∘ e ∘ Sum.inl →
      rv O ∘ g x = Φ u ∘ f ∘ Sum.inl)
    (r s c : (Fin d → K) → Fin m → K)
    (hr : ∀ (x : Fin d → K) u, u ∈ U → rv O ∘ x = u ∘ e ∘ Sum.inl →
      ∀ j, rv O (r x j) = u (e (.inr j)))
    (hs : ∀ (x : Fin d → K) u, u ∈ U → rv O ∘ x = u ∘ e ∘ Sum.inl →
      ∀ j, rv O (s x j) = Φ u (f (.inr j)))
    (hc : ∀ (x : Fin d → K), rv O ∘ x ∈ A →
      ∀ j, O.valuation (c x j) * O.valuation (r x j) = O.valuation (s x j)) :
    let G := affineLift e f g c (fun x j => s x j - c x j * r x j)
    BijOn G {a | rv O ∘ a ∈ U} {b | rv O ∘ b ∈ V} ∧
      ∀ a : Fin k → K, rv O ∘ a ∈ U → rv O ∘ G a = Φ (rv O ∘ a) := by
  let G := affineLift e f g c (fun x j => s x j - c x j * r x j)
  let p (a : Fin k → K) := a ∘ e ∘ Sum.inl
  let q (b : Fin k → K) := b ∘ f ∘ Sum.inl
  have hbase (a : Fin k → K) (ha : rv O ∘ a ∈ U) : rv O ∘ p a ∈ A :=
    hA ▸ mem_image_of_mem _ ha
  have hleft (a : Fin k → K) : q (G a) = g (p a) :=
    funext fun i => by simp [q, p, G, affineLift, Function.comp_def]
  have hright (a : Fin k → K) (j : Fin m) :
      G a (f (.inr j)) = s (p a) j + c (p a) j * (a (e (.inr j)) - r (p a) j) := by
    simp [G, affineLift, p]
    ring
  have ht (x : Fin d → K) {u : Fin k → RV0 O} (hu : u ∈ U)
      (hp : rv O ∘ x = u ∘ e ∘ Sum.inl) (j : Fin m) :
      s x j ≠ 0 ∧ c x j ≠ 0 := by
    have hs0 : s x j ≠ 0 := (map_ne_zero (rv O)).mp (hs x u hu hp j ▸ hVnz _ (hΦ hu) _)
    refine ⟨hs0, fun he => (map_ne_zero O.valuation).mpr hs0 ?_⟩
    simpa [he] using (hc x (hp.symm ▸ hA ▸ mem_image_of_mem _ hu) j).symm
  have hball (x : Fin d → K) (u : Fin k → RV0 O) (hu : u ∈ U)
      (hp : rv O ∘ x = u ∘ e ∘ Sum.inl) (j : Fin m) (a : K) :
      rv O (s x j + c x j * (a - r x j)) = Φ u (f (.inr j)) ↔
        rv O a = u (e (.inr j)) := by
    have hr0 : r x j ≠ 0 := (map_ne_zero (rv O)).mp (hr x u hu hp j ▸ hUnz u hu _)
    obtain ⟨hs0, hc0⟩ := ht x hu hp j
    rw [← hr x u hu hp j, ← hs x u hu hp j, rv_eq_rv_iff_valuation O hs0,
      rv_eq_rv_iff_valuation O hr0, add_sub_cancel_left, map_mul,
      ← hc x (hp.symm ▸ hA ▸ mem_image_of_mem _ hu) j,
      mul_lt_mul_iff_right₀ (pos_iff_ne_zero.mpr ((map_ne_zero O.valuation).mpr hc0))]
  have hlift (a : Fin k → K) (ha : rv O ∘ a ∈ U) : rv O ∘ G a = Φ (rv O ∘ a) := by
    funext i
    obtain ⟨i | j, rfl⟩ := f.surjective i
    · exact (congrArg (rv O) (congrFun (hleft a) i)).trans
        (congrFun (hgl (p a) (rv O ∘ a) ha rfl) i)
    · simpa only [Function.comp_apply, hright] using
        (hball (p a) (rv O ∘ a) ha rfl j _).mpr rfl
  change BijOn G _ _ ∧ _
  refine ⟨⟨?_, ?_, ?_⟩, hlift⟩
  · exact fun a ha => show rv O ∘ G a ∈ V from hlift a ha ▸ hΦ ha
  · intro a ha a' ha' h
    have hp : p a = p a' := hg.injOn (hbase a ha) (hbase a' ha') (by
      rw [← hleft, ← hleft, h])
    funext i
    obtain ⟨i | j, rfl⟩ := e.surjective i
    · exact congrFun hp i
    · have hc0 := (ht (p a) ha rfl j).2
      have hj := congrFun h (f (.inr j))
      rw [hright, hright, ← hp] at hj
      exact sub_left_injective (mul_right_injective₀ hc0 (add_right_injective (s (p a) j) hj))
  · intro b hb
    have hbB : rv O ∘ q b ∈ B := hB ▸ mem_image_of_mem _ (show rv O ∘ b ∈ V from hb)
    obtain ⟨x, hx, hxg⟩ := hg.surjOn hbB
    obtain ⟨u, hu, hxu⟩ := hA.symm ▸ hx
    have huv : Φ u = rv O ∘ b := hV (hΦ hu) hb
      ((hgl x u hu hxu.symm).symm.trans (congrArg (fun y => rv O ∘ y) hxg))
    let z (j : Fin m) := r x j + (b (f (.inr j)) - s x j) / c x j
    let a := Sum.elim x z ∘ e.symm
    have hpa : p a = x := by funext i; simp [p, a, Function.comp_def]
    have hz (j : Fin m) : s x j + c x j * (z j - r x j) = b (f (.inr j)) := by
      simp [z, mul_comm (c x j), (ht x hu hxu.symm j).2]
    have harv : rv O ∘ a = u := by
      funext i
      obtain ⟨i | j, rfl⟩ := e.surjective i
      · exact (congrArg (rv O) (congrFun hpa i)).trans (congrFun hxu.symm i)
      · simpa only [Function.comp_apply, a, Equiv.symm_apply_apply, Sum.elim_inr] using
          (hball x u hu hxu.symm j _).mp (by rw [hz, huv]; rfl)
    refine ⟨a, show rv O ∘ a ∈ U from harv.symm ▸ hu, funext fun i => ?_⟩
    obtain ⟨i | j, rfl⟩ := f.surjective i
    · exact (congrFun (hleft a) i).trans
        ((congrArg (fun t => g t i) hpa).trans (congrFun hxg i))
    · rw [hright, hpa]
      simpa only [a, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr] using hz j

/-- An RV set of dimension at most `d` partitions into pieces with injective projections. -/
private theorem isoLift_projection_partition {S : SortedSubstructure M₀} (Lin : LiftInputs S)
    {k d : ℕ} (hd : d ≤ k) {A : Set (Fin k → RV0 O)} (hA : isRVSet M₀ S A)
    (hdim : RVDimLT O A (d + 1)) :
    ∃ (N : ℕ) (Q : Fin N → Set (Fin k → RV0 O)) (p : Fin N → Fin d ↪ Fin k),
      (∀ i, isRVSet M₀ S (Q i)) ∧ Pairwise (fun i j => Disjoint (Q i) (Q j)) ∧
      (⋃ i, Q i) = A ∧ ∀ i, InjOn (fun u => u ∘ p i) (Q i) := by
  obtain ⟨N, Q', p, hQ', disj, cover, hinj⟩ :=
    definable_injective_projection_partition (Lin.satRV k) _ hA
      (Lin.pointwiseBasis k d hd _ hA ((withBot_lt_iff_le_pred _ (d + 1)).mp hdim))
  let Q (i : Fin N) : Set (Fin k → RV0 O) :=
    rvTupleAssignment (X := CanonicalSort O) ⁻¹' Q' i
  have heta (a : labelAssignment k (CanonicalSort O)) : rvTupleAssignment (a .rv) = a :=
    congrArg Subtype.val ((labelTupleEquiv univ).symm_apply_apply ⟨a, mem_univ _⟩)
  refine ⟨N, Q, p, fun i => ?_, fun i j hij => (disj hij).preimage _, ?_, fun i x hx y hy hxy =>
    congrFun (hinj i hx hy (congrArg (rvTupleAssignment (X := CanonicalSort O)) hxy)) .rv⟩
  · change SortedDefinableOver M₀ S.carrier
      {a : labelAssignment k (CanonicalSort O) | rvTupleAssignment (a .rv) ∈ Q' i}
    simpa only [heta, Set.ofPred_mem_eq] using hQ' i
  · rw [← Set.preimage_iUnion]
    exact congrArg (fun D => rvTupleAssignment (X := CanonicalSort O) ⁻¹' D) cover

/-- Refine both projection partitions using the source and target of a definable map. -/
private theorem paired_projection_partition {S : SortedSubstructure M₀} (Lin : LiftInputs S)
    {k d : ℕ} (hd : d ≤ k)
    {U V : Set (Fin k → RV0 O)} (hU : isRVSet M₀ S U) (hV : isRVSet M₀ S V)
    {Φ : (Fin k → RV0 O) → Fin k → RV0 O} (hΦb : BijOn Φ U V)
    (hΦ : isRVSet M₀ S
      {w : Fin k ⊕ Fin k → RV0 O | w ∘ Sum.inl ∈ U ∧ w ∘ Sum.inr = Φ (w ∘ Sum.inl)})
    (hdim : RVDimLT O U (d + 1)) (hdimV : RVDimLT O V (d + 1)) :
    ∃ (N M : ℕ) (A : Fin N × Fin M → Set (Fin k → RV0 O))
      (p : Fin N → Fin d ↪ Fin k) (q : Fin M → Fin d ↪ Fin k),
      (∀ i, isRVSet M₀ S (A i)) ∧ Pairwise (fun i j => Disjoint (A i) (A j)) ∧
      (⋃ i, A i) = U ∧
      ∀ i, InjOn (fun u => u ∘ p i.1) (A i) ∧ InjOn (fun v => v ∘ q i.2) (Φ '' A i) := by
  obtain ⟨N, Q, p, hQ, disjQ, coverQ, injQ⟩ := isoLift_projection_partition Lin hd hU hdim
  obtain ⟨M, R, q, hR, disjR, coverR, injR⟩ := isoLift_projection_partition Lin hd hV hdimV
  let A (i : Fin N × Fin M) : Set (Fin k → RV0 O) :=
    Q i.1 ∩ {u | u ∈ U ∧ Φ u ∈ R i.2}
  refine ⟨N, M, A, p, q, fun i => isRVSet_inter (hQ i.1)
    (isRVSet_preimage_graph hΦ (hR i.2)), ?_, ?_, fun i => ⟨(injQ _).mono inter_subset_left,
        (injR _).mono (by rintro _ ⟨x, hx, rfl⟩; exact hx.2.2)⟩⟩
  · intro i j hij
    refine disjoint_left.mpr fun u hu hv => ?_
    by_cases h : i.1 = j.1
    · exact disjoint_left.mp (disjR (fun h' => hij (Prod.ext h h'))) hu.2.2 hv.2.2
    · exact disjoint_left.mp (disjQ h) hu.1 hv.1
  · ext u
    simp only [mem_iUnion]
    refine ⟨fun ⟨i, hi⟩ => hi.2.1, fun hu => ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (coverQ ▸ hu)
    obtain ⟨j, hj⟩ := mem_iUnion.mp (coverR ▸ hΦb.mapsTo hu)
    exact ⟨(i, j), hi, hu, hj⟩

/-- The source and target coordinate charts give a paired definable partition. -/
theorem strictLift_paired_partition {S : SortedSubstructure M₀} (Lin : LiftInputs S)
    {k d : ℕ} (hd : d ≤ k)
    {U V : Set (Fin k → RV0 O)} (hU : isRVSet M₀ S U) (hV : isRVSet M₀ S V)
    {Φ : (Fin k → RV0 O) → Fin k → RV0 O} (hΦb : BijOn Φ U V)
    (hΦ : isRVSet M₀ S
      {w : Fin k ⊕ Fin k → RV0 O | w ∘ Sum.inl ∈ U ∧ w ∘ Sum.inr = Φ (w ∘ Sum.inl)})
    (hdim : RVDimLT O U (d + 1)) :
    ∃ (N M : ℕ) (A : Fin N × Fin M → Set (Fin k → RV0 O))
      (p : Fin N → Fin d ↪ Fin k) (q : Fin M → Fin d ↪ Fin k),
      (∀ i, isRVSet M₀ S (A i)) ∧ Pairwise (fun i j => Disjoint (A i) (A j)) ∧
      (⋃ i, A i) = U ∧
      ∀ i, InjOn (fun u => u ∘ p i.1) (A i) ∧ InjOn (fun v => v ∘ q i.2) (Φ '' A i) :=
  paired_projection_partition Lin hd hU hV hΦb hΦ hdim (by
    let U' : Set (labelAssignment k (CanonicalSort O)) := {a | a .rv ∈ U}
    let V' : Set (labelAssignment k (CanonicalSort O)) := {a | a .rv ∈ V}
    let e : U' ≃ V' :=
      (labelTupleEquiv U).trans ((hΦb.equiv Φ).trans (labelTupleEquiv V).symm)
    have hrel := Section4.labelTupleEquiv_relation (hΦb.equiv Φ)
      ((definable_tuple_graph _ Φ fun _ => rfl).mpr hΦ)
    have heq : rvPreimage e.symm U' = V' := by
      ext v
      exact ⟨fun ⟨hv, _⟩ => hv, fun hv => ⟨hv, (e.symm ⟨v, hv⟩).property⟩⟩
    change labelProjectionDimension U' < _ at hdim
    change labelProjectionDimension V' < _
    rw [← heq]
    exact (Lin.dimTransport k e.symm (inverse_label_graph e hrel) U' hU).trans_lt hdim)

/-- Refine the source and target projection partitions along a definable bijection. -/
theorem isoLift_paired_partition {S : SortedSubstructure M₀} (Lin : LiftInputs S)
    (laws : OrdinaryRVProjectionLaws M₀) {k d : ℕ} (hd : d ≤ k)
    {U V : Set (Fin k → RV0 O)} (hU : isRVSet M₀ S U) (hV : isRVSet M₀ S V)
    {Φ : (Fin k → RV0 O) → Fin k → RV0 O} (hΦb : BijOn Φ U V)
    (hΦ : isRVSet M₀ S
      {w : Fin k ⊕ Fin k → RV0 O | w ∘ Sum.inl ∈ U ∧ w ∘ Sum.inr = Φ (w ∘ Sum.inl)})
    (hdim : RVDimLT O U (d + 1)) :
    ∃ (N M : ℕ) (A : Fin N × Fin M → Set (Fin k → RV0 O))
      (p : Fin N → Fin d ↪ Fin k) (q : Fin M → Fin d ↪ Fin k),
      (∀ i, isRVSet M₀ S (A i)) ∧ Pairwise (fun i j => Disjoint (A i) (A j)) ∧
      (⋃ i, A i) = U ∧
      ∀ i, InjOn (fun u => u ∘ p i.1) (A i) ∧ InjOn (fun v => v ∘ q i.2) (Φ '' A i) :=
  paired_projection_partition Lin hd hU hV hΦb hΦ hdim (by
    have heq := OrdinaryRVProjectionLaws.dim_eq laws
      ⟨hΦb.equiv Φ, ((definable_tuple_graph _ Φ fun _ => rfl).mpr hΦ).mono
        fun _ => subset_univ _⟩
    rwa [RVDimLT, ← heq])

/-- The restriction of a coordinate projection to an RV set has a definable graph. -/
theorem isoLift_projection_graph {S : SortedSubstructure M₀} {k d : ℕ}
    (p : Fin d → Fin k) {A : Set (Fin k → RV0 O)} (hA : isRVSet M₀ S A) :
    isRVSet M₀ S {w : Fin k ⊕ Fin d → RV0 O |
      w ∘ Sum.inl ∈ A ∧ w ∘ Sum.inr = (w ∘ Sum.inl) ∘ p} :=
  isRVSet_of_mixedPred (((mixedPred_of_isRVSet (I := Empty) hA Sum.inl).and
    (MixedPred.iInter fun j => MixedPred.eq_rv (.inr j) (.inl (p j)))).congr
      fun _ _ => and_congr_right' funext_iff.symm)

/-- An injective coordinate projection pulls back lower-dimensional definable sets. -/
theorem isoLift_projection_preimage_dim {S : SortedSubstructure M₀}
    (laws : OrdinaryRVProjectionLaws M₀) {k d : ℕ} (p : Fin d → Fin k)
    {A : Set (Fin k → RV0 O)} {B : Set (Fin d → RV0 O)}
    (hA : isRVSet M₀ S A) (hB : isRVSet M₀ S B) (hinj : InjOn (fun u => u ∘ p) A)
    (hBdim : RVDimLT O B d) :
    RVDimLT O {u | u ∈ A ∧ u ∘ p ∈ B} d := by
  have hC := isRVSet_inter hA (isRVSet_precomp p hB)
  let proj (u : Fin k → RV0 O) := u ∘ p
  let e := ((hinj.mono (inter_subset_left : A ∩ proj ⁻¹' B ⊆ A)).bijOn_image).equiv proj
  have he := (definable_tuple_graph (fun x => (e x).val) proj (fun _ => rfl)).mpr
    (isoLift_projection_graph p hC)
  change RVDimLT O (A ∩ proj ⁻¹' B) d
  rw [RVDimLT, OrdinaryRVProjectionLaws.dim_eq laws ⟨e, he.mono fun _ => subset_univ _⟩]
  exact RVDimLT.mono O hBdim ((mapsTo_preimage proj B).mono_left inter_subset_right).image_subset

/-- A coordinate embedding extends to an enumeration of all the coordinates. -/
theorem exists_coordinate_enumeration {k d : ℕ} (p : Fin d ↪ Fin k) :
    ∃ e : Fin d ⊕ Fin (k - d) ≃ Fin k, ∀ i, e (.inl i) = p i := by
  classical
  let q := (Fintype.equivFinOfCardEq (show Fintype.card ((Set.range p)ᶜ : Set (Fin k)) =
      k - d by rw [Fintype.card_compl_set, Fintype.card_range, Fintype.card_fin,
        Fintype.card_fin])).symm
  let e := (Equiv.sumCongr (Equiv.ofInjective p p.injective) q).trans
    (@Equiv.sumCompl _ (Set.range p) (Classical.decPred _))
  exact ⟨e, fun _ => rfl⟩

/-- Projecting the graph of a map along coordinates determines the induced tuple graph. -/
theorem projected_tuple_graph_of_arity {S : SortedSubstructure M₀} {k l d m : ℕ}
    {U : Set (Fin k → RV0 O)} {Φ : (Fin k → RV0 O) → Fin l → RV0 O}
    (hΦ : isRVSet M₀ S {w : Fin k ⊕ Fin l → RV0 O |
      w ∘ Sum.inl ∈ U ∧ w ∘ Sum.inr = Φ (w ∘ Sum.inl)})
    (p : Fin d → Fin k) (q : Fin m → Fin k ⊕ Fin l)
    (g : (Fin d → RV0 O) → Fin m → RV0 O)
    (hg : ∀ u ∈ U, g (u ∘ p) = Sum.elim u (Φ u) ∘ q) :
    isRVSet M₀ S {w : Fin d ⊕ Fin m → RV0 O |
      w ∘ Sum.inl ∈ (fun u => u ∘ p) '' U ∧ w ∘ Sum.inr = g (w ∘ Sum.inl)} := by
  let I := (Fin d ⊕ Fin m) ⊕ (Fin k ⊕ Fin l)
  have h₁ := isRVSet_precomp (Sum.inr : Fin k ⊕ Fin l → I) hΦ
  have h₂ := isRVSet_iInter fun i : Fin d =>
    isRVSet_eq (S := S) (.inl (.inl i) : I) (.inr (.inl (p i)))
  have h₃ := isRVSet_iInter fun j : Fin m =>
    isRVSet_eq (S := S) (.inl (.inr j) : I) (.inr (q j))
  convert isRVSet_project (isRVSet_inter (isRVSet_inter h₁ h₂) h₃) using 1
  ext w
  simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
  change (_ ∧ _) ↔ ∃ z : Fin k ⊕ Fin l → RV0 O,
    ((z ∘ Sum.inl ∈ U ∧ z ∘ Sum.inr = Φ (z ∘ Sum.inl)) ∧
    (∀ i : Fin d, w (.inl i) = z (.inl (p i)))) ∧
    (∀ j : Fin m, w (.inr j) = z (q j))
  rw [exists_sum_assignment]
  change (_ ∧ _) ↔ ∃ u v, ((u ∈ U ∧ v = Φ u) ∧
    (∀ i, w (.inl i) = u (p i))) ∧ ∀ j, w (.inr j) = Sum.elim u v (q j)
  simp only [mem_image, and_assoc, ← funext_iff, exists_and_left, exists_eq_left]
  exact ⟨fun ⟨⟨u, hu, he⟩, hw⟩ =>
    ⟨u, hu, he.symm, hw.trans ((congrArg g he).symm.trans (hg u hu))⟩,
    fun ⟨u, hu, he, hw⟩ => ⟨⟨u, hu, he.symm⟩, hw.trans ((hg u hu).symm.trans (congrArg g he.symm))⟩⟩

/-- Projecting the graph of a map along coordinates determines the induced tuple graph. -/
theorem projected_tuple_graph {S : SortedSubstructure M₀} {k d m : ℕ}
    {U : Set (Fin k → RV0 O)} {Φ : (Fin k → RV0 O) → Fin k → RV0 O}
    (hΦ : isRVSet M₀ S {w : Fin k ⊕ Fin k → RV0 O |
      w ∘ Sum.inl ∈ U ∧ w ∘ Sum.inr = Φ (w ∘ Sum.inl)})
    (p : Fin d → Fin k) (q : Fin m → Fin k ⊕ Fin k)
    (g : (Fin d → RV0 O) → Fin m → RV0 O)
    (hg : ∀ u ∈ U, g (u ∘ p) = Sum.elim u (Φ u) ∘ q) :
    isRVSet M₀ S {w : Fin d ⊕ Fin m → RV0 O |
      w ∘ Sum.inl ∈ (fun u => u ∘ p) '' U ∧ w ∘ Sum.inr = g (w ∘ Sum.inl)} :=
  Section4.projected_tuple_graph_of_arity hΦ p q g hg

/-- The ratio of the forms, corrected by omitted coordinates and the permutation sign,
has a definable graph on the projected domain. -/
theorem projected_weight_graph {S : SortedSubstructure M₀} {k d m : ℕ}
    {U V : Set (Fin k → RV0 O)} {Φ : (Fin k → RV0 O) → Fin k → RV0 O}
    (hΦ : isRVSet M₀ S {w : Fin k ⊕ Fin k → RV0 O |
      w ∘ Sum.inl ∈ U ∧ w ∘ Sum.inr = Φ (w ∘ Sum.inl)}) (hΦV : MapsTo Φ U V)
    {ω σ : (Fin k → RV0 O) → RV0 O}
    (hω : isRVSet M₀ S {w : Fin k ⊕ Fin 1 → RV0 O |
      w ∘ Sum.inl ∈ U ∧ w (.inr 0) = ω (w ∘ Sum.inl)})
    (hσ : isRVSet M₀ S {w : Fin k ⊕ Fin 1 → RV0 O |
      w ∘ Sum.inl ∈ V ∧ w (.inr 0) = σ (w ∘ Sum.inl)})
    (e f : Fin d ⊕ Fin m ≃ Fin k) {s : RV0 O} (hs : s ∈ S.carrier .rv)
    (g : (Fin d → RV0 O) → Fin 1 → RV0 O)
    (hg : ∀ u ∈ U, g (u ∘ e ∘ Sum.inl) 0 =
      (ω u * ∏ i, u (e (.inr i))) / (σ (Φ u) * ∏ i, Φ u (f (.inr i))) / s) :
    isRVSet M₀ S {w : Fin d ⊕ Fin 1 → RV0 O |
      w ∘ Sum.inl ∈ (fun u => u ∘ e ∘ Sum.inl) '' U ∧
        w ∘ Sum.inr = g (w ∘ Sum.inl)} := by
  let I := (Fin d ⊕ Fin 1) ⊕ ((Fin k ⊕ Fin k) ⊕ Fin 6)
  let l (i : Fin k) : I := .inr (.inl (.inl i))
  let r (i : Fin k) : I := .inr (.inl (.inr i))
  let t (i : Fin 6) : I := .inr (.inr i)
  have h₁ := isRVSet_precomp (Sum.elim l r) hΦ
  have h₂ := isRVSet_precomp (Sum.elim l fun _ => t 0) hω
  have h₃ := isRVSet_precomp (Sum.elim r fun _ => t 1) hσ
  have h₄ := isRVSet_iInter fun i : Fin d =>
    isRVSet_eq (S := S) (.inl (.inl i) : I) (l (e (.inl i)))
  have h₅ := isRVSet_mul_prod (S := S) m (l ∘ e ∘ Sum.inr) (t 0) (t 2)
  have h₆ := isRVSet_mul_prod (S := S) m (r ∘ f ∘ Sum.inr) (t 1) (t 3)
  have h₇ := isRVSet_div (S := S) (t 2) (t 3) (t 4)
  have h₈ := isRVSet_eq_param (S := S) (t 5) s hs
  have h₉ := isRVSet_div (S := S) (t 4) (t 5) (.inl (.inr 0))
  convert isRVSet_project (isRVSet_inter (isRVSet_inter (isRVSet_inter
    (isRVSet_inter h₁ h₂) (isRVSet_inter h₃ h₄)) (isRVSet_inter h₅ h₆))
    (isRVSet_inter h₇ (isRVSet_inter h₈ h₉))) using 1
  ext w
  simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, l, r, t,
    Function.comp_def, Sum.elim_inl, Sum.elim_inr]
  rw [exists_sum_assignment]
  simp only [exists_sum_assignment, Fin.exists_fin_succ_pi, Fin.exists_fin_zero_pi]
  change (_ ∧ _) ↔ ∃ u v a b x y q c, ((((u ∈ U ∧ v = Φ u) ∧ u ∈ U ∧ a = ω u) ∧
    (v ∈ V ∧ b = σ v) ∧ (∀ i, w (.inl i) = u (e (.inl i)))) ∧
    x = a * (∏ i, u (e (.inr i))) ∧ y = b * (∏ i, v (f (.inr i)))) ∧
    q = x / y ∧ c = s ∧ w (.inr 0) = q / c
  simp only [and_assoc, exists_and_left, exists_eq_left, mem_image]
  simp only [funext_iff, Fin.forall_fin_one]
  constructor
  · rintro ⟨⟨u, hu, he⟩, hw⟩
    exact ⟨u, hu, hu, hΦV hu, fun i => (he i).symm,
      hw.trans ((congrArg (fun x => g x 0) (funext he)).symm.trans (hg u hu))⟩
  · rintro ⟨u, hu, _, _, he, hw⟩
    exact ⟨⟨u, hu, fun i => (he i).symm⟩,
      hw.trans ((hg u hu).symm.trans (congrArg (fun x => g x 0) (funext he).symm))⟩

/-- The leading term of a permutation sign is a nonzero weight of absolute value one. -/
theorem isoLift_sign_spec {S : SortedSubstructure M₀} (Pin : PreparationInputs S)
    (s : ℤˣ) : rv O ((s : ℤ) : K) ∈ S.carrier .rv ∧
      O.valuation ((s : ℤ) : K) = 1 ∧ rv O ((s : ℤ) : K) ≠ 0 := by
  obtain ⟨t, ht⟩ := Pin.minusOne
  have hneg : (-1 : K) ∈ S.carrier .vf := by
    rw [← ht]
    exact t.realize_mem (S := vfReductOfSortedSubstructure O hO.out P S) _
      (fun i => i.elim)
  have hrv : rv O (-1) ∈ S.carrier .rv :=
    canonicalStructure_rvMap (L := L) O hO.out P (-1) ▸ S.rvMap_mem hneg
  refine ⟨signRep_mem hrv s, ?_, signRep_ne_zero s⟩
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- Dividing the ratio of the adjusted weights by the permutation sign gives the
absolute Jacobian on the selected coordinates. -/
theorem isoLift_unsignedValue_adjusted {d m k : ℕ}
    (e f : Fin d ⊕ Fin m ≃ Fin k) (u v : Fin k → RV0 O) {ω σ c : RV0 O}
    (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0) (hσ : σ ≠ 0)
    (hc : unsignedValue O c = 1)
    (h : unsignedValue O ω = unsignedValue O σ * absGammaJacobian O u v) :
    unsignedValue O ((ω * (∏ i, u (e (.inr i)))) / (σ * (∏ i, v (f (.inr i)))) / c) =
      absGammaJacobian O (u ∘ e ∘ Sum.inl) (v ∘ f ∘ Sum.inl) := by
  have splitProd (g : Fin d ⊕ Fin m ≃ Fin k) (w : Fin k → RV0 O) :
      (∏ i, unsignedValue O (w i)) =
        (∏ i, unsignedValue O (w (g (.inl i)))) * (∏ i, unsignedValue O (w (g (.inr i)))) := by
    rw [← g.prod_comp (fun i => unsignedValue O (w i)), Fintype.prod_sum_type]
  have hur : (∏ i, unsignedValue O (u (e (.inr i)))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => unsignedValue_ne_zero O (hu (e (.inr i)))
  have hvr : (∏ i, unsignedValue O (v (f (.inr i)))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => unsignedValue_ne_zero O (hv (f (.inr i)))
  simp only [map_div₀ (G₀ := RV0 O) (G₀' := O.ValueGroup) (unsignedValue O), map_mul, map_prod,
    hc, div_one, h, absGammaJacobian, Function.comp_apply, splitProd e u, splitProd f v, mul_inv]
  field_simp [hur, hvr, unsignedValue_ne_zero O hσ]


omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- The adjusted ratio of the forms is nonzero. -/
theorem isoLift_adjusted_ne_zero {d m k : ℕ} (e f : Fin d ⊕ Fin m ≃ Fin k)
    (u v : Fin k → RV0 O) {ω σ c : RV0 O} (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0)
    (hω : ω ≠ 0) (hσ : σ ≠ 0) (hc : c ≠ 0) :
    (ω * (∏ i, u (e (.inr i)))) / (σ * (∏ i, v (f (.inr i)))) / c ≠ 0 :=
  rv_div_ne_zero (rv_div_ne_zero
    (mul_ne_zero hω (Finset.prod_ne_zero_iff.mpr fun i _ => hu (e (.inr i))))
    (mul_ne_zero hσ (Finset.prod_ne_zero_iff.mpr fun i _ => hv (f (.inr i))))) hc

omit [IsStrictOrderedRing K] hO in
/-- The pullback of a VF-small set along an injective coordinate projection is VF-small. -/
private theorem vfDimLT_projected {d k : ℕ} (p : Fin d ↪ Fin k)
    {N : Set (SortedAssignment (CanonicalSort O) (MixedVariables d (Fin d)))}
    (hN : VFDimLT N d) :
    VFDimLT {x : SortedAssignment (CanonicalSort O) (MixedVariables k (Fin k)) |
      mixedPoint (x .vf ∘ p) (x .rv ∘ p) ∈ N} k := by
  classical
  refine vfDimLT_of_interior_fiber fun t => ?_
  obtain ⟨e, he⟩ := exists_coordinate_enumeration p
  have hopen : IsOpenMap (fun a : Fin k → K => a ∘ p) := by
    let E := (Homeomorph.piCongrLeft (Y := fun _ => K) e).symm.trans
      Homeomorph.sumArrowHomeomorphProdArrow
    have hE : Prod.fst ∘ E = fun (a : Fin k → K) i => a (e (.inl i)) := rfl
    simpa only [hE, he, Function.comp_def] using isOpenMap_fst.comp E.isOpenMap
  let D := sortedFiber (mixedTuple '' N) (t ∘ p)
  suffices sortedFiber (mixedTuple '' {x : SortedAssignment (CanonicalSort O)
      (MixedVariables k (Fin k)) | mixedPoint (x .vf ∘ p) (x .rv ∘ p) ∈ N}) t =
      (fun a : Fin k → K => a ∘ p) ⁻¹' D by
    rw [this]
    exact subset_eq_empty (hopen.interior_preimage_subset_preimage_interior.trans
      (by rw [interior_fiber_eq_empty_of_vfDimLT hN (t ∘ p), preimage_empty])) rfl
  ext a
  change (a, t) ∈ mixedTuple '' _ ↔ (a ∘ p, t ∘ p) ∈ mixedTuple '' N
  rw [mem_mixedTuple_image_iff, mem_mixedTuple_image_iff]
  rfl

section Field

variable {F : OrderedFieldTerms L} (hF : InterpretsOrderedFieldTerms (A := K) F)
include hF

/-- Equality of the valuations of two field coordinates is a mixed predicate. -/
private theorem mixedPred_vfValue_eq {S : SortedSubstructure M₀} {I : Type} (i j : I) :
    MixedPred (O := O) (J := L) (P := P) S (I := I) (R := Empty)
      (fun v _ => O.valuation (v i) = O.valuation (v j)) := by
  let t (l : Fin 2) : (convexLanguage L).Term ((∅ : Set K) ⊕ Fin 2) := .var (.inr l)
  have h := mixedPredS_val_le (S := S) (I := I) (R := Empty) hF (empty_subset _) (t 0) (t 1)
  exact ((h ![i, j]).and (h ![j, i])).congr fun _ _ => by simpa [t] using le_antisymm_iff.symm

/-- A definable unit slope corrects the Jacobian to the specified field value whenever
the Jacobian has the same nonzero valuation. -/
theorem exists_definable_unitSlope {S : SortedSubstructure M₀} {d : ℕ}
    {g : (Fin d → K) → Fin d → K} {r : (Fin d → K) → Fin 1 → K}
    (hg : MixedPred (O := O) (J := L) (P := P) S (I := Fin d ⊕ Fin d) (R := Empty)
      (fun v _ => v ∘ Sum.inr = g (v ∘ Sum.inl)))
    (hr : MixedPred (O := O) (J := L) (P := P) S (I := Fin d ⊕ Fin 1) (R := Empty)
      (fun v _ => v ∘ Sum.inr = r (v ∘ Sum.inl))) :
    ∃ c : (Fin d → K) → K,
      MixedPred (O := O) (J := L) (P := P) S (I := Fin d ⊕ Unit) (R := Empty)
        (fun v _ => v (.inr ()) = c (v ∘ Sum.inl)) ∧
      (∀ a, O.valuation (c a) = 1) ∧
      ∀ a J, HasVFJacobianAt g a J → r a 0 ≠ 0 →
        O.valuation J = O.valuation (r a 0) → c a * J = r a 0 := by
  classical
  let Q (a : Fin d → K) (J : K) :=
    HasVFJacobianAt g a J ∧ J ≠ 0 ∧ O.valuation J = O.valuation (r a 0)
  let c (a : Fin d → K) : K :=
    if h : ∃ J, Q a J then r a 0 / h.choose else 1
  have hc (a : Fin d → K) (J : K) (hJ : Q a J) : c a = r a 0 / J := by
    have h : ∃ J, Q a J := ⟨J, hJ⟩
    simp only [c, dite_eq_left h, hasVFJacobianAt_unique h.choose_spec.1 hJ.1]
  let I := (Fin d ⊕ Unit) ⊕ (Unit ⊕ Unit)
  let a (i : Fin d) : I := .inl (.inl i)
  let j : I := .inr (.inl ())
  let e : I := .inr (.inr ())
  let b : I := .inl (.inr ())
  have hQ : MixedPred (O := O) (J := L) (P := P) S (I := I) (R := Empty)
      (fun v _ => Q (v ∘ a) (v j) ∧ v e = r (v ∘ a) 0) := by
    refine ((((Section4.mixedPred_hasVFJacobian_field hF hg).comap (Sum.elim a (fun _ => j)) id).and
      (MixedPred.eq_zero (R := Empty) hF j).not).and
        ((mixedPred_vfValue_eq hF j e).and (hr.comap (Sum.elim a (fun _ => e)) id))).congr
      fun v t => ?_
    change (_ ∧ (O.valuation (v j) = O.valuation (v e) ∧
      (fun _ : Fin 1 => v e) = r (v ∘ a))) ↔ _
    simp only [funext_iff, Fin.forall_fin_one]
    exact ⟨fun ⟨⟨hJ, hn⟩, hval, he⟩ => ⟨⟨hJ, hn, he ▸ hval⟩, he⟩,
      fun ⟨⟨hJ, hn, hval⟩, he⟩ => ⟨⟨hJ, hn⟩, he.symm ▸ hval, he⟩⟩
  have hmul : MixedPred S (fun (v : I → K) (_ : Empty → RV0 O) => v e = v b * v j) :=
    (mixedPred_vfTerm_eq (S := S) e
    (vfMulTerm F (.var (.inr b)) (.var (.inr j)))).congr fun (v : I → K) (_ : Empty → RV0 O) => by
      rw [realize_vfMulTerm O hO.out P hF]
      rfl
  have hgood : MixedPred S (fun (v : Fin d ⊕ Unit → K) (_ : Empty → RV0 O) =>
      ∃ J, Q (v ∘ Sum.inl) J ∧ v (.inr ()) = r (v ∘ Sum.inl) 0 / J) :=
    ((hQ.and hmul).exists_vf (Y := Unit ⊕ Unit)).congr
    fun (v : Fin d ⊕ Unit → K) (_ : Empty → RV0 O) => by
      rw [exists_sum_assignment]
      simp only [(Equiv.funUnique Unit K).symm.surjective.exists]
      change (∃ J E, (Q (v ∘ Sum.inl) J ∧ E = r (v ∘ Sum.inl) 0) ∧
        E = v (.inr ()) * J) ↔ ∃ J, Q (v ∘ Sum.inl) J ∧
          v (.inr ()) = r (v ∘ Sum.inl) 0 / J
      simp only [and_assoc, exists_and_left, exists_eq_left]
      exact exists_congr fun J => and_congr_right fun hJ => (eq_comm.trans (eq_div_iff hJ.2.1).symm)
  have hex : MixedPred S (fun (v : Fin d ⊕ Unit → K) (_ : Empty → RV0 O) =>
      ∃ J, Q (v ∘ Sum.inl) J) :=
    (hQ.exists_vf (Y := Unit ⊕ Unit)).congr
    fun (v : Fin d ⊕ Unit → K) (_ : Empty → RV0 O) => by
      rw [exists_sum_assignment]
      simp only [(Equiv.funUnique Unit K).symm.surjective.exists]
      change (∃ J E, Q (v ∘ Sum.inl) J ∧ E = r (v ∘ Sum.inl) 0) ↔ ∃ J, Q (v ∘ Sum.inl) J
      simp
  have hone : MixedPred (O := O) (J := L) (P := P) S (I := Fin d ⊕ Unit) (R := Empty)
      (fun v _ => v (.inr ()) = 1) :=
    (mixedPred_vfTerm_eq (S := S) (.inr ()) (vfOneTerm F)).congr fun v t => by
      rw [realize_vfOneTerm O hO.out P hF]
  refine ⟨c, (hgood.or (hex.not.and hone)).congr (fun v t => ?_), fun a => ?_,
    fun a J hJ he hval => ?_⟩
  · by_cases h : ∃ J, Q (v ∘ Sum.inl) J
    · have he (J) : Q (v ∘ Sum.inl) J ↔ J = h.choose :=
        ⟨fun hJ => hasVFJacobianAt_unique hJ.1 h.choose_spec.1, fun e => e.symm ▸ h.choose_spec⟩
      simp [c, he]
    · simp [c, show ∀ J, ¬ Q (v ∘ Sum.inl) J from fun J hJ => h ⟨J, hJ⟩]
  · by_cases h : ∃ J, Q a J
    · obtain ⟨J, hJ⟩ := h
      rw [hc _ J hJ, map_div₀, ← hJ.2.2, div_self ((map_ne_zero O.valuation).mpr hJ.2.1)]
    · simp only [c, dite_eq_right h, map_one]
  · have hn : J ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hval
      exact (map_ne_zero O.valuation).mpr he hval.symm
    rw [hc _ J ⟨hJ, hn, hval⟩, div_mul_cancel₀ _ hn]

/-- Two terms have equal values when neither is strictly smaller than the other. -/
private theorem mixedPred_vfTerms_eq {S : SortedSubstructure M₀} {I R : Type}
    (σ τ : SortedTerm L E (fun s => (S.carrier s : Type u) ⊕ VRVars I R s) .vf) :
    MixedPred (O := O) (J := L) (P := P) S (fun v t =>
      σ.realize M₀ (fun s => Sum.elim Subtype.val (vrPoint v t s)) =
        τ.realize M₀ (fun s => Sum.elim Subtype.val (vrPoint v t s))) :=
  (((MixedPred.lt hF σ τ).not).and (MixedPred.lt hF τ σ).not).congr fun _ _ =>
    ⟨fun ⟨hl, hr⟩ => le_antisymm (le_of_not_gt hr) (le_of_not_gt hl), fun e => by simp [e]⟩

/-- The diagonal slopes between the two completions, with one additional slope, are definable. -/
theorem mixedPred_correctedSlope {S : SortedSubstructure M₀} {d m : ℕ}
    {r s : (Fin d → K) → Fin m → K} {c₀ : (Fin d → K) → K} (j₀ : Fin m)
    (hr : MixedPred (O := O) (J := L) (P := P) S (I := Fin d ⊕ Fin m) (R := Empty)
      (fun v _ => v ∘ Sum.inr = r (v ∘ Sum.inl)))
    (hs : MixedPred (O := O) (J := L) (P := P) S (I := Fin d ⊕ Fin m) (R := Empty)
      (fun v _ => v ∘ Sum.inr = s (v ∘ Sum.inl)))
    (hc₀ : MixedPred (O := O) (J := L) (P := P) S (I := Fin d ⊕ Unit) (R := Empty)
      (fun v _ => v (.inr ()) = c₀ (v ∘ Sum.inl))) :
    MixedPred (O := O) (J := L) (P := P) S (I := Fin d ⊕ Fin m) (R := Empty)
      (fun v _ => v ∘ Sum.inr = fun j =>
        (s (v ∘ Sum.inl) j / r (v ∘ Sum.inl) j) * (if j = j₀ then c₀ (v ∘ Sum.inl) else 1)) := by
  let I := (Fin d ⊕ Fin m) ⊕ ((Fin m ⊕ Fin m) ⊕ Unit)
  let W := fun s => (S.carrier s : Type u) ⊕ VRVars I Empty s
  let a (i : Fin d) : I := .inl (.inl i)
  let y (j : Fin m) : I := .inl (.inr j)
  let xr (j : Fin m) : I := .inr (.inl (.inl j))
  let xs (j : Fin m) : I := .inr (.inl (.inr j))
  let xc : I := .inr (.inr ())
  let t (i : I) : SortedTerm L E W .vf := .var (.inr i)
  let τ (j : Fin m) : SortedTerm L E W .vf := if j = j₀ then t xc else vfOneTerm F
  have heq (j : Fin m) : MixedPred (O := O) (J := L) (P := P) S (I := I) (R := Empty)
      (fun v _ => v (y j) * v (xr j) =
        v (xs j) * (if j = j₀ then v xc else 1)) :=
    (mixedPred_vfTerms_eq hF (vfMulTerm F (t (y j)) (t (xr j)))
      (vfMulTerm F (t (xs j)) (τ j))).congr fun v _ => by
        rw [realize_vfMulTerm O hO.out P hF, realize_vfMulTerm O hO.out P hF]
        by_cases h : j = j₀ <;>
          simp only [τ, h, ite_true, ite_false, realize_vfOneTerm O hO.out P hF] <;> rfl
  have hd (j : Fin m) : MixedPred (O := O) (J := L) (P := P) S (I := I) (R := Empty)
      (fun v _ => v (y j) =
        v (xs j) / v (xr j) * (if j = j₀ then v xc else 1)) := by
    let hz := MixedPred.eq_zero (S := S) (R := Empty) hF (xr j)
    refine ((hz.and (MixedPred.eq_zero hF (y j))).or (hz.not.and (heq j))).congr fun v t => ?_
    by_cases h : v (xr j) = 0
    · simp [h]
    · rw [div_mul_eq_mul_div, eq_div_iff h]
      simp [h]
  refine ((((hr.comap (Sum.elim a xr) id).and (hs.comap (Sum.elim a xs) id)).and
    (hc₀.comap (Sum.elim a (fun _ => xc)) id)).and (MixedPred.iInter hd)).exists_vf.congr
    fun v _ => ?_
  rw [exists_sum_assignment]
  simp only [exists_sum_assignment, (Equiv.funUnique Unit K).symm.surjective.exists]
  let a := v ∘ Sum.inl
  change (∃ r' s' c', ((r' = r a ∧ s' = s a) ∧ c' = c₀ a) ∧
    ∀ j, v (.inr j) = s' j / r' j * (if j = j₀ then c' else 1)) ↔ _
  simp only [and_assoc, exists_and_left, exists_eq_left]
  exact funext_iff.symm

/-- The intercept sending a chosen source center to the target center is definable. -/
theorem mixedPred_affineIntercept {S : SortedSubstructure M₀} {d m : ℕ}
    {r s c : (Fin d → K) → Fin m → K}
    (hr : MixedPred (O := O) (J := L) (P := P) S (I := Fin d ⊕ Fin m) (R := Empty)
      (fun v _ => v ∘ Sum.inr = r (v ∘ Sum.inl)))
    (hs : MixedPred (O := O) (J := L) (P := P) S (I := Fin d ⊕ Fin m) (R := Empty)
      (fun v _ => v ∘ Sum.inr = s (v ∘ Sum.inl)))
    (hc : MixedPred (O := O) (J := L) (P := P) S (I := Fin d ⊕ Fin m) (R := Empty)
      (fun v _ => v ∘ Sum.inr = c (v ∘ Sum.inl))) :
    MixedPred (O := O) (J := L) (P := P) S (I := Fin d ⊕ Fin m) (R := Empty)
      (fun v _ => v ∘ Sum.inr = fun j =>
        s (v ∘ Sum.inl) j - c (v ∘ Sum.inl) j * r (v ∘ Sum.inl) j) := by
  let I := (Fin d ⊕ Fin m) ⊕ (Fin m ⊕ Fin m ⊕ Fin m)
  let W := fun s => (S.carrier s : Type u) ⊕ VRVars I Empty s
  let a (i : Fin d) : I := .inl (.inl i)
  let y (j : Fin m) : I := .inl (.inr j)
  let xr (j : Fin m) : I := .inr (.inl j)
  let xs (j : Fin m) : I := .inr (.inr (.inl j))
  let xc (j : Fin m) : I := .inr (.inr (.inr j))
  let t (i : I) : SortedTerm L E W .vf := .var (.inr i)
  have hb (j : Fin m) : MixedPred (O := O) (J := L) (P := P) S (I := I) (R := Empty)
      (fun v _ => v (y j) = v (xs j) - v (xc j) * v (xr j)) :=
    (mixedPred_vfTerm_eq (y j) (vfSubTerm F (t (xs j)) (vfMulTerm F (t (xc j)) (t (xr j))))).congr
      fun _ _ => by rw [realize_vfSubTerm O hO.out P hF, realize_vfMulTerm O hO.out P hF]; rfl
  refine ((((hr.comap (Sum.elim a xr) id).and (hs.comap (Sum.elim a xs) id)).and
    (hc.comap (Sum.elim a xc) id)).and (MixedPred.iInter hb)).exists_vf.congr
    fun v _ => ?_
  simp only [exists_sum_assignment]
  let a := v ∘ Sum.inl
  change (∃ r' s' c', ((r' = r a ∧ s' = s a) ∧ c' = c a) ∧
    ∀ j, v (.inr j) = s' j - c' j * r' j) ↔ _
  simp only [and_assoc, exists_and_left, exists_eq_left]
  exact funext_iff.symm

end Field

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- The adjusted field weight recovers the form identity for the full Jacobian. -/
theorem correctedJacobian_weight {m : ℕ} (j₀ : Fin m) (r s : Fin m → K)
    {ω σ : RV0 O} {ε c₀ J j w : K}
    (hr : ∀ i, rv O (r i) ≠ 0) (hs : ∀ i, rv O (s i) ≠ 0)
    (hσ : σ ≠ 0) (hε : rv O ε ≠ 0)
    (hJ : J = ε * (j * ∏ i, (s i / r i) * (if i = j₀ then c₀ else 1)))
    (hc : c₀ * j = w)
    (hw : rv O w = ((ω * ∏ i, rv O (r i)) / (σ * ∏ i, rv O (s i))) / rv O ε) :
    ω = σ * rv O J := by
  have hR : (∏ i, rv O (r i)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hr i
  have hS : (∏ i, rv O (s i)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hs i
  rw [hJ, Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_ite_eq',
    ite_eq_left (Finset.mem_univ _), show j * (((∏ i, s i) / ∏ i, r i) * c₀) =
    ((∏ i, s i) / ∏ i, r i) * (c₀ * j) by ac_rfl, hc, map_mul, map_mul, hw,
    map_div₀, show rv O (∏ i, r i) = ∏ i, rv O (r i) from map_prod (rv O).toMonoidHom _ _,
    show rv O (∏ i, s i) = ∏ i, rv O (s i) from map_prod (rv O).toMonoidHom _ _]
  field_simp [hR, hS, hσ, hε]

local notation "μL" => IntegrationTCVF.Section4.MuRVObject.lift

/-- Glue full-carrier morphisms over matching finite partitions of the tags. -/
theorem MuRVObject.exists_gluedTotalLiftHom {S : SortedSubstructure M₀} (I : MuVFInputs S)
    {k : ℕ} {U V : MuRVObject M₀ S k} {ι : Type} [Finite ι]
    {D : ι → Set (Fin U.arity → RV0 O)} {E : ι → Set (Fin V.arity → RV0 O)}
    (hD : ∀ i, isRVSet M₀ S (D i)) (hE : ∀ i, isRVSet M₀ S (E i))
    (hDU : ∀ i, D i ⊆ U.carrier) (hEV : ∀ i, E i ⊆ V.carrier)
    (hDd : Pairwise fun i j => Disjoint (D i) (D j))
    (hEd : Pairwise fun i j => Disjoint (E i) (E j))
    (hDc : (⋃ i, D i) = U.carrier) (hEc : (⋃ i, E i) = V.carrier)
    (φ : (Fin U.arity → RV0 O) → Fin V.arity → RV0 O)
    (F : ∀ i, (μL (U.restrict (D i) (hD i) (hDU i))).Hom
      (μL (V.restrict (E i) (hE i) (hEV i))))
    (hF : ∀ i (x : (F i).toEssential.domain),
      ((F i).toEssential.equiv x).val .rv = φ (x.val .rv))
    (hFd : ∀ i, (F i).toEssential.domain = (μL (U.restrict (D i) (hD i) (hDU i))).carrier)
    (hFr : ∀ i, (F i).toEssential.range = (μL (V.restrict (E i) (hE i) (hEV i))).carrier) :
    ∃ G : (μL U).Hom (μL V),
      (∀ x : G.toEssential.domain, (G.toEssential.equiv x).val .rv = φ (x.val .rv)) ∧
      G.toEssential.domain = (μL U).carrier ∧ G.toEssential.range = (μL V).carrier := by
  classical
  let H i := (F i).toEssential
  let dom (i : ι) : Set (SortedAssignment (CanonicalSort O)
      (MixedVariables k (Fin U.arity))) := (H i).domain
  let ran (i : ι) : Set (SortedAssignment (CanonicalSort O)
      (MixedVariables k (Fin V.arity))) := (H i).range
  have hmem (W : MuRVObject M₀ S k) {Q : Set (Fin W.arity → RV0 O)}
      (hQ : isRVSet M₀ S Q) (hQW : Q ⊆ W.carrier)
      (x : SortedAssignment (CanonicalSort O) (MixedVariables k (Fin W.arity))) :
      x ∈ (μL (W.restrict Q hQ hQW)).carrier ↔ x ∈ (μL W).carrier ∧ x .rv ∈ Q := by
    change x ∈ (μL (W.restrict Q hQ hQW)).carrier ↔
      x ∈ IntegrationTCVF.Section4.liftAbove W Q
    have he : IntegrationTCVF.Section4.liftAbove W Q = (μL (W.restrict Q hQ hQW)).carrier :=
      IntegrationTCVF.Section4.liftAbove_eq_restrictTags_carrier W.toRVObject hQ hQW
    exact Iff.of_eq (congrArg (x ∈ ·) he.symm)
  have hdom (i) (x) : x ∈ dom i ↔ x ∈ (μL U).carrier ∧ x .rv ∈ D i :=
    (Iff.of_eq (congrArg (x ∈ ·) (hFd i))).trans (hmem U (hD i) (hDU i) x)
  have hran (i) (x) : x ∈ ran i ↔ x ∈ (μL V).carrier ∧ x .rv ∈ E i :=
    (Iff.of_eq (congrArg (x ∈ ·) (hFr i))).trans (hmem V (hE i) (hEV i) x)
  have hcover (W : MuRVObject M₀ S k) (Q : ι → Set (Fin W.arity → RV0 O))
      (hQ : (⋃ i, Q i) = W.carrier)
      (R : ι → Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin W.arity))))
      (hR : ∀ i x, x ∈ R i ↔ x ∈ (μL W).carrier ∧ x .rv ∈ Q i) :
      (⋃ i, R i) = (μL W).carrier := by
    ext x
    simp only [Set.mem_iUnion, hR]
    refine ⟨fun ⟨_, hx, _⟩ => hx, fun hx => ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp
      (hQ.symm ▸ ((IntegrationTCVF.Section4.MuRVObject.mem_lift_iff W x).mp hx).1)
    exact ⟨i, hx, hi⟩
  have hDc' := hcover U D hDc dom hdom
  have hEc' := hcover V E hEc ran hran
  have hd : Pairwise fun i j => Disjoint (dom i) (dom j) := fun _ _ hij =>
    disjoint_left.mpr fun _ hx hy => disjoint_left.mp (hDd hij) ((hdom _ _).mp hx).2
      ((hdom _ _).mp hy).2
  have hr : Pairwise fun i j => Disjoint (ran i) (ran j) := fun _ _ hij =>
    disjoint_left.mpr fun _ hx hy => disjoint_left.mp (hEd hij) ((hran _ _).mp hx).2
      ((hran _ _).mp hy).2
  let X := ⋃ i, dom i
  let Y := ⋃ i, ran i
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
        (SumVariables (MixedVariables k (Fin U.arity)) (MixedVariables k (Fin V.arity)))) :=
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
  let G : EssentialBijection (M := M₀) (S := S) k (μL U).carrier (μL V).carrier :=
    { IntegrationTCVF.Section3.EssentialBijection.ofEquiv
        (SortedDefinableOver.iUnion fun i => (H i).domain_definable)
        (SortedDefinableOver.iUnion fun i => (H i).range_definable) e hgraph with
      domain_subset := hDc'.le
      range_subset := hEc'.le
      domain_small := (vfDimLT_empty k).mono (Set.sdiff_eq_empty.mpr hDc'.ge).le
      range_small := (vfDimLT_empty k).mono (Set.sdiff_eq_empty.mpr hEc'.ge).le }
  have hform (W : MuRVObject M₀ S k) {Q : Set (Fin W.arity → RV0 O)}
      {hQ : isRVSet M₀ S Q} {hQW : Q ⊆ W.carrier}
      {x : SortedAssignment (CanonicalSort O) (MixedVariables k (Fin W.arity))}
      (hx : x ∈ (μL W).carrier) (hy : x ∈ (μL (W.restrict Q hQ hQW)).carrier) :
      (μL W).form ⟨x, hx⟩ = (μL (W.restrict Q hQ hQW)).form ⟨x, hy⟩ := by
    let t := ObjectLift.tag W.toRVObject ⟨x, hx⟩
    let s := ObjectLift.tag (W.restrict Q hQ hQW).toRVObject ⟨x, hy⟩
    change W.form t = W.form ⟨s.val, hQW s.property⟩
    exact congrArg W.form (Subtype.ext ((ObjectLift.tag_val W.toRVObject ⟨x, hx⟩).trans
      (ObjectLift.tag_val (W.restrict Q hQ hQW).toRVObject ⟨x, hy⟩).symm))
  choose N hN hNk hgen using fun i => (F i).generic
  have hpres : G.Preserves (rv O) (μL U).form (μL V).form := by
    refine ⟨⋃ i, N i, SortedDefinableOver.iUnion hN,
      IntegrationTCVF.Section4.vfDimLT_iUnion I.toVFDimensionInputs hN hNk, ?_⟩
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp x.property
    obtain ⟨J, hJ, hω⟩ := hgen i ⟨x.val, hi⟩ (fun h => hx (mem_iUnion.mpr ⟨i, h⟩))
    refine ⟨J, ?_, ?_⟩
    · obtain ⟨W, g, hW, hxW, hloc, hg⟩ := hJ
      refine ⟨W, g, hW, hxW, fun a ha => ?_, hg⟩
      obtain ⟨h, hrv, hvf⟩ := hloc a ha
      let z : X := ⟨_, mem_iUnion.mpr ⟨i, h⟩⟩
      exact ⟨z.property, (congrFun (he i z h) .rv).trans
        (hrv.trans (congrFun (he i x hi).symm .rv)), (congrFun (he i z h) .vf).trans hvf⟩
    · refine (hform U _ _).trans (hω.trans ?_)
      let y := (H i).equiv ⟨x.val, hi⟩
      have hy := ((hran i y.val).mp y.property).1
      exact congrArg (· * rv O J) ((hform V hy ((H i).range_subset y.property)).symm.trans
        (congrArg (μL V).form (Subtype.ext (he i x hi).symm)))
  refine ⟨⟨G, hpres⟩, ?_, hDc', hEc'⟩
  intro x
  obtain ⟨i, hi⟩ := mem_iUnion.mp x.property
  exact (congrFun (he i x hi) .rv).trans (hF i ⟨x.val, hi⟩)

/-- On a pair of injective projection pieces, an affine lift preserves the forms away
from the pullback of a smaller-dimensional set in the base. -/
private theorem lift_projection_piece {S : SortedSubstructure M₀} (Idim : MuVFInputs S)
    (Pin : PreparationInputs S) (Lin : LiftInputs S)
    (laws : OrdinaryRVProjectionLaws M₀)
    (tsmooth : TorsorGenericSmoothness O M₀) (T : RVValueSection O)
    (separate : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)), isRVSet M₀ S D →
      SeparatedSets (fun _ => True) (fun _ => True)
        {w : (I → O.ValueGroupˣ) × (I → Residue O) | (fun i => T.join (w.1 i) (w.2 i)) ∈ D})
    (rdi : ResidueDifferentialInputs (L := L) O P)
    {F : OrderedFieldTerms L} (hF : InterpretsOrderedFieldTerms (A := K) F)
    {k d m : ℕ} (e f : Fin d ⊕ Fin m ≃ Fin k) (j₀ : Fin m)
    {U V : Set (Fin k → RV0 O)} (hU : isRVSet M₀ S U) (hV : isRVSet M₀ S V)
    (hUnz : ∀ u ∈ U, ∀ i, u i ≠ 0) (hVnz : ∀ v ∈ V, ∀ i, v i ≠ 0)
    (hp : InjOn (fun u => u ∘ e ∘ Sum.inl) U)
    (hq : InjOn (fun v => v ∘ f ∘ Sum.inl) V)
    {Φ : (Fin k → RV0 O) → Fin k → RV0 O} (hΦb : BijOn Φ U V)
    (hΦ : isRVSet M₀ S {w : Fin k ⊕ Fin k → RV0 O |
      w ∘ Sum.inl ∈ U ∧ w ∘ Sum.inr = Φ (w ∘ Sum.inl)})
    {ω σ : (Fin k → RV0 O) → RV0 O} (hωnz : ∀ u ∈ U, ω u ≠ 0)
    (hσnz : ∀ v ∈ V, σ v ≠ 0)
    (hω : isRVSet M₀ S {w : Fin k ⊕ Fin 1 → RV0 O |
      w ∘ Sum.inl ∈ U ∧ w (.inr 0) = ω (w ∘ Sum.inl)})
    (hσ : isRVSet M₀ S {w : Fin k ⊕ Fin 1 → RV0 O |
      w ∘ Sum.inl ∈ V ∧ w (.inr 0) = σ (w ∘ Sum.inl)})
    (hΓ : ∀ u ∈ U, unsignedValue O (ω u) =
      unsignedValue O (σ (Φ u)) * absGammaJacobian O u (Φ u)) :
    ∃ (B : Set (Fin k → RV0 O)) (_ : isRVSet M₀ S B), B ⊆ U ∧ RVDimLT O B d ∧
      ∃ (hC : isRVSet M₀ S (U \ B)) (hD : isRVSet M₀ S (Φ '' (U \ B))),
        ∃ H : (Section4.MuRVObject.lift ((Section4.MuRVObject.ofSet U hU hUnz ω hωnz hω).restrict
          (U \ B) hC sdiff_subset)).Hom
          (Section4.MuRVObject.lift ((Section4.MuRVObject.ofSet V hV hVnz σ hσnz hσ).restrict
            (Φ '' (U \ B)) hD (image_subset_iff.mpr fun _ h => hΦb.mapsTo h.1))),
          (∀ x : H.toEssential.domain, (H.toEssential.equiv x).val .rv = Φ (x.val .rv)) ∧
          H.toEssential.domain =
            (μL ((MuRVObject.ofSet U hU hUnz ω hωnz hω).restrict
              (U \ B) hC sdiff_subset)).carrier ∧
          H.toEssential.range =
            (μL ((MuRVObject.ofSet V hV hVnz σ hσnz hσ).restrict
              (Φ '' (U \ B)) hD (image_subset_iff.mpr fun _ h => hΦb.mapsTo h.1))).carrier := by
  classical
  let p (u : Fin k → RV0 O) := u ∘ e ∘ Sum.inl
  let q (v : Fin k → RV0 O) := v ∘ f ∘ Sum.inl
  let A := p '' U
  let C := q '' V
  let iu := Function.invFunOn p U
  have hiu (u) (hu : u ∈ U) : iu (p u) = u := hp.leftInvOn_invFunOn hu
  let Ψ x := q (Φ (iu x))
  have hΨu (u : Fin k → RV0 O) (hu : u ∈ U) : Ψ (p u) = q (Φ u) := by
    simp only [Ψ, hiu u hu]
  have hΨ := projected_tuple_graph hΦ (e ∘ Sum.inl) (Sum.inr ∘ f ∘ Sum.inl) Ψ hΨu
  have hΨb : BijOn Ψ A C :=
    hq.bijOn_image.comp (hΦb.comp (hp.bijOn_image.invOn_invFunOn.symm.bijOn
      hp.bijOn_image.surjOn.mapsTo_invFunOn hp.bijOn_image.mapsTo))
  have hA : isRVSet M₀ S A := isRVSet_image_of_graph (isoLift_projection_graph _ hU)
  have hC : isRVSet M₀ S C := isRVSet_image_of_graph (isoLift_projection_graph _ hV)
  have hAnz : ∀ x ∈ A, ∀ i, x i ≠ 0 := fun _ ⟨u, hu, he⟩ i => he ▸ hUnz u hu (e (.inl i))
  have hCnz : ∀ x ∈ C, ∀ i, x i ≠ 0 := fun _ ⟨v, hv, he⟩ i => he ▸ hVnz v hv (f (.inl i))
  obtain ⟨g, hg, hgl, hgb⟩ := exists_definable_lift Lin Pin.minusOne Pin.fieldTerms hA hC hAnz
    hCnz (hΨb.equiv Ψ) ((definable_tuple_graph _ Ψ fun _ => rfl).mpr hΨ)
  obtain ⟨B', hB', hB'd, N, hN, hNd, hγ⟩ :=
    IntegrationTCVF.Section4.exists_gammaJacobian_eq Idim laws tsmooth T separate rdi hF
      hA hC hAnz hCnz hΨb hΨ hg hgb hgl

  let r₀ (x : Fin d → RV0 O) : Fin m → RV0 O := iu x ∘ e ∘ Sum.inr
  let s₀ (x : Fin d → RV0 O) : Fin m → RV0 O := Φ (iu x) ∘ f ∘ Sum.inr
  have hr₀ (u : Fin k → RV0 O) (hu : u ∈ U) :
      r₀ (p u) = u ∘ e ∘ Sum.inr := by simp only [r₀, hiu u hu]
  have hs₀ (u : Fin k → RV0 O) (hu : u ∈ U) :
      s₀ (p u) = Φ u ∘ f ∘ Sum.inr := by simp only [s₀, hiu u hu]
  obtain ⟨r, hr, hrrv⟩ := exists_definable_completion Lin hA r₀
    (projected_tuple_graph hΦ (e ∘ Sum.inl) (Sum.inl ∘ e ∘ Sum.inr) r₀ hr₀)
  obtain ⟨s, hs, hsrv⟩ := exists_definable_completion Lin hA s₀
    (projected_tuple_graph hΦ (e ∘ Sum.inl) (Sum.inr ∘ f ∘ Sum.inr) s₀ hs₀)
  have hrep {a : Fin d → K} {u : Fin k → RV0 O} (hu : u ∈ U) (ha : rv O ∘ a = p u) :
      (∀ j, rv O (r a j) = u (e (.inr j))) ∧
      (∀ j, rv O (s a j) = Φ u (f (.inr j))) := by
    have h : rv O ∘ a ∈ A := ha.symm ▸ mem_image_of_mem p hu
    exact ⟨fun j => by simpa only [ha, hr₀ u hu, Function.comp_apply] using congrFun (hrrv a h) j,
      fun j => by simpa only [ha, hs₀ u hu, Function.comp_apply] using congrFun (hsrv a h) j⟩
  let ε : K := ((Equiv.Perm.sign (f.symm.trans e) : ℤ) : K)
  obtain ⟨hεbase, hεval, hεnz⟩ := isoLift_sign_spec Pin (Equiv.Perm.sign (f.symm.trans e))
  let weight (u : Fin k → RV0 O) : RV0 O :=
    (ω u * ∏ i, u (e (.inr i))) / (σ (Φ u) * ∏ i, Φ u (f (.inr i))) / rv O ε
  let w (x : Fin d → RV0 O) : Fin 1 → RV0 O := fun _ => weight (iu x)
  have hw (u : Fin k → RV0 O) (hu : u ∈ U) : w (p u) 0 = weight u := by
    simp only [w, hiu u hu]
  have hwnz (u : Fin k → RV0 O) (hu : u ∈ U) : weight u ≠ 0 :=
    isoLift_adjusted_ne_zero e f u (Φ u) (hUnz u hu) (hVnz _ (hΦb.mapsTo hu))
      (hωnz u hu) (hσnz _ (hΦb.mapsTo hu)) hεnz
  obtain ⟨Ew, hEw, hEwrv⟩ := exists_definable_completion Lin hA w
    (projected_weight_graph hΦ hΦb.mapsTo hω hσ e f hεbase w hw)
  obtain ⟨c₀, hc₀, hval₀, hcor⟩ := exists_definable_unitSlope hF hg hEw
  let c (x : Fin d → K) (j : Fin m) := (s x j / r x j) * (if j = j₀ then c₀ x else 1)
  let b (x : Fin d → K) (j : Fin m) := s x j - c x j * r x j
  let G := affineLift e f g c b
  have hc := mixedPred_correctedSlope hF j₀ hr hs hc₀
  have hG := mixedPred_affineLift hF e f (c := c) (b := b) hg hc
    (mixedPred_affineIntercept hF hr hs hc)
  have hscale (x : Fin d → K) (hx : rv O ∘ x ∈ A) (j : Fin m) :
      O.valuation (c x j) * O.valuation (r x j) = O.valuation (s x j) := by
    obtain ⟨u, hu, he⟩ := hx
    have hv := (map_ne_zero O.valuation).mpr
      ((map_ne_zero (rv O)).mp ((hrep hu he.symm).1 j ▸ hUnz u hu _))
    dsimp only [c]
    rw [map_mul, map_div₀, show O.valuation (if j = j₀ then c₀ x else 1) = 1 by
      split <;> simp [hval₀], mul_one, div_mul_cancel₀ _ hv]
  obtain ⟨hGb, hGrv⟩ := affineLift_bijOn e f rfl rfl hq hUnz hVnz hΦb.mapsTo hgb
    (fun x u hu ha => (hgl x (ha.symm ▸ mem_image_of_mem p hu)).trans
      ((congrArg Ψ ha).trans (hΨu u hu)))
    r s c (fun _ _ hu ha => (hrep hu ha).1) (fun _ _ hu ha => (hrep hu ha).2) hscale

  let B := {u | u ∈ U ∧ p u ∈ B'}
  have hB : isRVSet M₀ S B := isRVSet_inter hU (isRVSet_precomp (e ∘ Sum.inl) hB')
  have hgood : isRVSet M₀ S (U \ B) := isRVSet_inter hU (isRVSet_compl hB)
  have hgΦ := restrict_tuple_graph hΦ hgood sdiff_subset
  have htgt := isRVSet_image_of_graph hgΦ
  let π : Fin d ↪ Fin k := ⟨e ∘ Sum.inl, e.injective.comp Sum.inl_injective⟩
  have hsub := (hΦb.mapsTo.mono_left (sdiff_subset : U \ B ⊆ U)).image_subset
  refine ⟨B, hB, inter_subset_left,
    isoLift_projection_preimage_dim laws (e ∘ Sum.inl) hU hB' hp hB'd, hgood, htgt, ?_⟩
  refine ⟨Section4.liftHom Idim hgood htgt (fun u hu => hUnz u hu.1)
    (fun v hv => hVnz v (hsub hv))
    (fun u hu => hωnz u hu.1)
    (fun v hv => hσnz v (hsub hv))
    (restrict_volume_graph hω hgood sdiff_subset)
    (restrict_volume_graph hσ htgt hsub)
    hG hgΦ (bijOn_lift_image hΦb hGb hGrv sdiff_subset)
    (fun a ha => hGrv a ha.1) ((MixedPred.of_set hN).comap π π).to_set
    (vfDimLT_projected π hNd) ?_, fun _ => rfl, rfl, rfl⟩
  intro a ha haN J hJ
  let x := a ∘ e ∘ Sum.inl
  let u := rv O ∘ a
  have hx : rv O ∘ x ∈ A := mem_image_of_mem p ha.1
  obtain ⟨j, hj, hdet⟩ := hasVFJacobianAt_affineLift e f g c b a hJ
  have hE : rv O (Ew x 0) = weight u := (congrFun (hEwrv x hx) 0).trans (hw u ha.1)
  have heval : O.valuation (Ew x 0) = absGammaJacobian O (p u) (q (Φ u)) := by
    rw [← unsignedValue_rv, hE]
    exact isoLift_unsignedValue_adjusted e f u (Φ u) (hUnz u ha.1)
      (hVnz _ (hΦb.mapsTo ha.1)) (hσnz _ (hΦb.mapsTo ha.1))
      ((unsignedValue_rv O ε).trans hεval) (hΓ u ha.1)
  have hjval : O.valuation j = absGammaJacobian O (p u) (q (Φ u)) := by
    rw [← hΨu u ha.1, ← unsignedValue_rv]
    exact hγ x hx (fun h => ha.2 ⟨ha.1, h⟩) haN j hj
  have hce := hcor x j hj ((map_ne_zero (rv O)).mp (hE.symm ▸ hwnz u ha.1))
    (hjval.trans heval.symm)
  have ⟨hrv, hsv⟩ := hrep (a := x) (u := u) ha.1 rfl
  refine correctedJacobian_weight j₀ (r x) (s x) (fun i => hrv i ▸ hUnz u ha.1 _)
    (fun i => hsv i ▸ hVnz _ (hΦb.mapsTo ha.1) _) (hσnz _ (hΦb.mapsTo ha.1)) hεnz
    hdet hce (hE.trans ?_)
  simp only [weight, hrv, hsv, u, ε]

/-- Glue two lifts over a cut and its image. -/
private theorem exists_lift_of_cut {S : SortedSubstructure M₀} (I : MuVFInputs S)
    {k : ℕ} {U V : MuRVObject M₀ S k} {A C : Set (Fin U.arity → RV0 O)}
    (hA : isRVSet M₀ S A) (hC : isRVSet M₀ S C)
    (hAU : A ⊆ U.carrier) (hCU : C ⊆ U.carrier) (hdisj : Disjoint A C)
    (hcover : A ∪ C = U.carrier)
    {φ : (Fin U.arity → RV0 O) → Fin V.arity → RV0 O}
    (hφ : BijOn φ U.carrier V.carrier)
    (hB : isRVSet M₀ S (φ '' A)) (hD : isRVSet M₀ S (φ '' C))
    (f : (Section4.MuRVObject.lift (U.restrict A hA hAU)).Hom
      (Section4.MuRVObject.lift (V.restrict (φ '' A) hB (hφ.mapsTo.mono_left hAU).image_subset)))
    (g : (Section4.MuRVObject.lift (U.restrict C hC hCU)).Hom
      (Section4.MuRVObject.lift (V.restrict (φ '' C) hD (hφ.mapsTo.mono_left hCU).image_subset)))
    (hf : ∀ x : f.toEssential.domain, (f.toEssential.equiv x).val .rv = φ (x.val .rv))
    (hg : ∀ x : g.toEssential.domain, (g.toEssential.equiv x).val .rv = φ (x.val .rv))
    (hfd : f.toEssential.domain = (μL (U.restrict A hA hAU)).carrier)
    (hfr : f.toEssential.range =
      (μL (V.restrict (φ '' A) hB (hφ.mapsTo.mono_left hAU).image_subset)).carrier)
    (hgd : g.toEssential.domain = (μL (U.restrict C hC hCU)).carrier)
    (hgr : g.toEssential.range =
      (μL (V.restrict (φ '' C) hD (hφ.mapsTo.mono_left hCU).image_subset)).carrier) :
    ∃ F : (Section4.MuRVObject.lift U).Hom (Section4.MuRVObject.lift V),
      (∀ x : F.toEssential.domain, (F.toEssential.equiv x).val .rv = φ (x.val .rv)) ∧
      F.toEssential.domain = (μL U).carrier ∧ F.toEssential.range = (μL V).carrier := by
  let P (i : Bool) := cond i C A
  let Q (i : Bool) := cond i (φ '' C) (φ '' A)
  have hP (i : Bool) : isRVSet M₀ S (P i) := by cases i; exact hA; exact hC
  have hQ (i : Bool) : isRVSet M₀ S (Q i) := by cases i; exact hB; exact hD
  have hPU (i : Bool) : P i ⊆ U.carrier := by cases i; exact hAU; exact hCU
  have hQV (i : Bool) : Q i ⊆ V.carrier := by
    cases i
    · exact (hφ.mapsTo.mono_left hAU).image_subset
    · exact (hφ.mapsTo.mono_left hCU).image_subset
  have hPair {α : Type u} {X Y : Set α} (h : Disjoint X Y) :
      Pairwise fun i j : Bool => Disjoint (cond i Y X) (cond j Y X) := by
    intro i j hij
    cases i <;> cases j <;> first | exact (hij rfl).elim | exact h | exact h.symm
  have hUnion {α : Type u} (X Y : Set α) : (⋃ i : Bool, cond i Y X) = X ∪ Y := by
    ext a
    constructor
    · intro ha
      obtain ⟨i, hi⟩ := mem_iUnion.mp ha
      cases i
      · exact Or.inl hi
      · exact Or.inr hi
    · rintro (ha | ha)
      · exact mem_iUnion.mpr ⟨false, ha⟩
      · exact mem_iUnion.mpr ⟨true, ha⟩
  let FG (i : Bool) : (Section4.MuRVObject.lift (U.restrict (P i) (hP i) (hPU i))).Hom
      (Section4.MuRVObject.lift (V.restrict (Q i) (hQ i) (hQV i))) := by
    cases i
    · exact f
    · exact g
  have hcut := Section4.image_cut hφ hAU hCU hdisj hcover
  have hQc : (⋃ i, Q i) = V.carrier := (hUnion (φ '' A) (φ '' C)).trans hcut.2
  refine IntegrationTCVF.Section4.MuRVObject.exists_gluedTotalLiftHom I
    (U := U) (V := V) (ι := Bool) hP hQ hPU hQV (hPair hdisj) (hPair hcut.1)
    ((hUnion A C).trans hcover) hQc φ FG ?_ ?_ ?_
  · intro i
    cases i
    · exact hf
    · exact hg
  · intro i
    cases i
    · exact hfd
    · exact hgd
  · intro i
    cases i
    · exact hfr
    · exact hgr

/-- Below the ambient dimension, the everywhere identity suffices to lift a morphism. -/
private theorem exists_lift_of_small {S : SortedSubstructure M₀} (Idim : MuVFInputs S)
    (Pin : PreparationInputs S) (Lin : LiftInputs S)
    (laws : OrdinaryRVProjectionLaws M₀)
    (tsmooth : TorsorGenericSmoothness O M₀) (T : RVValueSection O)
    (separate : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)), isRVSet M₀ S D →
      SeparatedSets (fun _ => True) (fun _ => True)
        {w : (I → O.ValueGroupˣ) × (I → Residue O) | (fun i => T.join (w.1 i) (w.2 i)) ∈ D})
    (rdi : ResidueDifferentialInputs (L := L) O P)
    {F : OrderedFieldTerms L} (hF : InterpretsOrderedFieldTerms (A := K) F)
    {k n : ℕ} (hn : n ≤ k)
    {U V : Set (Fin k → RV0 O)} (hU : isRVSet M₀ S U) (hV : isRVSet M₀ S V)
    (hUnz : ∀ u ∈ U, ∀ i, u i ≠ 0) (hVnz : ∀ v ∈ V, ∀ i, v i ≠ 0)
    {Φ : (Fin k → RV0 O) → Fin k → RV0 O} (hΦb : BijOn Φ U V)
    (hΦ : isRVSet M₀ S {w : Fin k ⊕ Fin k → RV0 O |
      w ∘ Sum.inl ∈ U ∧ w ∘ Sum.inr = Φ (w ∘ Sum.inl)})
    {ω σ : (Fin k → RV0 O) → RV0 O} (hωnz : ∀ u ∈ U, ω u ≠ 0)
    (hσnz : ∀ v ∈ V, σ v ≠ 0)
    (hω : isRVSet M₀ S {w : Fin k ⊕ Fin 1 → RV0 O |
      w ∘ Sum.inl ∈ U ∧ w (.inr 0) = ω (w ∘ Sum.inl)})
    (hσ : isRVSet M₀ S {w : Fin k ⊕ Fin 1 → RV0 O |
      w ∘ Sum.inl ∈ V ∧ w (.inr 0) = σ (w ∘ Sum.inl)})
    (hΓ : ∀ u ∈ U, unsignedValue O (ω u) =
      unsignedValue O (σ (Φ u)) * absGammaJacobian O u (Φ u)) (hdim : RVDimLT O U n) :
    ∃ H : (Section4.MuRVObject.lift (Section4.MuRVObject.ofSet U hU hUnz ω hωnz hω)).Hom
        (Section4.MuRVObject.lift (Section4.MuRVObject.ofSet V hV hVnz σ hσnz hσ)),
      (∀ x : H.toEssential.domain, (H.toEssential.equiv x).val .rv = Φ (x.val .rv)) ∧
      H.toEssential.domain = (μL (MuRVObject.ofSet U hU hUnz ω hωnz hω)).carrier ∧
      H.toEssential.range = (μL (MuRVObject.ofSet V hV hVnz σ hσnz hσ)).carrier := by
  classical
  induction n generalizing U V with
  | zero =>
    have hUe := eq_empty_of_rvDimLT_zero hdim
    have hVe : V = ∅ := by rw [← hΦb.image_eq, hUe, Set.image_empty]
    let D (_ : Empty) : Set (Fin k → RV0 O) := ∅
    have hD (i : Empty) : isRVSet M₀ S (D i) := i.elim
    exact IntegrationTCVF.Section4.MuRVObject.exists_gluedTotalLiftHom Idim (ι := Empty)
      (U := Section4.MuRVObject.ofSet U hU hUnz ω hωnz hω)
      (V := Section4.MuRVObject.ofSet V hV hVnz σ hσnz hσ)
      hD hD (fun i => i.elim) (fun i => i.elim)
      (fun i => i.elim) (fun i => i.elim)
      (by change (⋃ i, D i) = U; simpa [D] using hUe.symm)
      (by change (⋃ i, D i) = V; simpa [D] using hVe.symm)
      Φ (fun i => i.elim) (fun i => i.elim) (fun i => i.elim) (fun i => i.elim)
  | succ d ih =>
    have hd : d ≤ k := by omega
    obtain ⟨N, M, A, p, q, hA, disj, cover, hinj⟩ :=
      isoLift_paired_partition Lin laws hd hU hV hΦb hΦ hdim
    let B (i : Fin N × Fin M) := Φ '' A i
    have hAU (i) : A i ⊆ U := cover ▸ subset_iUnion A i
    have hBV i := (hΦb.mapsTo.mono_left (hAU i)).image_subset
    have hΦi (i) := restrict_tuple_graph hΦ (hA i) (hAU i)
    have hB (i) : isRVSet M₀ S (B i) := isRVSet_image_of_graph (hΦi i)
    have hBc : ⋃ i, B i = V := by simp only [B, ← image_iUnion, cover, hΦb.image_eq]
    have hBd : Pairwise fun i j => Disjoint (B i) (B j) :=
      fun i j hij => (disj hij).image hΦb.injOn (hAU i) (hAU j)
    let UA i := (MuRVObject.ofSet U hU hUnz ω hωnz hω).restrict (A i) (hA i) (hAU i)
    let VB i := (MuRVObject.ofSet V hV hVnz σ hσnz hσ).restrict (B i) (hB i) (hBV i)
    suffices ∀ i, ∃ H : (μL (UA i)).Hom (μL (VB i)),
        (∀ x : H.toEssential.domain, (H.toEssential.equiv x).val .rv = Φ (x.val .rv)) ∧
        H.toEssential.domain = (μL (UA i)).carrier ∧
        H.toEssential.range = (μL (VB i)).carrier by
      choose H hH hd hr using this
      exact IntegrationTCVF.Section4.MuRVObject.exists_gluedTotalLiftHom Idim hA hB hAU hBV
        disj hBd cover hBc Φ H hH hd hr
    intro i
    have hAi := fun u hu => hUnz u (hAU i hu)
    have hBi := fun v hv => hVnz v (hBV i hv)
    have hωi := restrict_volume_graph hω (hA i) (hAU i)
    have hσi := restrict_volume_graph hσ (hB i) (hBV i)
    have hωni := fun u hu => hωnz u (hAU i hu)
    have hσni := fun v hv => hσnz v (hBV i hv)
    let U₀ := MuRVObject.ofSet (A i) (hA i) hAi ω hωni hωi
    let V₀ := MuRVObject.ofSet (B i) (hB i) hBi σ hσni hσi
    have hΦbi : BijOn Φ (A i) (B i) := (hΦb.injOn.mono (hAU i)).bijOn_image
    obtain ⟨e, he⟩ := exists_coordinate_enumeration (p i.1)
    obtain ⟨f, hf⟩ := exists_coordinate_enumeration (q i.2)
    let j : Fin (k - d) := ⟨0, by omega⟩
    obtain ⟨D, hD, hDA, hDd, hgood, htgt, H, hH, hHd, hHr⟩ :=
      lift_projection_piece Idim Pin Lin laws
      tsmooth T separate rdi hF e f j (hA i) (hB i) hAi hBi
      (by simpa only [Function.comp_def, he] using (hinj i).1)
      (by simpa only [Function.comp_def, hf] using (hinj i).2)
      hΦbi (hΦi i) hωni hσni hωi hσi (fun u hu => hΓ u (hAU i hu))
    have hDΦ := restrict_tuple_graph (hΦi i) hD hDA
    have hE := isRVSet_image_of_graph hDΦ
    have hEB : Φ '' D ⊆ B i := image_mono hDA
    obtain ⟨G, hG, hGd, hGr⟩ :=
      ih hd hD hE (fun u hu => hAi u (hDA hu)) (fun v hv => hBi v (hEB hv))
      (hΦbi.injOn.mono hDA).bijOn_image hDΦ
      (fun u hu => hωni u (hDA hu)) (fun v hv => hσni v (hEB hv))
      (restrict_volume_graph hωi hD hDA) (restrict_volume_graph hσi hE hEB)
      (fun u hu => hΓ u (hAU i (hDA hu))) hDd
    exact exists_lift_of_cut (U := U₀) (V := V₀) Idim hgood hD sdiff_subset hDA
      disjoint_sdiff_left (sdiff_union_of_subset hDA) hΦbi htgt hE H G hH hG hHd hHr hGd hGr

/-- A morphism between identity-labelled objects lifts on the whole carrier. -/
theorem MuRVObject.Hom.existsTotalLiftOfSet {S : SortedSubstructure M₀} (Idim : MuVFInputs S)
    (Pin : PreparationInputs (L := L) (P := P) S) (Lin : LiftInputs S)
    (laws : OrdinaryRVProjectionLaws M₀)
    (tsmooth : TorsorGenericSmoothness O M₀) (T : RVValueSection O)
    (separate : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)), isRVSet M₀ S D →
      SeparatedSets (fun _ => True) (fun _ => True)
        {w : (I → O.ValueGroupˣ) × (I → Residue O) | (fun i => T.join (w.1 i) (w.2 i)) ∈ D})
    (rdi : ResidueDifferentialInputs (L := L) O P)
    {F : OrderedFieldTerms L} (hF : InterpretsOrderedFieldTerms (A := K) F) {k : ℕ}
    {U V : Set (Fin k → RV0 O)} {hU : isRVSet M₀ S U} {hV : isRVSet M₀ S V}
    {hUnz : ∀ x ∈ U, ∀ i, x i ≠ 0} {hVnz : ∀ x ∈ V, ∀ i, x i ≠ 0}
    {ω σ : (Fin k → RV0 O) → RV0 O} {hωnz : ∀ x ∈ U, ω x ≠ 0} {hσnz : ∀ x ∈ V, σ x ≠ 0}
    {hω : isRVSet M₀ S
      {w : Fin k ⊕ Fin 1 → RV0 O | w ∘ Sum.inl ∈ U ∧ w (.inr 0) = ω (w ∘ Sum.inl)}}
    {hσ : isRVSet M₀ S
      {w : Fin k ⊕ Fin 1 → RV0 O | w ∘ Sum.inl ∈ V ∧ w (.inr 0) = σ (w ∘ Sum.inl)}}
    (Fm : (IntegrationTCVF.Section4.MuRVObject.ofSet U hU hUnz ω hωnz hω).Hom
      (IntegrationTCVF.Section4.MuRVObject.ofSet V hV hVnz σ hσnz hσ)) :
    ∃ H : (μL (IntegrationTCVF.Section4.MuRVObject.ofSet U hU hUnz ω hωnz hω)).Hom
        (μL (IntegrationTCVF.Section4.MuRVObject.ofSet V hV hVnz σ hσnz hσ)),
      (∀ x : H.toEssential.domain,
        (H.toEssential.equiv x).val .rv = IntegrationTCVF.Section4.rvHomMap Fm (x.val .rv)) ∧
      H.toEssential.domain =
        (μL (IntegrationTCVF.Section4.MuRVObject.ofSet U hU hUnz ω hωnz hω)).carrier ∧
      H.toEssential.range =
        (μL (IntegrationTCVF.Section4.MuRVObject.ofSet V hV hVnz σ hσnz hσ)).carrier := by
  classical
  let Φ := IntegrationTCVF.Section4.rvHomMap Fm
  have hΦU (u : U) : Φ u.val = (Fm.toEquiv u).val :=
    IntegrationTCVF.Section4.rvHomMap_of_mem Fm u.property
  have hΦ := IntegrationTCVF.Section4.rvHomMap_graph Fm
  have hΦb := IntegrationTCVF.Section4.rvHomMap_bijOn Fm
  have hΓ (u : Fin k → RV0 O) (hu : u ∈ U) : unsignedValue O (ω u) =
      unsignedValue O (σ (Φ u)) * absGammaJacobian O u (Φ u) :=
    hΦU ⟨u, hu⟩ ▸ Fm.everywhere ⟨u, hu⟩
  let U₀ := IntegrationTCVF.Section4.MuRVObject.ofSet U hU hUnz ω hωnz hω
  let V₀ := IntegrationTCVF.Section4.MuRVObject.ofSet V hV hVnz σ hσnz hσ
  obtain ⟨g, hg, hrv, hgb⟩ := IntegrationTCVF.Section4.exists_definable_lift
    Lin Pin.minusOne Pin.fieldTerms hU hV hUnz hVnz Fm.toEquiv Fm.definable
  obtain ⟨B, hB, hBk, hBJ⟩ :=
    IntegrationTCVF.Section4.MuRVObject.Hom.lift_jacobian laws tsmooth T separate rdi hF Fm g hg hrv
  have hgl (a : Fin k → K) (ha : rv O ∘ a ∈ U) := (hrv a ha).trans (hΦU ⟨_, ha⟩).symm
  let A := U \ B
  let C := U ∩ B
  have hA : isRVSet M₀ S A := isRVSet_inter hU (isRVSet_compl hB)
  have hC : isRVSet M₀ S C := isRVSet_inter hU hB
  have hAU : A ⊆ U := sdiff_subset
  have hCU : C ⊆ U := inter_subset_left
  have hAΦ := IntegrationTCVF.Section4.restrict_tuple_graph hΦ hA hAU
  have hCΦ := IntegrationTCVF.Section4.restrict_tuple_graph hΦ hC hCU
  have hAi := isRVSet_image_of_graph hAΦ
  have hCi := isRVSet_image_of_graph hCΦ
  have hAV := (hΦb.mapsTo.mono_left hAU).image_subset
  have hCV := (hΦb.mapsTo.mono_left hCU).image_subset
  have hdisj : Disjoint A C := disjoint_sdiff_left.mono_right inter_subset_right
  have hcov : A ∪ C = U := sdiff_union_inter U B
  have hCd := RVDimLT.mono O hBk (inter_subset_right : C ⊆ B)
  obtain ⟨G, hG, hGd, hGr⟩ :=
    IntegrationTCVF.Section4.exists_lift_of_small Idim Pin Lin laws tsmooth T separate rdi hF
      le_rfl hC hCi
      (fun u hu => hUnz u (hCU hu)) (fun v hv => hVnz v (hCV hv))
      (hΦb.injOn.mono hCU).bijOn_image hCΦ
      (fun u hu => hωnz u (hCU hu)) (fun v hv => hσnz v (hCV hv))
      (IntegrationTCVF.Section4.restrict_volume_graph hω hC hCU)
      (IntegrationTCVF.Section4.restrict_volume_graph hσ hCi hCV)
      (fun u hu => hΓ u (hCU hu)) hCd
  refine IntegrationTCVF.Section4.exists_lift_of_cut (U := U₀) (V := V₀)
    Idim hA hC hAU hCU hdisj hcov hΦb hAi hCi ?_ G ?_ hG ?_ ?_ hGd hGr
  · exact IntegrationTCVF.Section4.liftHom Idim hA hAi (fun x hx => hUnz x (hAU hx))
      (fun x hx => hVnz x (hAV hx))
      (fun x hx => hωnz x (hAU hx)) (fun x hx => hσnz x (hAV hx))
      (IntegrationTCVF.Section4.restrict_volume_graph hω hA hAU)
      (IntegrationTCVF.Section4.restrict_volume_graph hσ hAi hAV)
      hg hAΦ (IntegrationTCVF.Section4.bijOn_lift_image hΦb hgb hgl hAU)
      (fun a ha => hgl a (hAU ha))
      (N₀ := ∅) ⟨.falsum, fun _ => Iff.rfl⟩ (vfDimLT_empty k) (by
        intro a ha _ J hJ
        obtain ⟨J₀, hJ₀, he⟩ := hBJ a (hAU ha) ha.2
        rw [IntegrationTCVF.Section4.hasVFJacobianAt_unique hJ hJ₀]
        exact he.trans (congrArg (fun v : Fin k → RV0 O => σ v * rv O J₀)
          (hΦU ⟨_, hAU ha⟩).symm))
  · intro x; rfl
  · rfl
  · rfl

/-- A morphism between identity-labelled objects lifts with the prescribed tag map. -/
theorem MuRVObject.Hom.existsLiftOfSet {S : SortedSubstructure M₀} (Idim : MuVFInputs S)
    (Pin : PreparationInputs (L := L) (P := P) S) (Lin : LiftInputs S)
    (laws : OrdinaryRVProjectionLaws M₀)
    (tsmooth : TorsorGenericSmoothness O M₀) (T : RVValueSection O)
    (separate : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)), isRVSet M₀ S D →
      SeparatedSets (fun _ => True) (fun _ => True)
        {w : (I → O.ValueGroupˣ) × (I → Residue O) | (fun i => T.join (w.1 i) (w.2 i)) ∈ D})
    (rdi : ResidueDifferentialInputs (L := L) O P)
    {F : OrderedFieldTerms L} (hF : InterpretsOrderedFieldTerms (A := K) F) {k : ℕ}
    {U V : Set (Fin k → RV0 O)} {hU : isRVSet M₀ S U} {hV : isRVSet M₀ S V}
    {hUnz : ∀ x ∈ U, ∀ i, x i ≠ 0} {hVnz : ∀ x ∈ V, ∀ i, x i ≠ 0}
    {ω σ : (Fin k → RV0 O) → RV0 O} {hωnz : ∀ x ∈ U, ω x ≠ 0} {hσnz : ∀ x ∈ V, σ x ≠ 0}
    {hω : isRVSet M₀ S
      {w : Fin k ⊕ Fin 1 → RV0 O | w ∘ Sum.inl ∈ U ∧ w (.inr 0) = ω (w ∘ Sum.inl)}}
    {hσ : isRVSet M₀ S
      {w : Fin k ⊕ Fin 1 → RV0 O | w ∘ Sum.inl ∈ V ∧ w (.inr 0) = σ (w ∘ Sum.inl)}}
    (Fm : (Section4.MuRVObject.ofSet U hU hUnz ω hωnz hω).Hom
      (Section4.MuRVObject.ofSet V hV hVnz σ hσnz hσ)) :
    ∃ H : (Section4.MuRVObject.lift (Section4.MuRVObject.ofSet U hU hUnz ω hωnz hω)).Hom
        (Section4.MuRVObject.lift (Section4.MuRVObject.ofSet V hV hVnz σ hσnz hσ)),
      ∀ x : H.toEssential.domain,
        (H.toEssential.equiv x).val .rv = Section4.rvHomMap Fm (x.val .rv) := by
  obtain ⟨H, hH, _, _⟩ := IntegrationTCVF.Section4.MuRVObject.Hom.existsTotalLiftOfSet
    Idim Pin Lin laws tsmooth T separate rdi hF Fm
  exact ⟨H, hH⟩

/-- **Lemma 4.24 for the identity labels** (without the relatively unary and proper parts):
isomorphic objects of `μRV[k]` with the identity labels have lifts with the same class in
`K₊ μVF[k]`. -/
theorem MuRVObject.lpcls_lift_eq_ofSet {S : SortedSubstructure M₀} (Idim : MuVFInputs S)
    (Pin : PreparationInputs (L := L) (P := P) S) (Lin : LiftInputs S)
    (laws : OrdinaryRVProjectionLaws M₀)
    (tsmooth : TorsorGenericSmoothness O M₀) (T : RVValueSection O)
    (separate : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)), isRVSet M₀ S D →
      SeparatedSets (fun _ => True) (fun _ => True)
        {w : (I → O.ValueGroupˣ) × (I → Residue O) | (fun i => T.join (w.1 i) (w.2 i)) ∈ D})
    (rdi : ResidueDifferentialInputs (L := L) O P)
    {F : OrderedFieldTerms L} (hF : InterpretsOrderedFieldTerms (A := K) F) {k : ℕ}
    (U V : Set (Fin k → RV0 O)) (hU : isRVSet M₀ S U) (hV : isRVSet M₀ S V)
    (hUnz : ∀ x ∈ U, ∀ i, x i ≠ 0) (hVnz : ∀ x ∈ V, ∀ i, x i ≠ 0)
    (ω σ : (Fin k → RV0 O) → RV0 O) (hωnz : ∀ x ∈ U, ω x ≠ 0) (hσnz : ∀ x ∈ V, σ x ≠ 0)
    (hω : isRVSet M₀ S
      {w : Fin k ⊕ Fin 1 → RV0 O | w ∘ Sum.inl ∈ U ∧ w (.inr 0) = ω (w ∘ Sum.inl)})
    (hσ : isRVSet M₀ S
      {w : Fin k ⊕ Fin 1 → RV0 O | w ∘ Sum.inl ∈ V ∧ w (.inr 0) = σ (w ∘ Sum.inl)})
    (h : (MuRVObject.ofSet U hU hUnz ω hωnz hω).Isomorphic
      (MuRVObject.ofSet V hV hVnz σ hσnz hσ)) :
    (muVFLevels O L P S).lpcls (MuRVObject.lift (MuRVObject.ofSet U hU hUnz ω hωnz hω)) =
      (muVFLevels O L P S).lpcls (MuRVObject.lift (MuRVObject.ofSet V hV hVnz σ hσnz hσ)) := by
  obtain ⟨Fm⟩ := h
  obtain ⟨H, _⟩ :=
    Section4.MuRVObject.Hom.existsLiftOfSet Idim Pin Lin laws tsmooth T separate rdi hF Fm
  exact GradedScissors.lpcls_eq_of_iso (C := Section4.muVFLevels O L P S) ⟨H⟩

/-- **Lemma 4.24** (without the relatively unary and proper parts): isomorphic objects of
`μRV[k]` have lifts with the same class in `K₊ μVF[k]`. -/
theorem MuRVObject.lpcls_lift_eq {S : SortedSubstructure M₀} (Idim : MuVFInputs S)
    (Pin : PreparationInputs (L := L) (P := P) S) (Lin : LiftInputs S)
    (laws : OrdinaryRVProjectionLaws M₀)
    (tsmooth : TorsorGenericSmoothness O M₀) (T : RVValueSection O)
    (separate : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)), isRVSet M₀ S D →
      SeparatedSets (fun _ => True) (fun _ => True)
        {w : (I → O.ValueGroupˣ) × (I → Residue O) | (fun i => T.join (w.1 i) (w.2 i)) ∈ D})
    (rdi : ResidueDifferentialInputs (L := L) O P)
    {F : OrderedFieldTerms L} (hF : InterpretsOrderedFieldTerms (A := K) F) {k : ℕ}
    (U V : MuRVObject M₀ S k) (h : U.Isomorphic V) :
    (muVFLevels O L P S).lpcls (MuRVObject.lift U) =
      (muVFLevels O L P S).lpcls (MuRVObject.lift V) :=
  IntegrationTCVF.Section4.MuRVObject.lpcls_lift_eq_of_identity Idim laws tsmooth T separate
    (MuRVObject.lpcls_lift_eq_ofSet Idim Pin Lin laws tsmooth T separate rdi hF) U V h

/-- **Corollary 4.28** (first half): the lifting map induces a homomorphism of Grothendieck
semigroups `K₊ μRV[k] → K₊ μVF[k]`, `[U] ↦ [μL U]`, and it is surjective. -/
theorem corollary_4_28 {S : SortedSubstructure M₀} (Idim : MuVFInputs S)
    (Pin : PreparationInputs (L := L) (P := P) S) (Lin : LiftInputs S)
    (laws : OrdinaryRVProjectionLaws M₀)
    (tsmooth : TorsorGenericSmoothness O M₀) (T : RVValueSection O)
    (separate : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)), isRVSet M₀ S D →
      SeparatedSets (fun _ => True) (fun _ => True)
        {w : (I → O.ValueGroupˣ) × (I → Residue O) | (fun i => T.join (w.1 i) (w.2 i)) ∈ D})
    (rdi : ResidueDifferentialInputs (L := L) O P)
    {F : OrderedFieldTerms L} (hF : InterpretsOrderedFieldTerms (A := K) F) (k : ℕ) :
    ∃ φ : (muRV M₀ S).LevelPlus k →+ (muVFLevels O L P S).LevelPlus k,
      (∀ U, φ ((muRV M₀ S).lpcls U) = (muVFLevels O L P S).lpcls (MuRVObject.lift U)) ∧
      Function.Surjective φ :=
  exists_liftLevel_of_iso hF Idim Pin fun U V h =>
    MuRVObject.lpcls_lift_eq Idim Pin Lin laws tsmooth T separate rdi hF U V h

end IntegrationTCVF.Section4
