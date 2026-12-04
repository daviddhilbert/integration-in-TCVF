module

public import TCVFSection3.VFRegularity
public import Section3.FixedBaseOrientation
public import Section3.ValueChartLocus
public import Section3.ExceptionalLabels
public import Section5.MixedGraphIsomorphisms

/-!
# Remark 3.5 · Essential bijections are generically regular

An essential bijection `H` between sets of `VF`-dimension at most `k` is regular
(`EssentialBijection.IsRegularAt`) outside a definable set of `VF`-dimension less than `k`
(`vfRegularity`), given the inputs of the `VF`-dimension theory (`VFDimensionInputs`), the ordered
field terms of the language, and generic smoothness of definable maps of `VF`
(`VFGenericSmoothness`): a map `Kⁿ → Kⁿ` whose coordinates have definable graphs has strict partial
derivatives at some point of every nonempty open set. As `TorsorGenericSmoothness`, the latter is
stated for a structure of the canonical shape; it holds in the first paper's canonical models
(`CanonicalQEModel.vfGenericSmoothness`, module `CanonicalVFSmoothness`).

* **Definable relations** (`MixedPred`): relations between field coordinates and `RV`-coordinates
  that are definable over the base. They are closed under the Boolean operations, renaming of
  coordinates and quantification over finitely many coordinates of either sort, and contain the
  strict inequalities between field terms built with the ordered field terms of the language. The
  interior of a definable family of subsets of `VF^n` is definable (`MixedPred.interior`): a point
  is interior when an open box around it lies in the set.
* **Regularity is first order.** At `x = (a, t)`, the first condition of regularity says that `a`
  is interior to the set of `a'` at which `H(·, t)` is defined with the `RV`-part of `H(a, t)`
  (`EssentialBijection.mixedPred_rvEq`); the second is the first-order definition of strict partial
  derivatives, with the values of the `VF`-part read through the graph of `H`
  (`EssentialBijection.mixedPred_vfPart`, `EssentialBijection.mixedPred_strictPartials`).
* **A fiber criterion** (`vfDimLT_of_interior_fiber`): a set all of whose `RV`-fibers have empty
  interior has `VF`-dimension less than the number of field coordinates.
* **Generic regularity** (`vfRegularity`): let `N` be the set of points of the domain at which `H`
  is not regular. The map `x ↦ (x_VF, (x_RV, H(x)_RV))` (`EssentialBijection.rvExtend`) is a
  definable bijection of `N` onto a set `N'`, of the same `VF`-dimension. If the fiber of `N'` over
  `(t, s)` contained a nonempty open set `W`, then `H(·, t)` would be defined on `W` with `RV`-part
  `s`, and generic smoothness would give a point of `W` at which the `VF`-part of `H` at `t` has
  strict partial derivatives: a regular point of `N`. So `N'` and `N` have `VF`-dimension less
  than `k`.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section5 FirstOrder Set

universe u

attribute [local instance] Preorder.topology

section Statement

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (O : ValuationSubring K)
  {L : Language} {E : Type*} (M : SortedStructure L E (CanonicalSort O))

/-- **Generic smoothness of definable maps of `VF`** for `M`: a map `Kⁿ → Kⁿ` whose coordinates
have definable graphs (with any parameters) has strict partial derivatives at some point of every
nonempty open set. -/
@[expose]
def VFGenericSmoothness : Prop :=
  ∀ {n : ℕ} (f : (Fin n → K) → Fin n → K),
    (∀ j, SortedDefinableOver M (fun _ => univ)
      {w : SortedAssignment (CanonicalSort O) (MixedVariables (n + 1) Empty) |
        w .vf (Fin.last n) = f (w .vf ∘ Fin.castSucc) j}) →
    ∀ W : Set (Fin n → K), IsOpen W → W.Nonempty → ∃ b ∈ W, ∃ D, HasStrictPartialsAt f b D

end Statement

/-! ### Definable relations between field and `RV`-coordinates -/

section Calculus

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {J : Language.{u, u}} [J.Structure K] [J.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  (S : SortedSubstructure (canonicalStructure (L := J) O hO.out P))

local notation "M₀" => canonicalStructure (L := J) O hO.out P

/-- Field coordinates indexed by `I` and `RV`-coordinates indexed by `R`. -/
abbrev VRVars (I R : Type) : TCsort → Type
  | .vf => I
  | .rv => R

/-- The point with field coordinates `v` and `RV`-coordinates `t`. -/
@[expose]
def vrPoint {I R : Type} (v : I → K) (t : R → RV0 O) :
    SortedAssignment (CanonicalSort O) (VRVars I R)
  | .vf => v
  | .rv => t

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem vrPoint_eta {I R : Type} (x : SortedAssignment (CanonicalSort O) (VRVars I R)) :
    vrPoint (x .vf) (x .rv) = x := by
  funext s
  cases s <;> rfl

/-- A relation between field coordinates and `RV`-coordinates, definable over `S`. -/
@[expose]
def MixedPred {I R : Type} (Q : (I → K) → (R → RV0 O) → Prop) : Prop :=
  SortedDefinableOver M₀ S.carrier
    {x : SortedAssignment (CanonicalSort O) (VRVars I R) | Q (x .vf) (x .rv)}

variable {S}

namespace MixedPred

variable {I R : Type} {Q Q' : (I → K) → (R → RV0 O) → Prop}

theorem congr (h : MixedPred S Q) (e : ∀ v t, Q v t ↔ Q' v t) : MixedPred S Q' := by
  have eq : {x : SortedAssignment (CanonicalSort O) (VRVars I R) | Q' (x .vf) (x .rv)} =
      {x | Q (x .vf) (x .rv)} := Set.ext fun x => (e _ _).symm
  unfold MixedPred
  rw [eq]
  exact h

theorem and (h : MixedPred S Q) (h' : MixedPred S Q') : MixedPred S (fun v t => Q v t ∧ Q' v t) :=
  SortedDefinableOver.inter h h'

theorem or (h : MixedPred S Q) (h' : MixedPred S Q') : MixedPred S (fun v t => Q v t ∨ Q' v t) :=
  SortedDefinableOver.union h h'

theorem not (h : MixedPred S Q) : MixedPred S (fun v t => ¬ Q v t) :=
  SortedDefinableOver.compl h

theorem imp (h : MixedPred S Q) (h' : MixedPred S Q') : MixedPred S (fun v t => Q v t → Q' v t) :=
  (h.not.or h').congr fun _ _ => imp_iff_not_or.symm

theorem iInter {ι : Type*} [Finite ι] {Q : ι → (I → K) → (R → RV0 O) → Prop}
    (h : ∀ i, MixedPred S (Q i)) : MixedPred S (fun v t => ∀ i, Q i v t) := by
  have h' := SortedDefinableOver.iInter h
  unfold MixedPred
  convert h' using 1
  ext x
  simp only [mem_iInter, mem_ofPred_eq]

/-- Renaming and repeating coordinates. -/
theorem comap {I' R' : Type} (h : MixedPred S Q) (f : I → I') (g : R → R') :
    MixedPred S (fun (v : I' → K) (t : R' → RV0 O) => Q (v ∘ f) (t ∘ g)) := by
  let ρ : ∀ s, VRVars I R s → VRVars I' R' s
    | .vf => f
    | .rv => g
  exact SortedDefinableOver.pullback_relabel h ρ

/-- Existential quantification over field and `RV`-coordinates. -/
theorem exists_mixed {Y Z : Type} [Finite Y] [Finite Z]
    {Q : (I ⊕ Y → K) → (R ⊕ Z → RV0 O) → Prop} (h : MixedPred S Q) :
    MixedPred S (fun v t => ∃ (y : Y → K) (z : Z → RV0 O), Q (Sum.elim v y) (Sum.elim t z)) := by
  let ρ : ∀ s, VRVars (I ⊕ Y) (R ⊕ Z) s → SumVariables (VRVars I R) (VRVars Y Z) s
    | .vf => id
    | .rv => id
  have h' := definable_project_mixed (W := VRVars Y Z) (SortedDefinableOver.pullback_relabel h ρ)
  unfold MixedPred
  convert h' using 1
  ext x
  exact ⟨fun ⟨y, z, hyz⟩ => ⟨vrPoint y z, hyz⟩, fun ⟨w, hw⟩ => ⟨w .vf, w .rv, hw⟩⟩

/-- Existential quantification over field coordinates. -/
theorem exists_vf {Y : Type} [Finite Y] {Q : (I ⊕ Y → K) → (R → RV0 O) → Prop}
    (h : MixedPred S Q) : MixedPred S (fun v t => ∃ y : Y → K, Q (Sum.elim v y) t) :=
  ((h.comap id (Sum.inl : R → R ⊕ Empty)).exists_mixed (Z := Empty)).congr fun _ _ =>
    ⟨fun ⟨y, _, hy⟩ => ⟨y, hy⟩, fun ⟨y, hy⟩ => ⟨y, Empty.elim, hy⟩⟩

/-- Universal quantification over field coordinates. -/
theorem forall_vf {Y : Type} [Finite Y] {Q : (I ⊕ Y → K) → (R → RV0 O) → Prop}
    (h : MixedPred S Q) : MixedPred S (fun v t => ∀ y : Y → K, Q (Sum.elim v y) t) :=
  h.not.exists_vf.not.congr fun _ _ => by simp only [not_exists, not_not]

theorem eq_vf (i j : I) : MixedPred S (fun (v : I → K) (_ : R → RV0 O) => v i = v j) :=
  SortedDefinableOver.coordinate_eq (M := M₀) (A := S.carrier) (Var := VRVars I R) .vf i j

theorem eq_rv (i j : R) : MixedPred S (fun (_ : I → K) (t : R → RV0 O) => t i = t j) :=
  SortedDefinableOver.coordinate_eq (M := M₀) (A := S.carrier) (Var := VRVars I R) .rv i j

variable {F : OrderedFieldTerms J} (hF : InterpretsOrderedFieldTerms (A := K) F)
include hF

/-- A field coordinate equal to `0`. -/
theorem eq_zero (i : I) : MixedPred S (fun (v : I → K) (_ : R → RV0 O) => v i = 0) := by
  have h := SortedDefinableOver.coordinate_eq_term (M := M₀) (A := S.carrier)
    (Var := VRVars I R) .vf i (vfZeroTerm F)
  unfold MixedPred
  convert h using 1
  ext x
  rw [mem_ofPred_eq, mem_ofPred_eq, realize_vfZeroTerm O hO.out P hF]

/-- A strict inequality between two field terms in the coordinates. -/
theorem lt (σ τ : SortedTerm J E (fun s => (S.carrier s : Type u) ⊕ VRVars I R s) .vf) :
    MixedPred S (fun v t => σ.realize M₀ (fun s => Sum.elim Subtype.val (vrPoint v t s)) <
      τ.realize M₀ (fun s => Sum.elim Subtype.val (vrPoint v t s))) := by
  obtain ⟨ψ, hψ⟩ := exists_lt_formula O hO.out P F hF σ τ
  refine ⟨ψ, fun x => ?_⟩
  simp only [hψ, mem_ofPred_eq]
  rw [vrPoint_eta]

theorem pos (i : I) : MixedPred S (fun (v : I → K) (_ : R → RV0 O) => 0 < v i) :=
  (lt hF (vfZeroTerm F) (.var (.inr i))).congr fun v t => by
    rw [realize_vfZeroTerm O hO.out P hF]
    rfl

theorem lt_vf (i j : I) : MixedPred S (fun (v : I → K) (_ : R → RV0 O) => v i < v j) :=
  lt hF (.var (.inr i)) (.var (.inr j))

/-- `v i - v j < v l`. -/
theorem sub_lt (i j l : I) :
    MixedPred S (fun (v : I → K) (_ : R → RV0 O) => v i - v j < v l) :=
  (lt hF (vfSubTerm F (.var (.inr i)) (.var (.inr j))) (.var (.inr l))).congr fun v t => by
    rw [realize_vfSubTerm O hO.out P hF]
    rfl

/-- `|v x - v y| < v d`, written as two strict inequalities. -/
theorem abs_sub_lt (x y d : I) :
    MixedPred S (fun (v : I → K) (_ : R → RV0 O) => v x - v y < v d ∧ v y - v x < v d) :=
  (sub_lt hF x y d).and (sub_lt hF y x d)

/-- `¬ (e (u - p))² < (y₁ - y₂ - c (u - p))²`. -/
theorem not_increment_lt (e u p y₁ y₂ c : I) :
    MixedPred S (fun (v : I → K) (_ : R → RV0 O) =>
      ¬ (v e * (v u - v p)) * (v e * (v u - v p)) <
        (v y₁ - v y₂ - v c * (v u - v p)) * (v y₁ - v y₂ - v c * (v u - v p))) := by
  let x : SortedTerm J E (fun s => (S.carrier s : Type u) ⊕ VRVars I R s) .vf :=
    vfSubTerm F (.var (.inr u)) (.var (.inr p))
  let σ := vfMulTerm F (.var (.inr e)) x
  let τ := vfSubTerm F (vfSubTerm F (.var (.inr y₁)) (.var (.inr y₂)))
    (vfMulTerm F (.var (.inr c)) x)
  refine (lt hF (vfMulTerm F σ σ) (vfMulTerm F τ τ)).not.congr fun v t => ?_
  simp only [σ, τ, x, realize_vfSubTerm O hO.out P hF, realize_vfMulTerm O hO.out P hF]
  rfl

end MixedPred

namespace MixedPred

/-- A definable set of points `(a, t)` of `VF^n × RV^m`. -/
theorem of_set {n m : ℕ} {D : Set (SortedAssignment (CanonicalSort O) (MixedVariables n (Fin m)))}
    (h : SortedDefinableOver M₀ S.carrier D) : MixedPred S (fun a t => mixedPoint a t ∈ D) := by
  let ρ : ∀ s, MixedVariables n (Fin m) s → VRVars (Fin n) (Fin m) s
    | .vf => id
    | .rv => id
  have h' := SortedDefinableOver.pullback_relabel h ρ
  unfold MixedPred
  convert h' using 1
  ext x
  have e : (fun s => x s ∘ ρ s) = mixedPoint (x .vf) (x .rv) := by
    funext s
    cases s <;> rfl
  change _ ↔ (fun s => x s ∘ ρ s) ∈ D
  rw [e]
  rfl

theorem to_set {n m : ℕ} {Q : (Fin n → K) → (Fin m → RV0 O) → Prop} (h : MixedPred S Q) :
    SortedDefinableOver M₀ S.carrier
      {x : SortedAssignment (CanonicalSort O) (MixedVariables n (Fin m)) | Q (x .vf) (x .rv)} := by
  let ρ : ∀ s, VRVars (Fin n) (Fin m) s → MixedVariables n (Fin m) s
    | .vf => id
    | .rv => id
  exact SortedDefinableOver.pullback_relabel h ρ

/-- A definable relation between points of `VF^n × RV^m` and of `VF^n' × RV^m'`. -/
theorem of_relation {n n' m m' : ℕ}
    {Rel : SortedAssignment (CanonicalSort O) (MixedVariables n (Fin m)) →
      SortedAssignment (CanonicalSort O) (MixedVariables n' (Fin m')) → Prop}
    (h : DefinableRelation M₀ S.carrier Rel) :
    MixedPred S (I := Fin n ⊕ Fin n') (R := Fin m ⊕ Fin m') (fun v t =>
      Rel (mixedPoint (v ∘ Sum.inl) (t ∘ Sum.inl)) (mixedPoint (v ∘ Sum.inr) (t ∘ Sum.inr))) := by
  let ρ : ∀ s, SumVariables (MixedVariables n (Fin m)) (MixedVariables n' (Fin m')) s →
      VRVars (Fin n ⊕ Fin n') (Fin m ⊕ Fin m') s
    | .vf => id
    | .rv => id
  have h' := SortedDefinableOver.pullback_relabel h ρ
  unfold MixedPred
  convert h' using 1
  ext x
  have e₁ : (fun s => (fun s => x s ∘ ρ s) s ∘ Sum.inl) =
      mixedPoint (x .vf ∘ Sum.inl) (x .rv ∘ Sum.inl) := by
    funext s
    cases s <;> rfl
  have e₂ : (fun s => (fun s => x s ∘ ρ s) s ∘ Sum.inr) =
      mixedPoint (x .vf ∘ Sum.inr) (x .rv ∘ Sum.inr) := by
    funext s
    cases s <;> rfl
  change _ ↔ Rel (fun s => (fun s => x s ∘ ρ s) s ∘ Sum.inl)
    (fun s => (fun s => x s ∘ ρ s) s ∘ Sum.inr)
  rw [e₁, e₂]
  rfl

theorem to_relation {n n' m m' : ℕ}
    {Rel : SortedAssignment (CanonicalSort O) (MixedVariables n (Fin m)) →
      SortedAssignment (CanonicalSort O) (MixedVariables n' (Fin m')) → Prop}
    (h : MixedPred S (I := Fin n ⊕ Fin n') (R := Fin m ⊕ Fin m') (fun v t =>
      Rel (mixedPoint (v ∘ Sum.inl) (t ∘ Sum.inl)) (mixedPoint (v ∘ Sum.inr) (t ∘ Sum.inr)))) :
    DefinableRelation M₀ S.carrier Rel := by
  let ρ : ∀ s, VRVars (Fin n ⊕ Fin n') (Fin m ⊕ Fin m') s →
      SumVariables (MixedVariables n (Fin m)) (MixedVariables n' (Fin m')) s
    | .vf => id
    | .rv => id
  have h' := SortedDefinableOver.pullback_relabel h ρ
  unfold DefinableRelation
  convert h' using 1
  ext x
  have e₁ : (fun s => x s ∘ Sum.inl) = mixedPoint (x .vf ∘ Sum.inl) (x .rv ∘ Sum.inl) := by
    funext s
    cases s <;> rfl
  have e₂ : (fun s => x s ∘ Sum.inr) = mixedPoint (x .vf ∘ Sum.inr) (x .rv ∘ Sum.inr) := by
    funext s
    cases s <;> rfl
  change Rel (fun s => x s ∘ Sum.inl) (fun s => x s ∘ Sum.inr) ↔ _
  rw [e₁, e₂]
  rfl

end MixedPred

/-- **The interior of a definable family of sets in `VF^n` is definable**: a point is interior
when an open box around it lies in the set. -/
theorem MixedPred.interior {F : OrderedFieldTerms J} (hF : InterpretsOrderedFieldTerms (A := K) F)
    {n : ℕ} {R : Type} {Q : (Fin n → K) → (Fin n → K) → (R → RV0 O) → Prop}
    (h : MixedPred S (I := Fin n ⊕ Fin n) (fun v t => Q (v ∘ Sum.inl) (v ∘ Sum.inr) t)) :
    MixedPred S (fun (a : Fin n → K) t => a ∈ interior {a' | Q a a' t}) := by
  have : OrderTopology K := ⟨rfl⟩
  -- coordinates: the point `a`, the corners `l`, `u` of a box, and a point `y` of the box
  have box {I : Type} (l x u : Fin n → I) : MixedPred S (R := R)
      (fun (v : I → K) _ => ∀ j, v (l j) < v (x j) ∧ v (x j) < v (u j)) :=
    MixedPred.iInter fun j => (MixedPred.lt_vf hF _ _).and (MixedPred.lt_vf hF _ _)
  have inner := (box (fun j => Sum.inl (Sum.inr (Sum.inl j))) Sum.inr
    (fun j => Sum.inl (Sum.inr (Sum.inr j)))).imp
    (h.comap (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr :
      Fin n ⊕ Fin n → (Fin n ⊕ (Fin n ⊕ Fin n)) ⊕ Fin n) id)
  have outer := ((box (fun j => Sum.inr (Sum.inl j)) Sum.inl (fun j => Sum.inr (Sum.inr j))).and
    inner.forall_vf).exists_vf (Y := Fin n ⊕ Fin n)
  refine outer.congr fun a t => ?_
  rw [GeneralizedEuler.Section3.mem_interior_iff_box]
  change (∃ lu : Fin n ⊕ Fin n → K, (∀ j, lu (.inl j) < a j ∧ a j < lu (.inr j)) ∧
    ∀ y : Fin n → K, (∀ j, lu (.inl j) < y j ∧ y j < lu (.inr j)) → Q a y t) ↔ _
  constructor
  · rintro ⟨lu, ha, hy⟩
    exact ⟨lu ∘ Sum.inl, lu ∘ Sum.inr, ha, hy⟩
  · rintro ⟨l, u, ha, hy⟩
    exact ⟨Sum.elim l u, ha, hy⟩

end Calculus

/-! ### The regular points of an essential bijection -/

section Regular

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {J : Language.{u, u}} [J.Structure K] [J.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)} {k r r' : ℕ}
  {A : Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r)))}
  {B : Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r')))}
  (H : EssentialBijection (M := canonicalStructure (L := J) O hO.out P) (S := S) k A B)

local notation "M₀" => canonicalStructure (L := J) O hO.out P

/-- The graph of `H`. -/
theorem EssentialBijection.mixedPred_graph :
    MixedPred S (I := Fin k ⊕ Fin k) (R := Fin r ⊕ Fin r') (fun v t =>
      ∃ h : mixedPoint (v ∘ Sum.inl) (t ∘ Sum.inl) ∈ H.domain,
        (H.equiv ⟨_, h⟩).val = mixedPoint (v ∘ Sum.inr) (t ∘ Sum.inr)) :=
  MixedPred.of_relation H.definable

/-- The coordinate `j` of the `VF`-part of `H` at fixed `RV`-coordinates has a definable graph. -/
theorem EssentialBijection.mixedPred_vfPart {F : OrderedFieldTerms J}
    (hF : InterpretsOrderedFieldTerms (A := K) F) (j : Fin k) :
    MixedPred S (I := Fin k ⊕ Unit) (R := Fin r)
      (fun v t => v (.inr ()) = H.vfPart t (v ∘ Sum.inl) j) := by
  have h₁ := (((H.mixedPred_graph).comap
    (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr : Fin k ⊕ Fin k → (Fin k ⊕ Unit) ⊕ Fin k) id).and
    (MixedPred.eq_vf (Sum.inl (Sum.inr ())) (Sum.inr j))).exists_mixed (Y := Fin k) (Z := Fin r')
  have h₂ := ((MixedPred.of_set H.domain_definable).comap Sum.inl id).not.and
    (MixedPred.eq_zero hF (Sum.inr ()))
  refine (h₁.or h₂).congr fun v t => ?_
  change (∃ (y : Fin k → K) (z : Fin r' → RV0 O), (∃ h : mixedPoint (v ∘ Sum.inl) t ∈ H.domain,
      (H.equiv ⟨_, h⟩).val = mixedPoint y z) ∧ v (.inr ()) = y j) ∨
    (mixedPoint (v ∘ Sum.inl) t ∉ H.domain ∧ v (.inr ()) = 0) ↔ _
  by_cases hd : mixedPoint (v ∘ Sum.inl) t ∈ H.domain
  · rw [H.vfPart_of_mem hd]
    constructor
    · rintro (⟨y, z, ⟨h, hH⟩, hy⟩ | ⟨hn, -⟩)
      · rw [hy, hH]
        rfl
      · exact absurd hd hn
    · intro hv
      exact Or.inl ⟨_, _, ⟨hd, (mixedPoint_eta _).symm⟩, hv⟩
  · have h0 : H.vfPart t (v ∘ Sum.inl) = 0 := by
      simp [EssentialBijection.vfPart, hd]
    rw [h0]
    constructor
    · rintro (⟨y, z, ⟨h, -⟩, -⟩ | ⟨-, h⟩)
      · exact absurd h hd
      · exact h
    · intro hv
      exact Or.inr ⟨hd, hv⟩

/-- Two points with `RV`-coordinates `t` at which `H` is defined with the same `RV`-part. -/
theorem EssentialBijection.mixedPred_rvEq :
    MixedPred S (I := Fin k ⊕ Fin k) (R := Fin r) (fun v t =>
      ∃ (h : mixedPoint (v ∘ Sum.inr) t ∈ H.domain) (h' : mixedPoint (v ∘ Sum.inl) t ∈ H.domain),
        (H.equiv ⟨_, h⟩).val .rv = (H.equiv ⟨_, h'⟩).val .rv) := by
  have h := ((H.mixedPred_graph.comap
      (Sum.elim (Sum.inl ∘ Sum.inr) (Sum.inr ∘ Sum.inl) :
        Fin k ⊕ Fin k → (Fin k ⊕ Fin k) ⊕ (Fin k ⊕ Fin k)) id).and
    (H.mixedPred_graph.comap (Sum.elim (Sum.inl ∘ Sum.inl) (Sum.inr ∘ Sum.inr) :
        Fin k ⊕ Fin k → (Fin k ⊕ Fin k) ⊕ (Fin k ⊕ Fin k)) id)).exists_mixed
      (Y := Fin k ⊕ Fin k) (Z := Fin r')
  refine h.congr fun v t => ?_
  change (∃ (y : Fin k ⊕ Fin k → K) (z : Fin r' → RV0 O),
      (∃ h : mixedPoint (v ∘ Sum.inr) t ∈ H.domain,
        (H.equiv ⟨_, h⟩).val = mixedPoint (y ∘ Sum.inl) z) ∧
      (∃ h : mixedPoint (v ∘ Sum.inl) t ∈ H.domain,
        (H.equiv ⟨_, h⟩).val = mixedPoint (y ∘ Sum.inr) z)) ↔ _
  constructor
  · rintro ⟨y, z, ⟨h, e⟩, ⟨h', e'⟩⟩
    exact ⟨h, h', by rw [e, e']; rfl⟩
  · rintro ⟨h, h', e⟩
    refine ⟨Sum.elim ((H.equiv ⟨_, h⟩).val .vf) ((H.equiv ⟨_, h'⟩).val .vf),
      (H.equiv ⟨_, h⟩).val .rv, ⟨h, (mixedPoint_eta _).symm⟩, ⟨h', ?_⟩⟩
    rw [e]
    exact (mixedPoint_eta _).symm

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] hO [J.Structure K]
  [J.Structure (Residue O)] in
private theorem comp_ite_eq_update {I : Type} (v : I → K) (p : Fin k → I) (u : I) (i : Fin k) :
    (fun c => v (if c = i then u else p c)) = Function.update (fun c => v (p c)) i (v u) := by
  funext c
  by_cases hc : c = i
  · subst hc
    simp
  · simp [hc]

omit hO [J.Structure K] [J.Structure (Residue O)] in
private theorem not_mul_self_lt_iff {ε x a : K} (hε : 0 < ε) :
    ¬ (ε * x) * (ε * x) < a * a ↔ |a| ≤ ε * |x| := by
  rw [not_lt, ← abs_le_iff_mul_self_le, abs_mul, abs_of_pos hε]

/-- **Having strict partial derivatives is definable**: the points `(a, t)` at which the
`VF`-part of `H` at `t` has strict partial derivatives at `a`. The values of the `VF`-part are
read through the graph of `H`; the absolute values are written with squares. -/
theorem EssentialBijection.mixedPred_strictPartials {F : OrderedFieldTerms J}
    (hF : InterpretsOrderedFieldTerms (A := K) F) :
    MixedPred S (I := Fin k) (R := Fin r)
      (fun a t => ∃ D, HasStrictPartialsAt (H.vfPart t) a D) := by
  -- coordinates: `a`, the matrix `D`, `ε`, `δ`, the point `p`, the new coordinate `u`, the values
  -- `y₁ = f(p with p_i := u)_j` and `y₂ = f(p)_j`
  let I₃ := ((Fin k ⊕ (Fin k × Fin k)) ⊕ Unit) ⊕ Unit
  let I₄ := I₃ ⊕ (Fin k ⊕ (Unit ⊕ (Unit ⊕ Unit)))
  let a (c : Fin k) : I₄ := .inl (.inl (.inl (.inl c)))
  let D (j i : Fin k) : I₄ := .inl (.inl (.inl (.inr (j, i))))
  let ε : I₄ := .inl (.inl (.inr ()))
  let δ : I₄ := .inl (.inr ())
  let p (c : Fin k) : I₄ := .inr (.inl c)
  let u : I₄ := .inr (.inr (.inl ()))
  let y₁ : I₄ := .inr (.inr (.inr (.inl ())))
  let y₂ : I₄ := .inr (.inr (.inr (.inr ())))
  have val₁ (i j : Fin k) : MixedPred S (fun (v : I₄ → K) t =>
      v y₁ = H.vfPart t (Function.update (fun c => v (p c)) i (v u)) j) :=
    ((H.mixedPred_vfPart hF j).comap
      (Sum.elim (fun c => if c = i then u else p c) (fun _ => y₁)) id).congr fun v t => by
      change v y₁ = H.vfPart t (fun c => v (if c = i then u else p c)) j ↔ _
      rw [comp_ite_eq_update]
  have val₂ (j : Fin k) : MixedPred S (fun (v : I₄ → K) t =>
      v y₂ = H.vfPart t (fun c => v (p c)) j) :=
    (H.mixedPred_vfPart hF j).comap (Sum.elim p (fun _ => y₂)) id
  have h₄ := (MixedPred.iInter fun c => MixedPred.abs_sub_lt hF (p c) (a c) δ).imp
    (MixedPred.iInter fun i => (MixedPred.abs_sub_lt hF u (p i) δ).imp
      (MixedPred.iInter fun j => (val₁ i j).imp ((val₂ j).imp
        (MixedPred.not_increment_lt hF ε u (p i) y₁ y₂ (D j i)))))
  have h₃ := (MixedPred.pos hF (.inr () : I₃)).and h₄.forall_vf
  have h₂ := (MixedPred.pos hF (.inr () : (Fin k ⊕ (Fin k × Fin k)) ⊕ Unit)).imp
    (h₃.exists_vf (Y := Unit))
  have h₀ := (h₂.forall_vf (Y := Unit)).exists_vf (Y := Fin k × Fin k)
  refine h₀.congr fun b t => ?_
  change (∃ D' : Fin k × Fin k → K, ∀ e : Unit → K, 0 < e () → ∃ d : Unit → K, 0 < d () ∧
    ∀ w : Fin k ⊕ (Unit ⊕ (Unit ⊕ Unit)) → K,
      (∀ c, w (.inl c) - b c < d () ∧ b c - w (.inl c) < d ()) →
      ∀ i, (w (.inr (.inl ())) - w (.inl i) < d () ∧ w (.inl i) - w (.inr (.inl ())) < d ()) →
      ∀ j, w (.inr (.inr (.inl ()))) =
          H.vfPart t (Function.update (fun c => w (.inl c)) i (w (.inr (.inl ())))) j →
        w (.inr (.inr (.inr ()))) = H.vfPart t (fun c => w (.inl c)) j →
        ¬ (e () * (w (.inr (.inl ())) - w (.inl i))) * (e () * (w (.inr (.inl ())) - w (.inl i))) <
          (w (.inr (.inr (.inl ()))) - w (.inr (.inr (.inr ()))) -
              D' (j, i) * (w (.inr (.inl ())) - w (.inl i))) *
            (w (.inr (.inr (.inl ()))) - w (.inr (.inr (.inr ()))) -
              D' (j, i) * (w (.inr (.inl ())) - w (.inl i)))) ↔ _
  constructor
  · rintro ⟨D', hD'⟩
    refine ⟨Matrix.of fun j i => D' (j, i), fun e he => ?_⟩
    obtain ⟨d, hd, hall⟩ := hD' (fun _ => e) he
    refine ⟨d (), hd, fun q hq i x hx j => ?_⟩
    have h := hall (Sum.elim q (Sum.elim (fun _ => x) (Sum.elim
        (fun _ => H.vfPart t (Function.update q i x) j) (fun _ => H.vfPart t q j))))
      (fun c => abs_sub_lt_iff.mp (hq c)) i (abs_sub_lt_iff.mp hx) j rfl rfl
    rw [not_mul_self_lt_iff he] at h
    exact h
  · rintro ⟨D, hD⟩
    refine ⟨fun ji => D ji.1 ji.2, fun e he => ?_⟩
    obtain ⟨d, hd, hall⟩ := hD (e ()) he
    refine ⟨fun _ => d, hd, fun w hw i hi j h₁ h₂ => ?_⟩
    rw [not_mul_self_lt_iff he, h₁, h₂]
    exact hall (fun c => w (.inl c)) (fun c => abs_sub_lt_iff.mpr (hw c)) i _
      (abs_sub_lt_iff.mpr hi) j

/-- The coordinate graphs of the `VF`-part of `H` at fixed `RV`-coordinates are definable with
parameters. -/
theorem EssentialBijection.vfPart_graph_definable {F : OrderedFieldTerms J}
    (hF : InterpretsOrderedFieldTerms (A := K) F) (t : Fin r → RV0 O) (j : Fin k) :
    SortedDefinableOver M₀ (fun _ => univ)
      {w : SortedAssignment (CanonicalSort O) (MixedVariables (k + 1) Empty) |
        w .vf (Fin.last k) = H.vfPart t (w .vf ∘ Fin.castSucc) j} := by
  let ρ : ∀ s, VRVars (Fin k ⊕ Unit) (Fin r) s →
      SumVariables (MixedVariables (k + 1) Empty) (VRVars Empty (Fin r)) s
    | .vf => Sum.elim (fun c => Sum.inl c.castSucc) (fun _ => Sum.inl (Fin.last k))
    | .rv => Sum.inr
  exact ((SortedDefinableOver.pullback_relabel (H.mixedPred_vfPart hF j) ρ).fix_right
    (vrPoint Empty.elim t)).mono fun _ => subset_univ _

/-- The point `(x_VF, (x_RV, H(x)_RV))` of a point `x` of a subset of the domain of `H`. -/
@[expose]
def EssentialBijection.rvExtend
    {N : Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r)))} (hN : N ⊆ H.domain)
    (x : N) : SortedAssignment (CanonicalSort O) (MixedVariables k (Fin (r + r'))) :=
  mixedPoint (x.val .vf) (Fin.append (x.val .rv) ((H.equiv ⟨x.val, hN x.prop⟩).val .rv))

theorem EssentialBijection.rvExtend_injective
    {N : Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r)))} (hN : N ⊆ H.domain) :
    Function.Injective (H.rvExtend hN) := by
  intro x y hxy
  have hv : x.val .vf = y.val .vf := congrArg (fun z => z .vf) hxy
  have hr : x.val .rv = y.val .rv := by
    funext i
    have h := congrFun (congrArg (fun z => z .rv) hxy) (Fin.castAdd r' i)
    simpa only [EssentialBijection.rvExtend, mixedPoint_rv, Fin.append_left] using h
  apply Subtype.ext
  rw [← mixedPoint_eta x.val, ← mixedPoint_eta y.val, hv, hr]

/-- The map `x ↦ (x_VF, (x_RV, H(x)_RV))` has a definable graph. -/
theorem EssentialBijection.rvExtend_definable
    {N : Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r)))} (hN : N ⊆ H.domain)
    (hNd : SortedDefinableOver M₀ S.carrier N) :
    DefinableRelation M₀ S.carrier (fun a b => ∃ h : a ∈ N, H.rvExtend hN ⟨a, h⟩ = b) := by
  apply MixedPred.to_relation
  have h := ((MixedPred.of_set hNd).comap Sum.inl Sum.inl).and
    ((MixedPred.iInter fun c : Fin k => MixedPred.eq_vf (S := S) (R := Fin r ⊕ Fin (r + r'))
      (Sum.inr c) (Sum.inl c)).and
    ((MixedPred.iInter fun i : Fin r => MixedPred.eq_rv (S := S) (I := Fin k ⊕ Fin k)
      (Sum.inr (Fin.castAdd r' i)) (Sum.inl i)).and
    ((H.mixedPred_graph.comap (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr :
        Fin k ⊕ Fin k → (Fin k ⊕ Fin k) ⊕ Fin k)
      (Sum.elim Sum.inl (fun i => Sum.inr (Fin.natAdd r i)) :
        Fin r ⊕ Fin r' → Fin r ⊕ Fin (r + r'))).exists_vf (Y := Fin k))))
  refine h.congr fun v t => ?_
  change (mixedPoint (v ∘ Sum.inl) (t ∘ Sum.inl) ∈ N ∧ (∀ c, v (.inr c) = v (.inl c)) ∧
    (∀ i, t (.inr (Fin.castAdd r' i)) = t (.inl i)) ∧ ∃ y : Fin k → K,
      ∃ h : mixedPoint (v ∘ Sum.inl) (t ∘ Sum.inl) ∈ H.domain, (H.equiv ⟨_, h⟩).val =
        mixedPoint y (fun i => t (.inr (Fin.natAdd r i)))) ↔ _
  constructor
  · rintro ⟨hx, hv, hr, y, hd, hH⟩
    refine ⟨hx, ?_⟩
    simp only [EssentialBijection.rvExtend, mixedPoint_vf, mixedPoint_rv]
    congr 1
    · exact funext fun c => (hv c).symm
    · funext i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · rw [Fin.append_left]
        exact (hr i).symm
      · rw [Fin.append_right, hH]
        rfl
  · rintro ⟨hx, he⟩
    have hvf := congrArg (fun z => z .vf) he
    have hrv := congrArg (fun z => z .rv) he
    simp only [EssentialBijection.rvExtend, mixedPoint_vf, mixedPoint_rv] at hvf hrv
    refine ⟨hx, fun c => (congrFun hvf c).symm, fun i => ?_, (H.equiv ⟨_, hN hx⟩).val .vf,
      hN hx, ?_⟩
    · have h := congrFun hrv (Fin.castAdd r' i)
      rw [Fin.append_left] at h
      exact h.symm
    · rw [← mixedPoint_eta (H.equiv _).val]
      congr 1
      funext i
      have h := congrFun hrv (Fin.natAdd r i)
      rw [Fin.append_right] at h
      exact h

end Regular

/-! ### Generic regularity -/

section Main

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {J : Language.{u, u}} [J.Structure K] [J.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}

local notation "M₀" => canonicalStructure (L := J) O hO.out P

omit [IsStrictOrderedRing K] hO in
/-- A set all of whose `RV`-fibers have empty interior has `VF`-dimension less than `n`. -/
theorem vfDimLT_of_interior_fiber {n m : ℕ}
    {D : Set (SortedAssignment (CanonicalSort O) (MixedVariables n (Fin m)))}
    (h : ∀ y, interior (sortedFiber (mixedTuple '' D) y) = ∅) : VFDimLT D n := by
  unfold VFDimLT
  change dimensionWithBot (mixedTuple '' D) _ < _
  rcases (mixedTuple '' D).eq_empty_or_nonempty with he | hne
  · rw [he, dimensionWithBot_empty]
    exact WithBot.bot_lt_coe n
  obtain ⟨y, hy, hdim⟩ := exists_nonempty_fiber_projectionDimension_eq_vfDimension hne
  rw [dimensionWithBot_of_nonempty hne, ← hdim]
  have h' := dimensionWithBot_lt_arity_iff.mpr (h y)
  rwa [projectionDimensionWithBot, dimensionWithBot_of_nonempty hy] at h'

/-- **Remark 3.5: essential bijections are generically regular.** The points of the domain at
which `H` is not regular form a definable set `N`. The map `x ↦ (x_VF, (x_RV, H(x)_RV))` is a
definable bijection of `N` onto a set `N'` of the same `VF`-dimension; an `RV`-fiber of `N'` over
`(t, s)` with nonempty interior `W` would contain, by generic smoothness of the `VF`-part of `H` at
`t` on `W`, a regular point of `N`. -/
theorem vfRegularity (I : VFDimensionInputs S) {F : OrderedFieldTerms J}
    (hF : InterpretsOrderedFieldTerms (A := K) F)
    (smooth : VFGenericSmoothness O (canonicalStructure (L := J) O hO.out P)) :
    VFRegularity S := by
  intro k r r' A B H
  -- the regular points `(a, t)`: an open set around `a` on which `H(·, t)` is defined with the
  -- `RV`-part of `H(a, t)`, and strict partial derivatives of the `VF`-part at `a`
  let Q (a a' : Fin k → K) (t : Fin r → RV0 O) : Prop :=
    ∃ (h : mixedPoint a' t ∈ H.domain) (h' : mixedPoint a t ∈ H.domain),
      (H.equiv ⟨_, h⟩).val .rv = (H.equiv ⟨_, h'⟩).val .rv
  let Reg (a : Fin k → K) (t : Fin r → RV0 O) : Prop :=
    a ∈ interior {a' | Q a a' t} ∧ ∃ D, HasStrictPartialsAt (H.vfPart t) a D
  have hReg : MixedPred S Reg :=
    (MixedPred.interior hF (Q := Q) H.mixedPred_rvEq).and (H.mixedPred_strictPartials hF)
  let N := {x : SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r)) |
    mixedPoint (x .vf) (x .rv) ∈ H.domain ∧ ¬ Reg (x .vf) (x .rv)}
  have hN : SortedDefinableOver M₀ S.carrier N :=
    ((MixedPred.of_set H.domain_definable).and hReg.not).to_set
  have hsub : N ⊆ H.domain := fun x hx => mixedPoint_eta x ▸ hx.1
  let e := MixedGraphIso.toRange (H.rvExtend hsub) (H.rvExtend_injective hsub)
    (H.rvExtend_definable hsub hN)
  refine ⟨N, hN, I.vfDimLT_of_equivalent hN (e.target_definable hN) e.equivalent
    (vfDimLT_of_interior_fiber fun y => ?_), fun x hx => ?_⟩
  · -- a fiber over `y = (t, s)` with nonempty interior `W` contains a regular point
    by_contra hne
    let W := interior (sortedFiber (mixedTuple '' Set.range (H.rvExtend hsub)) y)
    let t : Fin r → RV0 O := fun i => y (Fin.castAdd r' i)
    let s : Fin r' → RV0 O := fun i => y (Fin.natAdd r i)
    have hW (a : Fin k → K) (ha : a ∈ W) :
        ∃ h : mixedPoint a t ∈ N, (H.equiv ⟨_, hsub h⟩).val .rv = s := by
      obtain ⟨z, ⟨⟨x, hxN⟩, rfl⟩, hz⟩ := interior_subset ha
      have hva : x .vf = a := (Prod.ext_iff.mp hz).1
      have hry : Fin.append (x .rv) ((H.equiv ⟨x, hsub hxN⟩).val .rv) = y :=
        (Prod.ext_iff.mp hz).2
      have hxt : x .rv = t := funext fun i => by
        have h := congrFun hry (Fin.castAdd r' i)
        rwa [Fin.append_left] at h
      have hx : x = mixedPoint a t := by rw [← mixedPoint_eta x, hva, hxt]
      subst hx
      refine ⟨hxN, funext fun i => ?_⟩
      have h := congrFun hry (Fin.natAdd r i)
      rwa [Fin.append_right] at h
    obtain ⟨b, hbW, D, hD⟩ := smooth (H.vfPart t) (H.vfPart_graph_definable hF t) W
      isOpen_interior (Set.nonempty_iff_ne_empty.mpr hne)
    obtain ⟨hbN, hbs⟩ := hW b hbW
    refine hbN.2 ⟨interior_maximal (fun a' ha' => ?_) isOpen_interior hbW, D, hD⟩
    obtain ⟨ha'N, ha's⟩ := hW a' ha'
    exact ⟨hsub ha'N, hsub hbN, ha's.trans hbs.symm⟩
  · -- outside `N`, `H` is regular
    have hx' : mixedPoint (x.val .vf) (x.val .rv) ∈ H.domain := by
      rw [mixedPoint_eta]
      exact x.prop
    obtain ⟨hint, D, hD⟩ : Reg (x.val .vf) (x.val .rv) := by
      by_contra hn
      exact hx ⟨hx', hn⟩
    refine ⟨⟨_, isOpen_interior, hint, fun a ha => ?_⟩, D, hD⟩
    obtain ⟨h, h', he⟩ := interior_subset ha
    refine ⟨h, he.trans ?_⟩
    have hxx : (⟨mixedPoint (x.val .vf) (x.val .rv), h'⟩ : H.domain) = x :=
      Subtype.ext (mixedPoint_eta _)
    rw [hxx]

end Main

end IntegrationTCVF.Section3
