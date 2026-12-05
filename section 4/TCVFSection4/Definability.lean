module

public import TCVFSection4.Radii
public import TCVFSection3.CanonicalDefinability

/-!
# Definable relations used in §4.1

Atomic definable relations between field and `RV`-coordinates in the canonical structure, as
`MixedPred` (Section 3): `t_j = rv(v_i)`, `t_j = c`, `|vrv(t_i)| = |vrv(t_j)|`; the definability of
a map between sets with `RV`-coordinates (`MapDefinable`: its graph is definable with parameters);
and the passage from `MixedPred` to the codings of graphs of `|Γ|`-valued maps used by
Lemmas 2.31, 2.33 and 2.35 (`valueGraphDefinable_of_mixedPred`,
`mixedValueGraphDefinable_of_mixedPred`).
-/

public section

noncomputable section

namespace IntegrationTCVF.Section4

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  FirstOrder FirstOrder.Language Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

local notation "⊤ₛ" => topSubstructure (L := L) (O := O) (hO := hO.out) (power := P)

/-- `t_j = rv(v_i)` is definable. -/
theorem mixedPred_rv_eq {S : SortedSubstructure M₀} {I R : Type} (i : I) (j : R) :
    MixedPred (J := L) S (fun (v : I → K) (t : R → RV0 O) => t j = rv O (v i)) := by
  have h := SortedDefinableOver.coordinate_eq_term (M := M₀) (A := S.carrier)
    (Var := VRVars I R) .rv j (rvOfVF (L := L) (E := E) (.var (.inr i)))
  exact h

/-- The RV hull of a definable set is definable over the same parameters. -/
theorem mixedPred_rvHull {S : SortedSubstructure M₀} {k r : ℕ}
    {A : Set ((Fin k → K) × (Fin r → RV0 O))}
    (hA : MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ A)) :
    MixedPred (O := O) (J := L) (P := P) S (fun v t => (v, t) ∈ rvHull O A) := by
  have h : MixedPred (O := O) (J := L) (P := P) S
      (I := Fin k ⊕ Fin k) (R := Fin r ⊕ Fin k) (fun v t =>
        (v ∘ Sum.inr, t ∘ Sum.inl) ∈ A ∧
        (∀ i, t (Sum.inr i) = rv O (v (Sum.inr i))) ∧
        ∀ i, t (Sum.inr i) = rv O (v (Sum.inl i))) :=
    (hA.comap Sum.inr Sum.inl).and
      ((MixedPred.iInter fun i =>
          IntegrationTCVF.Section4.mixedPred_rv_eq (Sum.inr i) (Sum.inr i)).and
        (MixedPred.iInter fun i =>
          IntegrationTCVF.Section4.mixedPred_rv_eq (Sum.inl i) (Sum.inr i)))
  refine (h.exists_mixed (Y := Fin k) (Z := Fin k)).congr fun v t => ?_
  simp only [Sum.elim_inr, Sum.elim_inl, Function.comp_def]
  constructor
  · rintro ⟨a, s, ha, hsa, hsv⟩
    exact ⟨(a, t), ha, Prod.ext (funext fun i => (hsa i).symm.trans (hsv i)) rfl⟩
  · rintro ⟨⟨a, s⟩, ha, he⟩
    have hs : s = t := congrArg Prod.snd he
    subst s
    exact ⟨a, rv O ∘ a, ha, fun _ => rfl, fun i => congrFun (congrArg Prod.fst he) i⟩

/-- `t_j = c` is definable over a base containing `c`. -/
theorem mixedPred_rv_eq_param {S : SortedSubstructure M₀} {I R : Type} (j : R) (c : RV0 O)
    (hc : c ∈ S.carrier .rv) :
    MixedPred (J := L) S (fun (_ : I → K) (t : R → RV0 O) => t j = c) :=
  SortedDefinableOver.coordinate_eq_parameter (M := M₀) (A := S.carrier) (Var := VRVars I R) .rv j
    ⟨c, hc⟩

/-- A definable set of `RV`-tuples, read in some `RV`-coordinates. -/
theorem mixedPred_of_isRVSet {S : SortedSubstructure M₀} {W I R : Type} {D : Set (W → RV0 O)}
    (hD : isRVSet M₀ S D) (e : W → R) :
    MixedPred (J := L) S (fun (_ : I → K) (t : R → RV0 O) => t ∘ e ∈ D) := by
  let ρ : ∀ s, RVVariables W s → VRVars I R s
    | .vf => PEmpty.elim
    | .rv => e
  exact SortedDefinableOver.pullback_relabel hD ρ

/-- `|vrv(t_i)| = |vrv(t_j)|` is definable. -/
theorem mixedPred_unsignedValue_eq {S : SortedSubstructure M₀} {I R : Type} (i j : R) :
    MixedPred (J := L) S (fun (_ : I → K) (t : R → RV0 O) =>
      unsignedValue O (t i) = unsignedValue O (t j)) :=
  (mixedPred_of_isRVSet (isRVSet_unsignedValue_eq (S := S) (0 : Fin 2) 1) ![i, j]).congr
    fun _ _ => Iff.rfl

/-- A relation definable over `S` is definable with parameters. -/
theorem MixedPred.toTop {S : SortedSubstructure M₀} {I R : Type}
    {Q : (I → K) → (R → RV0 O) → Prop} (h : MixedPred (J := L) S Q) : MixedPred ⊤ₛ Q := by
  unfold MixedPred at h ⊢
  exact SortedDefinableOver.mono h fun _ => subset_univ _

/-- The graph of a map between sets with `RV`-coordinates is definable with parameters. -/
@[expose]
def MapDefinable {n n' m m' : ℕ}
    (f : (Fin n → K) × (Fin m → RV0 O) → (Fin n' → K) × (Fin m' → RV0 O)) : Prop :=
  MixedPred ⊤ₛ (I := Fin n ⊕ Fin n') (R := Fin m ⊕ Fin m') (fun v t =>
    f (v ∘ Sum.inl, t ∘ Sum.inl) = (v ∘ Sum.inr, t ∘ Sum.inr))

/-- A `MixedPred` without field coordinates gives the coding of a graph used by Lemma 2.31. -/
theorem valueGraphDefinable_of_mixedPred {k : ℕ} {U : Set (Fin k → RV0 O)}
    {g : (Fin k → RV0 O) → O.ValueGroup}
    (h : MixedPred ⊤ₛ (I := Empty) (R := Fin (k + 1)) (fun _ t =>
      Fin.init t ∈ U ∧ unsignedValue O (t (Fin.last k)) = g (Fin.init t))) :
    ValueGraphDefinable (L := L) O P U g := by
  let ρ : ∀ s, VRVars Empty (Fin (k + 1)) s → RVVariables (Fin (k + 1)) s
    | .vf => Empty.elim
    | .rv => id
  have h' := SortedDefinableOver.pullback_relabel h ρ
  unfold ValueGraphDefinable
  convert h' using 1 <;> rfl

/-- A `MixedPred` gives the coding of a graph used by Lemmas 2.33 and 2.35. -/
theorem mixedValueGraphDefinable_of_mixedPred {n m : ℕ}
    {A : Set ((Fin n → K) × (Fin m → RV0 O))} {p : (Fin n → K) × (Fin m → RV0 O) → O.ValueGroup}
    (h : MixedPred ⊤ₛ (I := Fin (n + 1)) (R := Fin m) (fun v t =>
      (v ∘ Fin.castSucc, t) ∈ A ∧ O.valuation (v (Fin.last n)) = p (v ∘ Fin.castSucc, t))) :
    MixedValueGraphDefinable (L := L) O P A p := by
  have h' := h.to_set
  unfold MixedValueGraphDefinable
  convert h' using 1 <;> rfl

end IntegrationTCVF.Section4
