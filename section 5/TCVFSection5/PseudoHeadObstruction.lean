module

public import TCVFSection5.PaperHeads
public import TCVFSection5.PaperSetting
public import TCVFSection5.PseudoLiftedChains
import TCVFSection4.Definability

/-! Obstructions to lifting pseudo heads on pinned fibers before initial regularization. -/

public section

noncomputable section

set_option linter.style.haveILetI false

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder FirstOrder.Language Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Pt" => fun (n : ℕ) (I : Type) => PreparationPoint O (Fin n) I
local notation "vfCons" => Fin.cons (α := fun _ => K)

section Heads

variable {n k : ℕ}

/-- Every nonempty pinned unary fiber is presented by a pseudo chain lifted directly on the
pinned source, before adjoining the leading term by initial regularization. -/
@[expose] def PaperPseudoHead.HasLiftedFibers
    {A : RetainedFieldFamily (O := O) (canonicalStructure (L := L) O hO.out P) S (n + 1) k}
    (H : PaperPseudoHead (O := O) (L := L) (P := P) (S := S) A) : Prop :=
  ∀ (b : Fin n → K) (t : RetainedFieldFamily.tags (O := O) A → RV0 O),
    (paperFiberSource (O := O) (L := L) (P := P) (S := S) A H.src b t).Nonempty →
      ∃ (s : ℕ) (G : Pt 1 (Fin H.srcArity) → Pt 1 (Fin s)),
        IsPaperSpecialCovariant (L := L) (P := P) (paperMixedBase S b t) .pseudo
          (paperFiberSource A H.src b t) G ∧
          PaperFiberPresentation (L := L) (P := P) A H.src b t H.lift G

/-- A pinned unary fiber with no leading-term coordinate and with a missing point in an
occurring leading-term disc cannot be presented by a pseudo chain lifted directly on the
pinned source. Initial regularization supplies the leading-term coordinate. -/
theorem PaperPseudoHead.not_hasLiftedFibers_of_missing_lead
    {A : RetainedFieldFamily (O := O) (canonicalStructure (L := L) O hO.out P) S (n + 1) k}
    (H : PaperPseudoHead (O := O) (L := L) (P := P) (S := S) A)
    {b : Fin n → K} {t : RetainedFieldFamily.tags (O := O) A → RV0 O} {x z : K}
    (hx : (vfCons x b, t) ∈ A.carrier)
    (hnolead : ∀ j : RetainedFieldFamily.tags (O := O) A,
      ∃ y : K, (vfCons y b, t) ∈ A.carrier ∧ t j ≠ rv O y)
    (hrv : rv O z = rv O x) (hz : (vfCons z b, t) ∉ A.carrier) :
    ¬ H.HasLiftedFibers := by
  let p : Pt 1 (Fin H.srcArity) := (fun _ => x, t ∘ H.src)
  have hp : p ∈ paperFiberSource A H.src b t := ⟨rfl, hx⟩
  have hlead : ¬ ∃ i : Fin H.srcArity, ∀ w ∈ paperFiberSource A H.src b t,
      w.2 i = rv O (w.1 0) := by
    rintro ⟨i, hi⟩
    obtain ⟨y, hy, hne⟩ := hnolead (H.src i)
    exact hne (hi ((fun _ => y), t ∘ H.src) ⟨rfl, hy⟩)
  intro h
  obtain ⟨s, G, hG, present⟩ := h b t ⟨p, hp⟩
  have hfield := paperPseudoUnary_fst_eq_of_no_lead hG hlead
  let q : Pt 1 (Fin s) := (fun _ => z, (G p).2)
  have hq : paperRawLabels q ∈ paperRawLabels '' (G '' paperFiberSource A H.src b t) := by
    refine ⟨G p, mem_image_of_mem _ hp, ?_⟩
    unfold paperRawLabels
    rw [hfield p hp]
    exact congrArg (fun a => Sum.elim (fun _ : Unit => a) (G p).2) hrv.symm
  obtain ⟨w, hw, he⟩ := (H.fiber_pullback present q).mpr hq
  have hwz : w.1 0 = z := by
    simpa only [q, hfield w hw] using congrArg (fun v : Pt 1 (Fin s) => v.1 0) he
  exact hz (hwz ▸ hw.2)

end Heads

variable {F : OrderedFieldTerms L}

private def gridPair (hF : InterpretsOrderedFieldTerms (A := K) F) :
    ContractionPair S 2 0 0 := by
  let D : Set (Pt 2 (Fin 0)) := {p | ∀ i, p.1 i = 0 ∨ p.1 i = 1}
  let form : Pt 2 (Fin 0) → RV0 O := fun _ => 1
  have hD (R : Type) : MixedPred S (I := Fin 2) (R := R)
      (fun v _ => ∀ i, v i = 0 ∨ v i = 1) := by
    refine MixedPred.iInter fun i => (MixedPred.eq_zero hF i).or ?_
    have h := SortedDefinableOver.coordinate_eq_term (M := M₀) (A := S.carrier)
      (Var := VRVars (Fin 2) R) .vf i (vfOneTerm F)
    unfold MixedPred
    convert h using 1
    ext a
    rw [mem_ofPred_eq, mem_ofPred_eq, realize_vfOneTerm O hO.out P hF]
  have hgraph : SortedDefinableOver M₀ S.carrier {a | mixedTuple a ∈ formGraph form '' D} := by
    change MixedPred S (fun (v : Fin 2 → K) (t : Fin 1 → RV0 O) => (v, t) ∈ formGraph form '' D)
    refine ((hD (Fin 1)).and (mixedPred_rv_eq_param (S := S) (I := Fin 2) (0 : Fin 1) 1
      one_mem_base)).congr fun v t => ?_
    constructor
    · rintro ⟨hv, ht⟩
      exact ⟨(v, Fin.elim0), hv, Prod.ext rfl (funext fun i => by
        rw [Fin.eq_zero i]
        exact ht.symm)⟩
    · rintro ⟨p, hp, he⟩
      have hv : ∀ i, p.1 i = 0 ∨ p.1 i = 1 := hp
      rw [show p.1 = v from congrArg Prod.fst he] at hv
      exact ⟨hv, (congrFun (congrArg Prod.snd he) 0).symm⟩
  exact ⟨D, hD (Fin 0), ⟨le_rfl, fun _ _ i => i.elim0, fun _ _ => Set.toFinite _⟩,
    form, fun _ _ => rv_one_ne_zero, hgraph⟩

private theorem gridPair_permute_mem (hF : InterpretsOrderedFieldTerms (A := K) F)
    (σ : Equiv.Perm (Fin 2)) (v : Fin 2 → K) :
    (v, fun _ => 1) ∈ ((gridPair (S := S) hF).graphFamily.permuteVF σ).carrier ↔
      ∀ i, v i = 0 ∨ v i = 1 := by
  change (v ∘ σ.symm, fun _ => 1) ∈ (gridPair (S := S) hF).graphFamily.carrier ↔ _
  constructor
  · rintro ⟨p, hp, he⟩ i
    have e := congrFun (congrArg Prod.fst he) (σ i)
    change p.1 (σ i) = v (σ.symm (σ i)) at e
    rw [σ.symm_apply_apply] at e
    exact e ▸ hp (σ i)
  · intro hv
    refine ⟨(v ∘ σ.symm, Fin.elim0), fun i => hv (σ.symm i), Prod.ext rfl ?_⟩
    funext i
    rw [Fin.eq_zero i]
    rfl

private theorem gridPair_no_lifted_head (hF : InterpretsOrderedFieldTerms (A := K) F)
    {ε : K} (hε : ε ≠ 0) (hsmall : O.valuation ε < 1)
    (σ : Equiv.Perm (Fin 2)) (H : PaperPseudoHead ((gridPair (S := S) hF).graphFamily.permuteVF σ)) :
    ¬ PaperPseudoHead.HasLiftedFibers H := by
  let z := 1 + ε
  have hzrv : rv O z = rv O (1 : K) := (rv_eq_rv_iff_valuation O one_ne_zero).mpr (by
    simpa only [z, add_sub_cancel_left, map_one] using hsmall)
  have hz0 : z ≠ 0 := fun e => rv_one_ne_zero (by
    simpa only [e, map_zero, map_one] using hzrv.symm)
  have hz1 : z ≠ 1 := fun e => hε (add_left_cancel (e.trans (add_zero 1).symm))
  have mem (x : K) (hx : x = 0 ∨ x = 1) :
      (Fin.cons x (fun _ : Fin 1 => 0), fun _ => 1) ∈
        ((gridPair (S := S) hF).graphFamily.permuteVF σ).carrier :=
    (gridPair_permute_mem hF σ _).mpr (Fin.cases hx (fun _ => Or.inl rfl))
  refine PaperPseudoHead.not_hasLiftedFibers_of_missing_lead H (mem 1 (Or.inr rfl)) ?_ hzrv ?_
  · intro j
    exact ⟨0, mem 0 (Or.inl rfl), by simpa only [map_zero] using (rv_one_ne_zero (O := O))⟩
  · intro hz
    exact ((gridPair_permute_mem hF σ _).mp hz 0).elim hz0 hz1

end IntegrationTCVF.Section5

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section5
  IntegrationTCVF.Section3 IntegrationTCVF.Section4 FirstOrder FirstOrder.Language

universe u

variable {L : Language.{u, u}} {E : Type u} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {K : Type u} {F : OrderedFieldTerms L} {powerGraph : E → L.Formula (Fin 2)} {T : L.Theory}
  [T.IsUniversal] {Tv : (convexLanguage L).Theory}

omit [IsStrictOrderedRing E] in
/-- For the zero-one grid with constant volume form, neither coordinate order admits a first
pseudo head with lifts directly on all pinned unary fibers. The initially regularized fibers
have the leading-term coordinate that these pinned sources lack. -/
theorem exists_pair_no_lifted_first_head (M : TCVFModel T Tv F powerGraph K) :
    letI _instField := M.d.field
    letI _instOrder := M.d.order
    letI _instRing := M.d.orderedRing
    letI _instStructure := M.d.languageStructure
    letI _instResidueStructure := M.d.residueStructure
    letI _instConvex : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
    ∀ {S : SortedSubstructure (canonicalStructure (L := L) M.d.ring M.d.convex M.d.rvPowers.pow)},
      M.IsPaperBase S → ∃ A : ContractionPair S 2 0 0,
        ∀ (σ : Equiv.Perm (Fin 2)) (H : PaperPseudoHead (A.graphFamily.permuteVF σ)),
          ¬ PaperPseudoHead.HasLiftedFibers H := by
  letI instField := M.d.field
  letI instOrder := M.d.order
  letI instRing := M.d.orderedRing
  letI instStructure := M.d.languageStructure
  letI instResidueStructure := M.d.residueStructure
  letI instConvex : Fact (IsOrderConvex M.d.ring) := ⟨M.d.convex⟩
  intro S _
  obtain ⟨ε, hε, hsmall⟩ :=
    (Valuation.isNontrivial_iff_exists_lt_one M.d.ring.valuation).mp M.nontrivial
  exact ⟨gridPair M.d.orderedTerms, gridPair_no_lifted_head M.d.orderedTerms hε hsmall⟩

end IntegrationTCVF.Section5
