module

public import TCVFSection5.StandardContractions
public import TCVFSection5.TwoCells
public import TCVFSection5.BlowupCongruence

/-!
# Two-cell fibers and comparison of the two contraction orders

The fibers are taken on the form graph, over all the tags of the indicated contraction
stage. The measured comparisons use the degree-two component of the terminal object.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3
  IntegrationTCVF.Section4 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "Fam" => RetainedFieldFamily M₀ S
local notation "Pt" => fun (n : ℕ) (I : Type) => PreparationPoint O (Fin n) I
attribute [local instance] Preorder.topology

variable {m n k : ℕ} {kind : SpecialKind}

/-- The coordinate orders 12 and 21 use Lean indices 0 and 1. -/
@[expose] def order12 : Equiv.Perm (Fin 2) := Equiv.refl _
@[expose] def order21 : Equiv.Perm (Fin 2) := Equiv.swap 0 1

namespace StandardContraction

/-- The VF plane of the preimage of one full terminal tuple. The old tags are determined
on this preimage by `exists_oldTags`. The plane uses the original VF coordinates. -/
@[expose] def planeFiber {A : Fam 2 k} {σ : Equiv.Perm (Fin 2)}
    (C : StandardContraction kind A σ) (s : Fin C.arity → RV0 O) : Set (K × K) :=
  {z | ∃ t, (![z.1, z.2], t) ∈ A.carrier ∧ C.contract (![z.1, z.2], t) = s}

end StandardContraction

/-- Immediately after two heads the target has a complementary VF tuple `q.1` and
RV history `q.2`. In run order the full inverse image is one plane cell with that
VF tuple and a single old tag tuple appended. -/
@[expose] def TwoHeadCellFibers {A : Fam (n + 2) k} {B : Fam (n + 1) (k + 1)}
    {D : Fam n (k + 2)} (f : Pt (n + 2) A.tags → Pt (n + 2) B.tags)
    (g : Pt (n + 1) B.tags → Pt (n + 1) D.tags) : Prop :=
  ∀ q ∈ D.carrier, ∃ (cell : Set (K × K)) (old : A.tags → RV0 O),
    IsTwoCell ((SortedStructure.termGenerated M₀ (centerAssignment O hO.out P S q.1)).adjoinRV
      (range q.2)) cell ∧
    A.carrier ∩ (contractHead g ∘ contractHead f) ⁻¹' {q} =
      (fun z : K × K => (Fin.cons z.1 (Fin.cons z.2 q.1), old)) '' cell

/-- A run with a distinguished consecutive pair of heads, indexed by the number of
preceding heads and by the actual composite lift. At the distinguished stage the
two-head map has 2-cell fibers over the untouched coordinates and the accumulated tags. -/
inductive TwoCellFiberRun (kind : SpecialKind) : ℕ → {v k d : ℕ} → (A : Fam v k) →
    (T : Fam 0 d) → (Pt v A.tags → Pt v T.tags) → Prop
  | here {n k d : ℕ} {A : Fam (n + 2) k} {B : Fam (n + 1) (k + 1)}
      {D : Fam n (k + 2)} {T : Fam 0 d} {f g h}
      (first : ContractionHead kind A B f) (second : ContractionHead kind B D g)
      (fibers : TwoHeadCellFibers (A := A) (B := B) (D := D) f g)
      (tail : ContractionRun kind D T h) :
      TwoCellFiberRun kind 0 A T (consLift f (consLift g h))
  | next {j n k d : ℕ} {A : Fam (n + 1) k} {B : Fam n (k + 1)} {T : Fam 0 d} {f g}
      (head : ContractionHead kind A B f) (tail : TwoCellFiberRun kind j B T g) :
      TwoCellFiberRun kind (j + 1) A T (consLift f g)

namespace ContractionPair

/-- Read the two VF coordinates of the pair as a plane over its original RV tags. -/
@[expose] def planeFamily (A : ContractionPair S 2 m 0) :
    Set ((K × K) × (Fin m → RV0 O)) :=
  {p | (![p.1.1, p.1.2], p.2) ∈ A.carrier}

/-- The two runs act on the same form graph and have the same measured degree-two class. -/
@[expose] def HasEqualMeasuredOrders (A : ContractionPair S 2 m 0) : Prop :=
  ∃ (C : StandardContraction .pseudo A.graphFamily order12)
    (D : StandardContraction .pseudo A.graphFamily order21),
    (muRV M₀ S).lpcls (A.measured C) = (muRV M₀ S).lpcls (A.measured D)

/-- Double boundedness of each measured object supplies its representative in μRV^db[2]. -/
@[expose] def HasEqualMeasuredOrdersDb (A : ContractionPair S 2 m 0) : Prop :=
  ∃ (C : StandardContraction .proper A.graphFamily order12)
    (D : StandardContraction .proper A.graphFamily order21)
    (hC : MuRVObject.IsDoublyBounded (A.measured C))
    (hD : MuRVObject.IsDoublyBounded (A.measured D)),
    (muRVdb M₀ S).lpcls ⟨A.measured C, hC⟩ = (muRVdb M₀ S).lpcls ⟨A.measured D, hD⟩

variable (I : RVAlgebraInputs S) (Pin : PreparationInputs S)
  {F : OrderedFieldTerms L} (Icov : CovarianceInputs (L := L) O P F)
  (pts : BaseVFPoints S) (charts : PositioningChartHypotheses S)
  (head : HeadPreparationHypotheses (L := L) O hO.out P S)

include I Pin Icov pts charts head

end ContractionPair

end IntegrationTCVF.Section5
