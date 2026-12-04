module

public import TCVFSection3.TensorMap
public import TCVFSection3.FiniteInclusion

/-!
# Faces of presented semirings

Let `Q` be a property of the objects of a presented Grothendieck semiring `K₊ C[*]` that behaves like
"doubly bounded": it is invariant under isomorphisms, holds for the empty and the unit objects, an
object cut into two parts has it exactly when both parts have it, and a product has it exactly when
both factors have it or one factor is empty (`FaceData`). Then the inclusion of the full
subcategory, `K₊ C_Q[*] → K₊ C[*]`, is injective (`GradedScissors.fullInclusion_injective`).

The proof is a retraction onto `K₊ C_Q[*]` with an absorbing element `∞` added (`Absorb`): the class
of an object goes to itself if it has `Q` and to `∞` otherwise (`faceRetraction`). The addition and
multiplication of `Absorb R` are those of `R`, with `∞` absorbing except that `0 · ∞ = 0`; it is a
semiring when `R` has no zero divisors and no two nonzero elements with sum `0` (`FaceHyp`). These
hold in `K₊ C_Q[*]` because the nonemptiness of objects is a homomorphism to the two-element
semiring `{0, 1}` with `1 + 1 = 1` (`Supp`, `faceSupport`) that vanishes only at `0`.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

/-! ### The semiring of supports -/

/-- The two-element semiring `{0, 1}` with `1 + 1 = 1`: whether a class is nonempty. -/
@[ext]
structure Supp where
  /-- Whether the class is nonempty. -/
  val : Bool

namespace Supp

instance : Add Supp := ⟨fun a b => ⟨a.val || b.val⟩⟩
instance : Mul Supp := ⟨fun a b => ⟨a.val && b.val⟩⟩
instance : Zero Supp := ⟨⟨false⟩⟩
instance : One Supp := ⟨⟨true⟩⟩

instance : CommSemiring Supp where
  add_assoc a b c := by
    obtain ⟨a⟩ := a; obtain ⟨b⟩ := b; obtain ⟨c⟩ := c
    cases a <;> cases b <;> cases c <;> rfl
  zero_add a := by obtain ⟨a⟩ := a; cases a <;> rfl
  add_zero a := by obtain ⟨a⟩ := a; cases a <;> rfl
  add_comm a b := by obtain ⟨a⟩ := a; obtain ⟨b⟩ := b; cases a <;> cases b <;> rfl
  mul_assoc a b c := by
    obtain ⟨a⟩ := a; obtain ⟨b⟩ := b; obtain ⟨c⟩ := c
    cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by obtain ⟨a⟩ := a; cases a <;> rfl
  mul_one a := by obtain ⟨a⟩ := a; cases a <;> rfl
  zero_mul a := by obtain ⟨a⟩ := a; cases a <;> rfl
  mul_zero a := by obtain ⟨a⟩ := a; cases a <;> rfl
  left_distrib a b c := by
    obtain ⟨a⟩ := a; obtain ⟨b⟩ := b; obtain ⟨c⟩ := c
    cases a <;> cases b <;> cases c <;> rfl
  right_distrib a b c := by
    obtain ⟨a⟩ := a; obtain ⟨b⟩ := b; obtain ⟨c⟩ := c
    cases a <;> cases b <;> cases c <;> rfl
  mul_comm a b := by obtain ⟨a⟩ := a; obtain ⟨b⟩ := b; cases a <;> cases b <;> rfl
  nsmul := nsmulRec
  npow := npowRec

theorem one_ne_zero' : (1 : Supp) ≠ 0 := fun h => Bool.noConfusion (congrArg Supp.val h)

theorem eq_zero_of_add_eq_zero {a b : Supp} (h : a + b = 0) : a = 0 ∧ b = 0 := by
  obtain ⟨a⟩ := a; obtain ⟨b⟩ := b
  cases a <;> cases b
  · exact ⟨rfl, rfl⟩
  all_goals exact absurd (congrArg Supp.val h) (by decide)

theorem eq_zero_or_eq_zero_of_mul_eq_zero {a b : Supp} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  obtain ⟨a⟩ := a; obtain ⟨b⟩ := b
  cases a <;> cases b
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact absurd (congrArg Supp.val h) (by decide)

theorem sum_eq_zero {ι : Type*} (s : Finset ι) (f : ι → Supp) (h : ∑ i ∈ s, f i = 0) :
    ∀ i ∈ s, f i = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun i hi => absurd hi (Finset.notMem_empty i)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at h
    obtain ⟨h1, h2⟩ := eq_zero_of_add_eq_zero h
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact h1
    · exact ih h2 i hi

end Supp

/-! ### A semiring with an absorbing element -/

/-- The hypotheses under which `R` with an absorbing element is a semiring. -/
class FaceHyp (R : Type*) [Semiring R] : Prop where
  one_ne_zero : (1 : R) ≠ 0
  eq_zero_or_eq_zero_of_mul_eq_zero : ∀ a b : R, a * b = 0 → a = 0 ∨ b = 0
  eq_zero_of_add_eq_zero : ∀ a b : R, a + b = 0 → a = 0

/-- `R` with an absorbing element `∞`. -/
inductive Absorb (R : Type*) where
  /-- An element of `R`. -/
  | fin : R → Absorb R
  /-- The absorbing element. -/
  | top : Absorb R

namespace Absorb

variable {R : Type*} [Semiring R]

/-- The addition: that of `R`, with `∞` absorbing. -/
@[expose]
def add : Absorb R → Absorb R → Absorb R
  | fin a, fin b => fin (a + b)
  | _, _ => top

open Classical in
/-- The multiplication: that of `R`, with `∞` absorbing except `0 · ∞ = 0`. -/
@[expose]
def mul : Absorb R → Absorb R → Absorb R
  | fin a, fin b => fin (a * b)
  | fin a, top => if a = 0 then fin 0 else top
  | top, fin b => if b = 0 then fin 0 else top
  | top, top => top

instance : Add (Absorb R) := ⟨add⟩
instance : Mul (Absorb R) := ⟨mul⟩
instance : Zero (Absorb R) := ⟨fin 0⟩
instance : One (Absorb R) := ⟨fin 1⟩

theorem fin_add_fin (a b : R) : fin a + fin b = fin (a + b) := rfl
theorem add_top (x : Absorb R) : x + top = top := by cases x <;> rfl
theorem top_add (x : Absorb R) : top + x = top := by cases x <;> rfl
theorem fin_mul_fin (a b : R) : fin a * fin b = fin (a * b) := rfl
theorem top_mul_top : (top : Absorb R) * top = top := rfl

open Classical in
theorem fin_mul_top (a : R) : fin a * top = if a = 0 then fin 0 else top := rfl

open Classical in
theorem top_mul_fin (b : R) : top * fin b = if b = 0 then fin 0 else top := rfl

theorem zero_def : (0 : Absorb R) = fin 0 := rfl
theorem one_def : (1 : Absorb R) = fin 1 := rfl

omit [Semiring R] in
theorem fin_injective : Function.Injective (fin : R → Absorb R) := fun _ _ h => by cases h; rfl

variable [FaceHyp R]

theorem mul_eq_zero_iff (a b : R) : a * b = 0 ↔ a = 0 ∨ b = 0 :=
  ⟨FaceHyp.eq_zero_or_eq_zero_of_mul_eq_zero a b, fun h => by
    rcases h with rfl | rfl
    · exact zero_mul b
    · exact mul_zero a⟩

theorem add_eq_zero_iff (a b : R) : a + b = 0 ↔ a = 0 ∧ b = 0 :=
  ⟨fun h => ⟨FaceHyp.eq_zero_of_add_eq_zero a b h,
    FaceHyp.eq_zero_of_add_eq_zero b a ((add_comm b a).trans h)⟩,
    fun ⟨ha, hb⟩ => by rw [ha, hb, add_zero]⟩

open Classical in
instance instSemiring : Semiring (Absorb R) where
  add_assoc a b c := by
    rcases a with a | _ <;> rcases b with b | _ <;> rcases c with c | _ <;>
      simp only [fin_add_fin, add_top, top_add, add_assoc]
  zero_add a := by rcases a with a | _ <;> simp only [zero_def, fin_add_fin, add_top, zero_add]
  add_zero a := by rcases a with a | _ <;> simp only [zero_def, fin_add_fin, top_add, add_zero]
  add_comm a b := by
    rcases a with a | _ <;> rcases b with b | _ <;> simp only [fin_add_fin, add_top, top_add, add_comm]
  mul_assoc a b c := by
    rcases a with a | _ <;> rcases b with b | _ <;> rcases c with c | _ <;>
      simp only [fin_mul_fin, fin_mul_top, top_mul_fin, top_mul_top] <;>
      (try split_ifs) <;>
      simp_all [fin_mul_fin, fin_mul_top, top_mul_fin, top_mul_top, mul_eq_zero_iff, mul_assoc]
  one_mul a := by
    rcases a with a | _
    · simp only [one_def, fin_mul_fin, one_mul]
    · simp [one_def, fin_mul_top, FaceHyp.one_ne_zero]
  mul_one a := by
    rcases a with a | _
    · simp only [one_def, fin_mul_fin, mul_one]
    · simp [one_def, top_mul_fin, FaceHyp.one_ne_zero]
  zero_mul a := by
    rcases a with a | _
    · simp only [zero_def, fin_mul_fin, zero_mul]
    · simp [zero_def, fin_mul_top]
  mul_zero a := by
    rcases a with a | _
    · simp only [zero_def, fin_mul_fin, mul_zero]
    · simp [zero_def, top_mul_fin]
  left_distrib a b c := by
    rcases a with a | _ <;> rcases b with b | _ <;> rcases c with c | _ <;>
      simp only [fin_mul_fin, fin_mul_top, top_mul_fin, top_mul_top, fin_add_fin, add_top,
        top_add] <;>
      (try split_ifs) <;>
      simp_all [fin_add_fin, add_top, top_add, add_eq_zero_iff, mul_add]
  right_distrib a b c := by
    rcases a with a | _ <;> rcases b with b | _ <;> rcases c with c | _ <;>
      simp only [fin_mul_fin, fin_mul_top, top_mul_fin, top_mul_top, fin_add_fin, add_top,
        top_add] <;>
      (try split_ifs) <;>
      simp_all [fin_add_fin, add_top, top_add, add_eq_zero_iff, add_mul]
  nsmul := nsmulRec
  npow := npowRec

/-- `R → R ∪ {∞}`, an injective homomorphism of semirings. -/
@[expose]
def finHom : R →+* Absorb R where
  toFun := fin
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

end Absorb

/-! ### Faces of a presented semiring -/

namespace GradedScissors

universe u

variable (C : GradedScissors.{u}) (Q : ∀ {k}, C.Obj k → Prop)

/-- Emptiness is compatible with the relations of `C`: it is invariant under isomorphisms, the unit
is nonempty, a cut object is empty exactly when both parts are, and a product exactly when one
factor is. -/
structure EmptyData : Prop where
  empty_iso : ∀ {k} {U V : C.Obj k}, C.Iso U V → (C.IsEmpty U ↔ C.IsEmpty V)
  unit_nonempty : ∀ {U : C.Obj 0}, C.IsUnit U → ¬ C.IsEmpty U
  empty_cut : ∀ {k} {U V W : C.Obj k}, C.IsCut U V W →
    (C.IsEmpty U ↔ C.IsEmpty V ∧ C.IsEmpty W)
  empty_prod : ∀ {k l} {U : C.Obj k} {V : C.Obj l} {W : C.Obj (k + l)}, C.IsProduct U V W →
    (C.IsEmpty W ↔ C.IsEmpty U ∨ C.IsEmpty V)

/-- The properties of a "face" `Q` of `C`: invariant under isomorphisms, containing the empty and the
unit objects, an object cut into two parts has `Q` exactly when both parts do, and a product has
`Q` exactly when both factors do or one factor is empty; and emptiness is compatible with the
relations. -/
structure FaceData : Prop extends EmptyData C where
  iso_iff : ∀ {k} {U V : C.Obj k}, C.Iso U V → (Q U ↔ Q V)
  of_empty : ∀ {k} {U : C.Obj k}, C.IsEmpty U → Q U
  of_unit : ∀ {U : C.Obj 0}, C.IsUnit U → Q U
  cut_iff : ∀ {k} {U V W : C.Obj k}, C.IsCut U V W → (Q U ↔ Q V ∧ Q W)
  prod_iff : ∀ {k l} {U : C.Obj k} {V : C.Obj l} {W : C.Obj (k + l)}, C.IsProduct U V W →
    (Q W ↔ (Q U ∧ Q V) ∨ C.IsEmpty U ∨ C.IsEmpty V)

variable {C Q}

open Classical in
/-- The support `K₊ C_Q[*] → {0, 1}`: whether a class is nonempty. -/
@[expose]
def faceSupport (hF : C.EmptyData) (Q : ∀ {k}, C.Obj k → Prop) : (C.full Q).Semiring →+* Supp :=
  (C.full Q).semiringLift (fun U => if C.IsEmpty U.1 then 0 else 1)
    (fun {_ U V} h => by
      by_cases hU : C.IsEmpty U.1
      · rw [ite_eq_left hU, ite_eq_left ((hF.empty_iso h).mp hU)]
      · rw [ite_eq_right hU, ite_eq_right fun hV => hU ((hF.empty_iso h).mpr hV)])
    (fun {_ U} h => ite_eq_left h)
    (fun {U} h => ite_eq_right (hF.unit_nonempty h))
    (fun {_ U V W} h => by
      have hc := hF.empty_cut h
      by_cases hV : C.IsEmpty V.1 <;> by_cases hW : C.IsEmpty W.1
      · rw [ite_eq_left (hc.mpr ⟨hV, hW⟩), ite_eq_left hV, ite_eq_left hW, add_zero]
      · rw [ite_eq_right fun hU => hW (hc.mp hU).2, ite_eq_left hV, ite_eq_right hW, zero_add]
      · rw [ite_eq_right fun hU => hV (hc.mp hU).1, ite_eq_right hV, ite_eq_left hW, add_zero]
      · rw [ite_eq_right fun hU => hV (hc.mp hU).1, ite_eq_right hV, ite_eq_right hW]
        rfl)
    (fun {_ _ U V W} h => by
      have hp := hF.empty_prod h
      by_cases hU : C.IsEmpty U.1 <;> by_cases hV : C.IsEmpty V.1
      · rw [ite_eq_left (hp.mpr (Or.inl hU)), ite_eq_left hU, zero_mul]
      · rw [ite_eq_left (hp.mpr (Or.inl hU)), ite_eq_left hU, zero_mul]
      · rw [ite_eq_left (hp.mpr (Or.inr hV)), ite_eq_left hV, mul_zero]
      · rw [ite_eq_right fun hW => (hp.mp hW).elim hU hV, ite_eq_right hU, ite_eq_right hV, mul_one])

open Classical in
theorem faceSupport_cls (hF : C.EmptyData) {k : ℕ} (U : (C.full Q).Obj k) :
    faceSupport hF Q ((C.full Q).cls U) = if C.IsEmpty U.1 then 0 else 1 := by
  unfold faceSupport
  exact semiringLift_cls (C := C.full Q) _ _ (fun h => ite_eq_left h)
    (fun h => ite_eq_right (hF.unit_nonempty h)) _ _ U

/-- The support vanishes only at `0`, when the classes of `C_Q` are closed under products and contain
`1`. -/
theorem eq_zero_of_faceSupport (hF : C.EmptyData)
    (hmul : ∀ {k l : ℕ} (U : (C.full Q).Obj k) (V : (C.full Q).Obj l), ∃ W : (C.full Q).Obj (k + l),
      (C.full Q).cls U * (C.full Q).cls V = (C.full Q).cls W)
    (U1 : (C.full Q).Obj 0) (h1 : (C.full Q).cls U1 = 1) {x : (C.full Q).Semiring}
    (hx : faceSupport hF Q x = 0) : x = 0 := by
  classical
  obtain ⟨n, g, rfl⟩ := exists_sum_cls (C.full Q) hmul U1 h1 x
  rw [map_sum] at hx
  refine Finset.sum_eq_zero fun i hi => ?_
  have h := Supp.sum_eq_zero _ _ hx i hi
  rw [faceSupport_cls] at h
  by_cases hE : C.IsEmpty (g i).2.1
  · exact cls_eq_zero (C := C.full Q) hE
  · rw [ite_eq_right hE] at h
    exact absurd h Supp.one_ne_zero'

/-- `K₊ C_Q[*]` satisfies the hypotheses of `Absorb`. -/
theorem faceHyp (hF : C.EmptyData)
    (hmul : ∀ {k l : ℕ} (U : (C.full Q).Obj k) (V : (C.full Q).Obj l), ∃ W : (C.full Q).Obj (k + l),
      (C.full Q).cls U * (C.full Q).cls V = (C.full Q).cls W)
    (U1 : (C.full Q).Obj 0) (h1 : (C.full Q).cls U1 = 1) : FaceHyp (C.full Q).Semiring where
  one_ne_zero h := Supp.one_ne_zero' (by rw [← map_one (faceSupport hF Q), h, map_zero])
  eq_zero_or_eq_zero_of_mul_eq_zero a b h := by
    have h' : faceSupport hF Q a * faceSupport hF Q b = 0 := by rw [← map_mul, h, map_zero]
    rcases Supp.eq_zero_or_eq_zero_of_mul_eq_zero h' with ha | hb
    · exact Or.inl (eq_zero_of_faceSupport hF hmul U1 h1 ha)
    · exact Or.inr (eq_zero_of_faceSupport hF hmul U1 h1 hb)
  eq_zero_of_add_eq_zero a b h := by
    have h' : faceSupport hF Q a + faceSupport hF Q b = 0 := by rw [← map_add, h, map_zero]
    exact eq_zero_of_faceSupport hF hmul U1 h1 (Supp.eq_zero_of_add_eq_zero h').1

open Classical in
/-- **The retraction onto the face**: `[U] ↦ [U]` if `U` has `Q`, and `∞` otherwise. -/
@[expose]
def faceRetraction (hF : FaceData C Q) [FaceHyp (C.full Q).Semiring] :
    C.Semiring →+* Absorb (C.full Q).Semiring :=
  C.semiringLift (fun U => if h : Q U then Absorb.fin ((C.full Q).cls ⟨U, h⟩) else Absorb.top)
    (fun {_ U V} h => by
      by_cases hU : Q U
      · have hV := (hF.iso_iff h).mp hU
        rw [dite_eq_left hU, dite_eq_left hV]
        exact congrArg Absorb.fin (cls_eq_of_iso (C := C.full Q) (U := ⟨U, hU⟩) (V := ⟨V, hV⟩) h)
      · rw [dite_eq_right hU, dite_eq_right fun hV => hU ((hF.iso_iff h).mpr hV)])
    (fun {_ U} h => by
      rw [dite_eq_left (hF.of_empty h)]
      exact congrArg Absorb.fin (cls_eq_zero (C := C.full Q) (U := ⟨U, hF.of_empty h⟩) h))
    (fun {U} h => by
      rw [dite_eq_left (hF.of_unit h)]
      exact congrArg Absorb.fin (cls_eq_one (C := C.full Q) (U := ⟨U, hF.of_unit h⟩) h))
    (fun {_ U V W} h => by
      have hc := hF.cut_iff h
      by_cases hU : Q U
      · rw [dite_eq_left hU, dite_eq_left (hc.mp hU).1, dite_eq_left (hc.mp hU).2, Absorb.fin_add_fin]
        exact congrArg Absorb.fin (cls_eq_add (C := C.full Q) (U := ⟨U, hU⟩)
          (V := ⟨V, (hc.mp hU).1⟩) (W := ⟨W, (hc.mp hU).2⟩) h)
      · rw [dite_eq_right hU]
        by_cases hV : Q V
        · rw [dite_eq_right fun hW => hU (hc.mpr ⟨hV, hW⟩), Absorb.add_top]
        · rw [dite_eq_right hV, Absorb.top_add])
    (fun {_ _ U V W} h => by
      have hp := hF.prod_iff h
      have he := hF.empty_prod h
      have hsupp {m : ℕ} (X : C.Obj m) (hX : Q X) (hXe : ¬ C.IsEmpty X) :
          (C.full Q).cls ⟨X, hX⟩ ≠ 0 := fun h0 => by
        have := faceSupport_cls hF.toEmptyData (⟨X, hX⟩ : (C.full Q).Obj m)
        rw [h0, map_zero, ite_eq_right hXe] at this
        exact Supp.one_ne_zero' this.symm
      by_cases hU : Q U <;> by_cases hV : Q V
      · have hW := hp.mpr (Or.inl ⟨hU, hV⟩)
        rw [dite_eq_left hW, dite_eq_left hU, dite_eq_left hV, Absorb.fin_mul_fin]
        exact congrArg Absorb.fin (cls_eq_mul (C := C.full Q) (U := ⟨U, hU⟩) (V := ⟨V, hV⟩)
          (W := ⟨W, hW⟩) h)
      · rw [dite_eq_left hU, dite_eq_right hV, Absorb.fin_mul_top]
        by_cases hUe : C.IsEmpty U
        · have hW := hp.mpr (Or.inr (Or.inl hUe))
          rw [dite_eq_left hW, ite_eq_left (cls_eq_zero (C := C.full Q) (U := ⟨U, hU⟩) hUe)]
          exact congrArg Absorb.fin (cls_eq_zero (C := C.full Q) (U := ⟨W, hW⟩)
            (he.mpr (Or.inl hUe)))
        · rw [ite_eq_right (hsupp U hU hUe), dite_eq_right fun hW => ?_]
          rcases hp.mp hW with ⟨-, h'⟩ | h' | h'
          · exact hV h'
          · exact hUe h'
          · exact hV (hF.of_empty h')
      · rw [dite_eq_right hU, dite_eq_left hV, Absorb.top_mul_fin]
        by_cases hVe : C.IsEmpty V
        · have hW := hp.mpr (Or.inr (Or.inr hVe))
          rw [dite_eq_left hW, ite_eq_left (cls_eq_zero (C := C.full Q) (U := ⟨V, hV⟩) hVe)]
          exact congrArg Absorb.fin (cls_eq_zero (C := C.full Q) (U := ⟨W, hW⟩)
            (he.mpr (Or.inr hVe)))
        · rw [ite_eq_right (hsupp V hV hVe), dite_eq_right fun hW => ?_]
          rcases hp.mp hW with ⟨h', -⟩ | h' | h'
          · exact hU h'
          · exact hU (hF.of_empty h')
          · exact hVe h'
      · rw [dite_eq_right hU, dite_eq_right hV, Absorb.top_mul_top, dite_eq_right fun hW => ?_]
        rcases hp.mp hW with ⟨h', -⟩ | h' | h'
        · exact hU h'
        · exact hU (hF.of_empty h')
        · exact hV (hF.of_empty h'))

theorem faceRetraction_fullInclusion (hF : FaceData C Q) [FaceHyp (C.full Q).Semiring] :
    (faceRetraction hF).comp (C.fullInclusion Q) = Absorb.finHom :=
  semiringHom_ext (C.full Q) fun {_} U => by
    rw [RingHom.comp_apply, fullInclusion_cls]
    unfold faceRetraction
    rw [semiringLift_cls, dite_eq_left U.2]
    rfl

/-- **The inclusion of a face is injective** on the presented semirings. -/
theorem fullInclusion_injective (hF : FaceData C Q)
    (hmul : ∀ {k l : ℕ} (U : (C.full Q).Obj k) (V : (C.full Q).Obj l), ∃ W : (C.full Q).Obj (k + l),
      (C.full Q).cls U * (C.full Q).cls V = (C.full Q).cls W)
    (U1 : (C.full Q).Obj 0) (h1 : (C.full Q).cls U1 = 1) :
    Function.Injective (C.fullInclusion Q) := by
  have := faceHyp hF.toEmptyData hmul U1 h1
  intro x y hxy
  have h := congrArg (faceRetraction hF) hxy
  rw [← RingHom.comp_apply, ← RingHom.comp_apply, faceRetraction_fullInclusion] at h
  exact Absorb.fin_injective h

end GradedScissors

end IntegrationTCVF.Section3
