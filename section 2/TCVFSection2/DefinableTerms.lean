module

public import Mathlib.ModelTheory.Definability

/-!
# Definability with parameters: terms and atomic relations

The lemmas of §2.3 are stated for sets definable with arbitrary parameters: "for
convenience, we shall enlarge `S` so that all the relevant parametrically definable sets
become definable". Here `Def L' s` is Mathlib's definability of `s ⊆ K^β` in a first-order
language `L'` with all of `K` as parameters. For the field sort of `T`-convex valued fields
`L'` is the language `L_convex` of the first paper, in which the order and the field
operations are named; the lemmas below only use that the graphs of the relations and
functions involved are definable.

A function of the coordinates is a *definable term* (`IsDefTerm`) if its graph is definable.
Coordinates and constants are definable terms, definable terms can be substituted into
definable sets (`def_subst`), and a relation with a definable graph composed with definable
terms is definable (`def_rel₂`, `def_rel₃`).
-/

public section

namespace IntegrationTCVF.Section2

open FirstOrder Set

variable {K : Type*} (L' : FirstOrder.Language) [L'.Structure K]

/-- Definability in `L'` with all elements of `K` as parameters. -/
abbrev Def {α : Type*} (s : Set (α → K)) : Prop :=
  (univ : Set K).Definable L' s

/-- A function of finitely many coordinates is a definable term if its graph is definable; the
coordinate `none` carries the value. -/
@[expose]
def IsDefTerm {β : Type*} (t : (β → K) → K) : Prop :=
  Def L' {w : Option β → K | w none = t (w ∘ some)}

variable {L'}

theorem Def.preimage {α β : Type*} {s : Set (α → K)} (h : Def L' s) (σ : α → β) :
    Def L' {v : β → K | v ∘ σ ∈ s} :=
  h.preimage_comp σ

private theorem option_elim_comp_some {β : Type*} (a : K) (v : β → K) :
    (fun o : Option β => o.elim a v) ∘ some = v := rfl

/-- Substitution of a definable term for one coordinate of a definable set. -/
theorem def_subst {β : Type*} [Finite β] {t : (β → K) → K} (ht : IsDefTerm L' t)
    {S : Set (Option β → K)} (hS : Def L' S) :
    Def L' {v : β → K | (fun o : Option β => o.elim (t v) v) ∈ S} := by
  let σ : Option β → β ⊕ Unit := fun o => o.elim (Sum.inr ()) Sum.inl
  have h1 := ht.preimage σ
  have h2 := hS.preimage σ
  have h3 := (h1.inter h2).exists_of_finite (β := Unit)
  convert h3 using 1
  ext v
  have key (u : Unit → K) : (Sum.elim v u ∘ σ) = fun o : Option β => o.elim (u ()) v := by
    funext o
    cases o <;> rfl
  simp only [mem_ofPred_eq, mem_inter_iff, key]
  constructor
  · intro hv
    exact ⟨fun _ => t v, rfl, hv⟩
  · rintro ⟨u, hu, hS'⟩
    have hu' : u () = t v := hu
    rwa [hu'] at hS'

theorem isDefTerm_coord {β : Type*} (i : β) : IsDefTerm L' (fun v : β → K => v i) := by
  have h := (Definable.diagonal (L := L') (univ : Set K)).preimage_comp
    (![none, some i] : Fin 2 → Option β)
  show Def L' _
  convert h using 2
  ext w
  simp [Function.comp_def]

theorem isDefTerm_const {β : Type*} (c : K) : IsDefTerm L' (fun _ : β → K => c) := by
  have h := (Definable.singleton_of_mem (L := L') (mem_univ c)).preimage_comp
    (fun _ : Fin 1 => (none : Option β))
  show Def L' _
  convert h using 2
  ext w
  simp [Function.comp_def]

theorem IsDefTerm.precomp {β γ : Type*} {t : (β → K) → K} (ht : IsDefTerm L' t) (σ : β → γ) :
    IsDefTerm L' (fun v : γ → K => t (v ∘ σ)) := by
  have h := ht.preimage (Option.map σ)
  show Def L' _
  convert h using 2
  ext w
  simp only [mem_ofPred_eq, Function.comp_apply, Option.map_none]
  rfl

/-- A binary relation with a definable graph, applied to two definable terms. -/
theorem def_rel₂ {β : Type*} [Finite β] {R : K → K → Prop}
    (hR : Def L' {x : Fin 2 → K | R (x 0) (x 1)}) {s t : (β → K) → K}
    (hs : IsDefTerm L' s) (ht : IsDefTerm L' t) : Def L' {v : β → K | R (s v) (t v)} := by
  have g1 : Def L' {u : Option (Option β) → K | R (u (some none)) (u none)} := by
    have h := hR.preimage (![some none, none] : Fin 2 → Option (Option β))
    convert h using 1
    ext; rfl
  have g2 : Def L' {w : Option β → K | R (w none) (t (w ∘ some))} := by
    have h := def_subst (ht.precomp some) g1
    convert h using 1
    ext; rfl
  have g3 := def_subst hs g2
  convert g3 using 1
  ext; rfl

/-- A ternary relation with a definable graph, applied to three definable terms. -/
theorem def_rel₃ {β : Type*} [Finite β] {R : K → K → K → Prop}
    (hR : Def L' {x : Fin 3 → K | R (x 0) (x 1) (x 2)}) {r s t : (β → K) → K}
    (hr : IsDefTerm L' r) (hs : IsDefTerm L' s) (ht : IsDefTerm L' t) :
    Def L' {v : β → K | R (r v) (s v) (t v)} := by
  have g1 : Def L' {u : Option (Option (Option β)) → K |
      R (u (some (some none))) (u (some none)) (u none)} := by
    have h := hR.preimage
      (![some (some none), some none, none] : Fin 3 → Option (Option (Option β)))
    convert h using 1
    ext; rfl
  have g2 : Def L' {x : Option (Option β) → K |
      R (x (some none)) (x none) (t (x ∘ some ∘ some))} := by
    have h := def_subst ((ht.precomp some).precomp some) g1
    convert h using 1
    ext; rfl
  have g3 : Def L' {w : Option β → K | R (w none) (s (w ∘ some)) (t (w ∘ some))} := by
    have h := def_subst (hs.precomp some) g2
    convert h using 1
    ext; rfl
  have g4 := def_subst hr g3
  convert g4 using 1
  ext; rfl

/-- A function with a definable graph, applied to two definable terms, is a definable term. -/
theorem IsDefTerm.comp₂ {β : Type*} [Finite β] {F : K → K → K}
    (hF : Def L' {x : Fin 3 → K | x 2 = F (x 0) (x 1)}) {s t : (β → K) → K}
    (hs : IsDefTerm L' s) (ht : IsDefTerm L' t) : IsDefTerm L' (fun v => F (s v) (t v)) := by
  have h := def_rel₃ (R := fun a b c => c = F a b) hF (hs.precomp some) (ht.precomp some)
    (isDefTerm_coord (L' := L') (none : Option β))
  exact h

theorem Def.inter' {α : Type*} {s t : Set (α → K)} (hs : Def L' s) (ht : Def L' t) :
    Def L' {v | v ∈ s ∧ v ∈ t} :=
  hs.inter ht

theorem Def.union' {α : Type*} {s t : Set (α → K)} (hs : Def L' s) (ht : Def L' t) :
    Def L' {v | v ∈ s ∨ v ∈ t} :=
  hs.union ht

theorem def_iUnion {α ι : Type*} [Finite ι] {s : ι → Set (α → K)} (h : ∀ i, Def L' (s i)) :
    Def L' {v | ∃ i, v ∈ s i} := by
  have := definable_iUnion_of_finite (A := (univ : Set K)) (L := L') h
  convert this using 1
  ext v
  simp

theorem def_iInter {α ι : Type*} [Finite ι] {s : ι → Set (α → K)} (h : ∀ i, Def L' (s i)) :
    Def L' {v | ∀ i, v ∈ s i} := by
  have := definable_iInter_of_finite (A := (univ : Set K)) (L := L') h
  convert this using 1
  ext v
  simp

/-- Existential quantification over finitely many coordinates. -/
theorem Def.exists_coords {α β : Type*} [Finite β] {S : Set (α ⊕ β → K)} (h : Def L' S) :
    Def L' {v : α → K | ∃ u : β → K, Sum.elim v u ∈ S} :=
  h.exists_of_finite

end IntegrationTCVF.Section2
