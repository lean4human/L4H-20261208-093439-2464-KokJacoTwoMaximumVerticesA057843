import Mathlib

/-- Append the uncapped right endpoint of vertex `i` after counting its earlier neighbors. -/
def kokJacoExtend (table : Array ℕ) (i : ℕ) : Array ℕ :=
  let earlier := ((Finset.range i).filter fun j => 1 ≤ j ∧ i ≤ table[j]!).card
  table.push (2 * i - earlier)

/-- The endpoint table, with a dummy entry at index zero. -/
def kokJacoEndpoints : ℕ → Array ℕ
  | 0 => ([0] : List ℕ).toArray
  | i + 1 => kokJacoExtend (kokJacoEndpoints i) (i + 1)

def kokJacoRight (i : ℕ) : ℕ :=
  (kokJacoEndpoints i).back!

def kokJacoAdj (i j : ℕ) : Prop :=
  (i < j ∧ j ≤ kokJacoRight i) ∨ (j < i ∧ i ≤ kokJacoRight j)

/-- Positive vertex labels, truncated at the order of the graph. -/
abbrev KokJacoVertex (n : ℕ) := ↑(Finset.Icc 1 n)

/-- The simple undirected finite linear Jaco graph of order `n`. -/
def kokJacoGraph (n : ℕ) : SimpleGraph (KokJacoVertex n) where
  Adj a b := kokJacoAdj a.1 b.1
  symm := ⟨by
    intro a b hab
    rcases hab with hab | hab
    · exact Or.inr hab
    · exact Or.inl hab⟩
  loopless := ⟨by
    intro a haa
    rcases haa with haa | haa <;> omega⟩

private instance (n : ℕ) : DecidableRel (kokJacoGraph n).Adj := by
  intro a b
  simp only [kokJacoGraph, kokJacoAdj]
  infer_instance

/-- All labels whose undirected degree equals the maximum degree. -/
noncomputable def kokJaconian (n : ℕ) : Finset ℕ :=
  (Finset.univ.filter fun v : KokJacoVertex n =>
    (kokJacoGraph n).degree v = (kokJacoGraph n).maxDegree).map
      (Function.Embedding.subtype _)

/-- OEIS A057843 at its original index, allowing the negative first term. -/
noncomputable def kokA057843 (t : ℕ) : ℤ :=
  ⌊(t : ℝ) * Real.goldenRatio ^ 2⌋ - 3

/-- Kok's Conjecture 2.5(b) and the order realization on the two-maximizer family. -/
def wishpool_target_prop : Prop :=
  (∀ n : ℕ, 3 ≤ n →
    ((kokJaconian n).card = 2 ↔ ∃ t : ℕ, 2 ≤ t ∧ (n : ℤ) = kokA057843 t)) ∧
  (∀ t : ℕ, 2 ≤ t → ∃ n : ℕ, 2 ≤ n ∧ (kokJaconian n).card = 2 ∧ (n : ℤ) = kokA057843 t)
