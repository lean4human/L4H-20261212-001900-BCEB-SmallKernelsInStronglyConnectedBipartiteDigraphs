import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Combinatorics.Quiver.Path.Vertices
import Mathlib.Data.Fintype.Card

def wishpool_target_prop : Prop :=
  ∀ q : ℕ, 3 ≤ q →
    ∃ C : ℕ,
      ∀ (V : Type) [Fintype V] (D : Digraph V),
        letI : Quiver.{0} V := ⟨fun a b => PLift (D.Adj a b)⟩
        (∀ v, ¬ D.Adj v v) →
        (∃ color : V → Bool, ∀ a b, D.Adj a b → color a ≠ color b) →
        (∀ a b : V, ∃ p : Quiver.Path a b, p.vertices.Nodup) →
        ∃ Q : Finset V,
          (∀ a b, a ∈ Q → b ∈ Q → ¬ D.Adj a b) ∧
          (∀ v : V, ∃ a ∈ Q, ∃ p : Quiver.Path a v, p.vertices.Nodup ∧ p.length ≤ q) ∧
          (q + 1) * Q.card ≤ Fintype.card V + (q + 1) * C
