import Mathlib

-- Source: "A set $S$ of vertices of a finite simple graph dominates the graph if
-- each vertex is in $S$ or has a neighbor in $S$."
def wishpool_dominates {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ v : V, v ∈ S ∨ ∃ u ∈ S, G.Adj v u

-- Source: "$\ds(H)$ for the number of all dominating subsets of $H$".
noncomputable def wishpool_domCount {V : Type} [Fintype V] (G : SimpleGraph V) : ℕ :=
  {S : Finset V | wishpool_dominates G S}.ncard

-- Lemma (Boundary repair): every $H$-edge incident to a vertex outside $B$ is a
-- $G$-edge  ⟹  d(H) ≤ 2^{|B|} d(G).
def wishpool_target_prop : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G H : SimpleGraph V) (B : Finset V),
    (∀ u v : V, H.Adj u v → (u ∉ B ∨ v ∉ B) → G.Adj u v) →
    wishpool_domCount H ≤ 2 ^ B.card * wishpool_domCount G
