import Target

open Finset

private noncomputable def dominatingSets {V : Type} [Fintype V] (G : SimpleGraph V) :
    Finset (Finset V) := by
  classical
  exact univ.filter (wishpool_dominates G)

private theorem mem_dominatingSets {V : Type} [Fintype V] (G : SimpleGraph V)
    (S : Finset V) : S ∈ dominatingSets G ↔ wishpool_dominates G S := by
  classical
  simp [dominatingSets]

private theorem domCount_eq_card {V : Type} [Fintype V] (G : SimpleGraph V) :
    wishpool_domCount G = (dominatingSets G).card := by
  classical
  unfold wishpool_domCount
  rw [← Set.ncard_coe_finset]
  congr 1
  ext S
  exact (mem_dominatingSets G S).symm

theorem wishpool_solution : wishpool_target_prop := by
  intro V _ _ G H B hEdge
  classical
  -- The intersection records precisely the vertices that union with B can erase.
  let repair : dominatingSets H → dominatingSets G × B.powerset := fun S =>
    (⟨S.val ∪ B, (mem_dominatingSets G _).mpr (by
      have hS := (mem_dominatingSets H S.val).mp S.property
      intro v
      by_cases hv : v ∈ B
      · exact Or.inl (mem_union_right _ hv)
      · rcases hS v with hvS | ⟨u, hu, hadj⟩
        · exact Or.inl (mem_union_left _ hvS)
        · exact Or.inr ⟨u, mem_union_left _ hu, hEdge v u hadj (Or.inl hv)⟩)⟩,
      ⟨S.val ∩ B, mem_powerset.mpr inter_subset_right⟩)
  have hinj : Function.Injective repair := by
    intro S T h
    have hUnion : S.val ∪ B = T.val ∪ B := congrArg (fun p => p.1.val) h
    have hInter : S.val ∩ B = T.val ∩ B := congrArg (fun p => p.2.val) h
    apply Subtype.ext
    ext v
    by_cases hv : v ∈ B
    · simpa [hv] using Iff.of_eq (congrArg (fun U : Finset V => v ∈ U) hInter)
    · simpa [hv] using Iff.of_eq (congrArg (fun U : Finset V => v ∈ U) hUnion)
  have hCard := Fintype.card_le_of_injective repair hinj
  simpa only [domCount_eq_card, Fintype.card_prod, Fintype.card_coe, card_powerset, mul_comm]
    using hCard
