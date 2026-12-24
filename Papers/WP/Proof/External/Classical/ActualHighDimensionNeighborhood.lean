import Papers.WP.Proof.External.Classical.ActualIndependentChartGenerators

/-! A question about dimension greater than one can be checked in a
suitable member of an arbitrary open cover. -/

noncomputable section
set_option autoImplicit false

open TopologicalSpace

namespace WP.NefFoundations.Hyperplane

variable {T : Type} [TopologicalSpace T] {U : Set T} {x : T}

private def localClosedPiece (h : IsOpen U) (hx : x ∈ U)
    (C : IrreducibleCloseds T) (hc : x ∈ C) : IrreducibleCloseds U :=
  ⟨Subtype.val ⁻¹' (C : Set T),
    ⟨⟨⟨x, hx⟩, hc⟩, C.isIrreducible.2.preimage h.isOpenEmbedding_subtypeVal⟩,
    C.isClosed.preimage continuous_subtype_val⟩

private theorem localClosedPiece_lt (h : IsOpen U) (hx : x ∈ U)
    {C D : IrreducibleCloseds T} (hc : x ∈ C) (hd : x ∈ D) (hlt : C < D) :
    localClosedPiece h hx C hc < localClosedPiece h hx D hd := by
  have hs := SetLike.coe_ssubset_coe.mpr hlt
  obtain ⟨y, hy, hy'⟩ := Set.not_subset.mp hs.2
  obtain ⟨z, hz, hu, hz'⟩ := D.isIrreducible.2 U (C : Set T)ᶜ h C.isClosed.isOpen_compl
    ⟨x, hd, hx⟩ ⟨y, hy, hy'⟩
  exact lt_of_le_not_ge (fun _ hm => hs.1 hm) fun he => hz' (he (show
    (⟨z, hu⟩ : U) ∈ localClosedPiece h hx D hd from hz))

/-- Pick a point in the smallest member of a strict three-term chain.
Every open neighborhood still contains such a chain. -/
theorem exists_high_dimension_point (h : 1 < topologicalKrullDim T) :
    ∃ x : T, ∀ U : Set T, IsOpen U → x ∈ U → 1 < topologicalKrullDim U := by
  rw [topologicalKrullDim, ← not_le, Order.krullDim_le_one_iff] at h
  push Not at h
  obtain ⟨D, h₁, h₂⟩ := h
  obtain ⟨C, hc⟩ := not_isMin_iff.mp h₁
  obtain ⟨F, hf⟩ := not_isMax_iff.mp h₂
  obtain ⟨x, hx⟩ := C.isIrreducible.1
  have hd : x ∈ D := (SetLike.coe_subset_coe.mpr hc.le) hx
  have hg : x ∈ F := (SetLike.coe_subset_coe.mpr hf.le) hd
  refine ⟨x, fun U hu hxu => ?_⟩
  rw [topologicalKrullDim, ← not_le, Order.krullDim_le_one_iff]
  intro he
  rcases he (localClosedPiece hu hxu D hd) with hm | hm
  · exact (not_isMin_iff.mpr ⟨_, localClosedPiece_lt hu hxu hx hd hc⟩) hm
  · exact (not_isMax_iff.mpr ⟨_, localClosedPiece_lt hu hxu hd hg hf⟩) hm

end WP.NefFoundations.Hyperplane
