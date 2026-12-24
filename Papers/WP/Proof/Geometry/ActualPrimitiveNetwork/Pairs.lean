import Papers.WP.Proof.Geometry.ActualPrimitiveNetwork.Period

/-! Each deck translate contributes at most one off-diagonal primitive-period
self-intersection parameter pair. No simplicity hypothesis is used. -/
noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
namespace WP.V5.Stage1.PrimitiveNetwork
open Set WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.Axial
open WP.External.HyperbolicPacking

variable (Γ : Subgroup SL(2, ℝ)) [IsCancelSMul Γ ℍ]

/-- Two contacts with different ORIGINAL axis parameters force the translated
whole line to coincide with that original line. -/
theorem line_preserved_of_two_contacts (u : PrimitiveAxis (DeckGroup Γ) univ)
    (g : Γ) {s₁ s₂ t₁ t₂ : ℝ} (hne : s₁ ≠ s₂)
    (h₁ : (g : SL(2, ℝ)) • u.axis s₁ = u.axis t₁)
    (h₂ : (g : SL(2, ℝ)) • u.axis s₂ = u.axis t₂) :
    ∀ r, (g : SL(2, ℝ)) • u.axis r ∈ range u.axis := by
  obtain ⟨P, hP⟩ := raw_axis_frame Γ u
  obtain ⟨a, ha⟩ := hP ▸ (mem_range_self s₁ : u.axis s₁ ∈ range u.axis)
  obtain ⟨b, hb⟩ := hP ▸ (mem_range_self s₂ : u.axis s₂ ∈ range u.axis)
  have hab : a ≠ b := by
    intro he
    apply hne
    exact u.isometry.injective (ha.symm.trans (he ▸ hb))
  have hsub := ConvexDomain.geodesicLine_subset_of_two_points
    ((g : SL(2, ℝ)) * P) P hab
    (show conjugateAxis ((g : SL(2, ℝ)) * P) a ∈ range (conjugateAxis P) by
      rw [conjugateAxis, mul_smul]
      change (g : SL(2, ℝ)) • conjugateAxis P a ∈ range (conjugateAxis P)
      rw [ha, h₁]
      exact hP ▸ mem_range_self t₁)
    (show conjugateAxis ((g : SL(2, ℝ)) * P) b ∈ range (conjugateAxis P) by
      rw [conjugateAxis, mul_smul]
      change (g : SL(2, ℝ)) • conjugateAxis P b ∈ range (conjugateAxis P)
      rw [hb, h₂]
      exact hP ▸ mem_range_self t₂)
  intro r
  rw [hP]
  apply hsub
  obtain ⟨c, hc⟩ := hP ▸ (mem_range_self r : u.axis r ∈ range u.axis)
  refine ⟨c, ?_⟩
  simpa only [conjugateAxis, mul_smul] using
    congrArg (fun z : ℍ => (g : SL(2, ℝ)) • z) hc

variable [DiscreteTopology Γ]

def offDiagonalLiftPairs (u : PrimitiveAxis (DeckGroup Γ) univ) (g : Γ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Ico 0 u.period ∧ p.2 ∈ Ico 0 u.period ∧ p.1 ≠ p.2 ∧
    (g : SL(2, ℝ)) • u.axis p.1 = u.axis p.2}

/-- Distinct self-intersection pairs cannot belong to one translated full
lift. A whole-line coincidence would make either pair diagonal by primitivity. -/
theorem offDiagonalLiftPairs_subsingleton (u : PrimitiveAxis (DeckGroup Γ) univ) (g : Γ) :
    (offDiagonalLiftPairs Γ u g).Subsingleton := by
  rintro p ⟨hps, hpt, hpne, hpe⟩ q ⟨hqs, hqt, hqne, hqe⟩
  by_cases he : p.1 = q.1
  · apply Prod.ext he
    apply u.isometry.injective
    exact hpe.symm.trans ((congrArg (fun r => (g : SL(2, ℝ)) • u.axis r) he).trans hqe)
  · exact False.elim (hpne (preserved_line_parameter_eq Γ u g p.1 p.2 hps hpt
      (line_preserved_of_two_contacts Γ u g he hpe hqe) hpe))

end WP.V5.Stage1.PrimitiveNetwork
