import Papers.WP.Proof.Geometry.ActualPrimitiveNetwork.Period
import Papers.WP.Proof.Geometry.ActualCoreAmbientCut.AxisClass

/-! Distinct actual primitive classes have at most one intersection of a
fixed pair of complete lifted lines. No projected simplicity is assumed. -/
noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
namespace WP.V5.Stage1.FinitePrimitive
open Set WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.Axial WP.External.HyperbolicPacking

variable (Γ : Subgroup SL(2, ℝ)) [IsCancelSMul Γ ℍ]

theorem translated_axis_subset_of_two_contacts (u v : PrimitiveAxis (DeckGroup Γ) univ)
    (g : Γ) {s₁ s₂ t₁ t₂ : ℝ} (hne : s₁ ≠ s₂)
    (h₁ : (g : SL(2, ℝ)) • v.axis s₁ = u.axis t₁)
    (h₂ : (g : SL(2, ℝ)) • v.axis s₂ = u.axis t₂) :
    ∀ x ∈ range v.axis, (g : SL(2, ℝ)) • x ∈ range u.axis := by
  obtain ⟨P, hP⟩ := PrimitiveNetwork.raw_axis_frame Γ v
  obtain ⟨Q, hQ⟩ := PrimitiveNetwork.raw_axis_frame Γ u
  obtain ⟨a, ha⟩ := hP ▸ (mem_range_self s₁ : v.axis s₁ ∈ range v.axis)
  obtain ⟨b, hb⟩ := hP ▸ (mem_range_self s₂ : v.axis s₂ ∈ range v.axis)
  have hab : a ≠ b := by
    intro he
    exact hne (v.isometry.injective (ha.symm.trans (he ▸ hb)))
  have hsub := ConvexDomain.geodesicLine_subset_of_two_points
    ((g : SL(2, ℝ)) * P) Q hab
    (show conjugateAxis ((g : SL(2, ℝ)) * P) a ∈ range (conjugateAxis Q) by
      rw [conjugateAxis, mul_smul]
      change (g : SL(2, ℝ)) • conjugateAxis P a ∈ range (conjugateAxis Q)
      rw [ha, h₁]
      exact hQ ▸ mem_range_self t₁)
    (show conjugateAxis ((g : SL(2, ℝ)) * P) b ∈ range (conjugateAxis Q) by
      rw [conjugateAxis, mul_smul]
      change (g : SL(2, ℝ)) • conjugateAxis P b ∈ range (conjugateAxis Q)
      rw [hb, h₂]
      exact hQ ▸ mem_range_self t₂)
  rintro x ⟨r, rfl⟩
  rw [hQ]
  apply hsub
  obtain ⟨c, hc⟩ := hP ▸ (mem_range_self r : v.axis r ∈ range v.axis)
  refine ⟨c, ?_⟩
  simpa only [conjugateAxis, mul_smul] using
    congrArg (fun z : ℍ => (g : SL(2, ℝ)) • z) hc

variable [DiscreteTopology Γ]

def liftPairs (u v : PrimitiveAxis (DeckGroup Γ) univ) (g : Γ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Ico 0 v.period ∧ p.2 ∈ Ico 0 u.period ∧
    (g : SL(2, ℝ)) • v.axis p.1 = u.axis p.2}

theorem liftPairs_subsingleton (u v : PrimitiveAxis (DeckGroup Γ) univ)
    (hne : Classes.classOf Γ u ≠ Classes.classOf Γ v) (g : Γ) :
    (liftPairs Γ u v g).Subsingleton := by
  rintro p ⟨_, _, hpe⟩ q ⟨_, _, hqe⟩
  by_cases he : p.1 = q.1
  · apply Prod.ext he
    exact u.isometry.injective (hpe.symm.trans
      ((congrArg (fun r => (g : SL(2, ℝ)) • v.axis r) he).trans hqe))
  · exact False.elim (hne (CoreAmbientCut.class_eq_of_translated_axis Γ u v g
      (translated_axis_subset_of_two_contacts Γ u v g he hpe hqe)))

end WP.V5.Stage1.FinitePrimitive
