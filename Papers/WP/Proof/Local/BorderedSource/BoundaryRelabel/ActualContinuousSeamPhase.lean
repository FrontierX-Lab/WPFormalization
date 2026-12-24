import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualSeamPhysicalPhase
import Papers.WP.Proof.Local.Representation.PSLAction

/-! The real sewing phase is read by actual normalized height, with
continuity in both original frames and in the gluing holonomy. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers

open WP.V5.Local WP.V5.Local.Representation WP.V5.RootedHolonomy.PositiveFrame
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification

/-- The full real signed phase read at parameter zero on the actual first
oriented axis and measured in the actual second frame. -/
def originalSeamPhysicalPhase (P Q : SL(2, ℝ)) (g : PSL2) : ℝ :=
  Real.log (Q⁻¹ • (g • conjugateAxis P 0)).im

theorem continuous_original_seam_physical_phase {T : Type*} [TopologicalSpace T]
    {P Q : T → SL(2, ℝ)} {g : T → PSL2}
    (hP : Continuous P) (hQ : Continuous Q) (hg : Continuous g) :
    Continuous fun s => originalSeamPhysicalPhase (P s) (Q s) (g s) := by
  have hX : Continuous (fun s => (Q s)⁻¹ • (g s • ((P s) • axis 0))) :=
    hQ.inv.smul (hg.smul (hP.smul continuous_const))
  apply (UpperHalfPlane.continuous_im.comp hX).log
  intro s
  exact ((Q s)⁻¹ • (g s • ((P s) • axis 0)) : ℍ).im_pos.ne'

/-- The continuous height readout is exactly the signed geometric sewing
phase, including its literal original projective matrix equality. -/
theorem original_opposite_seam_eq_continuous_physical_phase
    (P Q : SL(2, ℝ)) (g : PSL2)
    (hAxis : (fun z : ℍ => g • z) '' range (conjugateAxis P) = range (conjugateAxis Q))
    (hOpposite : ∃ z : ℍ, 0 < (P⁻¹ • z).re ∧ (Q⁻¹ • (g • z)).re < 0) :
    g = project (Q * (diagonal (originalSeamPhysicalPhase P Q g) * quarterTurn) * P⁻¹) ∧
      ∀ t : ℝ, g • conjugateAxis P t =
        conjugateAxis Q (originalSeamPhysicalPhase P Q g - t) := by
  obtain ⟨τ, hG, hT, _, _⟩ := original_opposite_seam_has_exact_real_phase P Q g hAxis hOpposite
  have hPhase : originalSeamPhysicalPhase P Q g = τ := by
    unfold originalSeamPhysicalPhase
    rw [hT 0, sub_zero]
    simp only [conjugateAxis, inv_smul_smul, axis_im, Real.log_exp]
  rw [hPhase]
  exact ⟨hG, hT⟩

end WP.V5.Stage1.DisjointCarriers
