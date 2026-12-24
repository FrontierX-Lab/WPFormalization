import Papers.WP.Proof.Local.BallBorel.DisplacementRoots
import Papers.WP.Proof.Local.BallBorel.MeasuredBall
import Papers.WP.Proof.Local.BallBorel.WindowFiniteness

/-! The paper's actual primitive-window generation and measured-ball
reconstruction are conclusions proved from the separately sourced ordinary
primitive-root inputs. They are not hypotheses or classical interface fields. -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
open Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups NNReal
namespace WP.V5.Local.BallBorel
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Statements
open WP.V5.MeasuredGeometry

/-- Primitive powers recover every actual ambient translation needed for
the radius-r ball, with the source's exact `4r+1` window. -/
theorem primitive_short_recovery (Gamma : SurfaceGroup) (r : ℝ≥0)
    (hfin : (primitiveWindow Gamma.val.group (4 * (r : ℝ) + 1)).Finite)
    (a : PSL2) (ha : a ∈ Gamma.val.group) (hdisp : displacement a ≤ 4 * (r : ℝ)) :
    a ∈ generatedGroup (primitiveConfiguration Gamma (4 * (r : ℝ) + 1) hfin) := by
  by_cases hne : a = 1
  · rw [hne]
    exact Subgroup.one_mem _
  obtain ⟨b, hb, m, hm, hpow, hd⟩ :=
    exists_primitive_power_with_displacement Gamma.val.group Gamma.property.2 a ha hne
  have hdb : displacement b ≤ 4 * (r : ℝ) + 1 := by
    have h := (hd UpperHalfPlane.I).trans hdisp
    change displacement b ≤ 4 * (r : ℝ) at h
    linarith
  have hbwin : b ∈ primitiveWindow Gamma.val.group (4 * (r : ℝ) + 1) := ⟨hb, hdb⟩
  have hbgen : b ∈ generatedGroup (primitiveConfiguration Gamma (4 * (r : ℝ) + 1) hfin) := by
    apply Subgroup.subset_closure
    change b ∈ hfin.toFinset
    exact hfin.mem_toFinset.mpr hbwin
  rw [← hpow]
  exact Subgroup.pow_mem _ hbgen m

/-- Full actual pointed measured ball reconstruction from the primitive
configuration, preserving the ambient metric and literal physical area. -/
theorem quotientBall_primitive_generated (C : QuotientClassicalGeometry)
    (Gamma : SurfaceGroup) (r : ℝ≥0)
    (hfin : (primitiveWindow Gamma.val.group (4 * (r : ℝ) + 1)).Finite) :
    quotientBall C
      (generatedSurface (primitiveGoodConfiguration Gamma (4 * (r : ℝ) + 1) hfin)) r =
      quotientBall C Gamma r := by
  apply quotientBall_eq_of_short_translations C
    (generatedSurface (primitiveGoodConfiguration Gamma (4 * (r : ℝ) + 1) hfin)) Gamma
    (generated_primitive_le Gamma (4 * (r : ℝ) + 1) hfin) r
  exact primitive_short_recovery Gamma r hfin

theorem extension_primitive_ambient (C : QuotientClassicalGeometry)
    (Gamma : SurfaceGroup) (r : ℝ≥0) (F : CompactGHP → ℝ)
    (hfin : (primitiveWindow Gamma.val.group (4 * (r : ℝ) + 1)).Finite) :
    extendBallObservable C r F (primitiveConfiguration Gamma (4 * (r : ℝ) + 1) hfin) =
      F (quotientBall C Gamma r) := by
  rw [extension_primitive_evaluation, quotientBall_primitive_generated C Gamma r hfin]

end WP.V5.Local.BallBorel
