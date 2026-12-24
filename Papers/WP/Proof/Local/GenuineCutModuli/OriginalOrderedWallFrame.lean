import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMarkedWallPermutation
import Papers.WP.Proof.Local.BasedCarrier.AxisGeometry
import Papers.WP.Proof.Geometry.HyperbolicCyclicCoordinates

/-! Exactly oriented physical Möbius frames on the original ordered lift. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.CutTree

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.Geometry.HyperbolicModel.Axial Uniqueness Classification CyclicCoordinates

/-- An orientation-preserving physical frame for an original primitive
axis, with its exact positive longitudinal period on the entire plane. -/
theorem exists_original_ordered_axis_frame {Γ : SurfaceGroup} (a : PSLAxis Γ) :
    ∃ P : SL(2,ℝ), range a.axis = range (conjugateAxis P) ∧
      ∀ z : ℍ, (a.deck : PSL2) • (P • z) = P • (diagonal a.period • z) := by
  obtain ⟨g,hg⟩ := QuotientGroup.mk_surjective (a.deck : PSL2)
  have hg' : ∀ t : ℝ, g • a.axis t = a.axis (t+a.period) := by
    intro t
    change (QuotientGroup.mk g : PSL2) • a.axis t = _
    rw [hg,a.translates]
  have hAx : IsAxial (QuotientGroup.mk g : PSL2) := ⟨a.axis,a.isometry,a.period,a.period_pos,by simpa only [hg] using a.translates⟩
  have hHyp : 2 < |Matrix.trace g.val| := (isAxial_mk_iff g).mp hAx
  refine ⟨conjugator g hHyp, range_axis_eq g hHyp a.axis a.isometry a.period a.period_pos hg',fun z => ?_⟩
  have hPeriod := period_eq_translationLength g a.axis a.isometry a.period a.period_pos hg'
  rw [hPeriod,translationLength_eq_traceLength g hHyp,← hg]
  exact Deformation.action_via_conjugator g hHyp z

/-- The physically shifted frame uses the actual conjugating deck word of
that wall. The period remains the input ordered curve's actual arclength. -/
theorem exists_original_lifted_wall_frame (Γ : SurfaceGroup) {m : ℕ} (cut : Fin m → PSLAxis Γ)
    (i : Fin m) (d : Deck Γ) :
    ∃ P : SL(2,ℝ), (orderedLiftedWall Γ cut i d).val = range (conjugateAxis P) ∧
      ∀ z : ℍ, ((d*(cut i).deck*d⁻¹ : Deck Γ) : PSL2) • (P • z) = P • (diagonal (cut i).period • z) := by
  obtain ⟨P,hP,hAct⟩ := exists_original_ordered_axis_frame (cut i)
  obtain ⟨g,hg⟩ := QuotientGroup.mk_surjective (d : PSL2)
  refine ⟨g*P,?_,fun z => ?_⟩
  · change (fun z : ℍ => (d : PSL2) • z) '' range (cut i).axis = _
    rw [hP,← Set.range_comp,← hg]
    exact congrArg range (by funext s; simp only [conjugateAxis,Function.comp_apply,mul_smul]; rfl)
  · simp only [Subgroup.coe_mul,Subgroup.coe_inv,mul_smul]
    have hG (x : ℍ) : g • x = (d : PSL2) • x := by change (QuotientGroup.mk g : PSL2) • x = _; rw [hg]
    rw [hG,inv_smul_smul,hAct,hG]

end WP.V5.Local.CutTree
