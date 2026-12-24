import Papers.WP.Proof.Spectral.Hecke.Poincare.SurfaceSeriesComparison
import Papers.WP.Proof.Spectral.Hecke.Poincare.SeparatedOrbitSeries

/-! Orbit packing for the actual positive-waist, two-parabolic subgroup.
The exact two-coset dictionary supplies the original Hecke upper bound. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false
open Metric Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.HeckePoincareProof
open WP.V5.Task2.CriticalMoving WP.V5.Spectral.FunnelPingPongProof
open WP.Geometry.HyperbolicModel

private theorem discrete_free_orbit_series (G : Subgroup SL(2,ℝ))
    [DiscreteTopology G] [IsCancelSMul G ℍ] {s : ℝ} (hs : 1 < s) :
    Summable (fun g : G => Real.exp (-s*dist UpperHalfPlane.I (g • UpperHalfPlane.I))) := by
  let o := UpperHalfPlane.I
  obtain ⟨ε,hε,hIso⟩ := OrbitSurface.exists_ball_projection_isometry G o
  have hMover (g : G) (hg : g ≠ 1) : ε ≤ dist o (g • o) := by
    by_contra! h
    let a : ball o ε := ⟨o,mem_ball_self hε⟩
    let b : ball o ε := ⟨g • o,by simpa only [mem_ball,dist_comm] using h⟩
    have hEq : OrbitSurface.projection G b.val = OrbitSurface.projection G a.val :=
      OrbitSurface.projection_smul G g o
    have hFix : g • o = o := congrArg Subtype.val (hIso.injective hEq)
    exact hg (IsCancelSMul.eq_one_of_smul hFix)
  have hSep (a b : G) (hne : a ≠ b) : ε/2+ε/2 ≤ dist (a • o) (b • o) := by
    have hh : a⁻¹*b ≠ 1 := fun h => hne (inv_mul_eq_one.mp h)
    have h := hMover _ hh
    calc
      _ = ε := by ring
      _ ≤ dist o ((a⁻¹*b) • o) := h
      _ = dist (a⁻¹ • (a • o)) (a⁻¹ • (b • o)) := by rw [inv_smul_smul,mul_smul]
      _ = _ := (OrbitSurface.isometry_action G a⁻¹).dist_eq _ _
  exact separated_orbit_exp_summable (fun g : G => g • o) (half_pos hε) hSep o hs

theorem width_gt_two_poincare_converges {w s : ℝ} (hw : 2 < w) (hs : 1 < s) :
    PoincareConverges w s := by
  rw [actual_poincare_converges_iff w s hw]
  unfold twoParabolicConverges
  let G := twoParabolicSLGroup w
  let : DiscreteTopology G := twoParabolicSLGroup_discrete w hw
  let : IsCancelSMul G ℍ := twoParabolicSLGroup_free w hw
  let e : FreeGroup Bool ≃ twoParabolicGroup w := (sourceActionEquiv w hw).toEquiv
  let eG : FreeGroup Bool ≃* G :=
    (MonoidHom.ofInjective (sourceHom_injective w hw)).trans (MulEquiv.subgroupCongr (sourceHom_range w))
  rw [← e.summable_iff]
  change Summable (fun a : FreeGroup Bool => Real.exp (-s*dist UpperHalfPlane.I
    (sourceHom w a • UpperHalfPlane.I)))
  have hG := discrete_free_orbit_series G hs
  have hSub : Summable (fun a : FreeGroup Bool => Real.exp (-s*dist UpperHalfPlane.I
    (eG a • UpperHalfPlane.I))) := hG.comp_injective eG.injective
  exact hSub.congr (fun a => rfl)

#print axioms width_gt_two_poincare_converges

end WP.V5.Spectral.HeckePoincareProof
