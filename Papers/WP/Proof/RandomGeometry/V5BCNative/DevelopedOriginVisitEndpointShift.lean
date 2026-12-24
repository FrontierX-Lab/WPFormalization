import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginVisitEndpointCoordinate
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginRootVisitShift

/-! Translation of genuine ideal abscissas in the original root frame. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

open Set Metric Filter
open scoped UpperHalfPlane MatrixGroups Topology Pointwise
open WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicModel.Axial.AxisClassification

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation

private theorem klein_root_abscissa_den_ne_zero {q : ℂ} (hq : q ∈ closedBall (0:ℂ) 1)
    (hI : q ≠ Complex.I) : 1-q.im ≠ 0 := by
  intro h
  have him : q.im = 1 := by linarith only [h]
  have hn : ‖q‖ ≤ 1 := by simpa only [mem_closedBall,dist_zero_right] using hq
  have hSq := (sq_le_sq₀ (norm_nonneg q) zero_le_one).mpr hn
  rw [Complex.sq_norm,Complex.normSq_apply,him] at hSq
  apply hI
  apply Complex.ext _ him
  change q.re = 0
  nlinarith only [hSq]

/-- A horizontal shift of the whole original finite development extends
with the same shift to every finite ideal abscissa of that frame. -/
theorem finiteOriginKleinRootAbscissa_horizontal_shift (A B : SL(2,ℝ)) (r : ℝ) (p : ℂ)
    (hp : p ∈ closedBall (0:ℂ) 1)
    (hA : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ A) p ≠ Complex.I)
    (hB : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ B) p ≠ Complex.I)
    (hAct : ∀ z : ℍ, B • z = r +ᵥ (A • z)) :
    finiteOriginKleinRootAbscissa B p = r+finiteOriginKleinRootAbscissa A p := by
  let U := ball (0:ℂ) 1
  have hp' : p ∈ closure U := by
    dsimp only [U]
    rwa [closure_ball _ (by norm_num : (1:ℝ) ≠ 0)]
  let : NeBot (𝓝[U] p) := mem_closure_iff_nhdsWithin_neBot.mp hp'
  have hC (M : SL(2,ℝ))
      (hInf : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ M) p ≠ Complex.I) :
      ContinuousWithinAt (finiteOriginKleinRootAbscissa M) U p := by
    let g := Matrix.SpecialLinearGroup.mapGL ℝ M
    have hg : ContinuousWithinAt (kleinAction g) U p :=
      (continuousOn_kleinAction_closedDisk g p hp).mono ball_subset_closedBall
    have hre := Complex.continuous_re.continuousAt.comp_continuousWithinAt hg
    have him := Complex.continuous_im.continuousAt.comp_continuousWithinAt hg
    exact hre.div (continuousWithinAt_const.sub him)
      (klein_root_abscissa_den_ne_zero (kleinAction_maps_closedDisk g hp) hInf)
  have hEq : finiteOriginKleinRootAbscissa B =ᶠ[𝓝[U] p]
      (fun q => r+finiteOriginKleinRootAbscissa A q) := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    let z := kleinHomeomorph.symm ⟨q,hq⟩
    have hz : klein z = q := congrArg Subtype.val (kleinHomeomorph.apply_symm_apply ⟨q,hq⟩)
    rw [←hz,finiteOriginKleinRootAbscissa_finite,finiteOriginKleinRootAbscissa_finite,
      hAct,UpperHalfPlane.vadd_re]
  exact tendsto_nhds_unique_of_eventuallyEq (hC B hB) (continuousWithinAt_const.add (hC A hA)) hEq

/-- Applying a power of the original unit parabolic shifts every
actual finite or finite-ideal developed endpoint by that same integer. -/
theorem finiteOrigin_marked_endpoint_int_shift (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (p δ : R.cusps.lift.group) (m : ℤ)
    (hP : inFrame (finiteOriginUnitFrame t R) p = unipotent 1 ∨
      inFrame (finiteOriginUnitFrame t R) p = -unipotent 1)
    (q : ℂ) (hq : q ∈ closedBall (0:ℂ) 1) :
    let Δ := R.cusps.lift.group
    let P := finiteOriginUnitFrame t R
    let S := P⁻¹*(δ:SL(2,ℝ))
    let T := P⁻¹*((p^m*δ:Δ):SL(2,ℝ))
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) q ≠ Complex.I →
    finiteOriginKleinRootAbscissa T q = (m:ℝ)+finiteOriginKleinRootAbscissa S q := by
  intro Δ P S T hS
  let e := p^m*δ
  have hE : p^(-m)*e = δ := by
    dsimp only [e]
    rw [zpow_neg,inv_mul_cancel_left]
  have hT : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ T) q ≠ Complex.I := by
    intro he
    have h := (finiteOrigin_marked_frame_int_shift_on_closed_disk t R p e (-m) hP).2 q hq he
    change kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (P⁻¹*((p^(-m)*e:Δ):SL(2,ℝ)))) q =
      Complex.I at h
    rw [hE] at h
    exact hS h
  exact finiteOriginKleinRootAbscissa_horizontal_shift S T m q hq hS hT
    (finiteOrigin_marked_frame_int_shift_on_closed_disk t R p δ m hP).1

end WP.V5.Brownian.BC
