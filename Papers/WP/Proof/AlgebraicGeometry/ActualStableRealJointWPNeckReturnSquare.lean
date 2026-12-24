import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckDisk
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinRing

/-! The two deck elements on the boundary of a periodic square commute. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource


namespace Surface

open WP.V5.Local.BorderedWP
open Physical.Holonomy.Goldman.Periods
open scoped UpperHalfPlane Manifold MatrixGroups
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel
open Physical.Holonomy.Goldman.Periods.Filling
open WP.Geometry.Prestable Pieces
namespace Realizable

open Metric
variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
local notation "π₀" => OrbitSurface.projection Γ


open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicThin
open WP.V5.Local.ConformalWitness.FiniteCuspCap
local notation "SL₂" => SL(2, ℝ)


theorem commute_square (a b : Γ) (p q : ℝ → ℍ) (hp : Continuous p) (hq : Continuous q)
    (he : p 0 = q 0) (ha : p 1 = a • p 0) (hb : q 1 = b • q 0)
    (F : ℝ × ℝ → FilledPoint Γ) (hf : Continuous F)
    (ho : ∀ t, F t ∈ range (oldPoint Γ)) (hp₀ : ∀ t, F (t, 0) = oldPoint Γ (π₀ (p t)))
    (hq₀ : ∀ t, F (0, t) = oldPoint Γ (π₀ (q t)))
    (hp₁ : ∀ t, F (t, 1) = F (t, 0)) (hq₁ : ∀ t, F (1, t) = F (0, t)) :
    Commute a b := by
  let V := (oldInclusionPartial Γ).symm ∘ F
  have hV (t) : oldPoint Γ (V t) = F t := by
    obtain ⟨q,hq⟩ := ho t
    simp only [V, Function.comp_apply, ← hq, oldPartial_symm_oldPoint]
  have hv : Continuous V := (oldPoint_isOpenEmbedding Γ).isInducing.continuous_iff.mpr
    (show Continuous (oldPoint Γ ∘ V) from (funext hV : oldPoint Γ ∘ V = F).symm ▸ hf)
  let A : C(ℝ × ℝ, OrbitSurface Γ) := ⟨V,hv⟩
  have hπ := OrbitSurface.projection_isCoveringMap Γ
  have hinj := (oldPoint_isOpenEmbedding Γ).injective
  have hs : π₀ (p 0) = A (0,0) := hinj ((hp₀ 0).symm.trans (hV _).symm)
  obtain ⟨B,⟨h₀,hl⟩,_⟩ := hπ.existsUnique_continuousMap_lifts A (0,0) (p 0) hs
  have hB (s t : ℝ) : oldPoint Γ (π₀ (B (s,t))) = F (s,t) := by
    rw [show π₀ (B (s,t)) = V (s,t) from congrFun hl (s,t),hV]
  have h₁ : (fun t => B (t,0)) = p := by
    refine hπ.eq_of_comp_eq (B.continuous.comp (continuous_id.prodMk continuous_const))
      hp (funext fun t => hinj ?_) 0 h₀
    exact (hB t 0).trans (hp₀ t)
  have h₂ : (fun t => B (0,t)) = q := by
    refine hπ.eq_of_comp_eq (B.continuous.comp (continuous_const.prodMk continuous_id))
      hq (funext fun t => hinj ?_) 0 (h₀.trans he)
    exact (hB 0 t).trans (hq₀ t)
  have h₃ : (fun t => B (1,t)) = fun t => a • q t := by
    refine hπ.eq_of_comp_eq (B.continuous.comp (continuous_const.prodMk continuous_id))
      ((isometry_smul ℍ (a : SL₂)).continuous.comp hq) ?_ 0
      ((congrFun h₁ 1).trans (ha.trans (congrArg (a • ·) he)))
    funext t
    change π₀ (B (1,t)) = π₀ (a • q t)
    rw [OrbitSurface.projection_smul]
    exact hinj ((hB 1 t).trans ((hq₁ t).trans (hq₀ t)))
  have h₄ : (fun t => B (t,1)) = fun t => b • p t := by
    refine hπ.eq_of_comp_eq (B.continuous.comp (continuous_id.prodMk continuous_const))
      ((isometry_smul ℍ (b : SL₂)).continuous.comp hp) ?_ 0
      ((congrFun h₂ 1).trans (hb.trans (congrArg (b • ·) he.symm)))
    funext t
    change π₀ (B (t,1)) = π₀ (b • p t)
    rw [OrbitSurface.projection_smul]
    exact hinj ((hB t 1).trans ((hp₁ t).trans (hp₀ t)))
  apply IsCancelSMul.right_cancel _ _ (p 0)
  rw [mul_smul,mul_smul,← ha,he,← hb]
  exact (congrFun h₃ 1).symm.trans (congrFun h₄ 1)
open Drop.Thin

def confine (r : ℝ) (t z : ℂ) : ℂ :=
  (min r (max (‖t‖ / r) ‖z‖) / ‖z‖) • z

theorem confine_continuous (r : ℝ) (t : ℂ) {z : ℂ} (hz : z ≠ 0) :
    ContinuousAt (confine r t) z := by
  have hd : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  exact ((continuousAt_const.min (continuousAt_const.max continuousAt_id.norm)).div
    continuousAt_id.norm hd).smul continuousAt_id

theorem confine_mem {r : ℝ} {t z : ℂ} (hr : 0 < r) (ht : ‖t‖ / r ≤ r) (hz : z ≠ 0) :
    confine r t z ∈ ringSet r t ∧ confine r t z ≠ 0 := by
  have hn := norm_pos_iff.mpr hz
  have hm : 0 < min r (max (‖t‖ / r) ‖z‖) := lt_min hr (lt_max_of_lt_right hn)
  have hh : ‖confine r t z‖ = min r (max (‖t‖ / r) ‖z‖) := by
    rw [confine,norm_smul,Real.norm_of_nonneg (div_pos hm hn).le,div_mul_cancel₀ _ hn.ne']
  refine ⟨⟨mem_closedBall_zero_iff.mpr (hh.trans_le (min_le_left _ _)),?_⟩,
    norm_pos_iff.mp (hh.symm ▸ hm)⟩
  change ‖t‖ ≤ r * ‖confine r t z‖
  rw [hh,mul_comm r,← div_le_iff₀ hr]
  exact le_min ht (le_max_left _ _)

theorem confine_eq {r : ℝ} {t z : ℂ} (hr : 0 < r) (ht : z ∈ ringSet r t) (hz : z ≠ 0) :
    confine r t z = z := by
  have h : ‖t‖ / r ≤ ‖z‖ := (div_le_iff₀ hr).mpr ((mul_comm r ‖z‖) ▸ ht.2)
  rw [confine,max_eq_right h,min_eq_right (mem_closedBall_zero_iff.mp ht.1),
    div_self (norm_ne_zero_iff.mpr hz),one_smul]

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
