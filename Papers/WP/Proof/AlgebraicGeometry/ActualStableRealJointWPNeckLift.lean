import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckTail

/-! A based lift preserves a prescribed deck transformation under a homotopy of free loops. -/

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

theorem moving_lift (c : Γ) (p : ℝ → ℍ) (hp : Continuous p) (he : p 1 = (c : SL₂) • p 0)
    (F : unitInterval × ℝ → FilledPoint Γ) (hf : Continuous F)
    (ho : ∀ t, F t ∈ range (oldPoint Γ)) (h₀ : ∀ t, F (0, t) = oldPoint Γ (π₀ (p t)))
    (hc : ∀ t, F (t, 0) = F (t, 1)) :
    ∃ u : ℝ → ℍ, Continuous u ∧ u 1 = (c : SL₂) • u 0 ∧
      ∀ t, oldPoint Γ (π₀ (u t)) = F (1, t) := by
  let V := (oldInclusionPartial Γ).symm ∘ F
  have hV (t) : oldPoint Γ (V t) = F t := by
    obtain ⟨q,hq⟩ := ho t
    simp only [V, Function.comp_apply, ← hq, oldPartial_symm_oldPoint]
  have hv : Continuous V := (oldPoint_isOpenEmbedding Γ).isInducing.continuous_iff.mpr
    (show Continuous (oldPoint Γ ∘ V) from (funext hV : oldPoint Γ ∘ V = F).symm ▸ hf)
  let A : C(unitInterval × ℝ, OrbitSurface Γ) := ⟨V,hv⟩
  let b : C(ℝ, ℍ) := ⟨p,hp⟩
  have ha : ∀ t, A (0, t) = π₀ (b t) := fun t => Sum.inl.inj ((hV (0, t)).trans (h₀ t))
  have hπ := OrbitSurface.projection_isCoveringMap Γ
  let B := hπ.liftHomotopy A b ha
  have hl : ∀ t, π₀ (B t) = V t := fun t => congrFun (hπ.liftHomotopy_lifts A b ha) t
  have hm : ∀ t, B (0, t) = p t := hπ.liftHomotopy_zero A b ha
  have hj : (fun t : unitInterval => B (t, 1)) = fun t => (c : SL₂) • B (t, 0) := by
    apply hπ.eq_of_comp_eq (B.continuous.comp (continuous_id.prodMk continuous_const))
      ((isometry_smul ℍ (c : SL₂)).continuous.comp
        (B.continuous.comp (continuous_id.prodMk continuous_const))) _ 0
    · change B (0, 1) = (c : SL₂) • B (0, 0)
      rw [hm,hm,he]
    funext t
    change π₀ (B (t, 1)) = π₀ (c • B (t, 0))
    rw [OrbitSurface.projection_smul,hl,hl]
    exact Sum.inl.inj ((hV _).trans ((hc t).symm.trans (hV _).symm))
  refine ⟨fun t => B (1, t),B.continuous.comp (continuous_const.prodMk continuous_id),
    congrFun hj 1,fun t => ?_⟩
  rw [hl,hV]


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
