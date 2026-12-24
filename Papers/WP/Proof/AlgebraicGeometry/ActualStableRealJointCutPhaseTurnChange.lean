import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutPhaseCircle
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNBound

/-! The normalized one-form and curvature from the locally finite phase atlas. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource


namespace Physical.Surgery

open Weak
variable {d : ℕ}
local notation "V" => RealModel d
variable {x : RealModel d} {μ δ : RealModel d → ℝ}
    {θ : RealModel d → Alt d 1} {H : RealModel d → Alt d 2}

variable {r : RealModel d → RealModel d}
    {μ' δ' : RealModel d → ℝ} {θ' : RealModel d → Alt d 1} {H' : RealModel d → Alt d 2}

theorem turn_change (a : ℝ) (hr : DifferentiableAt ℝ r x)
    (he : μ =ᶠ[𝓝 x] μ' ∘ r) (hf : δ =ᶠ[𝓝 x] δ' ∘ r)
    (hd : 0 < δ x) (hd' : DifferentiableAt ℝ δ' (r x))
    (hh : μ x < a → DifferentiableAt ℝ μ' (r x) ∧
      θ x = (θ' (r x)).compContinuousLinearMap (fderiv ℝ r x) ∧
      H x = (H' (r x)).compContinuousLinearMap (fderiv ℝ r x)) :
    circle a μ δ θ x = (circle a μ' δ' θ' (r x)).compContinuousLinearMap (fderiv ℝ r x) ∧
    turn a μ δ θ H x = (turn a μ' δ' θ' H' (r x)).compContinuousLinearMap (fderiv ℝ r x) := by
  have hm : μ x = μ' (r x) := he.self_of_nhds
  have hδ : δ x = δ' (r x) := hf.self_of_nhds
  have hp : 0 < δ' (r x) := hd.trans_eq hδ
  rcases le_or_gt a (μ x) with hl|hl
  · have hu := hl.trans_eq hm
    rw [turn_zero θ H hd hl,turn_zero θ' H' hp hu,circle,circle,
      (correction_zero hd hl).1,(correction_zero hp hu).1,zero_smul,zero_smul]
    exact ⟨rfl,rfl⟩
  obtain ⟨hM,h₁,h₂⟩ := hh hl
  constructor
  · rw [circle,circle,hδ,hm,h₁]
    rfl
  have ht := (taper_rule a (hM.comp x hr) (hd'.comp x hr) hp).fderiv
  have hz := (taper_rule a hM hd' hp).fderiv
  have hv := fderiv_comp x (taper_rule a hM hd' hp).differentiableAt hr
  rw [turn,turn,he.fderiv_eq,hf.fderiv_eq,he.self_of_nhds,hf.self_of_nhds,← ht,h₁,h₂]
  have hw : fderiv ℝ (fun y => correction a ((δ' ∘ r) y) ((μ' ∘ r) y)) x =
      (fderiv ℝ (fun y => correction a (δ' y) (μ' y)) (r x)).comp (fderiv ℝ r x) := hv
  rw [← hz,hw,← one_wedge_pull]
  rfl

end Physical.Surgery
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
