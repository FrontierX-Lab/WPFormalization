import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNBoundedCoordinates

/-! A finite sum of local integrable majorants works on each compact trace support. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n


open ContinuousAlternatingMap

namespace Gauge

variable {hr} (G : Gauge hr) (L : Fin n → ℝ)

theorem interior_bound (i : Idx) {p : V} (hp : p ∈ smoothOpen hr i) :
    G.BoundedCoordinates L i p := by
  have e := (smooth_open hr i).mem_nhds hp
  have hc := ((charts hr).C.smoothAt (smoothSlice hr L).val i hp.1).continuousAt
  have hu := (G.form_smooth i).contDiffAt e
  have hdv : ContinuousAt (extDeriv (G.form i)) p :=
    (alternatizeUncurryFinCLM (n := 1) ℝ V ℝ).continuous.continuousAt.comp
      (hu.continuousAt_fderiv (by simp))
  let b (x : V) := ‖(smoothSlice hr L).val.val i x‖ + ‖extDeriv (G.form i) x‖ +
    ‖fderiv ℝ (G.height i) x‖ * ‖G.form i x‖
  have hb : ContinuousAt b p := (hc.norm.add hdv.norm).add
    ((((G.height_smooth i).contDiffAt e).continuousAt_fderiv (by simp)).norm.mul
      hu.continuousAt.norm)
  obtain ⟨r,hr₀,hs⟩ := Metric.mem_nhds_iff.mp
    (hb.eventually (gt_mem_nhds (lt_add_one (b p))))
  refine ⟨Metric.ball p r,Metric.isOpen_ball,Metric.mem_ball_self hr₀,id,injOn_id _,?_,
    differentiableOn_id,b p + 1,by unfold b; positivity,?_⟩
  · rw [image_id]
    exact Metric.isBounded_ball.subset inter_subset_left
  intro x hx
  have hl : b x ≤ b p + 1 := le_of_lt (hs hx.1)
  refine ⟨ContinuousLinearMap.id ℝ V,?_,?_,?_,?_⟩
  · rw [fderiv_id]
    change |LinearMap.det (LinearMap.id : V →ₗ[ℝ] V)| *
      |LinearMap.det (LinearMap.id : V →ₗ[ℝ] V)| = _
    rw [LinearMap.det_id,abs_one,mul_one]
  all_goals
    apply le_trans _ hl
    unfold b
    first
    | exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
    | exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (by positivity)) (by positivity)
    | exact le_add_of_nonneg_left (by positivity)

theorem support_envelope (w : Cutoff (domains hr))
    (h : ∀ p ∈ w.realSupport, p ∉ smoothOpen hr w.target → G.BoundedCoordinates L w.target p) :
    ∃ b : V → ℝ, Integrable b ∧ (∀ x, 0 ≤ b x) ∧ ∀ x ∈ smoothPart hr w, ∀ j : ℕ,
      ‖liouville ((regular hr L (G.truncate j)).val.val w.target x)‖ ≤ b x := by
  classical
  have he (p : w.realSupport) : G.LocalEnvelope L w.target p := by
    apply G.envelope
    by_cases hp : p.val ∈ smoothOpen hr w.target
    · exact G.interior_bound L _ hp
    exact h p p.2 hp
  choose b hi hn hh using he
  obtain ⟨t,ht⟩ := w.compactReal.elim_nhds_subcover' _ (fun x hx => hh ⟨x,hx⟩)
  refine ⟨fun x => ∑ p ∈ t, b p x,integrable_finsetSum _ fun p _ => hi p,
    fun x => Finset.sum_nonneg fun p _ => hn p x,?_⟩
  intro y hy j
  obtain ⟨p,hp⟩ := mem_iUnion.mp (ht hy.1)
  obtain ⟨hp,hpy⟩ := mem_iUnion.mp hp
  exact (hpy hy.2 j).trans (Finset.single_le_sum (f := fun p => b p y) (fun p _ => hn p y) hp)

end Gauge
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
