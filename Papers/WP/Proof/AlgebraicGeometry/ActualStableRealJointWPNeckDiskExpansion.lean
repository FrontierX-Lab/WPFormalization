import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckDiskExpand

/-! Preservation of angular degree when passing from a finite disk to the plane. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Metric
open scoped Topology ComplexConjugate

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
namespace Monodromy

open WP.CircleLift

open scoped Manifold ContDiff UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.BorderedSource WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Task2.CriticalMoving.Joint (liftHomeomorph lift_action)
open WP.Topology.PlanarJordanBridge
open Physical.Holonomy.Goldman.Periods.Filling
open Physical.Holonomy.Goldman.Periods.Filling.Developing


namespace DiskTurn

open scoped unitInterval Pointwise
variable {M : Type} [TopologicalSpace M] [T2Space M]
variable {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n)
variable (E : CompleteSurface R.val ≃ₜ M)
local notation "p" => E ∘ referenceProjection R
local notation "Word" => Deck R.val
local notation "L₀" => classicalLift (Deck R.val) (And.right (Subtype.property R.val))
local notation "Δ₀" => linearGroup R.val

variable {a : PSLAxis R.val} (s : CutSides a) (φ : ℂ → M) (hφ : _root_.Topology.IsOpenEmbedding φ)
variable (ρ : Circle ≃ₜ Circle)
variable (hr : ∀ u : I, E (referenceProjection R (a.axis (u.val * a.period))) =
    φ (ρ (circleParam u.val)))

open OpenPartialHomeomorph

theorem positive_expand {f : ℂ → ℂ} (hf : positive f) (hb : f 0 ∈ ball (0 : ℂ) 1)
    (hc : ContinuousAt f 0) : positive (univUnitBall.symm ∘ f) := by
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp
    (hc.eventually (isOpen_ball.eventually_mem hb))
  filter_upwards [hf,Ioo_mem_nhdsGT hδ] with r hr hr'
  obtain ⟨ht,hn,he⟩ := hr
  let u (z : Circle) := f ((z : ℂ) * r)
  have hu : Continuous u := by
    simpa only [Pi.add_def,sub_add_cancel] using ht.add (continuous_const (y := f 0))
  have hv (z : Circle) : u z ∈ ball (0 : ℂ) 1 := hd (by
    simpa only [dist_zero_right,norm_mul,Circle.norm_coe,one_mul,
      Complex.norm_real,Real.norm_of_nonneg hr'.1.le] using hr'.2)
  let H (v : I × Circle) := expand (v.1, u v.2) - expand (v.1,f 0)
  have hH : Continuous H := continuous_iff_continuousAt.mpr fun v =>
    ((expand_cont _ (hv v.2)).comp (continuous_fst.prodMk
      (hu.comp continuous_snd)).continuousAt).sub
      ((expand_cont _ hb).comp (continuous_fst.prodMk continuous_const).continuousAt)
  have hN (v : I × Circle) : H v ≠ 0 := sub_ne_zero.mpr fun h =>
    hn v.2 (sub_eq_zero.mpr (expand_inj _ (hv v.2) hb h))
  have h0 (z : Circle) : H (0, z) = u z - f 0 := by simp [H,expand]
  have h1 (z : Circle) : H (1, z) = univUnitBall.symm (u z) - univUnitBall.symm (f 0) := by
    simp [H,expand,univUnitBall_symm_apply]
  refine ⟨(hH.comp (continuous_const (y := (1 : I)) |>.prodMk continuous_id)).congr h1,
    fun z => h1 z ▸ hN (1, z), ?_⟩
  exact (turn_homotopy H hH hN h0 h1).symm.trans he

end DiskTurn
end Monodromy
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
