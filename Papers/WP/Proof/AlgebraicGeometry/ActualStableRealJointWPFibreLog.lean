import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRationalModuli
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFilledUniformization
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPExponentialLift

/-! The intrinsic log of the hyperbolic area density in an arbitrary filled chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter Set
open scoped Topology ContDiff MatrixGroups Matrix.Norms.Elementwise UpperHalfPlane Manifold

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
open WP.V5.Local WP.V5.Local.Representation
namespace Physical.Holonomy.Goldman.Periods

open Physical.Liouville
local notation "SL₂" => SL(2, ℝ)

open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Spectral.FilledWeightCocycle
open Function.Periodic
namespace Filling

variable {Γ Δ : Subgroup SL₂} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
local notation "π₀" => WP.Geometry.HyperbolicModel.OrbitSurface.projection Γ
local notation "π₁" => WP.Geometry.HyperbolicModel.OrbitSurface.projection Δ

variable {f : ℂ → FilledPoint Γ} {z : ℂ} {r s : ℝ}

def ReadsArea (f : ℂ → FilledPoint Γ) (z : ℂ) (r : ℝ) : Prop :=
  ∃ a : ℂ → ℂ, PullMetric r a z ∧
    ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ a w ∧
      ∃ v : ℍ, ↑v = a w ∧ f w = oldPoint Γ (π₀ v)

def areaLog (f : ℂ → FilledPoint Γ) (z : ℂ) : ℝ := by
  classical
  exact if h : ∃ r, ReadsArea f z r then h.choose else 0

theorem ReadsArea.unique (h : ReadsArea f z r) (h' : ReadsArea f z s) : r = s := by
  obtain ⟨a, ha, he⟩ := h
  obtain ⟨b, hb, ht⟩ := h'
  have : Countable Γ := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  have hs : (Γ : Set SL₂).Countable := Set.to_countable _
  apply fibre_density a b ha hb hs
  filter_upwards [he,ht] with w hw hv
  obtain ⟨hd, u, hu, hu'⟩ := hw
  obtain ⟨hd', v, hv, hv'⟩ := hv
  have hu₀ : π₀ v = π₀ u := (oldPoint_isOpenEmbedding Γ).injective
    (hv'.symm.trans hu')
  obtain ⟨A, hA⟩ := (WP.Geometry.HyperbolicModel.OrbitSurface.projection_eq_iff Γ v u).mp hu₀
  refine ⟨hd, hd', hv ▸ v.im_pos, A.val, A.property, ?_⟩
  rw [← hu, ← hv, mobiusComplex, UpperHalfPlane.ofComplex_apply]
  exact congrArg (fun t : ℍ => (t : ℂ)) hA.symm

theorem ReadsArea.eq (h : ReadsArea f z r) : areaLog f z = r := by
  have h' : ∃ r, ReadsArea f z r := ⟨_, h⟩
  rw [areaLog, dite_eq_left h']
  exact h'.choose_spec.unique h

end Filling
end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
