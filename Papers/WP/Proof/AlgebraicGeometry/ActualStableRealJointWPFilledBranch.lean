import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFilledSurface

/-! A moving ordinary chart may use any deck translate of its chosen representative. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter
open scoped Topology ContDiff MatrixGroups Matrix.Norms.Elementwise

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
open Function.Periodic
open scoped UpperHalfPlane Manifold

namespace Filling
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift

variable (G : SurfaceGroup)
open WP.V5.Spectral.FilledWeightCocycle
local notation "Δ₀" => linearGroup G
abbrev Anchor := WP.Geometry.HyperbolicModel.OrbitSurface (linearGroup G)

def branch (q : Anchor G) (A : linearGroup G) : CompleteSurface G → ℂ :=
  mobiusComplex A.val ∘ chartAt ℂ (oldPoint Δ₀ q)

theorem branch_projects {p : CompleteSurface G} {q : Anchor G} (A : linearGroup G)
    (hp : p ∈ (chartAt ℂ (oldPoint Δ₀ q)).source) :
    ∃ w : ℍ, ↑w = branch G q A p ∧ projection G w = read G p ∧
      p ∈ Set.range (oldPoint Δ₀) := by
  obtain ⟨v, hv, he, hn⟩ := old_project G q p hp
  refine ⟨A.val • v, ?_, ?_, hn⟩
  · rw [branch, Function.comp_apply, ← hv, mobiusComplex, UpperHalfPlane.ofComplex_apply]
  · let l := classicalLift (Deck G) G.property.2
    rw [← lift_action (Deck G) l A v]
    exact (projection_smul G (l.equivalence A) v).trans he

theorem branch_derivative {f : ℂ → CompleteSurface G} {z : ℂ} {q : Anchor G}
    (A : linearGroup G) (h : Immerses Δ₀ f z) (hp : f z ∈ (chartAt ℂ (oldPoint Δ₀ q)).source) :
    deriv (branch G q A ∘ f) z ≠ 0 := by
  have hc := coordinate Δ₀ h hp
  obtain ⟨v, hv, _⟩ := old_project G q (f z) hp
  have hy : 0 < ((chartAt ℂ (oldPoint Δ₀ q) ∘ f) z).im := by
    rw [Function.comp_apply, ← hv]
    exact v.im_pos
  obtain ⟨hd, he⟩ := mobius_derivative A.val hy
  rw [branch, Function.comp_assoc, deriv_comp z hd hc.1.differentiableAt]
  refine mul_ne_zero (fun hn => ?_) hc.2
  rw [hn, map_zero, mul_zero] at he
  exact (one_div_ne_zero (pow_ne_zero 2 hy.ne')) he

end Filling

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
