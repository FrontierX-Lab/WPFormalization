import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFilledParameter

/-! Use one coherent lift of each marked image and its existing analytic filling. -/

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

def linearGroup : Subgroup SL₂ := (classicalLift (Deck G) G.property.2).group

instance discreteLinear : DiscreteTopology (linearGroup G) :=
  lift_discrete (Deck G) (classicalLift (Deck G) G.property.2)

instance freeLinear : IsCancelSMul (linearGroup G) ℍ := by
  let := native_free_of_torsionFree (Deck G) G.property.2
  exact lift_free (Deck G) (classicalLift (Deck G) G.property.2)

abbrev CompleteSurface := FilledPoint (linearGroup G)

def read : CompleteSurface G → OrbitSurface G :=
  Sum.elim (WP.V5.Task2.CriticalMoving.Joint.liftForward G
    (classicalLift (Deck G) G.property.2)) (fun _ => projection G UpperHalfPlane.I)

theorem old_project (q : WP.Geometry.HyperbolicModel.OrbitSurface (linearGroup G))
    (p : CompleteSurface G) (hp : p ∈ (chartAt ℂ (oldPoint (linearGroup G) q)).source) :
    ∃ w : ℍ, ↑w = chartAt ℂ (oldPoint (linearGroup G) q) p ∧ projection G w = read G p ∧
      p ∈ Set.range (oldPoint (linearGroup G)) := by
  obtain ⟨w, hw, he⟩ := old_parameter (linearGroup G) q p hp
  exact ⟨w, hw, by rw [he]; rfl, _, he.symm⟩

theorem centre_project {f : ℂ → CompleteSurface G} {z : ℂ}
    (h : Immerses (linearGroup G) f z) (hn : f z ∉ Set.range (oldPoint (linearGroup G))) :
    ∃ (Q : ℂ → ℂ) (P : SL₂) (t : ℝ), CuspCoordinate Q z ∧ 0 < t ∧ ∀ᶠ w in 𝓝[≠] z,
      f w ∈ Set.range (oldPoint (linearGroup G)) ∧
        ∀ v : ℍ, qParam t v = Q w → projection G (P • v) = read G (f w) := by
  rcases he : f z with p | c
  · exact (hn ⟨p, he.symm⟩).elim
  obtain ⟨Q, hQ, ho⟩ := centre_logarithms _ h c he
  refine ⟨Q, cuspClassFrame (linearGroup G) c, _, hQ,
    abs_pos.mpr (cuspClassShift_ne_zero _ c), ?_⟩
  filter_upwards [ho] with w hw
  refine ⟨hw.1, fun v hv => ?_⟩
  rw [hw.2 v hv]
  rfl

end Filling

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
