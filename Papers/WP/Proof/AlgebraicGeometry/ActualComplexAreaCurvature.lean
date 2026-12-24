import Papers.WP.Proof.AlgebraicGeometry.ActualComplexAreaArrows
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexAreaSquares

/-! The normalized real differential of an orbit sum defines a global one-form.
Its exterior derivative is the chartwise curvature of that sum. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff Real

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces
namespace Area

variable {g n d : ℕ} {ι : Type} {Y : ι → Family g n} {P : Pieces Y d}

variable (R : P.Pairs) (u : Cutoff P) {i : Index Y} {x : RealModel d}

theorem smooth (hx : x ∈ (realDiagram R).chart i) :
    ContDiffAt ℝ ∞ (realMass R i u) x :=
  ((mass_smooth R u i).contDiffAt ((P i).coordinates.isOpen.mem_nhds hx)).comp x
    (complexify d).contDiff.contDiffAt

theorem invariant (b : Arrow R) (hx : x ∈ (realDiagram R).overlap b) :
    realMass R b.i u x = realMass R b.j u ((realDiagram R).arrow b x) := by
  let z := complexify d x
  have h : z ∈ b.branch.change.source := hx
  have h₁ := b.branch.source h
  have h₂ := b.branch.target (b.branch.change.map_source h)
  obtain ⟨a, _⟩ := exists_iso_of_point h₁ h₂ (b.branch.left z h) (b.branch.right z h)
  change mass R u b.i z = mass R u b.j (complexify d
    ((complexify d).symm (b.branch.change z)))
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact mass_invariant R u h₁ h₂ a

theorem compatible (b : Arrow R) (hx : x ∈ (realDiagram R).overlap b) :
    Moving.dc (rotate d) (realMass R b.i u) x =
      (Moving.dc (rotate d) (realMass R b.j u) ((realDiagram R).arrow b x)).compContinuousLinearMap
        (fderiv ℝ ((realDiagram R).arrow b) x) := by
  let f := (realDiagram R).arrow b
  have he : realMass R b.i u =ᶠ[𝓝 x] realMass R b.j u ∘ f := by
    filter_upwards [((realDiagram R).overlapOpen b).mem_nhds hx] with y hy
    exact invariant R u b hy
  have hD := ((smooth R u (i := b.j) (x := f x) ((realDiagram R).mapsTo b hx)).differentiableAt
    (by simp)).hasFDerivAt
  have hF : DifferentiableAt ℝ f x := (((realDiagram R).smooth b).contDiffAt
    (((realDiagram R).overlapOpen b).mem_nhds hx)).differentiableAt (by simp)
  apply ContinuousAlternatingMap.ext
  intro v
  change Moving.dc _ _ _ v = Moving.dc (rotate d) (realMass R b.j u) (f x)
    (fderiv ℝ f x ∘ v)
  rw [Moving.dc_apply, Moving.dc_apply, he.fderiv_eq, (hD.comp x hF.hasFDerivAt).fderiv]
  exact congrArg (fun w => (4 * π)⁻¹ * fderiv ℝ (realMass R b.j u) (f x) w)
    (derivative_rotate b hx (v 0))

def potential : (realDiagram R).forms 1 :=
  ⟨fun j => ((realDiagram R).chart j).indicator (Moving.dc (rotate d) (realMass R j u)), by
    refine ⟨?_, fun _ _ hx => Set.indicator_of_notMem hx _, ?_⟩
    · intro j
      have h : ContDiffOn ℝ ∞ (Moving.dc (rotate d) (realMass R j u))
          ((realDiagram R).chart j) :=
        fun _ hx => (Moving.dc_smooth _ (smooth R u hx)).contDiffWithinAt
      exact h.congr fun _ hx => Set.indicator_of_mem hx _
    · intro b y hy
      dsimp only
      rw [Set.indicator_of_mem ((realDiagram R).overlapSub b hy),
        Set.indicator_of_mem ((realDiagram R).mapsTo b hy)]
      exact compatible R u b hy⟩

theorem curvature (hx : x ∈ (realDiagram R).chart i) :
    ((realDiagram R).differential 1 (potential R u)).val i x =
      extDeriv (Moving.dc (rotate d) (realMass R i u)) x := by
  rw [(realDiagram R).differential_apply _ i hx]
  have he : (potential R u).val i =ᶠ[𝓝 x] Moving.dc (rotate d) (realMass R i u) := by
    filter_upwards [((realDiagram R).chartOpen i).mem_nhds hx] with y hy
    exact Set.indicator_of_mem hy _
  exact he.extDeriv_eq

end Area
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces
