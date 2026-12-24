import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDevelopingDeck
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRationalUniformization

/-! Uniformize the lifted complex structure and read all local lifts in the new coordinate. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter Metric IsManifold
open scoped Topology Manifold ContDiff UpperHalfPlane MatrixGroups
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Physical.Holonomy.Goldman.Periods.Filling
namespace Developing

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN

variable {X M N : Type} [TopologicalSpace X] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace ℂ M] [ChartedSpace ℂ N] {p : X → M}

def Coordinate (p : X → M) (F : X ≃ₜ N) : Prop :=
  ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (p ∘ F.symm) ∧
    ∀ {Z : Type} [TopologicalSpace Z] [ChartedSpace ℂ Z] (g : Z → X) (z : Z),
      ContinuousAt g z → ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (p ∘ g) z →
        ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (F ∘ g) z

variable [IsManifold 𝓘(ℂ) ∞ M] (h : IsLocalHomeomorph p)

theorem to_coordinate : letI := pullAtlas h
    ∀ e : X ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ N, Coordinate p e.toHomeomorph := by
  let _ := pullAtlas h
  intro e
  refine ⟨(analytic_projection h).comp e.symm.contMDiff, ?_⟩
  intro Z _ _ g z hc hd
  exact (e.contMDiff _).comp z (analytic_lift h hc hd)

include h in
theorem uniformize [T2Space X] [SimplyConnectedSpace X] [NoncompactSpace X]
    [SecondCountableTopology X] :
    (∃ F : X ≃ₜ ℂ, Coordinate p F) ∨ (∃ F : X ≃ₜ ℍ, Coordinate p F) := by
  let _ := pullAtlas h
  let _ := pullManifold h
  rcases simply_connected_uniformization X with h₁ | h₂
  · obtain ⟨e⟩ := h₁
    exact Or.inl ⟨_, to_coordinate h e⟩
  · obtain ⟨e⟩ := h₂
    obtain ⟨d⟩ : Nonempty (unitDisc ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℍ) :=
      Uniformization.unit_ball_complex_diffeo_upperHalfPlane
    exact Or.inr ⟨_, to_coordinate h (e.trans d)⟩

omit [IsManifold 𝓘(ℂ) ∞ M] in
theorem Coordinate.analytic {q : ℍ → M} {F : ℍ ≃ₜ N} (hf : Coordinate q F)
    {a : PSL2} (ha : ∀ z : ℍ, q (a • z) = q z) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (conjugate F a) := by
  intro z
  let g := (Homeomorph.smul a : ℍ ≃ₜ ℍ) ∘ F.symm
  have hq : q ∘ g = q ∘ F.symm := funext fun _ => ha _
  exact hf.2 g z ((Homeomorph.smul a).continuous.comp F.symm.continuous).continuousAt
    (by rw [hq]; exact hf.1 _)

theorem half_plane (R : CofiniteSurfaceGroup) (q : ℍ → M) (hq : IsLocalHomeomorph q)
    (hp : ∀ (a : Deck R.val) (z : ℍ), q ((a : PSL2) • z) = q z) :
    ∃ F : ℍ ≃ₜ ℍ, Coordinate q F := by
  apply (uniformize hq).resolve_left
  rintro ⟨F, hF⟩
  exact no_plane R F (fun a => (hF.analytic (hp a)).contDiff.differentiable (by simp))

end Developing
end Physical.Holonomy.Goldman.Periods.Filling
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
