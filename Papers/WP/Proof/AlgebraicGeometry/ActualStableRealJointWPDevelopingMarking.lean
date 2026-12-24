import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDevelopingAdmissible
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDevelopingOriented
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDevelopingRemovable

/-! The developing map gives an oriented marking conformal throughout the prescribed ends. -/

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
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.Geometry.HyperbolicModel WP.V5.Spectral.ActualCuspCountProof

variable {n : ℕ} {R : CofiniteSurfaceGroup} (P : PeripheralSystem R.val n)
local notation "L₀" => classicalLift (Deck R.val) (And.right (Subtype.property R.val))
local notation "Δ₀" => linearGroup R.val

theorem marking {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) ∞ M] (hn : 0 < n) (E : CompleteSurface R.val ≃ₜ M)
    (hE : ∀ i, ∀ᶠ x in 𝓝 (referenceCentre P i), ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ E x) :
    ∃ (ρ : FN.Representation R) (F : ℍ ≃ₜ ℍ),
      (∀ (a : Deck R.val) z, F ((a : PSL2) • z) = ρ.hom a • F z) ∧
      IsotopicToIdentity F ∧
      ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ ((E ∘ referenceProjection R) ∘ F.symm) ∧
      (∀ i, ∃ U ∈ 𝓝 (referenceCentre P i),
        ∀ z : ℍ, referenceProjection R z ∈ U → ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ F z) := by
  let p := E ∘ referenceProjection R
  have hp : IsLocalHomeomorph p := E.isLocalHomeomorph.comp (projection_local R)
  obtain ⟨ρ, F, he, hf, hg⟩ :=
    realize R p hp (fun a z => congrArg E (projection_deck a z))
  have hu (i : Fin n) : ∃ U ∈ 𝓝 (referenceCentre P i),
      ∀ z : ℍ, referenceProjection R z ∈ U → ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ F z := by
    refine ⟨{x | ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ E x}, hE i, fun z hz => ?_⟩
    change ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ E (referenceProjection R z) at hz
    exact hg id z continuousAt_id (hz.comp z (reference_analytic R z))
  refine ⟨ρ, F, he, ?_, hf, hu⟩
  let i : Fin n := ⟨0, hn⟩
  obtain ⟨U, hU, h⟩ := hu i
  obtain ⟨_, hv, ⟨q, rfl⟩⟩ := mem_closure_iff_nhds.mp
    (denseRange_oldPoint Δ₀ (referenceCentre P i)) (_root_.interior U) (interior_mem_nhds.mpr hU)
  obtain ⟨z, rfl⟩ := OrbitSurface.projection_surjective Δ₀ q
  have hv' : referenceProjection R z ∈ _root_.interior U := hv
  have ha : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω F z := by
    apply removable_at z F F.continuous.continuousAt
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((reference_analytic R z).continuousAt
      (isOpen_interior.mem_nhds hv'))] with w hw
    exact h w (interior_subset hw)
  exact oriented F z (ha.of_le (by simp)) ((regular_symm F z ha).of_le (by simp))

end Developing
end Physical.Holonomy.Goldman.Periods.Filling
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
