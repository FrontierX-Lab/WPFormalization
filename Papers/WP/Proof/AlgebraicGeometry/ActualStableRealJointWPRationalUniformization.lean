import Papers.WP.Proof.Local.V5Uniformization
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRationalPuncture
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRationalExtension

/-! A topologically planar puncture in a compact Riemann surface is conformally planar. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter Metric IsManifold
open scoped Topology Manifold ContDiff
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Physical.Holonomy.Goldman.Periods.Filling

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ) ∞ M]

open WP.V5.Local

theorem punctured_uniformization [CompactSpace M] (p : M) (ht : Nonempty (punctured p ≃ₜ ℂ)) :
    Nonempty (punctured p ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℂ) := by
  obtain ⟨F⟩ := ht
  let _ : SecondCountableTopology (punctured p) := F.secondCountableTopology
  let _ : SimplyConnectedSpace (punctured p) :=
    F.toHomotopyEquiv.simplyConnectedSpace_iff.mpr inferInstance
  let _ : NoncompactSpace (punctured p) := not_compactSpace_iff.mp fun _ =>
    not_compactSpace_iff.mpr (inferInstanceAs (NoncompactSpace ℂ)) F.compactSpace
  apply (simply_connected_uniformization (punctured p)).resolve_right
  rintro ⟨e⟩
  apply no_disc p (Subtype.val ∘ e) (contMDiff_subtype_val.comp e.contMDiff)
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    exact (e x).property
  · intro hz
    exact ⟨e.symm ⟨z, hz⟩, congrArg Subtype.val (e.apply_symm_apply ⟨z, hz⟩)⟩

end Physical.Holonomy.Goldman.Periods.Filling
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
