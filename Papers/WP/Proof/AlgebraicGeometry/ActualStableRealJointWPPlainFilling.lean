import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckPlain
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRationalExtension
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDevelopingRemovable
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPAlgebraizeMaps

/-! Recover stable curves from their smooth unmarked parts up to the finite gluing choices. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable

open ComplexEtale WP.Topology
local notation "k₀" => Spec (CommRingCat.of ℂ)
local notation "o" => IsLocalRing.closedPoint ℂ
variable {g n : ℕ}

variable (hr : 2 < 2 * g + n) {C D : Physical.Object g n}
  [Smooth C.prestable.projection] [Smooth D.prestable.projection]

open Physical.Holonomy.Goldman.Periods.Filling

theorem fill_plain (e : punctured hr C ≃ₜ punctured hr D)
    (h : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (fun x : punctured hr C => (e x).val)) :
    ∃ E : Surface hr C ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Surface hr D, ∀ x : punctured hr C, E x = e x := by
  have hA := connectedPunctureBasis_of_complex_charts (Set.finite_range (marked hr (C := C)))
    (fun x _ => ⟨chartAt ℂ x, mem_chart_source ℂ x⟩)
  have hB := connectedPunctureBasis_of_complex_charts (Set.finite_range (marked hr (C := D)))
    (fun x _ => ⟨chartAt ℂ x, mem_chart_source ℂ x⟩)
  obtain ⟨F,hF,_⟩ := homeomorph_extending_finite_punctures
    (Set.finite_range _) (Set.finite_range _) hA hB e
  have he : (fun x : punctured hr C => F x) = (fun x => (e x).val) := funext hF
  have hf : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (fun x : punctured hr C => F x) := he.symm ▸ h
  obtain ⟨hp,hq⟩ := Developing.removable_equivalence F _ (Set.finite_range (marked hr (C := C)))
    (fun x hx => (contMDiffAt_subtype_iff (U := punctured hr C) (f := F)
      (x := ⟨x,hx⟩)).mp (hf _))
  exact ⟨⟨F.toEquiv,hp,hq⟩,hF⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable
