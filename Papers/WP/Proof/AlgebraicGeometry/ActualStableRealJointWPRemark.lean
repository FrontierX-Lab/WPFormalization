import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRemarkStable
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFilledUniformization

/-! The same analytic surface with the prescribed labelled points on a stable curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology
open IsManifold WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
local notation "G₀" => Spec (CommRingCat.of ℂ)

namespace Surface

theorem remark {n : ℕ} (hr : 2 < 2 * 0 + n) (B : StableMarkedCurveFamily G₀ 0 3)
    [Smooth B.prestable.projection] (s : Fin n → Surface (by decide) B)
    (hs : Function.Injective s) :
    ∃ (C : StableMarkedCurveFamily G₀ 0 n) (_ : Smooth C.prestable.projection)
      (E : Surface hr C ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Surface (by decide) B), ∀ i, E (marked hr i) = s i := by
  let C := reordered hr B s hs
  let h : 2 < 2 * 0 + 3 := by decide
  let _ : Smooth C.prestable.projection := ‹Smooth B.prestable.projection›
  let _ := analytic_manifold hr C
  let _ := analytic_manifold h B
  let f : Surface hr C → Surface h B := fun x => ⟨x.point, x.ground⟩
  let g : Surface h B → Surface hr C := fun x => ⟨x.point, x.ground⟩
  have hf : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω f := by
    intro x
    obtain ⟨D, hd⟩ := covered hr C x
    let e := diskChart hr C D
    let u := diskChart h B D
    have h₁ : e ∈ maximalAtlas 𝓘(ℂ) ω (Surface hr C) := subset_maximalAtlas (in_atlas hr C D)
    have h₂ : u ∈ maximalAtlas 𝓘(ℂ) ω (Surface h B) := subset_maximalAtlas (in_atlas h B D)
    have h₃ : x ∈ e.source := hd
    have h₄ : e x ∈ u.target := e.map_source h₃
    apply ((contMDiffAt_symm_of_mem_maximalAtlas h₂ h₄).comp x
      (contMDiffAt_of_mem_maximalAtlas h₁ h₃)).congr_of_eventuallyEq
    filter_upwards [e.open_source.eventually_mem h₃] with y hy
    apply Surface.ext
    have hz : e y ∈ ball (0 : ℂ) D.r := e.map_source hy
    exact (congrArg Surface.point (e.left_inv hy)).symm.trans
      ((param_point (C := C) hr D hz).trans (param_point (C := B) h D hz).symm)
  have hg : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω g := by
    intro x
    obtain ⟨D, hd⟩ := covered h B x
    let e := diskChart h B D
    let u := diskChart hr C D
    have h₁ : e ∈ maximalAtlas 𝓘(ℂ) ω (Surface h B) := subset_maximalAtlas (in_atlas h B D)
    have h₂ : u ∈ maximalAtlas 𝓘(ℂ) ω (Surface hr C) := subset_maximalAtlas (in_atlas hr C D)
    have h₃ : x ∈ e.source := hd
    have h₄ : e x ∈ u.target := e.map_source h₃
    apply ((contMDiffAt_symm_of_mem_maximalAtlas h₂ h₄).comp x
      (contMDiffAt_of_mem_maximalAtlas h₁ h₃)).congr_of_eventuallyEq
    filter_upwards [e.open_source.eventually_mem h₃] with y hy
    apply Surface.ext
    have hz : e y ∈ ball (0 : ℂ) D.r := e.map_source hy
    exact (congrArg Surface.point (e.left_inv hy)).symm.trans
      ((param_point (C := B) h D hz).trans (param_point (C := C) hr D hz).symm)
  exact ⟨C, inferInstance, ⟨⟨f, g, fun _ => rfl, fun _ => rfl⟩, hf, hg⟩, fun _ => rfl⟩

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
