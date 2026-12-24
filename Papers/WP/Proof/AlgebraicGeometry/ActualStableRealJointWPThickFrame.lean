import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickMove
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRemark

/-! An unlabelled algebraic isomorphism to a trinion is biholomorphic. -/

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

theorem remark_points {n : ℕ} (hr : 2 < 2 * 0 + n) (B : StableMarkedCurveFamily G₀ 0 3)
    [Smooth B.prestable.projection] (s : Fin n → Surface (by decide) B)
    (hs : Function.Injective s) :
    let _ : Smooth (reordered hr B s hs).prestable.projection :=
      ‹Smooth B.prestable.projection›
    ∃ E : Surface hr (reordered hr B s hs) ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Surface (by decide) B,
      ∀ x, (E x).point = x.point := by
  dsimp only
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
  exact ⟨⟨⟨f, g, fun _ => rfl, fun _ => rfl⟩, hf, hg⟩, fun _ => rfl⟩


theorem analytic_trinion {n : ℕ} (hr : 2 < 2 * 0 + n) (R : StableMarkedCurveFamily G₀ 0 n)
    (B : StableMarkedCurveFamily G₀ 0 3)
    [Smooth R.prestable.projection] [Smooth B.prestable.projection]
    (u : R.prestable.curve ≅ B.prestable.curve)
    (hu : u.hom ≫ B.prestable.projection = R.prestable.projection) :
    ∃ E : Surface hr R ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Surface (by decide) B,
      ∀ x, (E x).point = x.point ≫ u.hom := by
  let s : Fin n → Surface (by decide) B := fun i =>
    ⟨R.prestable.marks i ≫ u.hom,by rw [Category.assoc,hu,R.prestable.section_eq]⟩
  have hs : Function.Injective s := by
    intro i j he
    apply Orders.marks_injective (C := R)
    exact (cancel_mono u.hom).mp (congrArg Surface.point he)
  let C := reordered hr B s hs
  let _ : Smooth C.prestable.projection := ‹Smooth B.prestable.projection›
  let a : R ⟶ C := ⟨u,hu,fun _ => rfl⟩
  obtain ⟨e,he⟩ := remark_points hr B s hs
  exact ⟨(analyticTransport hr a).trans e,fun x => he _⟩

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
