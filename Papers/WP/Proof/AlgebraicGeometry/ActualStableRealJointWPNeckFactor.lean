import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckAxis


/-! A transverse holomorphic divisor supported on the union of the coordinate axes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.Geometry.NodeAlgebra
open WP.AlgebraicGeometry.UniversalSmoothing WP.AlgebraicGeometry.UniversalSmoothing.NodeTensor
open WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Smoothing

open Forget.Fibre.Jet Polynomial PencilSlice
local notation "k" => Spec (CommRingCat.of ℂ)

open Filter Forget.Fibre StableMarkedFamilyOver
open scoped _root_.Topology


variable {d : ℕ} {f : Model d → ℂ}

theorem axis_factor {I : Type} (e : I ↪ Fin d)
    {x : Model d} (c : OpenPartialHomeomorph (Model d) (Model d))
    (hx : x ∈ c.source) (hc : c x = 0) (ha : AnalyticAt ℂ c x) (hi : AnalyticAt ℂ c.symm 0)
    (hf : AnalyticAt ℂ f x) (h0 : f x = 0) {v : Model d} (hv : fderiv ℂ f x v ≠ 0)
    (hn : ∀ᶠ z in 𝓝 0, f (c.symm z) = 0 → ∃ l, z (e l) = 0) :
    ∃! l : I, ∃ u : Model d → ℂ, AnalyticAt ℂ u x ∧ u x ≠ 0 ∧
      ∀ᶠ z in 𝓝 x, f z = c z (e l) * u z := by
  have hi' : c.symm 0 = x := hc ▸ c.left_inv hx
  have hf' := hf.comp_of_eq hi hi'
  have he : (f ∘ c.symm) ∘ c =ᶠ[𝓝 x] f := by
    filter_upwards [c.open_source.eventually_mem hx] with y hy
    simp only [Function.comp_apply,c.left_inv hy]
  have hv' : fderiv ℂ (f ∘ c.symm) 0 (fderiv ℂ c x v) ≠ 0 := by
    rw [← he.fderiv_eq,fderiv_comp x (by rw [hc]; exact hf'.differentiableAt)
      ha.differentiableAt,hc] at hv
    exact hv
  obtain ⟨l,u,hu,hu',he'⟩ := select_axis e hf'
    (by rw [Function.comp_apply,hi',h0]) hv' hn
  have tc : Tendsto c (𝓝 x) (𝓝 0) := hc ▸ ha.continuousAt.tendsto
  refine ⟨l,⟨u ∘ c,hu.comp_of_eq ha hc,?_,?_⟩,?_⟩
  · rwa [Function.comp_apply,hc]
  · filter_upwards [tc.eventually he',he] with y hy hy'
    exact hy'.symm.trans hy
  rintro m ⟨w,-,-,hw⟩
  by_contra hml
  let b := fun a : ℂ => a • (Pi.single (e l) 1 : Model d)
  have tb : Tendsto b (𝓝[≠] 0) (𝓝 0) := by
    have h : Continuous b := continuous_id.smul continuous_const
    simpa [b] using (h.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
  have ti : Tendsto c.symm (𝓝 0) (𝓝 x) := hi' ▸ hi.continuousAt.tendsto
  have ho : 0 ∈ c.target := hc ▸ c.map_source hx
  obtain ⟨a,ha₀,h₁,h₂,h₃,h₄⟩ := (eventually_mem_nhdsWithin.and
    (tb.eventually ((c.open_target.eventually_mem ho).and
      (he'.and ((ti.eventually hw).and (hu.continuousAt.eventually_ne hu')))))).exists
  rw [c.right_inv h₁] at h₃
  change f (c.symm (b a)) = _ at h₂
  rw [h₃] at h₂
  have ha' : a ≠ 0 := ha₀
  simp [b,Pi.single_eq_of_ne (e.injective.ne hml),ha',h₄] at h₂

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Smoothing
