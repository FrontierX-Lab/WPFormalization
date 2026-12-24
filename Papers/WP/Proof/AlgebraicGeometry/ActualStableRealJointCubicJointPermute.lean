import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMarkedModuli
import Papers.WP.Proof.AlgebraicGeometry.StableMarkedFamilyRelabeling

/-! Changing the order of the labels fixes the complex disk atlas. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
local notation "G₀" => Spec (CommRingCat.of ℂ)

namespace Surface

open WP.Geometry.Cohomology Physical Pieces
open WP.Geometry.Prestable
namespace Variation
open Collision (stable_succ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)
variable (C : StableMarkedCurveFamily G₀ g n) [Smooth C.prestable.projection]
    (τ : Equiv.Perm (Fin n))

local notation "T₀" => relabelStableFamily C τ
local instance : Smooth (T₀).prestable.projection :=
  inferInstanceAs (Smooth C.prestable.projection)

def permutePoint (x : Surface hr C) : Surface hr (T₀) := ⟨x.point, x.ground⟩
def unpermutePoint (x : Surface hr (T₀)) : Surface hr C := ⟨x.point, x.ground⟩

omit [Smooth C.prestable.projection] in
theorem permute_param (D : Disk C.prestable.projection) (z : ℂ) :
    permutePoint hr C τ (parametrization hr D z) =
      parametrization hr (C := T₀) D z := by
  apply Surface.ext
  simp only [permutePoint, parametrization]
  split <;> rfl

omit [Smooth C.prestable.projection] in
theorem unpermute_param (D : Disk C.prestable.projection) (z : ℂ) :
    unpermutePoint hr C τ (parametrization hr (C := T₀) D z) =
      parametrization hr (C := C) D z := by
  rw [← permute_param]
  rfl

open IsManifold

theorem permute_smooth : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (permutePoint hr C τ) := by
  intro x
  obtain ⟨D, h⟩ := covered hr C x
  let e := diskChart hr C D
  let f := diskChart hr (T₀) D
  have hd : x ∈ e.source := h
  have hf : e x ∈ f.symm.source := e.map_source hd
  have hs : e ∈ maximalAtlas 𝓘(ℂ) ∞ (Surface hr C) := subset_maximalAtlas (in_atlas hr C D)
  have h₂ : f ∈ maximalAtlas 𝓘(ℂ) ∞ (Surface hr (T₀)) :=
    subset_maximalAtlas (in_atlas hr (T₀) D)
  apply ((contMDiffAt_symm_of_mem_maximalAtlas h₂ hf).comp x
    (contMDiffAt_of_mem_maximalAtlas hs hd)).congr_of_eventuallyEq
  filter_upwards [e.open_source.eventually_mem hd] with y hy
  exact (congrArg (permutePoint hr C τ) (e.left_inv hy).symm).trans (permute_param hr C τ D _)

theorem permute_analytic : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (permutePoint hr C τ) := by
  intro x
  refine contMDiffAt_iff.mpr ⟨(permute_smooth hr C τ).continuous.continuousAt, ?_⟩
  let D := (covered hr C x).choose
  let E := (covered hr (T₀) (permutePoint hr C τ x)).choose
  have hx : D.inner x.point := (covered hr C x).choose_spec
  have hE : E.inner (permutePoint hr C τ x).point := (covered hr (T₀) _).choose_spec
  let z := coordinate hr D x
  have hz : z ∈ ball (0 : ℂ) D.r := (coordinate_spec hr D hx).1
  have he : parametrization hr (C := (T₀)) D z = permutePoint hr C τ x :=
    (permute_param hr C τ D _).symm.trans
      (congrArg (permutePoint hr C τ) ((localEquiv hr D).left_inv hx))
  have h : z ∈ ((localEquiv hr (C := (T₀)) D).symm.trans (localEquiv hr E)).source :=
    ⟨hz, show E.inner (parametrization hr (C := (T₀)) D z).point by rw [he]; exact hE⟩
  change ContDiffWithinAt ℂ ω (coordinate hr E ∘ permutePoint hr C τ ∘ parametrization hr D) _ z
  refine (AnalyticAt.congr (analytic_transition hr (C := T₀) D E h) ?_).contDiffAt.contDiffWithinAt
  filter_upwards with t
  exact congrArg (coordinate hr E) (permute_param hr C τ D t).symm


theorem unpermute_smooth : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (unpermutePoint hr C τ) := by
  intro x
  obtain ⟨D, h⟩ := covered hr (T₀) x
  let e := diskChart hr (T₀) D
  let f := diskChart hr C D
  have hd : x ∈ e.source := h
  have hf : e x ∈ f.symm.source := e.map_source hd
  have hs : e ∈ maximalAtlas 𝓘(ℂ) ∞ (Surface hr (T₀)) :=
    subset_maximalAtlas (in_atlas hr (T₀) D)
  have h₂ : f ∈ maximalAtlas 𝓘(ℂ) ∞ (Surface hr C) :=
    subset_maximalAtlas (in_atlas hr C D)
  apply ((contMDiffAt_symm_of_mem_maximalAtlas h₂ hf).comp x
    (contMDiffAt_of_mem_maximalAtlas hs hd)).congr_of_eventuallyEq
  filter_upwards [e.open_source.eventually_mem hd] with y hy
  exact (congrArg (unpermutePoint hr C τ) (e.left_inv hy).symm).trans (unpermute_param hr C τ D _)

theorem unpermute_analytic : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (unpermutePoint hr C τ) := by
  intro x
  refine contMDiffAt_iff.mpr ⟨(unpermute_smooth hr C τ).continuous.continuousAt, ?_⟩
  let D := (covered hr (T₀) x).choose
  let E := (covered hr C (unpermutePoint hr C τ x)).choose
  have hx : D.inner x.point := (covered hr (T₀) x).choose_spec
  have hE : E.inner (unpermutePoint hr C τ x).point := (covered hr C _).choose_spec
  let z := coordinate hr D x
  have hz : z ∈ ball (0 : ℂ) D.r := (coordinate_spec hr D hx).1
  have he : parametrization hr (C := C) D z = unpermutePoint hr C τ x :=
    (unpermute_param hr C τ D _).symm.trans
      (congrArg (unpermutePoint hr C τ) ((localEquiv hr D).left_inv hx))
  have h : z ∈ ((localEquiv hr (C := C) D).symm.trans (localEquiv hr E)).source :=
    ⟨hz, show E.inner (parametrization hr (C := C) D z).point by rw [he]; exact hE⟩
  change ContDiffWithinAt ℂ ω (coordinate hr E ∘ unpermutePoint hr C τ ∘ parametrization hr D) _ z
  refine (AnalyticAt.congr (analytic_transition hr (C := C) D E h) ?_).contDiffAt.contDiffWithinAt
  filter_upwards with t
  exact congrArg (coordinate hr E) (unpermute_param hr C τ D t).symm


def jointPermute : Surface hr C ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Surface hr (T₀) :=
  ⟨⟨permutePoint hr C τ, unpermutePoint hr C τ, fun _ => rfl, fun _ => rfl⟩,
    permute_analytic hr C τ, unpermute_analytic hr C τ⟩

theorem joint_permute_mark (i : Fin n) :
    (jointPermute hr C τ).symm (marked hr i) = marked hr (τ i) := rfl

end Variation
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
