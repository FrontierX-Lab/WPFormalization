import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfacePathFamily
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFibreMarkedBranch

/-! The map forgetting only the label of an ordinary point preserves its disk atlas. -/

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
local notation "h₊" => stable_succ hr
variable (C : StableMarkedCurveFamily G₀ g (n + 1)) [Smooth C.prestable.projection]
local notation "R₀" x:max => retainedCurve hr x


def forgetPoint (x : Surface h₊ C) : Surface hr (R₀ C) := ⟨x.point, x.ground⟩
def restorePoint (x : Surface hr (R₀ C)) : Surface h₊ C := ⟨x.point, x.ground⟩

theorem forget_param (D : Disk C.prestable.projection) (z : ℂ) :
    forgetPoint hr C (parametrization h₊ D z) =
      parametrization hr (C := R₀ C) D z := by
  apply Surface.ext
  simp only [forgetPoint, parametrization]
  split <;> rfl

theorem restore_param (D : Disk C.prestable.projection) (z : ℂ) :
    restorePoint hr C (parametrization hr (C := R₀ C) D z) =
      parametrization h₊ (C := C) D z := by
  rw [← forget_param]
  rfl

theorem restore_mark (j : Fin n) :
    restorePoint hr C (marked hr j) = marked h₊ j.succ := rfl

open IsManifold

theorem forget_analytic : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (forgetPoint hr C) := by
  intro x
  obtain ⟨D, h⟩ := covered h₊ C x
  let e := diskChart h₊ C D
  let f := diskChart hr (R₀ C) D
  have hd : x ∈ e.source := h
  have hf : e x ∈ f.symm.source := e.map_source hd
  have hs : e ∈ maximalAtlas 𝓘(ℂ) ∞ (Surface h₊ C) := subset_maximalAtlas (in_atlas h₊ C D)
  have h₂ : f ∈ maximalAtlas 𝓘(ℂ) ∞ (Surface hr (R₀ C)) :=
    subset_maximalAtlas (in_atlas hr (R₀ C) D)
  apply ((contMDiffAt_symm_of_mem_maximalAtlas h₂ hf).comp x
    (contMDiffAt_of_mem_maximalAtlas hs hd)).congr_of_eventuallyEq
  filter_upwards [e.open_source.eventually_mem hd] with y hy
  exact (congrArg (forgetPoint hr C) (e.left_inv hy).symm).trans (forget_param hr C D _)

theorem restore_analytic : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (restorePoint hr C) := by
  intro x
  obtain ⟨D, h⟩ := covered hr (R₀ C) x
  let e := diskChart hr (R₀ C) D
  let f := diskChart h₊ C D
  have hd : x ∈ e.source := h
  have hf : e x ∈ f.symm.source := e.map_source hd
  have hs : e ∈ maximalAtlas 𝓘(ℂ) ∞ (Surface hr (R₀ C)) :=
    subset_maximalAtlas (in_atlas hr (R₀ C) D)
  have h₂ : f ∈ maximalAtlas 𝓘(ℂ) ∞ (Surface h₊ C) :=
    subset_maximalAtlas (in_atlas h₊ C D)
  apply ((contMDiffAt_symm_of_mem_maximalAtlas h₂ hf).comp x
    (contMDiffAt_of_mem_maximalAtlas hs hd)).congr_of_eventuallyEq
  filter_upwards [e.open_source.eventually_mem hd] with y hy
  exact (congrArg (restorePoint hr C) (e.left_inv hy).symm).trans (restore_param hr C D _)

def unlabel : Surface h₊ C ≃ₜ Surface hr (R₀ C) :=
  ⟨⟨forgetPoint hr C, restorePoint hr C, fun _ => rfl, fun _ => rfl⟩,
    (forget_analytic hr C).continuous, (restore_analytic hr C).continuous⟩

end Variation

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
