import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSpherePullback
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
namespace Sphere.Universal

theorem stable_count (q : ℕ) : 2 < 2 * 0 + (q + 3) := by omega

variable {qₙ : ℕ}

local notation "h₄" => (stable_count qₙ)
local notation "h₅" => (stable_count (qₙ + 1))
local notation "V₅" => Model (WP.dimension 0 (qₙ + 4))
local notation "C₅" => StableMarkedCurveFamily G₀ 0 (qₙ + 4)
variable (C : StableMarkedCurveFamily G₀ 0 (qₙ + 4)) [Smooth C.prestable.projection]
local notation "R₀" x:max => retainedCurve h₄ x


def forgetPoint (x : Surface h₅ C) : Surface h₄ (R₀ C) := ⟨x.point, x.ground⟩
def restorePoint (x : Surface h₄ (R₀ C)) : Surface h₅ C := ⟨x.point, x.ground⟩

theorem forget_param (D : Disk C.prestable.projection) (z : ℂ) :
    forgetPoint C (parametrization h₅ D z) =
      parametrization h₄ (C := R₀ C) D z := by
  apply Surface.ext
  simp only [forgetPoint, parametrization]
  split <;> rfl

theorem restore_param (D : Disk C.prestable.projection) (z : ℂ) :
    restorePoint C (parametrization h₄ (C := R₀ C) D z) =
      parametrization h₅ (C := C) D z := by
  rw [← forget_param]
  rfl

theorem restore_mark (j : Fin (qₙ + 3)) :
    restorePoint C (marked h₄ j) = marked h₅ j.succ := rfl

open IsManifold

theorem forget_analytic : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (forgetPoint C) := by
  intro x
  obtain ⟨D, h⟩ := covered h₅ C x
  let e := diskChart h₅ C D
  let f := diskChart h₄ (R₀ C) D
  have hd : x ∈ e.source := h
  have hf : e x ∈ f.symm.source := e.map_source hd
  have h₁ : e ∈ maximalAtlas 𝓘(ℂ) ∞ (Surface h₅ C) := subset_maximalAtlas (in_atlas h₅ C D)
  have h₂ : f ∈ maximalAtlas 𝓘(ℂ) ∞ (Surface h₄ (R₀ C)) :=
    subset_maximalAtlas (in_atlas h₄ (R₀ C) D)
  apply ((contMDiffAt_symm_of_mem_maximalAtlas h₂ hf).comp x
    (contMDiffAt_of_mem_maximalAtlas h₁ hd)).congr_of_eventuallyEq
  filter_upwards [e.open_source.eventually_mem hd] with y hy
  exact (congrArg (forgetPoint C) (e.left_inv hy).symm).trans (forget_param C D _)

theorem restore_analytic : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (restorePoint C) := by
  intro x
  obtain ⟨D, h⟩ := covered h₄ (R₀ C) x
  let e := diskChart h₄ (R₀ C) D
  let f := diskChart h₅ C D
  have hd : x ∈ e.source := h
  have hf : e x ∈ f.symm.source := e.map_source hd
  have h₁ : e ∈ maximalAtlas 𝓘(ℂ) ∞ (Surface h₄ (R₀ C)) :=
    subset_maximalAtlas (in_atlas h₄ (R₀ C) D)
  have h₂ : f ∈ maximalAtlas 𝓘(ℂ) ∞ (Surface h₅ C) :=
    subset_maximalAtlas (in_atlas h₅ C D)
  apply ((contMDiffAt_symm_of_mem_maximalAtlas h₂ hf).comp x
    (contMDiffAt_of_mem_maximalAtlas h₁ hd)).congr_of_eventuallyEq
  filter_upwards [e.open_source.eventually_mem hd] with y hy
  exact (congrArg (restorePoint C) (e.left_inv hy).symm).trans (restore_param C D _)

def unlabel : Surface h₅ C ≃ₜ Surface h₄ (R₀ C) :=
  ⟨⟨forgetPoint C, restorePoint C, fun _ => rfl, fun _ => rfl⟩,
    (forget_analytic C).continuous, (restore_analytic C).continuous⟩

end Sphere.Universal

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
