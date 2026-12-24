import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFibreMarkedBranch
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereUniversalFirstThree

/-! The normalized affine coordinate in any disk at the first marking of a smooth sphere. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
open WP.Geometry.Prestable WP.Geometry.SectionConormal
open WP.Geometry.IntrinsicConormalMatching.Coherence
open WP.AlgebraicGeometry.CurveGenus Deligne Deligne.Retained Deligne.Retained.Valuation

local notation "K₀" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)
    {F G : StableMarkedCurveFamily K₀ g (n + 1)}
    [Smooth F.prestable.projection] [Smooth G.prestable.projection]

namespace Surface


open IsManifold
namespace Sphere.Universal

variable {qₙ : ℕ}

local notation "h₄" => (stable_count qₙ)
local notation "h₅" => (stable_count (qₙ + 1))
local notation "C₅" => StableMarkedCurveFamily K₀ 0 (qₙ + 4)
variable (C : StableMarkedCurveFamily K₀ 0 (qₙ + 4)) [Smooth C.prestable.projection]
    (A : AtMark C) (x : Retained.Chart C 0) (r : unit K₀ ≅ markedCotangent C 0)
local notation "L" => loc h₅ C false
local notation "p" => parametrization h₅ (C := C) A.D
local notation "k" => coordinate h₅ (C := C) A.D

def normalizedPath : ℂ → ℂ := k ∘ L

theorem path_zero : normalizedPath C A 0 = 0 := by
  have h₀ := mem_ball_self (x := (0 : ℂ)) A.D.pos
  have he : L 0 = p 0 := by
    apply Surface.ext
    rw [loc_zero, param_point _ _ h₀, A.center]
    rfl
  rw [normalizedPath, Function.comp_apply, he]
  exact (localEquiv h₅ (C := C) A.D).right_inv h₀

theorem path_near : ∀ᶠ z in 𝓝 0, A.D.inner (L z).point := by
  have h₀ : A.D.inner (L 0).point := by
    refine ⟨0, mem_ball_self A.D.pos, ?_⟩
    rw [loc_zero, A.center]
    rfl
  exact (loc_analytic h₅ C false 0).continuousAt.eventually
    ((diskChart h₅ C A.D).open_source.eventually_mem h₀)

theorem path_image : ∀ᶠ z in 𝓝 0, p (normalizedPath C A z) = L z :=
  (path_near C A).mono fun _ h => (localEquiv h₅ (C := C) A.D).left_inv h

theorem path_analytic : AnalyticAt ℂ (normalizedPath C A) 0 := by
  let s := (L) ⁻¹' (diskChart h₅ C A.D).source
  have hs : IsOpen s := (diskChart h₅ C A.D).open_source.preimage
    (loc_analytic h₅ C false).continuous
  have hm : diskChart h₅ C A.D ∈ maximalAtlas 𝓘(ℂ) ∞ (Surface h₅ C) :=
    subset_maximalAtlas (in_atlas h₅ C A.D)
  have hd : DifferentiableOn ℂ (normalizedPath C A) s := by
    intro z hz
    have h : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (normalizedPath C A) z :=
      (contMDiffAt_of_mem_maximalAtlas hm (show L z ∈ (diskChart h₅ C A.D).source from hz)
        ).comp z (loc_analytic h₅ C false z)
    exact ((contMDiffAt_iff_contDiffAt.mp h).differentiableAt (by simp)).differentiableWithinAt
  exact hd.analyticAt (hs.mem_nhds (path_near C A).self_of_nhds)

theorem path_derivative : deriv (normalizedPath C A) 0 ≠ 0 := by
  have hm : diskChart h₅ C A.D ∈ maximalAtlas 𝓘(ℂ) ∞ (Surface h₅ C) :=
    subset_maximalAtlas (in_atlas h₅ C A.D)
  let f := read h₅ C false ∘ (p)
  have h₀ := (path_image C A).self_of_nhds
  have hf : DifferentiableAt ℂ f (normalizedPath C A 0) := by
    have h : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (read h₅ C false) (p (normalizedPath C A 0)) := by
      rw [h₀]
      exact read_analytic h₅ C false 0
    have ht : normalizedPath C A 0 ∈ (diskChart h₅ C A.D).target := by
      rw [path_zero]
      exact mem_ball_self A.D.pos
    have hd : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ f (normalizedPath C A 0) :=
      h.comp _ (contMDiffAt_symm_of_mem_maximalAtlas hm ht)
    exact (contMDiffAt_iff_contDiffAt.mp hd).differentiableAt (by simp)
  have he : f ∘ normalizedPath C A =ᶠ[𝓝 0] id := by
    filter_upwards [path_image C A] with z hz
    rw [Function.comp_apply, show f = read h₅ C false ∘ (p) from rfl, Function.comp_apply, hz,
      read_loc]
    rfl
  have hd := he.deriv_eq
  rw [deriv_comp _ hf (path_analytic C A).differentiableAt, deriv_id] at hd
  exact right_ne_zero_of_mul (hd.trans_ne one_ne_zero)

end Sphere.Universal

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
