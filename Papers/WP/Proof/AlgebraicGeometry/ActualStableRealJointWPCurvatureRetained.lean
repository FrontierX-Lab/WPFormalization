import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafAffine
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereUniversalMetric

/-! The moving retained isomorphism in the finite and reciprocal coordinates. -/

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
local notation "h₄" => stable_count qₙ
local notation "h₅" => stable_count (qₙ + 1)
local notation "C₅" => StableMarkedCurveFamily K₀ 0 (qₙ + 4)
local notation "C₄" => StableMarkedCurveFamily K₀ 0 (qₙ + 3)
local notation "R₀" x:max => retainedCurve h₄ x
open Physical Pieces
open scoped Real

variable {C D : StableMarkedCurveFamily K₀ 0 (qₙ + 4)} [Smooth C.prestable.projection]
    [Smooth D.prestable.projection]
    (a : retainedCurve (stable_count qₙ) C ⟶ retainedCurve (stable_count qₙ) D)
local notation "M" => Surface h₅ C
local notation "F₀" => loc h₅ C false
local notation "F₁" => loc h₅ D false
local notation "I₀" => loc h₅ C true
local notation "I₁" => loc h₅ D true

def retainedMap : Surface h₅ C → Surface h₅ D :=
  restorePoint D ∘ transport h₄ a ∘ forgetPoint C

theorem retained_hol : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (retainedMap a) := by
  let _ : Smooth (R₀ C).prestable.projection := ‹Smooth C.prestable.projection›
  let _ : Smooth (R₀ D).prestable.projection := ‹Smooth D.prestable.projection›
  exact (restore_analytic D).comp ((transport_holomorphic h₄ a).comp (forget_analytic C))

theorem retained_left (p : M) : retainedMap (Groupoid.inv a) (retainedMap a p) = p :=
  congrArg (restorePoint C) (transport_left h₄ a (forgetPoint C p))

theorem retained_marks (j : Fin (qₙ + 3)) :
    retainedMap a (marked h₅ j.succ) = marked h₅ j.succ :=
  congrArg (restorePoint D) (transport_marked h₄ a j)

def affineRead (b : Bool) (z : ℂ) := read h₅ D b (retainedMap a (loc h₅ C b z))

theorem at_infty : retainedMap a ((I₀) 0) = (I₁) 0 := by
  rw [loc_infty, loc_infty]
  exact retained_marks a 1

theorem affine_spec (z : ℂ) : (F₁) (affineRead a false z) = retainedMap a ((F₀) z) := by
  have hn : retainedMap a ((F₀) z) ≠ (I₁) 0 := by
    rw [← at_infty a]
    exact fun h => loc_ne h₅ C z (Function.LeftInverse.injective (retained_left a) h)
  obtain ⟨w, hw⟩ := (loc_range h₅ D false _).mpr hn
  rw [affineRead, hw, read_loc]

theorem affine_diff : Differentiable ℂ (affineRead a false) := by
  intro z
  have h₂ : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (read h₅ D false) (retainedMap a ((F₀) z)) := by
    rw [← affine_spec a]
    exact read_analytic _ _ _ _
  have hd : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (affineRead a false) z :=
    (h₂.comp _ (retained_hol a _)).comp z (loc_analytic h₅ C false z)
  exact (contMDiffAt_iff_contDiffAt.mp hd).differentiableAt (by simp)

theorem infty_zero : affineRead a true 0 = 0 := by
  rw [affineRead, at_infty, read_loc]

theorem infty_diff : DifferentiableAt ℂ (affineRead a true) 0 := by
  have h₂ : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (read h₅ D true) (retainedMap a ((I₀) 0)) := by
    rw [at_infty]
    exact read_analytic _ _ _ _
  have hd : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (affineRead a true) 0 :=
    (h₂.comp _ (retained_hol a _)).comp 0 (loc_analytic h₅ C true 0)
  exact (contMDiffAt_iff_contDiffAt.mp hd).differentiableAt (by simp)

theorem infty_spec :
    ∀ᶠ z in 𝓝 (0 : ℂ), (I₁) (affineRead a true z) = retainedMap a ((I₀) z) := by
  have hn : retainedMap a ((I₀) 0) ≠ (F₁) 0 := by
    rw [at_infty]
    exact (loc_ne h₅ D 0).symm
  have ht := ((retained_hol a).continuous.comp (loc_analytic h₅ C true).continuous).continuousAt
    (x := (0 : ℂ))
  filter_upwards [ht.eventually_ne hn] with z hz
  obtain ⟨w, hw⟩ := (loc_range h₅ D true _).mpr hz
  change retainedMap a ((I₀) z) = _ at hw
  rw [affineRead, hw, read_loc]

theorem infty_ne : deriv (affineRead a true) 0 ≠ 0 := by
  have he : affineRead (Groupoid.inv a) true ∘ affineRead a true =ᶠ[𝓝 0] id := by
    filter_upwards [infty_spec a] with z hz
    rw [Function.comp_apply, affineRead, hz, retained_left, read_loc, id_eq]
  have hd : DifferentiableAt ℂ (affineRead (Groupoid.inv a) true) (affineRead a true 0) := by
    rw [infty_zero]
    exact infty_diff _
  have hh := he.deriv_eq
  rw [deriv_comp _ hd (infty_diff a), deriv_id] at hh
  exact right_ne_zero_of_mul_eq_one hh

theorem infty_inversion :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), affineRead a true z = (affineRead a false z⁻¹)⁻¹ := by
  have h := (infty_diff a).hasDerivAt.tendsto_nhdsNE (infty_ne a)
  rw [infty_zero] at h
  filter_upwards [(infty_spec a).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
    h.eventually self_mem_nhdsWithin] with z hz h₁ h₂
  have he := reciprocal h₅ C (inv_ne_zero (show z ≠ 0 from h₁))
  have he' := reciprocal h₅ D (inv_ne_zero (show affineRead a true z ≠ 0 from h₂))
  rw [inv_inv] at he he'
  rw [hz, he, ← affine_spec] at he'
  exact (inv_eq_iff_eq_inv.mp (loc_injective h₅ D false he').symm)

end Sphere.Universal
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
