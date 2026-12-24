import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereDisjoint
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereFour

/-! A compact displacement moves only the designated puncture. -/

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

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicBoundary
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open Physical.Holonomy.Goldman.Periods.Filling
open Physical.Holonomy.Goldman.Periods.Filling.Developing
open WP.Analysis.PlanarRegularity WP.Analysis.PlanarRegularity.Beltrami
open scoped UpperHalfPlane MatrixGroups
open IsManifold Set
namespace Sphere

local notation "𝔻₀" => Metric.ball (0 : ℂ) 1

namespace Monodromy

local notation "h₃" => (of_decide_eq_true rfl : 2 < 2 * 0 + 3)

variable {R : CofiniteSurfaceGroup} (P : PeripheralSystem R.val 4)
    (B : StableMarkedCurveFamily G₀ 0 3) [Smooth B.prestable.projection]

variable (E : CompleteSurface R.val ≃ₜ Surface h₃ B) (F : ℍ ≃ₜ ℍ) (S : SL(2, ℝ))

open WP.V5.GenuineChildCut WP.V5.Local.BorderedWP WP.V5.Local.WPSource
open WP.Geometry.Cohomology Physical Pieces
open WP.V5.Spectral.ActualCuspCountProof
local notation "Raw" => MarkedRepresentation P 0
local notation "M" => Surface h₃ B
local notation "flat₀" => loc h₃ B false
local notation "top₀" => loc h₃ B true 0
local notation "Root" => referenceCentre P (Fin.last 3)

theorem planar_change
    (σ : Equiv.Perm (Fin 3)) (a : ℂ) (ha : 0 < ‖a‖) (ha' : ‖a‖ < 1)
    (hE : ∀ j : Fin 3, E (referenceCentre P j.castSucc) = flat₀ (![0,a,2] (σ j)))
    (hI : E Root = top₀)
    (hg : ∀ j, ∀ᶠ x in 𝓝 (referenceCentre P j), ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ E x) :
    ∃ φ : ℂ → ℂ, HasCompactSupport φ ∧ ContDiff ℝ 1 φ ∧ φ =ᶠ[𝓝 0] 0 ∧
    ∀ᶠ y in 𝓝 a, ∃ H : M ≃ₜ M,
      (∀ z, H (flat₀ z) = flat₀ (z + (y - a) * φ z)) ∧ H top₀ = top₀ ∧
      (∀ j : Fin 3, H (flat₀ (![0,a,2] j)) = flat₀ (![0,y,2] j)) ∧
      ∀ j, ∀ᶠ x in 𝓝 (referenceCentre P j), ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (E.trans H) x := by
  have hn : a ≠ 1 := fun h => by simp [h] at ha'
  have ht : a ≠ 2 := fun h => by norm_num [h] at ha'
  obtain ⟨φ, hc, hφ, h₀, _, h₁, h₂, hs⟩ := local_displacement (norm_pos_iff.mp ha) hn ht
  have h₂' := h₂ 2 (by rw [dist_comm]; exact half_le_self dist_nonneg)
  refine ⟨φ, hc, hφ, h₀, ?_⟩
  have hq : Tendsto (fun y : ℂ => y - a) (𝓝 a) (𝓝 0) :=
    by simpa only [id_eq, sub_self] using (tendsto_id (x := 𝓝 a)).sub_const a
  filter_upwards [hq.eventually hs] with y hy
  obtain ⟨e, he⟩ := hy
  obtain ⟨H, hi, h⟩ := extend_plane h₃ B B e
  have fin (j : Fin 3) : H (flat₀ (![0,a,2] j)) = flat₀ (![0,y,2] j) ∧
      ∀ᶠ x in 𝓝 (flat₀ (![0,a,2] j)), ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ H x := by
    have aux (z w : ℂ) (hv : φ =ᶠ[𝓝 z] fun _ => w) :
        H (flat₀ z) = flat₀ (z + (y - a) * w) ∧
        ∀ᶠ x in 𝓝 (flat₀ z), ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ H x := by
      refine ⟨by rw [h, he, hv.self_of_nhds], ?_⟩
      apply translation_germ h₃ B B H e h z ((y - a) * w)
      filter_upwards [hv] with v hv'
      rw [he, hv']
    fin_cases j
    · simpa using aux 0 0 h₀
    · simpa using aux a 1 h₁
    · simpa using aux 2 0 h₂'
  refine ⟨H, fun z => by rw [h, he], hi, fun j => (fin j).1, fun j => ?_⟩
  have ht' : ∀ᶠ x in 𝓝 (E (referenceCentre P j)), ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ H x := by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [hI]
      apply infinity_germ h₃ B B H e h hi _ hc
      intro z hz
      rw [he, image_eq_zero_of_notMem_tsupport hz, mul_zero, add_zero]
    · rw [hE]
      exact (fin (σ i)).2
  filter_upwards [hg j, E.continuous.continuousAt.eventually ht'] with x hx hx'
  exact hx'.comp x hx

end Monodromy
end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
