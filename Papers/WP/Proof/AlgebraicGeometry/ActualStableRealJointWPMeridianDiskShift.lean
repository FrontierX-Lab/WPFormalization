import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMeridianRegular

/-! Lifting the local displacement with a prescribed point over infinity. -/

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

variable (J : Surface h₃ B ≃ₜ Surface h₃ B) (F' : ℍ ≃ₜ ℍ)

theorem fixed_shift (hE : E (referenceCentre P (Fin.last 3)) = loc h₃ B true 0)
    (φ : ℂ → ℂ) (t : ℂ)
    (hJ : ∀ w, J (loc h₃ B false w) = loc h₃ B false (w + t * φ w))
    (T : SL(2, ℝ)) (w : ℂ) :
    sheet h₃ B (E.trans J) F' T⁻¹ (diskMove S T F F' w) =
      shift (sheet h₃ B E F S) φ t w := by
  change read h₃ B false (J (E (referenceProjection R (F'.symm
    (diskLift T⁻¹ (diskRead T (F' (F.symm (diskLift S w))))))))) = _
  rw [diskLift_read, F'.symm_apply_apply]
  unfold shift sheet
  conv_lhs => rw [← fixed_finite P B E hE, hJ, read_loc]

theorem fixed_lifts (hE : E (referenceCentre P (Fin.last 3)) = loc h₃ B true 0)
    (φ : ℂ → ℂ) (t : ℂ)
    (hJ : ∀ w, J (loc h₃ B false w) = loc h₃ B false (w + t * φ w))
    (hj : J (loc h₃ B true 0) = loc h₃ B true 0)
    (hf : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (((E.trans J) ∘ referenceProjection R) ∘ F'.symm))
    (b : ℍ) (hS : S • UpperHalfPlane.I = b) :
    LiftData (sheet h₃ B E F S) φ t (diskMove S (diskCenter F F' b) F F') := by
  let T := diskCenter F F' b
  obtain ⟨u, hu⟩ := diskMove_homeo S T F F'
  have he : (E.trans J) (referenceCentre P (Fin.last 3)) = loc h₃ B true 0 := by
    rw [Homeomorph.trans_apply, hE, hj]
  exact ⟨diskMove_zero S T F F' hS (diskCenter_apply F F' b), ⟨u, fun w => (hu w).symm⟩,
    _, fixed_regular P B (E.trans J) F' T⁻¹ he hf,
    fun w _ => fixed_shift P B E F S J F' hE φ t hJ T w⟩

theorem fixed_centre (a : ℂ) (σ : Equiv.Perm (Fin 3))
    (hE : ∀ j : Fin 3, E (referenceCentre P j.castSucc) = loc h₃ B false (![0,a,2] (σ j)))
    {φ : ℂ → ℂ} (hφ : φ =ᶠ[𝓝 0] 0) :
    ∃ b : ℍ, φ =ᶠ[𝓝 (read h₃ B false (E (referenceProjection R (F.symm b))))] 0 := by
  let j := (σ.symm 0).castSucc
  let f := read h₃ B false ∘ E
  have hv : E (referenceCentre P j) = loc h₃ B false 0 := by
    simp only [j, hE, Equiv.apply_symm_apply]
    rfl
  have hy : ContinuousAt f (referenceCentre P j) := by
    apply ContinuousAt.comp _ E.continuous.continuousAt
    rw [hv]
    exact (read_analytic h₃ B false 0).continuousAt
  have hh : f (referenceCentre P j) = 0 := by
    simp only [f, Function.comp_apply, hv, read_loc]
  have hn : ∀ᶠ v in 𝓝 (referenceCentre P j), φ =ᶠ[𝓝 (f v)] 0 :=
    hy.eventually (by rw [hh]; exact hφ.eventually_nhds)
  let U := {v | φ =ᶠ[𝓝 (f v)] 0}
  obtain ⟨_, hu, ⟨q, rfl⟩⟩ := mem_closure_iff_nhds.mp
    (denseRange_oldPoint (linearGroup R.val) (referenceCentre P j)) (_root_.interior U)
      (interior_mem_nhds.mpr hn)
  obtain ⟨w, rfl⟩ := OrbitSurface.projection_surjective (linearGroup R.val) q
  refine ⟨F w, ?_⟩
  rw [F.symm_apply_apply]
  exact (show oldPoint (linearGroup R.val)
      (OrbitSurface.projection (linearGroup R.val) w) ∈ U from interior_subset hu)

end Monodromy
end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
