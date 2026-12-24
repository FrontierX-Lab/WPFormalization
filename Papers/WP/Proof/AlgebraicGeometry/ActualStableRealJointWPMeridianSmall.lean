import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMeridianSmooth
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMeridianDiskShift
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMeridianPlanar

/-! Local marked coordinates along the actual three finite labels. -/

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

open Physical.Holonomy Physical.Holonomy.Goldman Physical.Holonomy.Goldman.Periods
open Origin WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal WP.V5.Local.Statements
open MeasureTheory
local notation "SL₂" => SL(2, ℝ)
variable {D : ReferencePants R P 0}

theorem small_motion (N : ClassicalFNCoordinates D 0)
    (σ : Equiv.Perm (Fin 3)) (a : ℂ) (ha : 0 < ‖a‖) (ha' : ‖a‖ < 1)
    (hE : ∀ j : Fin 3, E (referenceCentre P j.castSucc) = flat₀ (![0,a,2] (σ j)))
    (hI : E Root = top₀)
    (hg : ∀ j, ∀ᶠ x in 𝓝 (referenceCentre P j), ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ E x) :
    ∃ (u : ℂ → Raw) (J : ℂ → ℂ → ℂ),
    ContDiffAt ℝ 1 (coords (intrinsicFN N) ∘ toMarkedClass ∘ u) a ∧
    Continuous (fun z : ℂ × ℂ => J z.1 z.2) ∧ (∀ z, J a z = z) ∧
    ∀ᶠ y in 𝓝 a, ∃ H : M ≃ₜ M,
      (∀ z, H (flat₀ z) = flat₀ (J y z)) ∧ H top₀ = top₀ ∧
      (∀ j : Fin 3, H (flat₀ (![0,a,2] j)) = flat₀ (![0,y,2] j)) ∧
      ∃ K : ℍ ≃ₜ ℍ,
        (∀ (d : Deck R.val) z, K ((d : PSL2) • z) = (u y).val.hom d • K z) ∧
        ContractsEnds K (linearGroup R.val) ∧
        ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (((E.trans H) ∘ referenceProjection R) ∘ K.symm) := by
  obtain ⟨φ, hs, hc, hz, hm⟩ := planar_change P B E σ a ha ha' hE hI hg
  obtain ⟨r₀, L₀, he, _, hf⟩ := develop P E hg
  obtain ⟨b, hb⟩ := fixed_centre P B E L₀ a σ hE hz
  let G := sheet h₃ B E L₀ b.toSL2R
  have hb' := centered_zero h₃ B E L₀ b.toSL2R b b.toSL2R_smul_I
  let W := fun y : ℂ => ∃ H : M ≃ₜ M,
      (∀ z, H (flat₀ z) = flat₀ (z + (y - a) * φ z)) ∧ H top₀ = top₀ ∧
      (∀ j : Fin 3, H (flat₀ (![0,a,2] j)) = flat₀ (![0,y,2] j)) ∧
      ∀ j, ∀ᶠ x in 𝓝 (referenceCentre P j), ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (E.trans H) x
  have h (y : ℂ) : ∃ (r : Raw) (L : ℍ ≃ₜ ℍ), W y →
      (carries P r L ∧
        LiftData G φ (y - a) (diskMove b.toSL2R (diskCenter L₀ L b) L₀ L)) ∧
      ∃ H : M ≃ₜ M,
      (∀ z, H (flat₀ z) = flat₀ (z + (y - a) * φ z)) ∧ H top₀ = top₀ ∧
      (∀ j : Fin 3, H (flat₀ (![0,a,2] j)) = flat₀ (![0,y,2] j)) ∧
      ContractsEnds L (linearGroup R.val) ∧
      ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (((E.trans H) ∘ referenceProjection R) ∘ L.symm) := by
    by_cases hy : W y
    · obtain ⟨H, hH, hi, hj, hK⟩ := hy
      obtain ⟨r, L, hr, hL, hd⟩ := develop P (E.trans H) hK
      have hl := fixed_lifts P B E L₀ b.toSL2R H L hI φ (y - a) hH hi hd b b.toSL2R_smul_I
      exact ⟨r, L, fun _ => ⟨⟨hr, hl⟩, H, hH, hi, hj, hL, hd⟩⟩
    exact ⟨r₀, L₀, fun h' => (hy h').elim⟩
  choose r L hL using h
  refine ⟨r, fun y z => z + (y - a) * φ z, ?_, ?_, fun z => by simp, ?_⟩
  · refine smooth_rep P L₀ N a r₀ b r L G φ he
      (fixed_regular P B E L₀ b.toSL2R hI hf) hs hc ?_ ?_ ?_
    · unfold G
      rwa [hb']
    · intro w A hA j
      unfold G
      rw [hb', sheet, diskLift, diskOrbit_reference b.toSL2R L₀ b he hA j]
    exact hm.mono fun y hy => (hL y hy).1
  · exact continuous_snd.add
      ((continuous_fst.sub continuous_const).mul (hc.continuous.comp continuous_snd))
  filter_upwards [hm] with y hy
  obtain ⟨⟨hr, _⟩, H, hH, hi, hj, hK⟩ := hL y hy
  exact ⟨H, hH, hi, hj, L y, hr, hK⟩

end Monodromy
end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
