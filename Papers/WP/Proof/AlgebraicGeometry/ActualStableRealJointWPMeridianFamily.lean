import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMeridianMotion
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMeridianRead
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMeridianSphere

/-! A single marked sphere family over the entire open strip of radii and angles. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Metric
open scoped Topology ComplexConjugate

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
namespace Monodromy

open WP.CircleLift

open scoped Manifold ContDiff UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.BorderedSource WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Task2.CriticalMoving.Joint (liftHomeomorph lift_action)
open WP.Topology.PlanarJordanBridge
open Physical.Holonomy.Goldman.Periods.Filling
open Physical.Holonomy.Goldman.Periods.Filling.Developing

variable {R : CofiniteSurfaceGroup} (P : PeripheralSystem R.val 4)
local notation "L₀" => classicalLift (Deck R.val) (And.right (Subtype.property R.val))
local notation "Δ₀" => linearGroup R.val
local notation "Root" => referenceCentre P (Fin.last 3)
local notation "Base" => Physical.Holonomy.Goldman.Periods.Filling.punctured (Root)

variable (e : Physical.Holonomy.Goldman.Periods.Filling.punctured (referenceCentre P (Fin.last 3))
    ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℂ) (H : ℂ ≃ₜ ℂ)

open _root_.AlgebraicGeometry CategoryTheory WP.Geometry.Prestable
local notation "G₀" => Spec (CommRingCat.of ℂ)
local notation "h₃" => (of_decide_eq_true rfl : 2 < 2 * 0 + 3)
local notation "h₄" => (of_decide_eq_true rfl : 2 < 2 * 0 + 4)

variable (B : StableMarkedCurveFamily G₀ 0 3) [Smooth B.prestable.projection]
local notation "M" => Surface h₃ B
local notation "Ref" => CompleteSurface R.val
local notation "φ" => loc h₃ B false
local notation "p∞" => loc h₃ B true 0

open WP.Topology.PlanarJordanBridge
local notation "Strip" => Ioo (0 : ℝ) (3 / 4)
local notation "S" => (ℝ × ℝ)
variable {r t : ℝ}

open WP.V5.Local.BorderedWP WP.V5.Local.WPSource
open Physical Physical.Origin Physical.Holonomy.Goldman.Periods
local notation "Raw" => MarkedRepresentation P 0
local notation "f₀" => planeRead P e H
variable (σ : Equiv.Perm (Fin 3))

theorem move_sphere {s : S} (hs : s.1 ∈ Strip) :
    ∃ J : M ≃ₜ M, J p∞ = p∞ ∧ (∀ z, J (φ z) = φ (shift s z)) ∧
      (∀ᶠ x in 𝓝 p∞, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ J x) ∧
      ∀ i, ∀ᶠ x in 𝓝 (φ (triple i)), ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ J x := by
  obtain ⟨J,h₀,hJ⟩ := extend_plane h₃ B B (move s hs)
  refine ⟨J,h₀,hJ,?_,fun i => ?_⟩
  · apply infinity_germ h₃ B B J (shift s) hJ h₀ _ (isCompact_closedBall 0 1)
    intro z hz
    exact shift_outer _ (le_of_not_ge (by simpa [mem_closedBall] using hz))
  · obtain ⟨c,h⟩ := (shift_triple hs i).2
    have ht := (read_analytic h₃ B false (triple i)).continuousAt
    rw [ContinuousAt,read_loc] at ht
    filter_upwards [ht.eventually (eventually_eventually_nhds.mpr h),
      isClosed_singleton.isOpen_compl.eventually_mem (loc_ne h₃ B (triple i))] with x hx hne
    obtain ⟨u,rfl⟩ := (loc_range h₃ B false x).mpr hne
    rw [read_loc] at hx
    apply finite_germ h₃ B B J (shift s) hJ
    exact (show ContDiffAt ℂ ∞ (fun w => c * w) u from
      contDiffAt_const.mul contDiffAt_id).contMDiffAt.congr_of_eventuallyEq hx

theorem deformed {K : Set ℂ} (hk : IsCompact K) (hh : EqOn H id Kᶜ)
    (hm : ∀ i, ∀ᶠ z in 𝓝 (e (label P i)), H z = triple (σ i) + (z - e (label P i)))
    (s : S) (hs : s.1 ∈ Strip) :
    ∃ (E : Ref ≃ₜ M) (u : Raw), E (Root) = p∞ ∧
      (∀ i : Fin 3, E (referenceCentre P i.castSucc) = φ (![0, position s, 2] (σ i))) ∧
      (∀ i, ∀ᶠ x in 𝓝 (referenceCentre P i), ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ E x) ∧
      (∀ z, E (referenceProjection R z) = φ (shift s (f₀ z))) ∧ Developed P E u := by
  obtain ⟨T,hi,he,ht,hg⟩ := frame P B e H hk hh (q := triple ∘ σ) hm
  obtain ⟨J,h₀,hJ,hinf,hG⟩ := move_sphere B hs
  let E := T.trans J
  have hE (i) : ∀ᶠ x in 𝓝 (referenceCentre P i), ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ E x := by
    have hh' : ∀ᶠ x in 𝓝 (T (referenceCentre P i)), ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ J x := by
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rwa [hi]
      · rw [ht]
        exact hG _
    filter_upwards [hg i,T.continuous.continuousAt.eventually hh'] with x h₁ h₂
    exact h₂.comp x h₁
  obtain ⟨u,hu⟩ := develop P E hE
  refine ⟨E,u,(congrArg J hi).trans h₀,fun i => ?_,hE,fun z => ?_,hu⟩
  · exact (congrArg J (ht i)).trans ((hJ _).trans (congrArg φ (shift_triple hs (σ i)).1))
  · exact (congrArg J (he (ordinary P z))).trans (hJ _)

end Monodromy
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
