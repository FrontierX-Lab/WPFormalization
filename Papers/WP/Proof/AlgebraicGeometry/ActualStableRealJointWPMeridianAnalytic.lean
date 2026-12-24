import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMeridianReal
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMirrorVertical
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.Deriv.Star

/-! Two antiholomorphic reflections recover a regular complex germ on the upper half-plane. -/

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

open WP.Geometry.HyperbolicModel Mirror

theorem sheet_inverse (g : ℍ → ℂ) (h : IsLocallyInjective g) (z : ℍ)
    (hg : ∀ᶠ w in 𝓝 z, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ g w) :
    ∃ a : ℂ → ℂ, AnalyticAt ℂ a (g z) ∧ ∀ᶠ w in 𝓝 z, a (g w) = (w : ℂ) := by
  let f := g ∘ UpperHalfPlane.ofComplex
  have hs : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω g z :=
    removable_at z g hg.self_of_nhds.continuousAt (hg.filter_mono nhdsWithin_le_nhds)
  have hu : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω UpperHalfPlane.ofComplex (z : ℂ) :=
    UpperHalfPlane.contMDiffAt_ofComplex z.im_pos
  have ha : AnalyticAt ℂ f (z : ℂ) :=
    (hs.comp_of_eq hu (UpperHalfPlane.ofComplex_apply z)).contDiffAt.analyticAt
  obtain ⟨U,ho,hz,hi⟩ := h z
  have hn : deriv f (z : ℂ) ≠ 0 := by
    have hz' : UpperHalfPlane.ofComplex (z : ℂ) ∈ U := by
      rwa [UpperHalfPlane.ofComplex_apply]
    have ht : {w : ℂ | 0 < w.im} ∈ 𝓝 (z : ℂ) :=
      Complex.continuous_im.continuousAt (lt_mem_nhds z.im_pos)
    apply Uniformization.deriv_ne_zero_of_injOn ha
      (inter_mem (hu.continuousAt (ho.mem_nhds hz')) ht)
    intro x hx y hy he
    have he' := hi hx.1 hy.1 he
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hx.2,
      UpperHalfPlane.ofComplex_apply_of_im_pos hy.2] at he'
    exact congrArg UpperHalfPlane.coe he'
  have h₁ := ha.analyticAt_localInverse hn
  have hf (x : ℍ) : f x = g x := congrArg g (UpperHalfPlane.ofComplex_apply x)
  rw [hf z] at h₁
  refine ⟨_,h₁,?_⟩
  have hc : ContinuousAt UpperHalfPlane.coe z :=
    (UpperHalfPlane.contMDiff_coe (n := ω)).continuous.continuousAt
  filter_upwards [hc.eventually (ha.hasStrictDerivAt.eventually_left_inverse hn)] with w hw
  rw [←hf w]
  exact hw

theorem reflected_sheet (L : ℍ ≃ₜ ℍ) (g : ℍ → ℂ) (h : IsLocallyInjective g)
    (he : ∀ w, g (L w) = star (g w)) (z : ℍ)
    (hz : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ g z)
    (hw : ∀ᶠ w in 𝓝 (L z), ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ g w) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (L.trans vertical) z := by
  obtain ⟨a,ha,h₁⟩ := sheet_inverse g h (L z) hw
  have hb : AnalyticAt ℂ (conj ∘ a ∘ conj) (g z) := by
    rw [he] at ha
    rw [Complex.analyticAt_iff_eventually_differentiableAt] at ha ⊢
    exact (Complex.continuous_conj.continuousAt.eventually ha).mono fun _ h' =>
      differentiableAt_conj_conj_iff.mpr h'
  have hv : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞
      (fun w => (vertical (L w) : ℂ)) z := by
    apply ((hb.neg.contDiffAt.contMDiffAt.of_le (show (∞ : ℕ∞ω) ≤ ω by simp)).comp z hz)
      |>.congr_of_eventuallyEq
    filter_upwards [L.continuous.continuousAt.eventually h₁] with w hw'
    rw [he] at hw'
    change (vertical (L w) : ℂ) = -star (a (star (g w)))
    rw [hw',vertical_val]
  apply ((UpperHalfPlane.contMDiffAt_ofComplex (vertical (L z)).im_pos).comp z hv)
    |>.congr_of_eventuallyEq
  exact Eventually.of_forall fun w => (UpperHalfPlane.ofComplex_apply (vertical (L w))).symm

end Monodromy
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
