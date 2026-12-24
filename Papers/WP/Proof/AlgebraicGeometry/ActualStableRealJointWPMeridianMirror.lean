import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMeridianEnds

/-! An actual marked reflection with an oriented lift conformal in the prescribed ends. -/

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

include B in
theorem real_mirror (D : ReferencePants R P 0) :
    ∃ (T : Ref ≃ₜ Ref) (L : ℍ ≃ₜ ℍ) (e : MulAut (Deck R.val)),
      (∀ i, T (referenceCentre P i) = referenceCentre P i) ∧
      (∀ z, T (referenceProjection R z) = referenceProjection R (L z)) ∧
      Involutive e ∧
      (∀ (a : Deck R.val) z, L ((a : PSL2) • z) = (e a : PSL2) • L z) ∧
      IsotopicToIdentity (L.trans vertical) ∧ ContractsEnds (L.trans vertical) Δ₀ := by
  obtain ⟨π₀,E,J,L,e,hi,hm,hg,hJ,hj,hL,_,he,h⟩ := real_lift P B D
  let T := E.trans (J.trans E.symm)
  have ht (i) : T (referenceCentre P i) = referenceCentre P i := by
    apply E.injective
    change E (E.symm (J (E (referenceCentre P i)))) = _
    rw [E.apply_symm_apply]
    refine Fin.lastCases ?_ (fun k => ?_) i
    · rw [hi,hJ]
    rw [hm,hj]
    generalize π₀ k = m
    fin_cases m <;> norm_num [triple]
  have hT (z) : T (referenceProjection R z) = referenceProjection R (L z) := by
    change E.symm (J (E (referenceProjection R z))) = _
    rw [←hL,E.symm_apply_apply]
  have hu := reflected_near P B E J L T hi hg hj hL ht hT
  let F := L.trans vertical
  refine ⟨T,L,e,ht,hT,he,h,?_,marked_ends P F hu⟩
  obtain ⟨U,hU,hs⟩ := hu 0
  obtain ⟨_,hv,⟨q,rfl⟩⟩ := mem_closure_iff_nhds.mp
    (denseRange_oldPoint Δ₀ (referenceCentre P 0)) (_root_.interior U) (interior_mem_nhds.mpr hU)
  obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective Δ₀ q
  have hv' : referenceProjection R z ∈ _root_.interior U := hv
  have ha : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω F z := by
    apply removable_at z F F.continuous.continuousAt
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((reference_analytic R z).continuousAt
      (isOpen_interior.mem_nhds hv'))] with w hw
    exact hs w (interior_subset hw)
  exact oriented F z (ha.of_le (by simp)) ((regular_symm F z ha).of_le (by simp))

end Monodromy
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
