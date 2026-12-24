import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckMarkEndpoint

/-! A topological marking determines at most one developed marked class. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Metric AlgebraicGeometry CategoryTheory
open scoped Topology ComplexConjugate

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
namespace Monodromy.DiskTurn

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

variable {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n)
local notation "L₀" => classicalLift (Deck R.val) (And.right (Subtype.property R.val))
local notation "Δ₀" => linearGroup R.val

open scoped unitInterval Pointwise
variable {M : Type} [TopologicalSpace M] (E : CompleteSurface R.val ≃ₜ M)
local notation "p" => E ∘ referenceProjection R
local notation "Word" => Deck R.val

open WP.V5.Local.BorderedWP WP.V5.Local.WPSource
open Physical Physical.Origin Physical.Holonomy.Goldman.Periods
local notation "Raw" => MarkedRepresentation P 0


variable [ChartedSpace ℂ M]
local notation "Γ" r:max => linearGroup (BorderedWP.markedImage r)
local notation "π₁" r:max =>
  oldPoint (Γ r) ∘ WP.Geometry.HyperbolicModel.OrbitSurface.projection (Γ r)

def Tracked (u : Raw) : Prop :=
  ∃ (K : M ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ CompleteSurface (markedImage u)) (H : ℍ ≃ₜ ℍ),
    (∀ (d : Word) z, H ((d : PSL2) • z) = u.val.hom d • H z) ∧
    ∀ z, K (E (referenceProjection R z)) = (π₁ u) (H z)

set_option maxHeartbeats 620000 in
-- The two normalized cusp compactifications determine ordinary analytic covers.
theorem tracked_unique (u v : Raw) (hu : Tracked P E u) (hv : Tracked P E v) :
    toMarkedClass u = toMarkedClass v := by
  obtain ⟨K,H,hH,hK⟩ := hu
  obtain ⟨K',H',hH',hK'⟩ := hv
  let W := H.symm.trans H'
  let B := K' ∘ K.symm ∘ (π₁ u)
  have hb : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ B :=
    (K'.contMDiff.of_le (by simp)).comp
      ((K.symm.contMDiff.of_le (by simp)).comp
        (((oldPoint_analytic (Γ u)).comp
          (WP.Geometry.HyperbolicModel.OrbitSurface.analytic_projection (Γ u))).of_le (by simp)))
  have hh (z) : B z = (π₁ v) (W z) := by
    obtain ⟨x,rfl⟩ := H.surjective z
    change K' (K.symm ((π₁ u) (H x))) = (π₁ v) (H' (H.symm (H x)))
    rw [← hK,K.symm_apply_apply,H.symm_apply_apply,hK']
  obtain ⟨k,hk⟩ := marked_rigid (Γ v) W B hb hh
  have he (z) : H' z = k • H z := by
    rw [← hk]
    exact (congrArg H' (H.symm_apply_apply z)).symm
  apply Quot.sound
  refine ⟨k⁻¹,fun d => ?_⟩
  rw [inv_inv]
  apply WP.V5.IntrinsicLift.psl_eq_of_agree_open _ _ univ isOpen_univ univ_nonempty
  intro z _
  obtain ⟨x,rfl⟩ := H'.surjective z
  rw [← hH',he,he,hH,mul_smul,mul_smul,inv_smul_smul]

omit [ChartedSpace ℂ M] in
theorem align (E' : CompleteSurface R.val ≃ₜ M)
    (h : ∀ i, E (referenceCentre P i) = E' (referenceCentre P i))
    (B : I × ℍ → M) (hc : Continuous B)
    (h0 : ∀ z, B (0, z) = E (referenceProjection R z))
    (h1 : ∀ z, B (1, z) = E' (referenceProjection R z))
    (hd : ∀ t (w : Word) z, B (t, (w : PSL2) • z) = B (t, z))
    (ha : ∀ t z i, B (t, z) ≠ E (referenceCentre P i)) :
    ∃ L : ℍ ≃ₜ ℍ, (∀ z, E (referenceProjection R (L z)) = E' (referenceProjection R z)) ∧
      ∀ (w : Word) z, L ((w : PSL2) • z) = (w : PSL2) • L z := by
  obtain ⟨F,hf,hs⟩ := endpoint_equivariant P E B hc h0 hd ha
  have he z := (hf z).trans (h1 z)
  obtain ⟨l,hl⟩ := endpoint_inverse P E E' h F he
  exact ⟨l,fun z => by rw [hl]; exact he z,fun w z => by rw [hl,hl,hs]⟩

end Monodromy.DiskTurn
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
