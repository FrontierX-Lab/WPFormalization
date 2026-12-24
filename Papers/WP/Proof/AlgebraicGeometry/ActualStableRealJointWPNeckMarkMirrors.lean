import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckMarkOrbit
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckPairLaw
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanMirrorPullback

/-! Two choices of reversing lift differ by a labelled oriented re-marking. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric Set Function
open scoped Topology ContDiff Manifold UpperHalfPlane

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.Geometry.Prestable ComplexEtale Forget Forget.Fibre Pieces
open Collision (stable_succ)
open Surface Realizable Physical.Holonomy.Goldman.Periods.Filling
open Surface.Sphere.Monodromy.DiskTurn

namespace Drop

local notation "k₀" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)
local notation "h₁" => stable_succ hr
local notation "F" => forget hr
local notation "Q" => source hr
local notation "P" => domains hr
local notation "V" => Model (WP.dimension g (n + 1))
local notation "R₀" => complexify (WP.dimension g (n + 1))

open WP.V5.GenuineChildCut WP.V5.Local WP.V5.Local.BorderedWP WP.V5.Local.WPSource
open WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.V5.BoundaryRelabelProposal
open Physical Physical.Origin Physical.Surgery Physical.Holonomy.Goldman.Periods Reflection
open WP.V5.Local.MarkedReference Filling.Developing.Mirror

variable {G : CofiniteSurfaceGroup} (Y : PeripheralSystem G.val n)
local notation "W₀" => Deck G.val
local notation "B₀" => BorderedWP.MarkedRepresentation Y 0
variable (e d : MulAut (Deck G.val)) (L K : ℍ ≃ₜ ℍ)
    (hL : ∀ (a : Deck G.val) z, L ((a : PSL2) • z) = (e a : PSL2) • L z)
    (hK : ∀ (a : Deck G.val) z, K ((a : PSL2) • z) = (d a : PSL2) • K z)
    (he : ∀ i, IsConj (Y.generator i)⁻¹ (e (Y.generator i)))
    (hd : ∀ i, IsConj (Y.generator i)⁻¹ (d (Y.generator i)))
    (ho : IsotopicToIdentity (L.trans vertical)) (ho' : IsotopicToIdentity (K.trans vertical))
include hL hK he hd ho ho'

theorem mirror_difference : GeometricMarkingChange Y (e⁻¹ * d) := by
  constructor
  · intro i
    obtain ⟨a,ha⟩ := isConj_iff.mp (he i)
    obtain ⟨b,hb⟩ := isConj_iff.mp (hd i)
    refine ⟨e.symm (b * a⁻¹),e.injective ?_⟩
    change e (e.symm (d (Y.generator i))) = _
    rw [map_mul,map_mul,map_inv,e.apply_symm_apply,e.apply_symm_apply,←ha,←hb]
    group
  refine ⟨K.trans L.symm,?_,?_⟩
  · have h := plane_isotopicToIdentity_composition ho' (plane_isotopicToIdentity_symm ho)
    have h' : (K.trans vertical).trans (L.trans vertical).symm = K.trans L.symm := by
      apply Homeomorph.ext
      intro z
      exact congrArg L.symm (vertical.symm_apply_apply (K z))
    rwa [h'] at h
  intro a z
  change L.symm (K ((a : PSL2) • z)) = _
  rw [hK,inverse_lift e L hL]
  rfl

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
