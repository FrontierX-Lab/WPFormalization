import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckMarkPhase
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPShortFree
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckExists

/-! Triviality of automorphisms over the punctured neighbourhood of a collision. -/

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

variable {C : StableMarkedCurveFamily k₀ g n} [Smooth C.prestable.projection]

open WP.V5.GenuineChildCut WP.V5.Local WP.V5.Local.BorderedWP WP.V5.Local.WPSource
open WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.V5.BoundaryRelabelProposal
open Physical Physical.Origin Physical.Surgery Physical.Holonomy.Goldman.Periods Reflection
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.CircleLift
local notation "P₁" => actualWPPeripheral g (n + 1) h₁
local notation "R₁" => actualWPReference g (n + 1) h₁
local notation "β" => Deck (Subtype.val (R₁))
local notation "Raw" => BorderedWP.MarkedRepresentation P₁ 0
local notation "Δ" r:max => linearGroup (BorderedWP.markedImage r)
local notation "op" r:max =>
  oldPoint (Δ r) ∘ WP.Geometry.HyperbolicModel.OrbitSurface.projection (Δ r)
local notation "D₀" => ball (0 : ℂ) 1
local notation "M₀" => Surface hr C
open Surface.Sphere.Monodromy WP.Topology.PlanarJordanBridge

variable (i : Index (families (stable_succ hr))) {x : Model (WP.dimension g (n + 1))}
local notation "m₀" => Projection.onChart (F) i
local notation "idx" => Projection.onIndex (F) i
local notation "A" => Pieces.curve (P) (idx)
local notation "U₀" => LocalChart.domain (FramedChart.coordinates (Q i))


local notation "Y₁" y:max => Pieces.curve (domains (h₁)) i y

theorem collision_free (hx : x ∈ U₀) (t : Fin n)
    (hz : (sectionAt hr t).coord i ((R₀).symm x) = 0) :
    ∀ᶠ y in 𝓝 x, Smooth (Y₁ y).prestable.projection → Subsingleton (Y₁ y ⟶ Y₁ y) := by
  have hx' : R₀ ((R₀).symm x) ∈ U₀ := by simpa using hx
  have ht := collision_short hr i hx' t hz turnRadius_pos
  filter_upwards [(R₀).symm.continuous.continuousAt.eventually ht] with y hy hs
  have hy' := hy
  rw [ContinuousLinearEquiv.apply_symm_apply] at hy'
  obtain ⟨ρ,hρ⟩ := uniformizes h₁ (Y₁ y)
  obtain ⟨a,b,hp,hv⟩ := hy' hs ρ hρ
  refine ShortExit.short_aut hr ρ 0 t.succ ?_ (Y₁ y) hρ
  have h₀ : turnRadius ≤ 1 / 2 := min_le_left _ _
  have h : turnRadius ^ 2 / 2 ≤ 1 := by nlinarith [turnRadius_pos]
  exact (pairMoment_lt _ _ _ h).mpr
    ⟨_,_,⟨a,Or.inl rfl⟩,⟨b,Or.inl rfl⟩,hp.ne',
      div_lt_div_of_pos_right (pow_lt_pow_left₀ hv hp.le (by decide)) (by norm_num)⟩

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
