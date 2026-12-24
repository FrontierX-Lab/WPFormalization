import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckMarkOrbit
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckActiveFrame
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckExists

/-! Near the divisor the genuine based waist lies in the active twist chart. -/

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
local notation "T₁" => Fin (WP.dimension g (n + 1))

theorem mark_active (hstable : 2 < 2 * g + (n + 1 - 2)) (hx : x ∈ U₀) (t : Fin n)
    (hz : (sectionAt hr t).coord i ((R₀).symm x) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, ∀ (hs : Smooth (Y₁ y).prestable.projection) (u : Raw),
      @UniformizedBy g (n + 1) h₁ (Y₁ y) hs u →
        ∃ (D : ReferencePants (R₁) (P₁) g) (j : T₁), Nonempty (ClassicalFNCoordinates D 0) ∧
          BasedWaist D j 0 t.succ ∧ cuff D j (toMarkedClass u) < turnRadius ∧
          physicalLength (u.val.hom (D.axis j).deck) < ε := by
  have hx' : (R₀) ((R₀).symm x) ∈ U₀ := by rwa [ContinuousLinearEquiv.apply_symm_apply]
  have hv := collision_short hr i hx' t hz (lt_min hε turnRadius_pos)
  filter_upwards [(R₀).symm.continuous.continuousAt.eventually hv] with y hy hs u e
  rw [ContinuousLinearEquiv.apply_symm_apply] at hy
  obtain ⟨a,b,hp,hl⟩ := hy hs u e
  let q := (P₁).generator 0
  let r := (P₁).generator t.succ
  let f := pairMoment 0 t.succ (toModuli u)
  have hm : f ≤ physicalLength (u.val.hom ((b * r * b⁻¹) * (a * q * a⁻¹))) ^ 2 / 2 :=
    ((pairMoment_iff 0 t.succ u (pairMoment_bounds 0 t.succ (toModuli u)).2).mp le_rfl
      (a * q * a⁻¹) (b * r * b⁻¹) ⟨a,Or.inl rfl⟩ ⟨b,Or.inl rfl⟩).resolve_left hp.ne'
  have he : f < ε ^ 2 / 2 := hm.trans_lt (by
    exact div_lt_div_of_pos_right (pow_lt_pow_left₀ (lt_min_iff.mp hl).1 hp.le (by decide))
      (by norm_num))
  have ht : f < turnRadius ^ 2 / 2 := hm.trans_lt (by
    exact div_lt_div_of_pos_right (pow_lt_pow_left₀ (lt_min_iff.mp hl).2 hp.le (by decide))
      (by norm_num))
  obtain ⟨D,j,⟨T⟩,hw,hc⟩ :=
    active_frame h₁ hstable (Fin.succ_ne_zero t).symm (toMarkedClass u) ht
  refine ⟨D,j,⟨T⟩,hw,hc,?_⟩
  have heq : f = physicalLength (u.val.hom (D.axis j).deck) ^ 2 / 2 := by
    change pairMoment 0 t.succ (forgetMarking (P₁) 0 (toMarkedClass u)) = _
    rw [(active_read h₁ hstable T hw _ hc).1,←chart_length T,T.actualLength]
  nlinarith

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
