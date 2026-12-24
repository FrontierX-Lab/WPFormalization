import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPShortFrameCenter
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckLocalFrame

/-! A short labelled pair forces the stabilizer to be trivial. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped UpperHalfPlane MatrixGroups

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.ShortExit

open WP.Geometry.HyperbolicCollar WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicGaps.Normal OrderTrace
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift
open WP.V5.Local.BorderedWP WP.V5.GenuineChildCut

local notation "M" => SL(2, ℝ)
variable {Γ : Subgroup SL(2, ℝ)} {a b d : Γ} {P A B : SL(2, ℝ)}


open ComplexEtale ComplexEtale.Forget

open WP.V5.Local.WPSource WP.V5.Local.WeilPetersson WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.Classification
open Physical.Holonomy.Goldman.Periods.Filling Surface.Realizable
open WP.V5.Local.BorderedSource
open WP.Geometry.HyperbolicGaps.Normal.BasedPair
variable {g n : ℕ} (hr : 2 < 2 * g + n)
local notation "h₁" => Collision.stable_succ hr
local notation "R₁" => actualWPReference g (n + 1) h₁
local notation "P₁" => actualWPPeripheral g (n + 1) h₁
local notation "D₁" => Deck (Subtype.val (R₁))
variable (ρ : BorderedWP.MarkedRepresentation
    (actualWPPeripheral g (n + 1) (Collision.stable_succ hr)) 0)
local notation "Δ" => linearGroup (markedImage ρ)
local notation "L" => Surface.Realizable.lift ρ


open _root_.AlgebraicGeometry CategoryTheory Physical Surface
open Leading Leading.Fixed Leading.Fixed.Trinion
open WP.Geometry.Cohomology WP.V5.Local.Statements
open scoped Manifold ContDiff
local notation "S₁" => Leading.Fixed.mk g (n + 1) h₁ 0 (fun _ => le_rfl)
local notation "c₁" => complexify (WP.dimension g (n + 1))


open Set MeasureTheory Physical.Surgery WP.V5.BoundaryRelabelProposal
open scoped ENNReal

local notation "π₀" => QuotientGroup.mk' (Subgroup.center SL(2, ℝ))

theorem root_center (i : Fin (n + 1)) (d : D₁) (h : Brief hr ρ d) (u : PSL2)
    (ha : u * ρ.val.hom ((P₁).generator i) * u⁻¹ = ρ.val.hom ((P₁).generator i))
    (hb : u * ρ.val.hom d * u⁻¹ = ρ.val.hom d) : u = 1 := by
  obtain ⟨_,U,hu⟩ := root_frame hr ρ i
  obtain ⟨D,rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center SL(2, ℝ)) u
  have hc (x : D₁) (hx : 0 < |Matrix.trace (L x).val.val|)
      (he : π₀ D * ρ.val.hom x * (π₀ D)⁻¹ = ρ.val.hom x) :
      Commute D (L x).val := by
    have hn : tau (L x).val ≠ 0 := by
      rw [Matrix.trace_fin_two] at hx
      exact abs_pos.mp hx
    apply lift_commute hn
    rw [lift_projects hr ρ x]
    exact mul_inv_eq_iff_eq_mul.mp he
  have hk := (below hr ρ d h.1 h.2).1
  refine frame_identity hu hk (hc _ ?_ ha).symm (hc _ (by linarith) hb)
  rw [← hu.trace]
  norm_num [tau,unipotent]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.ShortExit
