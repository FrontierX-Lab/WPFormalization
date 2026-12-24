import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDeletePower
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckForgetLift
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfaceAll

/-! Peripheral monodromy in a smooth family under deletion of the first marked point. -/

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

local notation "𝔻₀" => Metric.ball (0 : ℂ) 1

open WP.V5.GenuineChildCut WP.V5.Local.BorderedWP WP.V5.Local.WPSource
open WP.Geometry.Cohomology Physical Pieces

namespace Deletion

open Sphere Function.Periodic Physical.Liouville
open scoped Real
local notation "p₀" => 2 * (π : ℂ) * Complex.I
local notation "SL₂" => SL(2, ℝ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)
variable {C : StableMarkedCurveFamily G₀ g n} [Smooth C.prestable.projection]
local notation "Rₙ" => actualWPReference g n hr
local notation "Pₙ" => actualWPPeripheral g n hr
local notation "Raw" => BorderedWP.MarkedRepresentation Pₙ 0
variable {ρ : BorderedWP.MarkedRepresentation (actualWPPeripheral g n hr) 0}
local notation "Δ" => linearGroup (markedImage ρ)
local notation "π₁" => OrbitSurface.projection Δ
local notation "Fₙ" => actualWPStableFN g n hr 0 (fun _ => le_rfl)


open Collision (stable_succ dimension_succ)
open Clutch.Contract Tail
variable (B : Lift hr C) [Smooth B.source.prestable.projection]
local notation "h₁" => stable_succ hr
local notation "P₁" => actualWPPeripheral g (n + 1) h₁
local notation "D₁" => Deck (Subtype.val (actualWPReference g (n + 1) h₁))
variable {σ : BorderedWP.MarkedRepresentation (actualWPPeripheral g (n + 1) (stable_succ hr)) 0}
local notation "Γ₁" => linearGroup (markedImage σ)
local notation "π₀" => OrbitSurface.projection Γ₁

open WP.V5.Local.Joint WP.V5.BoundaryRelabelProposal WP.V5.Local.BorderedSource
open WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

open WP.V5.Local.BasedCarrier WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.V5.Local.WeilPetersson

theorem positive (e : UniformizedBy h₁ B.source σ)
    (i j : Fin (n + 1)) (hij : i ≠ j) (a b : D₁)
    (ha : pslConjugateOrInverse ((P₁).generator i) a)
    (hb : pslConjugateOrInverse ((P₁).generator j) b) :
    0 < physicalLength (σ.val.hom (b*a)) := by
  obtain ⟨τ,f⟩ := uniformizes hr C
  obtain ⟨H,hc,hH⟩ := Realizable.forget_lift hr B e f
  have hx := no_power hr B e f H hc.continuous hH i j hij a b ha hb
  have hn : σ.val.hom (b*a) ≠ 1 := by
    intro h
    have he := σ.property.faithful (h.trans (map_one σ.val.hom).symm)
    exact hx i 1 0 (by simpa using he)
  have hm : IsAxial (σ.val.hom (b*a)) := by
    by_contra hh
    have hp := (parabolic_iff_not_axial_of_deck (markedImage σ) _
      (show σ.val.hom (b*a) ∈ σ.val.hom.range from ⟨_,rfl⟩) hn).mpr hh
    obtain ⟨k,d,z,_,_,hd⟩ := (σ.property.cusps (b*a)).mp hp
    exact hx k d z hd
  let T := Realizable.lift σ (b*a)
  have ht : (QuotientGroup.mk (T : SL₂) : PSL2) = σ.val.hom (b*a) := by
    let Y := markedImage σ
    let l := classicalLift (Deck Y) Y.property.2
    exact (l.projects T).trans (Realizable.lift_eval σ _)
  rw [← ht] at hm
  have he : physicalLength (σ.val.hom (b*a)) = translationLength (T : SL₂) := by
    unfold physicalLength translationLength
    simp only [T,Realizable.lift_smul]
  rw [he]
  exact translationLength_pos _ ((isAxial_mk_iff _).mp hm)

end Deletion
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
