import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDeleteSigned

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

variable (e : UniformizedBy (stable_succ hr) B.source σ) (f : UniformizedBy hr C ρ)
    (H : ℍ → ℍ) (hc : Continuous H)
    (hH : ∀ z, (f.choose.symm (oldPoint (linearGroup (markedImage ρ))
      (OrbitSurface.projection _ (H z)))).point =
      (e.choose.symm (oldPoint (linearGroup (markedImage σ))
        (OrbitSurface.projection _ z))).point ≫ B.contract)

open WP.V5.Local.Joint WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis

include hc hH in
theorem waist (i : Fin n) (a b : D₁)
    (ha : pslConjugateOrInverse ((P₁).generator 0) a)
    (hb : pslConjugateOrInverse ((P₁).generator i.succ) b) :
    ∃ d : Δ, ∃ hd : d ∈ primitiveParabolics (Δ),
      newPoint (Δ) (Quotient.mk (parabolicCuspSetoid (Δ)) ⟨d,hd⟩) = markedCentre ρ i ∧
      ∀ z : ℍ, H (σ.val.hom (b * a) • z) = (d : SL₂) • H z := by
  obtain ⟨d,hd,hm⟩ := retained hr B e f H hc hH i b hb
  have hv := (word ρ i).property
  have he : d ∈ primitiveParabolics (Δ) := by
    have ht : Matrix.trace (d : SL₂).val = Matrix.trace ((word ρ i).val : SL₂).val := by
      obtain ⟨c,h|h⟩ := hd
      · rw [h]
        exact Axial.trace_conjugate _ _
      rw [h]
      exact (Axial.trace_conjugate ((word ρ i).val⁻¹ : Δ) (c : SL₂)).trans
        (Axial.Uniqueness.trace_inv _)
    refine ⟨?_,(congrArg abs ht).trans hv.2.1,?_⟩
    · obtain ⟨c,h|h⟩ := hd
      · simp [h,mul_inv_eq_one, hv.1]
      simp [h,mul_inv_eq_one,hv.1]
    obtain ⟨c,h|h⟩ := hd
    · rw [h]
      exact primitive_conjugate c _ hv.2.2
    rw [h]
    exact primitive_conjugate c _ (primitive_inverse _ hv.2.2)
  refine ⟨d,he,?_,fun z => ?_⟩
  · rw [← word_centre]
    exact congrArg (newPoint (Δ))
      ((parabolicCuspClass_eq_iff (Δ) (word ρ i) ⟨d,he⟩).mpr hd).symm
  rw [map_mul,mul_smul,hm,forgotten hr B e f H hc hH a ha]

end Deletion
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
