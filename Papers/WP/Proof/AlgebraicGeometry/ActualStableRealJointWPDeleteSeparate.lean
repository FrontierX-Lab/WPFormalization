import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDeleteWaist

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
open WP.V5.BoundaryRelabelProposal
local notation "centre" d:max => newPoint (Δ) (Quotient.mk (parabolicCuspSetoid (Δ)) d)

include hc hH in
theorem survivor (i : Fin n) (b : D₁) (hb : pslConjugateOrInverse ((P₁).generator i.succ) b) :
    ∃ c : primitiveParabolics (Δ), centre c = markedCentre ρ i ∧
      ∀ z : ℍ, H (σ.val.hom b • z) = c.val.val • H z := by
  let a := (P₁).generator 0
  have ha : pslConjugateOrInverse ((P₁).generator 0) a := ⟨1,Or.inl (by simp [a])⟩
  obtain ⟨d,hd,he,hh⟩ := waist hr B e f H hc hH i a b ha hb
  refine ⟨⟨d,hd⟩,he,fun z => ?_⟩
  obtain ⟨t,ht⟩ := deck_action hr B e f H hc hH b
  have hz := hh z
  rw [map_mul,mul_smul,ht,forgotten hr B e f H hc hH a ha] at hz
  exact (ht z).trans hz

include hc hH in
theorem detect (i j : Fin (n + 1)) (hij : i ≠ j) (a b : D₁)
    (ha : pslConjugateOrInverse ((P₁).generator i) a)
    (hb : pslConjugateOrInverse ((P₁).generator j) b) (z : ℍ) :
    H (σ.val.hom (b*a) • z) ≠ H z := by
  rw [map_mul,mul_smul]
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact (hij rfl).elim
    | succ j =>
      obtain ⟨c,_,hc'⟩ := survivor hr B e f H hc hH j b hb
      rw [hc',forgotten hr B e f H hc hH a ha]
      exact fun hh => c.property.1 (IsCancelSMul.right_cancel c.val 1 (H z)
        (hh.trans (one_smul _ _).symm))
  | succ i =>
    obtain ⟨c,he,hc'⟩ := survivor hr B e f H hc hH i a ha
    cases j using Fin.cases with
    | zero =>
      rw [forgotten hr B e f H hc hH b hb,hc']
      exact fun hh => c.property.1 (IsCancelSMul.right_cancel c.val 1 (H z)
        (hh.trans (one_smul _ _).symm))
    | succ j =>
      obtain ⟨d,hd,hd'⟩ := survivor hr B e f H hc hH j b hb
      rw [hd',hc',← mul_smul]
      intro h
      have hh : d.val*c.val = 1 := IsCancelSMul.right_cancel _ 1 (H z)
        (h.trans (one_smul _ _).symm)
      have ht : centre c = centre d := congrArg (newPoint (Δ))
        ((parabolicCuspClass_eq_iff (Δ) c d).mpr
          ⟨1,Or.inr (by simpa using eq_inv_of_mul_eq_one_left hh)⟩)
      exact hij (congrArg Fin.succ (centre_injective ρ (he.symm.trans (ht.trans hd))))

end Deletion
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
