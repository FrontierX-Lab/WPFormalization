import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDeleteSeparate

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

open WP.V5.Local.Joint WP.V5.BoundaryRelabelProposal WP.V5.Local.BorderedSource
open WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

include hH in
theorem kills_power (a : D₁) (ha : pslConjugateOrInverse ((P₁).generator 0) a)
    (k : ℤ) (z : ℍ) (hs : Continuous H) : H (σ.val.hom (a ^ k) • z) = H z := by
  have h (n : ℕ) (w : ℍ) : H (σ.val.hom (a ^ n) • w) = H w := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',map_mul,mul_smul,forgotten hr B e f H hs hH a ha,ih]
  cases k with
  | ofNat n => simpa using h n z
  | negSucc n =>
    have ht := h (n + 1) (σ.val.hom (a ^ (Int.negSucc n)) • z)
    rw [← mul_smul,← map_mul,zpow_negSucc,mul_inv_cancel,map_one,one_smul] at ht
    rw [zpow_negSucc]
    exact ht.symm

include hc hH in
theorem no_power (i j : Fin (n + 1)) (hij : i ≠ j) (a b : D₁)
    (ha : pslConjugateOrInverse ((P₁).generator i) a)
    (hb : pslConjugateOrInverse ((P₁).generator j) b)
    (t : Fin (n + 1)) (d : D₁) (k : ℤ) :
    b*a ≠ d * (P₁).generator t ^ k * d⁻¹ := by
  intro he
  let p := Equiv.swap t 0
  obtain ⟨r⟩ := nonempty_peripheralRelabelling (P₁) p
  have eq := @pslConjugateOrInverse_equivalence (actualWPReference g (n + 1) h₁).val
  have ht := detect hr B e f H hc hH (p i) (p j) (p.injective.ne hij) _ _
    (eq.trans (r.peripheral i) (pslConjugateOrInverse_map r.deck ha))
    (eq.trans (r.peripheral j) (pslConjugateOrInverse_map r.deck hb)) UpperHalfPlane.I
  have hu : pslConjugateOrInverse ((P₁).generator 0) (r.deck (d * (P₁).generator t * d⁻¹)) := by
    have hm := r.peripheral t
    rw [show p t = 0 from Equiv.swap_apply_left _ _] at hm
    exact eq.trans hm (pslConjugateOrInverse_map r.deck ⟨d,Or.inl rfl⟩)
  have hv : b*a = (d * (P₁).generator t * d⁻¹)^k :=
    he.trans (map_zpow (MulAut.conj d) _ _)
  rw [← map_mul,hv,map_zpow] at ht
  exact ht (kills_power hr B e f H hH _ hu _ _ hc)

end Deletion
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
