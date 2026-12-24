import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMonodromyRegular
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMonodromyGauge

/-! A single conjugation normalizes all words and the developing germ together. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter Metric MeasureTheory
open scoped Topology ContDiff UpperHalfPlane MatrixGroups ComplexConjugate
open scoped Matrix.Norms.Elementwise

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Physical.Holonomy.Goldman.Periods.Filling.Developing

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicBoundary WP.Geometry.HyperbolicModel
open WP.V5.Local.BasedCarrier WP.V5.Local.BorderedWP.TraceCoordinates
open WP.V5.Stage1.MarkedPantsFamilyProposal WP.V5.Task2.CriticalMoving
open WP.V5.Local.BorderedSource WP.V5.Spectral.ParabolicPairProof
open WP.Analysis.PlanarRegularity

local notation "SL₂" => SL(2, ℝ)
local notation "i₀" => UpperHalfPlane.I
local notation "𝔻₀" => Metric.ball (0 : ℂ) 1

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}


open Beltrami BorderedWP

variable (b : ℍ) (F : ℍ ≃ₜ ℍ) (L : E → ℍ ≃ₜ ℍ)
    {G : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem G.val n}
    {ℓ₀ : Fin n → ℝ}

def centredDisk (y : E) := diskMove b.toSL2R (diskCenter F (L y) b) F (L y)

def calibration (y : E) : SL₂ := diskSpin (centredDisk b F L y) * diskCenter F (L y) b

def calibrated (f : E → MarkedRepresentation P ℓ₀) :=
  conjugated f (fun y => (calibration b F L y)⁻¹)

local notation "T" => calibration b F L
local notation "H" => centredDisk b F L

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem calibrated_class (f : E → MarkedRepresentation P ℓ₀) (y : E) :
    toMarkedClass (calibrated b F L f y) = toMarkedClass (f y) :=
  toMarkedClass_markedFrickeConjugate _ _

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem calibration_origin (y : E) : T y • L y (F.symm b) = i₀ := by
  rw [calibration, mul_smul, diskCenter_apply]
  exact rotation_smul_I _

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem calibrated_action (f : E → MarkedRepresentation P ℓ₀) (y : E)
    (a : Deck G.val) (w : ℍ) :
    (calibrated b F L f y).val.hom a • w = T y • ((f y).val.hom a • ((T y)⁻¹ • w)) := by
  rw [calibrated, conjugated_hom, map_inv, inv_inv, mul_smul, mul_smul]
  rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem calibrated_orbit {r₀ : MarkedRepresentation P ℓ₀} (f : E → MarkedRepresentation P ℓ₀)
    {a : Deck G.val} {A₀ : SL₂} (hp : proj A₀ = r₀.val.hom a)
    (hF : ∀ (c : Deck G.val) z, F ((c : PSL2) • z) = r₀.val.hom c • F z)
    (y : E) (hL : ∀ (c : Deck G.val) z, L y ((c : PSL2) • z) = (f y).val.hom c • L y z)
    {ν : Coeff} {d : ℝ} (h : diskSolution (H y) ν d) :
    cayley ((calibrated b F L f y).val.hom a • i₀) =
      Beltrami.phase (H y) * H y (diskOrbit b.toSL2R A₀ b 1) := by
  have ht : (T y)⁻¹ • i₀ = L y (F.symm b) :=
    inv_smul_eq_iff.mpr (calibration_origin b F L y).symm
  rw [calibrated_action, ht, ← hL, calibration, mul_smul, disk_spin_apply h]
  have he := diskOrbit_lift b.toSL2R F b hF hp 1
  rw [show (1 : Fin 4).val = 1 from rfl, pow_one] at he
  rw [← he]
  rfl

end Physical.Holonomy.Goldman.Periods.Filling.Developing
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
