import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckBasedRigid
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanAnnulusPick
import Papers.WP.Proof.Geometry.Classical.ParabolicCoreTail
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRealizableCell

/-! Holomorphic half-plane maps preserving one nonzero distance are Möbius. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource


namespace Surface

open WP.V5.Local.BorderedWP
open Physical.Holonomy.Goldman.Periods
open scoped UpperHalfPlane Manifold MatrixGroups
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel
open Physical.Holonomy.Goldman.Periods.Filling
open WP.Geometry.Prestable Pieces
namespace Realizable

open Metric
open Forget Forget.Fibre Collision Clutch.Contract IsManifold
local notation "k₀" => Spec (CommRingCat.of ℂ)


open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis Developing
open WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.UniformCusps
open WP.V5.Spectral.CuspEuclideanArea
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
local notation "SL₂" => SL(2, ℝ)

variable {g n : ℕ} (h : 2 < 2 * g + n)
local notation "P₀" => actualWPPeripheral g n h
local notation "R₀" => actualWPReference g n h
local notation "γ" => Deck (Subtype.val (actualWPReference g n h))
local notation "Raw" => BorderedWP.MarkedRepresentation P₀ 0

local notation "B₁" => Metric.ball (0 : ℂ) 1
local notation "I₀" => UpperHalfPlane.I

open WP.Geometry.HyperbolicBoundary WP.Geometry.HyperbolicArea
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.V5.Stage1.ParabolicCoreTailClassical


theorem rigid_psl {H : ℍ → ℍ} (hh : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ H)
    {u v : ℍ} (hu : u ≠ v) (hd : dist (H u) (H v) = dist u v) :
    ∃ A : SL₂, ∀ z : ℍ, H z = A • z := by
  let A := u.toSL2R
  let B := (H u).toSL2R⁻¹
  let k := diskRead B ∘ H ∘ diskLift A
  have ha : A • I₀ = u := UpperHalfPlane.toSL2R_smul_I u
  have hb : B • H u = I₀ := inv_smul_eq_iff.mpr (UpperHalfPlane.toSL2R_smul_I _).symm
  have h : cayley I₀ = 0 := by simp [cayley]
  have hk : Physical.Disc.FixesCentre k := by
    refine ⟨?_,fun _ _ => diskRead_mem B _,?_⟩
    · intro z hz
      have hf := (diskRead_smooth B _).comp z ((hh _).comp z (diskLift_smooth A hz))
      exact (hf.contDiffAt.differentiableAt (by simp)).differentiableWithinAt
    rw [← h, show k = diskRead B ∘ H ∘ diskLift A from rfl]
    simp only [Function.comp_apply, diskRead, diskLift, disk_source, ha, hb]
  have hw : cayley (A⁻¹ • v) ≠ 0 := by
    intro he
    have hs : A⁻¹ • v = I₀ := cayleyHomeomorph.injective (Subtype.ext (he.trans h.symm))
    exact hu (ha.symm.trans (inv_smul_eq_iff.mp hs).symm)
  have hc (z : ℍ) : k (cayley (A⁻¹ • z)) = cayley (B • H z) := by
    simp only [k, Function.comp_apply, diskRead, diskLift, disk_source, smul_inv_smul]
  have hp (z : ℍ) : cayley (A⁻¹ • z) ∈ B₁ := diskRead_mem A⁻¹ z
  have he : ‖k (cayley (A⁻¹ • v))‖ = ‖cayley (A⁻¹ • v)‖ := by
    rw [hc]
    apply same_cayley_norm
    rw [← hb, (isometry_smul ℍ B).dist_eq,
      show B • H u = A⁻¹ • u by rw [hb, inv_smul_eq_iff.mpr ha.symm],
      (isometry_smul ℍ A⁻¹).dist_eq, hd]
  obtain ⟨c,hn,he'⟩ := rigid_segment hk (hp v) hw he
  obtain ⟨T,hT⟩ := Physical.Disc.matrix_rotation hn
  refine ⟨B⁻¹ * (T * A⁻¹),fun z => ?_⟩
  have hx : B • H z = T • A⁻¹ • z :=
    cayleyHomeomorph.injective (Subtype.ext ((hc z).symm.trans
      ((he' _ (hp z)).trans (hT _).symm)))
  rw [mul_smul,mul_smul,← hx,inv_smul_smul]

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
