import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneAffineKernelPresentations
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneAffinePushforward
import Papers.WP.Proof.AlgebraicGeometry.ActualValuationFreePencilCover
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBrodyCoverNormal
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfacePathMetric
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineClosedImmersionModuleSections

/-! Read the hyperbolic metric using a local lift of the original frame. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric Set IsManifold
open scoped Manifold ContDiff Topology UpperHalfPlane MatrixGroups
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Surface.Variation

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
open Physical.Holonomy.Goldman.Periods Physical.Holonomy.Goldman.Periods.Filling
open Physical.Holonomy.Goldman.Periods.Filling.Developing
open WP.Analysis.PlanarRegularity WP.Analysis.PlanarRegularity.Beltrami
open WP.V5.GenuineChildCut WP.V5.Local.BorderedWP WP.V5.Local.WPSource
open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.ConformalWitness.FilledComplex WP.V5.Local.ConformalWitness.CuspDiskFamily
open Collision (stable_succ dimension_succ)

local notation "K₀" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)
local notation "h₊" => stable_succ hr
local notation "𝔻₀" => ball (0 : ℂ) 1
local notation "P₁" => actualWPPeripheral g n hr
local notation "SL₂" => SL(2, ℝ)


open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open Deligne Deligne.Sections
open WP.Geometry.IntrinsicConormalMatching.Coherence
open Deligne.Retained Deligne.Retained.Valuation
open MarkDisk Brody

variable {B : Scheme.{0}} (F : StableMarkedCurveFamily B g (n + 1))
    (r : unit B ≅ markedCotangent F 0)
local notation "σ" => F.prestable.marks 0
local notation "ε" => actualMarkedOpenEvaluation
local notation "π₀" => F.prestable.projection

open WP.Geometry.ModuleHomSheaf.Pullback WP.Geometry.ModuleHomSheaf.UnitPullback

theorem one_coefficient {W : F.prestable.curve.Opens} (hW : IsAffineOpen W) :
    ∃ v : Γ(ideal (σ),W), MarkDisk.coefficient F r v = 1 := by
  let _ := stableMarked_section_isClosedImmersion F 0
  let _ := Clutch.NodalProjection.unit_qc B
  let _ := Clutch.NodalProjection.unit_qc F.prestable.curve
  let _ := Split.affine_push_qc (σ) (unit B)
  let _ : (ideal (σ)).IsQuasicoherent :=
    Split.kernel_qc (WP.Geometry.SectionConormal.evaluation (σ))
  let V := (σ) ⁻¹ᵁ W
  obtain ⟨v,hv⟩ := actualAffineClosedImmersion_moduleSection_surjective (σ) hW
    (ideal (σ)) (markedCotangent F 0) (𝟙 _) (r.hom.app V (1 : Γ(B,V)))
  refine ⟨v,?_⟩
  have he : send (σ) (𝟙 _) le_rfl v = r.hom.app V (1 : Γ(B,V)) := by
    unfold send
    refine Eq.trans ?_ hv
    rw [show (homOfLE (le_refl V)).op = 𝟙 _ from Subsingleton.elim _ _,
      PresheafOfModules.map_id]
    rfl
  unfold MarkDisk.coefficient
  rw [he]
  rw [← schemeHom_comp_apply,r.hom_inv_id]
  rfl

end Surface.Variation
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
