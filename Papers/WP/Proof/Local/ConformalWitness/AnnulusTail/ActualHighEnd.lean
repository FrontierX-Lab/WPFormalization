import Papers.WP.Proof.Local.ConformalWitness.AnnulusTail.CylinderDictionary
import Papers.WP.Proof.Local.ConformalWitness.CuspEscape.ActualRepresentative

noncomputable section
open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.AnnulusTail

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.External.ShortLoopStraighteningGeometry
open WP.External.ShortComplementaryRegionGeometry
open WP.V5.Local.ConformalWitness.ParabolicLoops WP.V5.Local.ConformalWitness.CuspEscape
open WP.V5.Stage1.CollarInjectivity

/-- The genuine ORIGINAL closed tail above the chosen SAME Y, in original
LoopCircle parameters and zero-based height. -/
def highEndMap (Gamma : Subgroup SL(2, ℝ)) (gamma : Gamma)
    (P : SL(2, ℝ)) (q : ℝ) (hq : q ≠ 0)
    (hform : inFrame P gamma = unipotent q ∨ inFrame P gamma = -unipotent q)
    (Y : ℝ) (hY : cuspCutHeight q (1 / 8) ≤ Y) :
    C(LoopCircle × Ici (0 : ℝ), OrbitSurface Gamma) where
  toFun p := actualClosedTail Gamma gamma P q hform (1 / 8)
    (signedCircle q hq p.1, ⟨Y + p.2.val, by exact hY.trans (le_add_of_nonneg_right p.2.property)⟩)
  continuous_toFun := (actualClosedTail Gamma gamma P q hform (1 / 8)).continuous.comp
    ((signedCircle q hq).continuous.comp continuous_fst |>.prodMk
      ((continuous_const.add (continuous_subtype_val.comp continuous_snd)).subtype_mk _))

theorem highEndMap_isClosedEmbedding (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ] (gamma : Gamma)
    (hgamma : gamma ∈ primitiveParabolics Gamma) (P : SL(2, ℝ)) (q : ℝ) (hq : q ≠ 0)
    (hform : inFrame P gamma = unipotent q ∨ inFrame P gamma = -unipotent q)
    (Y : ℝ) (hY : cuspCutHeight q (1 / 8) ≤ Y) :
    IsClosedEmbedding (highEndMap Gamma gamma P q hq hform Y hY) := by
  let c := cuspCutHeight q (1 / 8)
  let h : Ici (0 : ℝ) → Ici c :=
    fun r => ⟨Y + r.val, hY.trans (le_add_of_nonneg_right r.property)⟩
  have hh : IsClosedEmbedding h := by
    have hr : IsClosedEmbedding (fun r : Ici (0 : ℝ) => Y + r.val) :=
      (Homeomorph.addLeft Y).isClosedEmbedding.comp isClosed_Ici.isClosedEmbedding_subtypeVal
    exact IsClosedEmbedding.of_comp IsEmbedding.subtypeVal hr
  have hp : IsClosedEmbedding (fun p : LoopCircle × Ici (0 : ℝ) =>
      (signedCircle q hq p.1, h p.2)) := (signedCircle q hq).isClosedEmbedding.prodMap hh
  exact (actualClosedTail_isClosedEmbedding Gamma gamma hgamma P q hform hq (1 / 8)
    (by norm_num) (by norm_num)).comp hp

/-- Every original circle parameter is the ACTUAL horizontal loop at SAME Y. -/
theorem highEndMap_zero (Gamma : Subgroup SL(2, ℝ)) (gamma : Gamma)
    (P : SL(2, ℝ)) (q : ℝ) (hq : q ≠ 0)
    (hform : inFrame P gamma = unipotent q ∨ inFrame P gamma = -unipotent q)
    (hact : ∀ z : ℍ, (gamma : SL(2, ℝ)) • (P • z) = P • (unipotent q • z))
    (Y : ℝ) (hY : cuspCutHeight q (1 / 8) ≤ Y) (z : LoopCircle) :
    highEndMap Gamma gamma P q hq hform Y hY (z, ⟨0, by simp⟩) =
      (horizontalLoop Gamma gamma P q hact (Real.exp Y) (Real.exp_pos _)).circleMap z := by
  rw [horizontalLoop_tail_height_graph Gamma gamma P q hq hform hact (1 / 8) Y hY z]
  change actualClosedTail _ _ _ _ _ _ _ = actualClosedTail _ _ _ _ _ _ _
  congr 1
  exact Prod.ext rfl (Subtype.ext (add_zero Y))

/-- All normal end fields on the SAME old high tail are now OWN consequences
of its proved closed embedding plus the literal original zero-circle graph. -/
def highCuspEnd (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ] (gamma : Gamma)
    (hgamma : gamma ∈ primitiveParabolics Gamma) (P : SL(2, ℝ)) (q : ℝ) (hq : q ≠ 0)
    (hform : inFrame P gamma = unipotent q ∨ inFrame P gamma = -unipotent q)
    (hact : ∀ z : ℍ, (gamma : SL(2, ℝ)) • (P • z) = P • (unipotent q • z))
    (Y : ℝ) (hY : cuspCutHeight q (1 / 8) ≤ Y) :
    CuspEndBoundedBy (horizontalLoop Gamma gamma P q hact (Real.exp Y) (Real.exp_pos _)) := by
  let : ChartedSpace (ℝ × ℝ) (OrbitSurface Gamma) := orbitCharts Gamma
  exact cuspEnd_of_closedCylinder _ (highEndMap Gamma gamma P q hq hform Y hY)
    (highEndMap_isClosedEmbedding Gamma gamma hgamma P q hq hform Y hY)
    (highEndMap_zero Gamma gamma P q hq hform hact Y hY)

end WP.V5.Local.ConformalWitness.AnnulusTail
