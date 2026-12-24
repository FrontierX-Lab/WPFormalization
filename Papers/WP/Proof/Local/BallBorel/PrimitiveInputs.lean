import Papers.WP.Proof.Local.BallBorel.BallExtension

/-! Actual primitive-window configurations and their genuine validity. The
ambient-versus-generated quotient-ball identification remains a distinct
geometric reconstruction obligation, not a property asserted here. -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory Topology
open scoped UpperHalfPlane MatrixGroups NNReal BigOperators Classical
namespace WP.V5.Local.BallBorel
open WP.V5.Local WP.V5.Local.Factorial WP.V5.Local.Representation
open WP.V5.Local.Statements WP.V5.MeasuredGeometry

def primitiveConfiguration (Gamma : SurfaceGroup) (R : ℝ)
    (hfin : (primitiveWindow Gamma.val.group R).Finite) : Configuration PSL2 :=
  ⟨hfin.toFinset⟩

theorem generated_primitive_le (Gamma : SurfaceGroup) (R : ℝ)
    (hfin : (primitiveWindow Gamma.val.group R).Finite) :
    generatedGroup (primitiveConfiguration Gamma R hfin) ≤ Gamma.val.group := by
  apply (Subgroup.closure_le Gamma.val.group).mpr
  intro g hg
  have hg' : g ∈ primitiveWindow Gamma.val.group R := by
    change g ∈ hfin.toFinset at hg
    exact hfin.mem_toFinset.mp hg
  exact hg'.1.1

theorem primitiveConfiguration_valid (Gamma : SurfaceGroup) (R : ℝ)
    (hfin : (primitiveWindow Gamma.val.group R).Finite) :
    ValidGenerated (primitiveConfiguration Gamma R hfin) := by
  have hle := generated_primitive_le Gamma R hfin
  constructor
  · exact DiscreteTopology.of_subset (s := (Gamma.val.group : Set PSL2))
      (t := (generatedGroup (primitiveConfiguration Gamma R hfin) : Set PSL2))
      Gamma.property.1 hle
  · intro g hg m hm hp
    have hgG : g ∈ Gamma.val.group := hle hg
    have hp' : (⟨g, hgG⟩ : Gamma.val.group) ^ m = 1 := by
      apply Subtype.ext
      simpa only [Subgroup.coe_pow, Subgroup.coe_one] using hp
    have he := Gamma.property.2 ⟨g, hgG⟩ m hm hp'
    simpa only [Subgroup.coe_one] using congrArg (fun b : Gamma.val.group => b.val) he

def primitiveGoodConfiguration (Gamma : SurfaceGroup) (R : ℝ)
    (hfin : (primitiveWindow Gamma.val.group R).Finite) : GoodConfiguration :=
  ⟨primitiveConfiguration Gamma R hfin, primitiveConfiguration_valid Gamma R hfin⟩

theorem extension_primitive_evaluation (C : QuotientClassicalGeometry) (r : ℝ≥0)
    (F : CompactGHP → ℝ) (Gamma : SurfaceGroup) (R : ℝ)
    (hfin : (primitiveWindow Gamma.val.group R).Finite) :
    extendBallObservable C r F (primitiveConfiguration Gamma R hfin) =
      F (quotientBall C (generatedSurface (primitiveGoodConfiguration Gamma R hfin)) r) :=
  extendBallObservable_good C r F (primitiveGoodConfiguration Gamma R hfin)

end WP.V5.Local.BallBorel
