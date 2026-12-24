import Papers.WP.Proof.Local.Joint.FrameBase

/-! The original WP probability and actual same-surface area/frame rooting.
These are fixed measure formulas, conditional only on clearly separated
classical measurable-family obligations. No limiting law is asserted. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open scoped UpperHalfPlane MatrixGroups
open Set MeasureTheory
namespace WP.V5.Local.Joint
open WP.V5.Local WP.V5.Local.Representation WP.External
open WP.External.HyperbolicPacking

theorem rootedFrameLaw_probability_of_measurable (Γ : CofiniteSurfaceGroup)
    (hm : Measurable (readModelFrame Γ.val)) : IsProbabilityMeasure (rootedFrameLaw Γ) := by
  constructor
  rw [rootedFrameLaw, Measure.smul_apply, smul_eq_mul,
    Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ]
  have hc : frameCoordinateMeasure Γ.val univ = area Γ.val univ := by
    rw [← frameMeasure_univ, frameMeasure,
      Measure.map_apply ((continuous_frameProjection Γ.val).comp continuous_modelFrame).measurable
        MeasurableSet.univ, Set.preimage_univ]
  rw [hc]
  exact ENNReal.inv_mul_cancel Γ.property.1 Γ.property.2

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  {A : AmbientRealization H} {hcomplete : CompleteAmbient A}

/-- UNCONSTRUCTED ordinary measurability specification of the fixed source
formulas. It does not contain probability, invariance, existence of a limit,
factorization, or any statistic from the paper as a field. -/
structure SourceRootingMeasurability (B : SourceBundle A hcomplete) : Prop where
  read : ∀ g n (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0)),
    Measurable (readModelFrame (B.group g n hs X))
  family : ∀ g n (hs : WP.Stable g n),
    Measurable (fun X : G.Moduli g n (fun _ => 0) =>
      rootedFrameLaw (B.cofiniteGroup g n hs X))

namespace SourceBundle
variable (B : SourceBundle A hcomplete)

/-- First sample the existing normalized WP measure on G.Moduli, then root
the SAME canonical quotient surface by its actual area and normalized angle. -/
def rootedGroupLaw (g n : ℕ) (hs : WP.Stable g n) : Measure SubgroupState :=
  (wpProbability G g n).bind (fun X => rootedFrameLaw (B.cofiniteGroup g n hs X))

theorem rootedGroupLaw_isProbability (hB : SourceRootingMeasurability B)
    (g n : ℕ) (hs : WP.Stable g n)
    (hpos : G.wpMeasure g n (fun _ => 0) univ ≠ 0) :
    IsProbabilityMeasure (B.rootedGroupLaw g n hs) := by
  let := wpProbability_isProbabilityMeasure G g n hs hpos
  constructor
  rw [rootedGroupLaw, Measure.bind_apply MeasurableSet.univ (hB.family g n hs).aemeasurable]
  have hp : ∀ X : G.Moduli g n (fun _ => 0),
      rootedFrameLaw (B.cofiniteGroup g n hs X) univ = 1 := by
    intro X
    let := rootedFrameLaw_probability_of_measurable (B.cofiniteGroup g n hs X) (hB.read g n hs X)
    exact measure_univ
  simp only [hp, lintegral_const, measure_univ, mul_one]

theorem groupLaw_isProbability (g n : ℕ) (hs : WP.Stable g n)
    (hpos : G.wpMeasure g n (fun _ => 0) univ ≠ 0) :
    IsProbabilityMeasure (B.groupLaw g n hs) := by
  let := wpProbability_isProbabilityMeasure G g n hs hpos
  constructor
  rw [groupLaw, Measure.map_apply (B.measurableGroup g n hs) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

end SourceBundle
end WP.V5.Local.Joint
