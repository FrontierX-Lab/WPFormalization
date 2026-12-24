import Papers.WP.Proof.Spectral.Joint.LiftCompatibility
import Papers.WP.Proof.Local.Joint.PrimitiveAxes

/-! Compose the canonical source/PSL and SL/PSL identifications. Curve axes,
periods, primitive deck elements and projected traces are transported together.
Agreement of unrelated scalar length catalogs is not used. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Task2.CriticalMoving.Joint
open Set MeasureTheory Topology
open scoped UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.Representation
open WP.External.HyperbolicPacking

universe u
variable (S : QuotientSurface.{u}) (hc : S.domain = univ)
  (h : WP.V5.Local.Joint.DeckRegularity S)
  (l : SL2Lift (Deck (WP.V5.Local.Joint.sourceGroup S h)))

/-- A point isometry fixed on the SAME covering representatives. Its target is
the actual pre-existing source surface, not a new surface with the same area. -/
def slSourceIsometry [DiscreteTopology l.group] :
    SLQuotient (WP.V5.Local.Joint.sourceGroup S h) l ≃ᵢ S.Point := by
  refine ⟨(liftEquiv (WP.V5.Local.Joint.sourceGroup S h) l).trans
    (WP.V5.Local.Joint.quotientSourceEquiv S hc h), Isometry.of_dist_eq fun x y => ?_⟩
  change dist
      (WP.V5.Local.Joint.quotientToSource S hc h
        (liftForward (WP.V5.Local.Joint.sourceGroup S h) l x))
      (WP.V5.Local.Joint.quotientToSource S hc h
        (liftForward (WP.V5.Local.Joint.sourceGroup S h) l y)) = dist x y
  rw [WP.V5.Local.Joint.quotientToSource_distance S hc h]
  exact (lift_distance (WP.V5.Local.Joint.sourceGroup S h) l x y).symm

@[simp] theorem slSource_projection [DiscreteTopology l.group] (z : ℍ) :
    slSourceIsometry S hc h l
      (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group z) = S.project z := rfl

theorem slSource_area [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (hΓ : QuotientGeometrySpecification (WP.V5.Local.Joint.sourceGroup S h))
    (harea : WP.V5.Local.Joint.SourceAreaCompatibility S hc h hΓ) :
    MeasurePreserving (slSourceIsometry S hc h l)
      (WP.Geometry.HyperbolicModel.OrbitSurface.area l.group) S.area := by
  let e : OrbitSurface (WP.V5.Local.Joint.sourceGroup S h) ≃ᵐ S.Point :=
    { toEquiv := WP.V5.Local.Joint.quotientSourceEquiv S hc h
      measurable_toFun := by
        have hh := (slSourceIsometry S hc h l).continuous.measurable.comp
          (liftHomeomorph (WP.V5.Local.Joint.sourceGroup S h) l).symm.continuous.measurable
        convert hh using 1
        funext x
        change (WP.V5.Local.Joint.quotientSourceEquiv S hc h) x =
          (WP.V5.Local.Joint.quotientSourceEquiv S hc h)
            (liftEquiv _ l ((liftEquiv _ l).symm x))
        simp only [Equiv.apply_symm_apply]
      measurable_invFun := by
        have hh := (liftForward_measurable (WP.V5.Local.Joint.sourceGroup S h) l).comp
          (slSourceIsometry S hc h l).symm.continuous.measurable
        convert hh using 1
        funext x
        change (WP.V5.Local.Joint.quotientSourceEquiv S hc h).symm x =
          liftEquiv _ l ((liftEquiv _ l).symm
            ((WP.V5.Local.Joint.quotientSourceEquiv S hc h).symm x))
        simp only [Equiv.apply_symm_apply] }
  have he : MeasurePreserving e.symm S.area (area (WP.V5.Local.Joint.sourceGroup S h)) := by
    change MeasurePreserving (WP.V5.Local.Joint.quotientSourceEquiv S hc h).symm
      S.area (area (WP.V5.Local.Joint.sourceGroup S h))
    exact harea
  exact (MeasurePreserving.symm e.symm he).comp
    (liftForward_measurePreserving (WP.V5.Local.Joint.sourceGroup S h) l hΓ)

/-- Every projected trace is preserved pointwise and hence as a set. -/
theorem slSource_trace [DiscreteTopology l.group] (a : ℝ → ℍ) :
    slSourceIsometry S hc h l ''
      (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group '' range a) =
      S.project '' range a := by
  rw [Set.image_image]
  rfl

end WP.V5.Task2.CriticalMoving.Joint

namespace WP.V5.Task2.CriticalMoving.Joint
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.Representation

/-- The same physical axial data after a coherent lift. -/
structure SLAxis {Γ : SurfaceGroup} (l : SL2Lift (Deck Γ)) where
  deck : l.group
  axis : ℝ → ℍ
  isometry : Isometry axis
  period : ℝ
  period_pos : 0 < period
  translates : ∀ t, (deck : SL(2, ℝ)) • axis t = axis (t + period)
  primitive : ∀ b : l.group, ∀ m : ℕ, 2 ≤ m → b ^ m ≠ deck

def liftAxis (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
    (a : WP.V5.Local.Joint.PSLAxis Γ) : SLAxis l where
  deck := l.equivalence.symm a.deck
  axis := a.axis
  isometry := a.isometry
  period := a.period
  period_pos := a.period_pos
  translates t := by
    rw [← lift_action Γ l (l.equivalence.symm a.deck)]
    simpa only [MulEquiv.apply_symm_apply] using a.translates t
  primitive b m hm hb := by
    apply a.primitive (l.equivalence b) m hm
    simpa only [map_pow, MulEquiv.apply_symm_apply] using congrArg l.equivalence hb

@[simp] theorem liftAxis_period (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
    (a : WP.V5.Local.Joint.PSLAxis Γ) : (liftAxis Γ l a).period = a.period := rfl

/-- When the ordinary period/minimal-displacement normalization is supplied,
the same physical length is the actual SL translation length. -/
theorem liftAxis_translationLength (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
    (haxis : WP.V5.Local.Joint.AxisPeriodTranslationLength Γ)
    (a : WP.V5.Local.Joint.PSLAxis Γ) :
    (liftAxis Γ l a).period = WP.Geometry.HyperbolicModel.Axial.translationLength
      ((liftAxis Γ l a).deck : SL(2, ℝ)) := by
  rw [lift_translationLength Γ l]
  simpa only [liftAxis, MulEquiv.apply_symm_apply] using haxis a

end WP.V5.Task2.CriticalMoving.Joint
