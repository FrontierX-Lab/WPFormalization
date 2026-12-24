import Papers.WP.Proof.Geometry.ActualFilledNormal.OldFactorBorel
import Papers.WP.Proof.Geometry.ActualFilledNormal.ClassOldArea
import Papers.WP.Proof.Local.BallBorel.QuotientCoordinates

/-! The area of the original modified surface has a Borel family of
upstairs representatives on one fixed upper half-plane. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Spectral.ActualFilledNormal
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BallBorel
open WP.V5.Stage1 WP.V5.Stage1.NativeQuotient
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Spectral.FilledWeightCocycle
open WP.Geometry.HyperbolicModel WP.V5.Geometry.ConformalNormal

local instance areaLiftDiscrete (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) :
    DiscreteTopology l.group := CoherentLift.lift_discrete (Deck Γ) l

local instance areaLiftFree (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) :
    IsCancelSMul l.group ℍ := by
  let := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
  exact CoherentLift.lift_free (Deck Γ) l

local instance liftedFilledMeasurable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) :
    MeasurableSpace (FilledPoint l.group) := borel _

local instance liftedFilledBorel (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) :
    BorelSpace (FilledPoint l.group) := ⟨rfl⟩

/-- Literal old area density on the actual native Dirichlet representative. -/
def groupUpstairsModifiedArea (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) : Measure ℍ :=
  ((volume : Measure ℍ).restrict (dirichletDomain Γ)).withDensity
    (groupOldDensity l.group ∘ OrbitSurface.projection l.group)

/-- The weighted area on the fixed upper half-plane is joint Borel across
any measurable family of actual effective surface groups. -/
theorem measurable_groupUpstairsModifiedArea {A : Type*} [MeasurableSpace A]
    (G : A → SurfaceGroup) (hG : Measurable G) (l : ∀ a, SL2Lift (Deck (G a))) :
    Measurable (fun a => groupUpstairsModifiedArea (G a) (l a)) := by
  let d (p : A × ℍ) : ℝ≥0∞ := groupOldDensity (l p.1).group
    (OrbitSurface.projection (l p.1).group p.2)
  have hD : Measurable d :=
    (measurable_groupModifiedOldFactor_family (G ∘ Prod.fst) (hG.comp measurable_fst)
      (fun p : A × ℍ => l p.1) Prod.snd measurable_snd).ennreal_ofReal
  apply Measure.measurable_of_measurable_coe
  intro s hs
  let E : Set (A × ℍ) := {p | p.2 ∈ s ∧ p.2 ∈ dirichletDomain (G p.1)}
  have hE : MeasurableSet E := (measurable_snd hs).inter
    (measurableSet_dirichletDomain_joint.preimage ((hG.comp measurable_fst).prodMk measurable_snd))
  have hInt := (hD.indicator hE).lintegral_prod_right' (ν := (volume : Measure ℍ))
  convert hInt using 1
  funext a
  unfold groupUpstairsModifiedArea
  rw [withDensity_apply _ hs, Measure.restrict_restrict hs]
  have hS : MeasurableSet (s ∩ dirichletDomain (G a)) :=
    hs.inter (measurable_dirichletDomain (G a))
  rw [← lintegral_indicator hS]
  rfl

/-- The literal Borel family of upstairs measures pushes forward to the
whole original filled area, including for infinite-area source surfaces. -/
theorem map_groupUpstairsModifiedArea (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) :
    (groupUpstairsModifiedArea Γ l).map (oldPoint l.group ∘ OrbitSurface.projection l.group) =
      areaMeasure (groupActualWeight l.group) := by
  have hOld : Measurable (oldPoint l.group) :=
    (oldPoint_isOpenEmbedding l.group).continuous.measurable
  have hP := OrbitSurface.measurable_projection l.group
  rw [← Measure.map_map hOld hP, group_area_eq_map_modifiedOld]
  congr 1
  ext s hs
  rw [Measure.map_apply hP hs, groupUpstairsModifiedArea, withDensity_apply _ (hP hs),
    groupModifiedOldMeasure, withDensity_apply _ hs,
    OrbitSurface.area_eq_map_restrict l.group (dirichletDomain_isFundamental Γ l),
    setLIntegral_map hs (measurable_groupOldDensity _) hP]
  rfl

end WP.V5.Spectral.ActualFilledNormal
