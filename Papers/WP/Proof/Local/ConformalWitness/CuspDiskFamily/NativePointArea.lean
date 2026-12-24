import Papers.WP.Proof.Local.ConformalWitness.CuspDiskFamily.InfiniteAreaNoncompact
import Papers.WP.Proof.Geometry.NativeQuotientGeometry.Complete

noncomputable section
open Set Topology MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local WP.V5.Local.Representation WP.V5.Stage1
open WP.Geometry.HyperbolicCusps
open WP.V5.Task2.CriticalMoving.Joint

local instance liftDiscrete (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) : DiscreteTopology l.group :=
  CoherentLift.lift_discrete (Deck Γ) l

local instance liftFree (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) : IsCancelSMul l.group ℍ := by
  let := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
  exact CoherentLift.lift_free (Deck Γ) l

/-- The original EFFECTIVE PSL quotient is literally the old-point summand.
The additional labels are the same true cusp classes of this supplied coherent
lift. No independently chosen surface/area is introduced. -/
def NativeFilledPoint (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) :=
  WP.V5.Local.Representation.OrbitSurface Γ ⊕ ParabolicCuspClass l.group

def filledLiftEquiv (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) :
    FilledPoint l.group ≃ NativeFilledPoint Γ l :=
  Equiv.sumCongr (liftEquiv Γ l) (Equiv.refl _)

/-- Transport through the actual representative-preserving quotient equivalence. -/
instance nativeFilledTopology (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) :
    TopologicalSpace (NativeFilledPoint Γ l) :=
  TopologicalSpace.induced (filledLiftEquiv Γ l).symm inferInstance

def filledLiftHomeomorph (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) :
    FilledPoint l.group ≃ₜ NativeFilledPoint Γ l where
  toEquiv := filledLiftEquiv Γ l
  continuous_toFun := by
    apply continuous_induced_rng.mpr
    convert (continuous_id : Continuous (fun p : FilledPoint l.group => p)) using 1
    funext p
    exact (filledLiftEquiv Γ l).symm_apply_apply p
  continuous_invFun := continuous_induced_dom

def nativeOldPoint (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
    (p : WP.V5.Local.Representation.OrbitSurface Γ) : NativeFilledPoint Γ l := Sum.inl p

theorem nativeOldPoint_isOpenEmbedding (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) :
    IsOpenEmbedding (nativeOldPoint Γ l) := by
  have he : nativeOldPoint Γ l = filledLiftHomeomorph Γ l ∘ oldPoint l.group ∘
      (liftHomeomorph Γ l).symm := by
    funext p
    change (Sum.inl p : NativeFilledPoint Γ l) = Sum.inl
      ((liftEquiv Γ l) ((liftEquiv Γ l).symm p))
    rw [Equiv.apply_symm_apply]
  rw [he]
  exact (filledLiftHomeomorph Γ l).isOpenEmbedding.comp
    ((oldPoint_isOpenEmbedding l.group).comp (liftHomeomorph Γ l).symm.isOpenEmbedding)

/-- WHOLE original point graph, on EVERY upper-half-plane representative. -/
@[simp] theorem filledLift_original_projection (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) (z : ℍ) :
    filledLiftHomeomorph Γ l
      (oldPoint l.group (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group z)) =
      nativeOldPoint Γ l (WP.V5.Local.Representation.projection Γ z) := rfl

@[simp] theorem filledLift_original_center (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
    (c : ParabolicCuspClass l.group) :
    filledLiftHomeomorph Γ l (newPoint l.group c) = (Sum.inr c : NativeFilledPoint Γ l) := rfl

/-- ALL actual area measures match, using the existing proved native metric/
Dirichlet producer internally. No hGamma or area-identification field is input. -/
theorem actual_lift_area_preserving (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) :
    MeasurePreserving (liftForward Γ l)
      (WP.Geometry.HyperbolicModel.OrbitSurface.area l.group)
      (WP.V5.Local.Representation.area Γ) :=
  liftForward_measurePreserving Γ l (NativeQuotient.quotientGeometrySpecification_of_lift Γ l)

theorem actual_lift_total_area (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) :
    WP.Geometry.HyperbolicModel.OrbitSurface.area l.group Set.univ =
      WP.V5.Local.Representation.area Γ Set.univ := by
  simpa only [preimage_univ] using
    (actual_lift_area_preserving Γ l).measure_preimage (s := Set.univ) MeasurableSet.univ

/-- ANY supplied coherent lift gives an actual noncompact filling of the
SAME native point carrier when its ORIGINAL hyperbolic area is infinite. -/
theorem not_compact_native_filled_of_infinite_area (Γ : SurfaceGroup)
    (l : SL2Lift (Deck Γ)) (harea : WP.V5.Local.Representation.area Γ Set.univ = ⊤) :
    ¬ CompactSpace (NativeFilledPoint Γ l) := by
  intro hcompact
  let : CompactSpace (NativeFilledPoint Γ l) := hcompact
  let : CompactSpace (FilledPoint l.group) := (filledLiftHomeomorph Γ l).symm.compactSpace
  exact not_compact_filled_of_infinite_old_area l.group
    ((actual_lift_total_area Γ l).trans harea) inferInstance

end WP.V5.Local.ConformalWitness.CuspDiskFamily
