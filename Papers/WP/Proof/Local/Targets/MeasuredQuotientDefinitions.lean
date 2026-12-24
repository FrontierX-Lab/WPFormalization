import Papers.WP.Proof.Local.Joint.RootedWPLaw
import Papers.WP.Proof.Geometry.V5MeasuredTopologies
import Papers.WP.Proof.Local.V5FiniteFactorial

/-! Actual complete PSL quotient and restricted-ambient ball classes. The
ordinary metric/properness/local-area obligations are explicit and uninhabited;
they do not contain a limit, selected observable, invariant law, or finite-area
condition. The same definitions therefore include infinite-area limit groups. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open scoped UpperHalfPlane MatrixGroups NNReal
open Set MeasureTheory Topology
namespace WP.V5.Local.Statements
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.MeasuredGeometry

/-- Ordinary classical geometry of the already fixed quotient formulas.
No inhabitant is supplied. No cofinite condition is imposed. -/
structure QuotientClassicalGeometry : Prop where
  geometry : ∀ Γ : SurfaceGroup, QuotientGeometrySpecification Γ
  proper : ∀ Γ : SurfaceGroup,
    let := metricSpaceFromSpecification Γ (geometry Γ)
    ProperSpace (OrbitSurface Γ)
  locallyFinite : ∀ Γ : SurfaceGroup,
    let := metricSpaceFromSpecification Γ (geometry Γ)
    IsLocallyFiniteMeasure (area Γ)

theorem quotient_native_borel (Γ : SurfaceGroup) (hΓ : QuotientGeometrySpecification Γ) :
    let := metricSpaceFromSpecification Γ hΓ
    BorelSpace (OrbitSurface Γ) := by
  rcases hΓ with ⟨hs, ht, hi, ho, hm, hj, hc, ha⟩
  exact ⟨rfl⟩

theorem quotient_native_topology (Γ : SurfaceGroup) (hΓ : QuotientGeometrySpecification Γ) :
    (metricSpaceFromSpecification Γ hΓ).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (OrbitSurface Γ)) := by
  rcases hΓ with ⟨hs, ht, hi, ho, hm, hj, hc, ha⟩
  rfl

/-- The actual same quotient metric and physical area, rooted at p. -/
def quotientPointedAt (C : QuotientClassicalGeometry) (Γ : SurfaceGroup)
    (p : OrbitSurface Γ) : ProperPointedMeasured := by
  let := metricSpaceFromSpecification Γ (C.geometry Γ)
  exact
    { Carrier := OrbitSurface Γ
      metric := metricSpaceFromSpecification Γ (C.geometry Γ)
      measurable := inferInstance
      borel := by
        change @BorelSpace (OrbitSurface Γ)
          (metricSpaceFromSpecification Γ (C.geometry Γ)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace _
        rw [quotient_native_topology]
        infer_instance
      root := p
      measure := area Γ
      proper := C.proper Γ
      locallyFinite := by
        change @IsLocallyFiniteMeasure (OrbitSurface Γ) _
          (metricSpaceFromSpecification Γ (C.geometry Γ)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace (area Γ)
        rw [quotient_native_topology]
        exact C.locallyFinite Γ }

def quotientPointed (C : QuotientClassicalGeometry) (Γ : SurfaceGroup) : ProperPointedMeasured :=
  quotientPointedAt C Γ (root Γ)

def quotientClass (C : QuotientClassicalGeometry) (Γ : SurfaceGroup) : ProperGHP :=
  toProperGHP (quotientPointed C Γ)

/-- The actual compact measured ball, with ambient metric and unnormalized
restricted area; it retains the entire ball, including measure-null geometry. -/
def quotientBallAt (C : QuotientClassicalGeometry) (Γ : SurfaceGroup)
    (p : OrbitSurface Γ) (r : ℝ≥0) : CompactGHP :=
  compactBallGHP (quotientPointedAt C Γ p) r

def quotientBall (C : QuotientClassicalGeometry) (Γ : SurfaceGroup) (r : ℝ≥0) : CompactGHP :=
  quotientBallAt C Γ (root Γ) r

/-- Actual closed ball of a proper measured-isometry class, formed from a
representative. The exact representative-independence theorem is separate.
Quot.out chooses a genuine input representative; it is not an observable field. -/
def measuredBall (x : ProperGHP) (r : ℝ≥0) : CompactGHP :=
  compactBallGHP (Quot.out x) r

/-- Unframed complete pointed hyperbolic surfaces inside the actual proper
measured-isometry-class space. There is no finite-area restriction. -/
def HyperbolicClass (C : QuotientClassicalGeometry) :=
  {x : ProperGHP // ∃ Γ : SurfaceGroup, quotientClass C Γ = x}

instance (C : QuotientClassicalGeometry) : MeasurableSpace (HyperbolicClass C) :=
  inferInstanceAs (MeasurableSpace {x : ProperGHP // ∃ Γ : SurfaceGroup, quotientClass C Γ = x})

def hyperbolicQuotientClass (C : QuotientClassicalGeometry) (Γ : SurfaceGroup) :
    HyperbolicClass C := ⟨quotientClass C Γ, Γ, rfl⟩

def hyperbolicBall (C : QuotientClassicalGeometry) (x : HyperbolicClass C) (r : ℝ≥0) :
    CompactGHP := measuredBall x.val r

def ballLaw (C : QuotientClassicalGeometry) (L : Measure (HyperbolicClass C))
    (r : ℝ≥0) : Measure CompactGHP := L.map (fun x => hyperbolicBall C x r)

end WP.V5.Local.Statements
