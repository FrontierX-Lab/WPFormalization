import Papers.WP.Proof.Local.Representation.Chabauty
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.Analysis.Complex.UpperHalfPlane.Measure

/-! Actual PSL₂ orbit carriers, the representative-independent orbit-distance
formula, and a fully explicit Dirichlet-domain area formula on that same
quotient. No metric, area, or local statistic is supplied as an opaque field. -/

noncomputable section
open scoped UpperHalfPlane MatrixGroups
open Set Metric MeasureTheory Topology
namespace WP.V5.Local.Representation
open WP.V5.Local

abbrev Deck (Γ : SurfaceGroup) := Γ.val.group

/-- The actual quotient of the actual upper-half-plane action. -/
def OrbitSurface (Γ : SurfaceGroup) := MulAction.orbitRel.Quotient (Deck Γ) ℍ

instance (Γ : SurfaceGroup) : TopologicalSpace (OrbitSurface Γ) :=
  inferInstanceAs (TopologicalSpace (MulAction.orbitRel.Quotient (Deck Γ) ℍ))
instance (Γ : SurfaceGroup) : MeasurableSpace (OrbitSurface Γ) := borel (OrbitSurface Γ)
instance (Γ : SurfaceGroup) : BorelSpace (OrbitSurface Γ) := ⟨rfl⟩

def projection (Γ : SurfaceGroup) : ℍ → OrbitSurface Γ := Quotient.mk _

theorem projection_surjective (Γ : SurfaceGroup) : Function.Surjective (projection Γ) :=
  Quotient.mk_surjective

theorem projection_eq_iff (Γ : SurfaceGroup) (z w : ℍ) :
    projection Γ z = projection Γ w ↔ ∃ a : Deck Γ, a • z = w := by
  change Quotient.mk _ z = Quotient.mk _ w ↔ _
  rw [eq_comm, Quotient.eq, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]

@[simp] theorem projection_smul (Γ : SurfaceGroup) (a : Deck Γ) (z : ℍ) :
    projection Γ (a • z) = projection Γ z :=
  (projection_eq_iff Γ _ _).mpr ⟨a⁻¹, inv_smul_smul a z⟩

theorem isOpenQuotientMap_projection (Γ : SurfaceGroup) : IsOpenQuotientMap (projection Γ) :=
  MulAction.isOpenQuotientMap_quotientMk

@[fun_prop] theorem continuous_projection (Γ : SurfaceGroup) : Continuous (projection Γ) :=
  (isOpenQuotientMap_projection Γ).continuous

@[fun_prop] theorem measurable_projection (Γ : SurfaceGroup) : Measurable (projection Γ) :=
  (continuous_projection Γ).measurable

instance (Γ : SurfaceGroup) : SecondCountableTopology (OrbitSurface Γ) :=
  (isOpenQuotientMap_projection Γ).secondCountableTopology

/-- Distance to the genuine deck orbit in the original hyperbolic metric. -/
def orbitDistance (Γ : SurfaceGroup) (z w : ℍ) : ℝ :=
  Metric.infDist z (MulAction.orbit (Deck Γ) w)

@[simp] theorem orbitDistance_self (Γ : SurfaceGroup) (z : ℍ) :
    orbitDistance Γ z z = 0 := Metric.infDist_zero_of_mem (MulAction.mem_orbit_self z)

@[simp] theorem orbitDistance_smul_right (Γ : SurfaceGroup) (z w : ℍ) (a : Deck Γ) :
    orbitDistance Γ z (a • w) = orbitDistance Γ z w := by
  simp only [orbitDistance, MulAction.orbit_smul]

@[simp] theorem orbitDistance_smul_left (Γ : SurfaceGroup) (z w : ℍ) (a : Deck Γ) :
    orbitDistance Γ (a • z) w = orbitDistance Γ z w := by
  have h := Metric.infDist_image (isometry_smul ℍ (a : PSL2)) (x := z)
    (t := MulAction.orbit (Deck Γ) w)
  have ho : (fun b : ℍ => a • b) '' MulAction.orbit (Deck Γ) w =
      MulAction.orbit (Deck Γ) w := MulAction.smul_orbit a w
  change Metric.infDist (a • z) ((fun b : ℍ => a • b) ''
    MulAction.orbit (Deck Γ) w) = Metric.infDist z (MulAction.orbit (Deck Γ) w) at h
  rw [ho] at h
  exact h

/-- The distance formula descends to actual quotient points without choosing representatives. -/
def quotientDistance (Γ : SurfaceGroup) (x y : OrbitSurface Γ) : ℝ :=
  Quotient.liftOn₂ x y (orbitDistance Γ) (by
    intro z w z' w' hz hw
    obtain ⟨a, rfl⟩ := MulAction.mem_orbit_iff.mp hz
    obtain ⟨b, rfl⟩ := MulAction.mem_orbit_iff.mp hw
    rw [orbitDistance_smul_left, orbitDistance_smul_right])

@[simp] theorem quotientDistance_projection (Γ : SurfaceGroup) (z w : ℍ) :
    quotientDistance Γ (projection Γ z) (projection Γ w) = orbitDistance Γ z w := rfl

@[simp] theorem quotientDistance_self (Γ : SurfaceGroup) (x : OrbitSurface Γ) :
    quotientDistance Γ x x = 0 := by
  obtain ⟨z, rfl⟩ := projection_surjective Γ x
  exact orbitDistance_self Γ z

/-- Lexicographic tie-breaking on actual Poincaré coordinates. -/
def coordinateLE (z w : ℍ) : Prop := z.re < w.re ∨ z.re = w.re ∧ z.im ≤ w.im

/-- A canonical Dirichlet transversal candidate. It chooses minimum distance
from I in each orbit and breaks the finitely many possible ties by coordinates.
Its transversal property is a separate classical geometry obligation. -/
def dirichletDomain (Γ : SurfaceGroup) : Set ℍ :=
  {z | ∀ a : Deck Γ,
    dist UpperHalfPlane.I z < dist UpperHalfPlane.I (a • z) ∨
      dist UpperHalfPlane.I z = dist UpperHalfPlane.I (a • z) ∧ coordinateLE z (a • z)}

/-- Borel measurability for each fixed actual discrete group follows directly
from the countable deck inequalities and the coordinate tie-breaking rule. -/
theorem measurable_dirichletDomain (Γ : SurfaceGroup) : MeasurableSet (dirichletDomain Γ) := by
  have hc (a : Deck Γ) : Continuous (fun z : ℍ => a • z) :=
    (isometry_smul ℍ (a : PSL2)).continuous
  have hd0 : Continuous (fun z : ℍ => dist UpperHalfPlane.I z) :=
    continuous_const.dist continuous_id
  have hda (a : Deck Γ) : Continuous (fun z : ℍ => dist UpperHalfPlane.I (a • z)) :=
    continuous_const.dist (hc a)
  have hm (a : Deck Γ) : MeasurableSet {z : ℍ |
      dist UpperHalfPlane.I z < dist UpperHalfPlane.I (a • z) ∨
        dist UpperHalfPlane.I z = dist UpperHalfPlane.I (a • z) ∧ coordinateLE z (a • z)} := by
    unfold coordinateLE
    apply MeasurableSet.union
    · exact (isOpen_lt hd0 (hda a)).measurableSet
    · apply MeasurableSet.inter
      · exact (isClosed_eq hd0 (hda a)).measurableSet
      · apply MeasurableSet.union
        · exact (isOpen_lt UpperHalfPlane.continuous_re
            (UpperHalfPlane.continuous_re.comp (hc a))).measurableSet
        · exact (isClosed_eq UpperHalfPlane.continuous_re
            (UpperHalfPlane.continuous_re.comp (hc a))).measurableSet.inter
              (isClosed_le UpperHalfPlane.continuous_im
                (UpperHalfPlane.continuous_im.comp (hc a))).measurableSet
  simpa only [dirichletDomain, Set.ofPred_forall] using MeasurableSet.iInter hm

/-- The physical area formula, on exactly the same quotient as quotientDistance.
It is not defined using genus, cusps, Euler characteristic or a chosen number. -/
def area (Γ : SurfaceGroup) : Measure (OrbitSurface Γ) :=
  (volume.restrict (dirichletDomain Γ)).map (projection Γ)

theorem area_univ (Γ : SurfaceGroup) :
    area Γ Set.univ = volume (dirichletDomain Γ) := by
  simp only [area, Measure.map_apply (measurable_projection Γ) MeasurableSet.univ,
    Set.preimage_univ, Measure.restrict_apply_univ]

/-- The complete pointed quotient is rooted at the identity model frame. -/
def root (Γ : SurfaceGroup) : OrbitSurface Γ := projection Γ UpperHalfPlane.I

/-- Closed balls use the restricted ambient quotient-distance formula. -/
def ambientClosedBall (Γ : SurfaceGroup) (r : ℝ) : Set (OrbitSurface Γ) :=
  {p | quotientDistance Γ (root Γ) p ≤ r}

def ambientBallArea (Γ : SurfaceGroup) (r : ℝ) : Measure (ambientClosedBall Γ r) :=
  (area Γ).comap Subtype.val

def ambientBallRoot (Γ : SurfaceGroup) (r : ℝ) (hr : 0 ≤ r) : ambientClosedBall Γ r :=
  ⟨root Γ, by simpa [ambientClosedBall] using hr⟩

/-- Conditional area rooting uses this actual area's total mass. -/
def areaRootLaw (Γ : SurfaceGroup) : Measure (OrbitSurface Γ) :=
  (area Γ Set.univ)⁻¹ • area Γ

/-- An ordinary finite positive actual-area condition, with no genus or local-law field. -/
def IsCofinite (Γ : SurfaceGroup) : Prop :=
  area Γ Set.univ ≠ 0 ∧ area Γ Set.univ ≠ ⊤

abbrev CofiniteSurfaceGroup := {Γ : SurfaceGroup // IsCofinite Γ}

theorem areaRootLaw_isProbability (Γ : CofiniteSurfaceGroup) :
    IsProbabilityMeasure (areaRootLaw Γ.val) := by
  constructor
  change (area Γ.val Set.univ)⁻¹ * area Γ.val Set.univ = 1
  exact ENNReal.inv_mul_cancel Γ.property.1 Γ.property.2

end WP.V5.Local.Representation
