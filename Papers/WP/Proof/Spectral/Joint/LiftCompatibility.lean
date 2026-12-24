import Papers.WP.Proof.Local.Representation.ConditionalMetric
import Papers.WP.Proof.Geometry.HyperbolicMeasure
import Papers.WP.Proof.Geometry.HyperbolicAxis

/-! A coherent SL lift acts on exactly the same upper-half-plane points as
its PSL image. The induced quotient comparison is canonical. No lift existence,
WP realization, spectral statistic or asymptotic conclusion is assumed. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Task2.CriticalMoving.Joint
open Set MeasureTheory Topology
open scoped UpperHalfPlane MatrixGroups Pointwise
open WP.V5.Local WP.V5.Local.Representation

variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))

abbrev SLQuotient := WP.Geometry.HyperbolicModel.OrbitSurface l.group

theorem lift_action (a : l.group) (z : ℍ) :
    (l.equivalence a : PSL2) • z = (a : SL(2, ℝ)) • z := by
  rw [← l.projects a]
  rfl

theorem lift_orbit (z : ℍ) :
    MulAction.orbit l.group z = MulAction.orbit (Deck Γ) z := by
  ext w
  simp only [MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨l.equivalence a, lift_action Γ l a z⟩
  · rintro ⟨a, rfl⟩
    refine ⟨l.equivalence.symm a, ?_⟩
    change ((l.equivalence.symm a : l.group) : SL(2, ℝ)) • z = (a : PSL2) • z
    simpa using (lift_action Γ l (l.equivalence.symm a) z).symm

/-- The quotient map is fixed by its action on representatives. -/
def liftForward : SLQuotient Γ l → OrbitSurface Γ :=
  WP.Geometry.HyperbolicModel.OrbitSurface.descend l.group (projection Γ) (by
    intro a z
    change projection Γ ((a : SL(2, ℝ)) • z) = projection Γ z
    rw [← lift_action Γ l a z]
    exact projection_smul Γ (l.equivalence a) z)

@[simp] theorem liftForward_projection (z : ℍ) :
    liftForward Γ l (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group z) =
      projection Γ z := rfl

theorem liftForward_bijective : Function.Bijective (liftForward Γ l) := by
  constructor
  · intro x y hxy
    obtain ⟨z, rfl⟩ := WP.Geometry.HyperbolicModel.OrbitSurface.projection_surjective l.group x
    obtain ⟨w, rfl⟩ := WP.Geometry.HyperbolicModel.OrbitSurface.projection_surjective l.group y
    obtain ⟨a, ha⟩ := (projection_eq_iff Γ z w).mp hxy
    change (a : PSL2) • z = w at ha
    apply (WP.Geometry.HyperbolicModel.OrbitSurface.projection_eq_iff l.group z w).mpr
    refine ⟨l.equivalence.symm a, ?_⟩
    change ((l.equivalence.symm a : l.group) : SL(2, ℝ)) • z = w
    rw [← lift_action Γ l (l.equivalence.symm a) z]
    simpa only [MulEquiv.apply_symm_apply] using ha
  · intro y
    obtain ⟨z, rfl⟩ := projection_surjective Γ y
    exact ⟨WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group z, rfl⟩

def liftEquiv : SLQuotient Γ l ≃ OrbitSurface Γ :=
  Equiv.ofBijective (liftForward Γ l) (liftForward_bijective Γ l)

theorem liftForward_continuous : Continuous (liftForward Γ l) :=
  (WP.Geometry.HyperbolicModel.OrbitSurface.continuous_iff l.group _).mpr
    (continuous_projection Γ)

theorem liftForward_measurable : Measurable (liftForward Γ l) :=
  (liftForward_continuous Γ l).measurable

theorem liftEquiv_symm_continuous : Continuous (liftEquiv Γ l).symm := by
  apply (isOpenQuotientMap_projection Γ).isQuotientMap.continuous_iff.mpr
  have hf : (liftEquiv Γ l).symm ∘ projection Γ =
      WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group := by
    funext z
    apply (liftEquiv Γ l).injective
    exact (liftEquiv Γ l).apply_symm_apply (projection Γ z)
  rw [hf]
  exact WP.Geometry.HyperbolicModel.OrbitSurface.continuous_projection l.group

def liftHomeomorph : SLQuotient Γ l ≃ₜ OrbitSurface Γ where
  toEquiv := liftEquiv Γ l
  continuous_toFun := liftForward_continuous Γ l
  continuous_invFun := liftEquiv_symm_continuous Γ l

theorem lift_distance [DiscreteTopology l.group] (x y : SLQuotient Γ l) :
    dist x y = quotientDistance Γ (liftEquiv Γ l x) (liftEquiv Γ l y) := by
  obtain ⟨z, rfl⟩ := WP.Geometry.HyperbolicModel.OrbitSurface.projection_surjective l.group x
  obtain ⟨w, rfl⟩ := WP.Geometry.HyperbolicModel.OrbitSurface.projection_surjective l.group y
  change Metric.infDist z (MulAction.orbit l.group w) =
    Metric.infDist z (MulAction.orbit (Deck Γ) w)
  rw [lift_orbit Γ l w]

/-- Install only the already specified native PSL metric; then the canonical
quotient map is an isometry. No unrelated metric is accepted. -/
def liftIsometryEquiv [DiscreteTopology l.group]
    (hΓ : QuotientGeometrySpecification Γ) :
    let := metricSpaceFromSpecification Γ hΓ
    SLQuotient Γ l ≃ᵢ OrbitSurface Γ := by
  let := metricSpaceFromSpecification Γ hΓ
  refine ⟨liftEquiv Γ l, Isometry.of_dist_eq fun x y => ?_⟩
  rw [installed_dist_eq Γ hΓ]
  exact (lift_distance Γ l x y).symm

theorem pslDomain_isFundamental [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (hΓ : QuotientGeometrySpecification Γ) :
    IsFundamentalDomain l.group (dirichletDomain Γ) (volume : Measure ℍ) := by
  rcases hΓ with ⟨_, _, _, _, hm, hinj, hsurj, _⟩
  have hiSL : Set.InjOn (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group)
      (dirichletDomain Γ) := by
    intro z hz w hw hzw
    exact hinj hz hw (congrArg (liftForward Γ l) hzw)
  refine ⟨hm.nullMeasurableSet, Filter.Eventually.of_forall ?_, ?_⟩
  · intro z
    have hz : projection Γ z ∈ projection Γ '' dirichletDomain Γ := by
      rw [hsurj]
      exact Set.mem_univ _
    obtain ⟨w, hw, hzw⟩ := hz
    obtain ⟨a, ha⟩ := (projection_eq_iff Γ z w).mp hzw.symm
    change (a : PSL2) • z = w at ha
    refine ⟨l.equivalence.symm a, ?_⟩
    change (((l.equivalence.symm a : l.group) : SL(2, ℝ)) • z) ∈ dirichletDomain Γ
    rw [← lift_action Γ l (l.equivalence.symm a) z]
    simpa only [MulEquiv.apply_symm_apply, ha] using hw
  · intro a b hab
    exact (WP.Geometry.HyperbolicModel.OrbitSurface.pairwise_disjoint_translates
      l.group hiSL hab).aedisjoint

/-- The two quotient area formulas agree because the fixed PSL domain is also
a fundamental domain for the same SL orbits. Numerical total area is insufficient. -/
theorem liftForward_measurePreserving [DiscreteTopology l.group]
    [IsCancelSMul l.group ℍ] (hΓ : QuotientGeometrySpecification Γ) :
    MeasurePreserving (liftForward Γ l)
      (WP.Geometry.HyperbolicModel.OrbitSurface.area l.group) (area Γ) := by
  refine ⟨liftForward_measurable Γ l, ?_⟩
  rw [WP.Geometry.HyperbolicModel.OrbitSurface.area_eq_map_restrict l.group
    (pslDomain_isFundamental Γ l hΓ)]
  rw [Measure.map_map (liftForward_measurable Γ l)
    (WP.Geometry.HyperbolicModel.OrbitSurface.measurable_projection l.group)]
  rfl

/-- Physical translation lengths are unaffected by choosing this coherent lift. -/
theorem lift_translationLength (a : l.group) :
    WP.Geometry.HyperbolicModel.Axial.translationLength (a : SL(2, ℝ)) =
      sInf (Set.range fun z : ℍ => dist z ((l.equivalence a : PSL2) • z)) := by
  simp only [WP.Geometry.HyperbolicModel.Axial.translationLength, lift_action Γ l]

end WP.V5.Task2.CriticalMoving.Joint
