import Papers.WP.Proof.Geometry.MeasuredTopologyDefinitions

/-! Genuine metric realization of the ORIGINAL ball-generated topology.
No instance is registered globally and no new metric-law input is introduced. -/
noncomputable section
set_option autoImplicit false
open Set Metric
namespace WP.V5.MeasuredGeometry.CompactProper

@[instance_reducible] def distanceMetric {A : Type*} (d : A → A → ℝ)
    (hself : ∀ x, d x x = 0) (hsym : ∀ x y, d x y = d y x)
    (htri : ∀ x y z, d x z ≤ d x y+d y z)
    (hzero : ∀ x y, d x y=0 → x=y) : MetricSpace A :=
  { dist := d
    dist_self := hself
    dist_comm := hsym
    dist_triangle := htri
    eq_of_dist_eq_zero := hzero _ _ }

theorem distanceMetric_topology {A : Type*} (d : A → A → ℝ)
    (hself : ∀ x, d x x = 0) (hsym : ∀ x y, d x y = d y x)
    (htri : ∀ x y z, d x z ≤ d x y+d y z)
    (hzero : ∀ x y, d x y=0 → x=y) :
    distanceTopology d =
      (distanceMetric d hself hsym htri hzero).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := by
  let _ := distanceMetric d hself hsym htri hzero
  apply TopologicalSpace.ext_iff.mpr
  intro S
  constructor
  · intro hS
    induction hS with
    | basic U hU =>
      obtain ⟨x,ε,hε,rfl⟩ := hU
      have heq : {y | d x y < ε} = ball x ε := by
        ext y
        change d x y < ε ↔ d y x < ε
        rw [hsym]
      rw [heq]
      exact isOpen_ball
    | univ => exact isOpen_univ
    | inter _ _ _ _ hU hV => exact hU.inter hV
    | sUnion _ _ h => exact isOpen_sUnion h
  · intro hS
    let _ : TopologicalSpace A := distanceTopology d
    apply isOpen_iff_forall_mem_open.mpr
    intro x hx
    obtain ⟨ε,hε,hsub⟩ := Metric.isOpen_iff.mp hS x hx
    refine ⟨{y | d x y < ε},?_,?_,?_⟩
    · intro y hy
      apply hsub
      change d y x < ε
      rwa [hsym y x]
    · exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨x,ε,hε,rfl⟩
    · change d x x < ε
      rwa [hself]

@[instance_reducible] def compactClassMetric : MetricSpace CompactGHP :=
  let h := CompactGHPQuotient.metric_axioms
  let hs : ∀ x, compactGHPDistance x x=0 := fun x => (h.2.2.2 x x).mpr rfl
  let hz : ∀ x y, compactGHPDistance x y=0 → x=y := fun x y => (h.2.2.2 x y).mp
  @MetricSpace.replaceTopology CompactGHP inferInstance
    (distanceMetric compactGHPDistance hs h.2.1 h.2.2.1 hz)
    (distanceMetric_topology compactGHPDistance hs h.2.1 h.2.2.1 hz)

theorem compactClassMetric_topology :
    compactClassMetric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace CompactGHP) := rfl

theorem compactClassMetric_dist (x y : CompactGHP) :
    (letI := compactClassMetric; dist x y) = compactGHPDistance x y := rfl

end WP.V5.MeasuredGeometry.CompactProper
