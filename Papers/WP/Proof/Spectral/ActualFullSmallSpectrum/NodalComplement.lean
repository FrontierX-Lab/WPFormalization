import Papers.WP.Proof.Spectral.ActualFullSmallSpectrum.CyclicRegionObstruction
import Papers.WP.Proof.Geometry.JointCarrierArea.AreaPartition

/-! The strict quarter bound detects a noncyclic component after retaining
any closed part of the nodal set. -/

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped UpperHalfPlane MatrixGroups ContDiff

namespace WP.V5.Spectral.Classical

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving WP.V5.Stage1.CyclicMetric
open WP.V5.Stage1.JointCarrierArea

attribute [local instance] Classical.propDecidable

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- A real smooth graph pair with strictly subquarter energy has a noncyclic
component in the complement of any closed set lying in its actual zero set. -/
theorem actual_smooth_graph_nodal_complement_has_noncyclic_component
    (u g : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable Γ u)
    (hg : MemLp g 2 (ActualPDE.surfaceArea Γ))
    (hGraph : ∀ z : ℍ, ActualPDE.positiveHyperbolicExpression Γ u z = g (OrbitSurface.projection Γ z))
    (huReal : ∀ p, (u p).im = 0)
    (hRay : (inner ℂ (hu.2.toLp u) (hg.toLp g)).re < (1 / 4 : ℝ) * ‖hu.2.toLp u‖ ^ 2)
    (Z : Set (ActualPDE.Surface Γ)) (hZ : IsClosed Z) (hZero : ∀ p ∈ Z, u p = 0) :
    ∃ x : ℍ, OrbitSurface.projection Γ x ∉ Z ∧
      ∀ a : SL(2, ℝ),
        componentGroup Γ (connectedComponentIn Zᶜ (OrbitSurface.projection Γ x)) x ≠ Subgroup.zpowers a := by
  let U := Zᶜ
  let D := openComponentRegion U
  have hU : IsOpen U := hZ.isOpen_compl
  let : LocallyPathConnectedSpace (ActualPDE.Surface Γ) :=
    (OrbitSurface.isOpenQuotientMap_projection Γ).isQuotientMap.locallyPathConnectedSpace
  let : SecondCountableTopology (ActualPDE.Surface Γ) :=
    (OrbitSurface.isOpenQuotientMap_projection Γ).secondCountableTopology
  let : LocallyConnectedSpace U := hU.locallyConnectedSpace
  let : SecondCountableTopology (ConnectedComponents U) :=
    (show IsOpenQuotientMap (ConnectedComponents.mk : U → ConnectedComponents U) from
      ⟨ConnectedComponents.surjective_coe, ConnectedComponents.continuous_coe,
        fun _ _ => isOpen_discrete _⟩).secondCountableTopology
  let : Countable (ConnectedComponents U) := countable_of_Lindelof_of_discrete
  have hEq (p : U) : D (ConnectedComponents.mk p) = connectedComponentIn U p.val := by
    rw [connectedComponentIn_eq_image p.property, show D = openComponentRegion U from rfl, openComponentRegion]
    congr 1
    ext q
    exact ConnectedComponents.coe_eq_coe'
  have hD (i : ConnectedComponents U) : IsOpen (D i) := by
    obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe i
    rw [hEq]
    exact hU.connectedComponentIn
  have hPath (i : ConnectedComponents U) : PathConnectedSpace (D i) := by
    let : LocallyPathConnectedSpace (D i) := (hD i).locallyPathConnectedSpace
    have hConn : IsConnected (D i) := by
      obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe i
      rw [hEq]
      exact isConnected_connectedComponentIn_iff.mpr p.property
    let : ConnectedSpace (D i) := isConnected_iff_connectedSpace.mp hConn
    exact PathConnectedSpace.of_locallyPathConnectedSpace
  have hDisjoint : Pairwise (Disjoint on D) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro p ⟨x, hx, hxp⟩ ⟨y, hy, hyp⟩
    have hxy : x = y := Subtype.ext (hxp.trans hyp.symm)
    exact hij (hx.symm.trans ((congrArg ConnectedComponents.mk hxy).trans hy))
  have hBoundary (i : ConnectedComponents U) (p : ActualPDE.Surface Γ)
      (hp : p ∈ closure (D i)) (hpNot : p ∉ D i) : u p = 0 := by
    apply hZero
    by_contra hpZ
    let q : U := ⟨p, hpZ⟩
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe i
    have hq : q ∈ closure (connectedComponent x) := by
      rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
      rw [hEq, connectedComponentIn_eq_image x.property] at hp
      exact hp
    have hClosed : IsClosed (connectedComponent x) := isClosed_connectedComponent
    have hq' : q ∈ connectedComponent x := hClosed.closure_eq ▸ hq
    exact hpNot ⟨q, ConnectedComponents.coe_eq_coe'.mpr hq', rfl⟩
  have hCover (p : ActualPDE.Surface Γ) (hp : p ∉ ⋃ i, D i) : u p = 0 := by
    apply hZero
    by_contra hpZ
    let q : U := ⟨p, hpZ⟩
    exact hp (mem_iUnion.mpr ⟨ConnectedComponents.mk q, q, rfl, rfl⟩)
  obtain ⟨i, x, hx, hNoncyclic⟩ :=
    actual_smooth_graph_strict_quarter_forces_noncyclic_region Γ u g hu hg hGraph huReal hRay
      D hD hPath hDisjoint hBoundary hCover
  obtain ⟨p, hp, hpEq⟩ := hx
  have hpU : OrbitSurface.projection Γ x ∈ U := hpEq ▸ p.property
  refine ⟨x, hpU, ?_⟩
  have hFiber : i = ConnectedComponents.mk p := hp.symm
  simpa only [hFiber, hEq, hpEq] using hNoncyclic

end WP.V5.Spectral.Classical
