import Papers.WP.Proof.Geometry.CarrierMonodromy.ThreeEdgeRouted
import Papers.WP.Proof.Geometry.ActualCompleteBorderedMatrixLift
import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.MovingEdgeReturningSpine

/-! The original waist generator is a literal member of a generating pair
for the genuine returning contact spine, based at its interior midpoint. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Topology
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.LeafNeighborhood

open WP.Geometry.HyperbolicModel CompleteFiniteType
open WP.Critical.ShortConfiguration WP.External.ShortRegularNeighborhoodGeometry
open WP.V5.Stage1.CarrierMonodromy

/-- The waist traversal uses two actual recorded edges and its exact
original matrix. Lifting half of the third edge changes only the basepoint. -/
theorem actual_returning_contact_carrier_generators_with_waist
    (E : Subgroup SL(2, ℝ)) [DiscreteTopology E] [IsCancelSMul E ℍ]
    (hFinite : OrbitSurface.area E univ ≠ ⊤)
    (N : EmbeddedNetwork.{0, 0} (OrbitSurface E)) (D : NeighborhoodData N)
    (u a : ℝ → ℍ) (hu : Continuous u) (ha : Continuous a)
    (L b ell : ℝ) (hEll : 0 < ell) (δ : E)
    (hPeriod : δ • u 0 = u L)
    (hO : u 0 = a 0) (hEnds : OrbitSurface.projection E (u 0) ≠
      OrbitSurface.projection E (u b))
    (hRecord : RecordedThreeEdges N ![0, b, 0] ![b, L, ell]
      ![OrbitSurface.projection E ∘ u, OrbitSurface.projection E ∘ u,
        OrbitSurface.projection E ∘ a])
    (hN : N.support = range (OrbitSurface.projection E ∘ u) ∪
      (OrbitSurface.projection E ∘ a) '' Icc 0 ell) :
    let S := (completeBorderedGeometry E hFinite).surface
    let l := completeBorderedGeometry_originalMatrixLift E hFinite
    ∀ hz : S.project (a (ell/2)) ∈ D.region,
      ∃ γ : E, Subgroup.closure ({(δ : SL(2, ℝ)), (γ : SL(2, ℝ))} : Set SL(2, ℝ)) =
        carrierSubgroup S rfl l D.region (a (ell/2)) hz := by
  intro S l hxD
  let z := u 0
  let x := a (ell/2)
  have hzN : S.project z ∈ N.support := by
    change OrbitSurface.projection E (u 0) ∈ N.support
    rw [hN]
    exact Or.inl (mem_range_self (f := OrbitSurface.projection E ∘ u) 0)
  have hzD : S.project z ∈ D.region := interior_subset (D.support_interior hzN)
  have hConn : IsPreconnected N.support := by
    rw [hN]
    have h₁ := isPreconnected_range ((OrbitSurface.continuous_projection E).comp hu)
    have h₂ : IsPreconnected (Set.image (OrbitSurface.projection E ∘ a) (Icc 0 ell)) :=
      isPreconnected_Icc.image (OrbitSurface.projection E ∘ a)
        ((OrbitSurface.continuous_projection E).comp ha).continuousOn
    have hz₁ : OrbitSurface.projection E (u 0) ∈ range (OrbitSurface.projection E ∘ u) :=
      mem_range_self (f := OrbitSurface.projection E ∘ u) 0
    have hz₂ : OrbitSurface.projection E (u 0) ∈ (OrbitSurface.projection E ∘ a) '' Icc 0 ell :=
      ⟨0,⟨le_rfl,hEll.le⟩,congrArg (OrbitSurface.projection E) hO.symm⟩
    exact IsPreconnected.union _ hz₁ hz₂ h₁ h₂
  let : PreconnectedSpace N.support := isPreconnected_iff_preconnectedSpace.mp hConn
  let A : Path z (u b) := {
    toFun := fun t => u ((t : ℝ)*b)
    continuous_toFun := hu.comp (continuous_subtype_val.mul_const b)
    source' := by simp [z]
    target' := by simp }
  let B : Path (u b) (δ • z) := {
    toFun := fun t => u (b + (t : ℝ)*(L-b))
    continuous_toFun := hu.comp (continuous_const.add (continuous_subtype_val.mul_const _))
    source' := by simp
    target' := by simp [z,hPeriod] }
  have hStart (j : Fin 3) : N.start (hRecord.index j) = (![0, b, 0] : Fin 3 → ℝ) j :=
    congrFun hRecord.start_eq j
  have hFinish (j : Fin 3) : N.finish (hRecord.index j) = (![b, L, ell] : Fin 3 → ℝ) j :=
    congrFun hRecord.finish_eq j
  have hCurve (j : Fin 3) : N.curve (hRecord.index j) =
      (![OrbitSurface.projection E ∘ u, OrbitSurface.projection E ∘ u,
        OrbitSurface.projection E ∘ a] : Fin 3 → ℝ → OrbitSurface E) j :=
    congrFun hRecord.curve_eq j
  have hA (t : unitInterval) : S.project (A t) =
      N.curve (hRecord.index 0)
        (N.start (hRecord.index 0) + (t : ℝ) *
          (N.finish (hRecord.index 0) - N.start (hRecord.index 0))) := by
    rw [hCurve,hStart,hFinish]
    change OrbitSurface.projection E (u ((t : ℝ)*b)) = _
    simp
  have hB (t : unitInterval) : S.project (B t) =
      N.curve (hRecord.index 1)
        (N.start (hRecord.index 1) + (t : ℝ) *
          (N.finish (hRecord.index 1) - N.start (hRecord.index 1))) := by
    rw [hCurve,hStart,hFinish]
    rfl
  obtain ⟨γ,hγ⟩ := carrierSubgroup_generators_of_two_edge_period S rfl l N D hRecord.index
    z (u b) hzN hzD δ A B hA hB hEnds
  let p : Path z x := {
    toFun := fun t => a ((t : ℝ)*(ell/2))
    continuous_toFun := ha.comp (continuous_subtype_val.mul_const _)
    source' := by simpa [z] using hO.symm
    target' := by simp [x] }
  have hp : JoinedIn (S.project ⁻¹' D.region) z x := by
    refine ⟨p,fun t => ?_⟩
    change S.project (p t) ∈ D.region
    apply interior_subset
    apply D.support_interior
    change OrbitSurface.projection E (a ((t : ℝ)*(ell/2))) ∈ N.support
    rw [hN]
    refine Or.inr ⟨(t : ℝ)*(ell/2),⟨mul_nonneg t.property.1 (half_pos hEll).le,?_⟩,rfl⟩
    exact (mul_le_of_le_one_left (half_pos hEll).le t.property.2).trans (half_lt_self hEll).le
  refine ⟨γ,hγ.trans ?_⟩
  unfold carrierSubgroup
  rw [carrierDeckGroup_eq_of_joined_basepoints S rfl l D.region hzD hxD hp]

end WP.V5.Stage1.LeafNeighborhood
