import Papers.WP.Proof.Geometry.ActualCuspContactNetwork
import Papers.WP.Proof.Geometry.ActualReturningContactGenerators

/-! The original cusp period occurs in a genuine generating pair of the
based carrier of the two cusp chords and their exterior connector. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Topology
open scoped UpperHalfPlane MatrixGroups IsMulCommutative

namespace WP.V5.Stage1.LeafNeighborhood

open WP.Geometry.HyperbolicModel CompleteFiniteType
open WP.Critical.ShortConfiguration WP.External.ShortRegularNeighborhoodGeometry
open WP.V5.Stage1.CarrierMonodromy

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

private def segmentPath (a : ℝ → ℍ) (ha : Continuous a) (L : ℝ) : Path (a 0) (a L) where
  toFun t := a ((t : ℝ) * L)
  continuous_toFun := ha.comp (continuous_subtype_val.mul_const L)
  source' := by simp
  target' := by simp

/-- Original period and connector lifts identify the actual noncyclic
finite-cut carrier, and preserve its basepoint on the cusp spine. -/
theorem actual_cusp_contact_spine_carrier
    (hf : OrbitSurface.area Γ univ ≠ ⊤) (P η : Γ) (hNon : ¬Commute P η)
    (N : EmbeddedNetwork.{0, 0} (OrbitSurface Γ)) (D : NeighborhoodData N)
    (a : Fin 3 → ℝ → ℍ) (L : Fin 3 → ℝ) (hIso : ∀ i, Isometry (a i)) (hL : ∀ i, 0 < L i)
    (h01 : a 0 (L 0) = a 1 0) (h10 : a 1 (L 1) = P • a 0 0)
    (h02 : a 0 (L 0) = η • a 2 0) (h20 : a 2 (L 2) = a 0 0)
    (hNe : OrbitSurface.projection Γ (a 0 0) ≠ OrbitSurface.projection Γ (a 1 0))
    (hSupport : N.support = ⋃ i, (OrbitSurface.projection Γ ∘ a i) '' Icc 0 (L i))
    (hRecord : RecordedThreeEdges N (fun _ => 0) L (fun i => OrbitSurface.projection Γ ∘ a i)) :
    let B := completeBorderedGeometry Γ hf
    let l := completeBorderedGeometry_originalMatrixLift Γ hf
    let z := a 0 0
    IsPreconnected N.support ∧ ∃ (hzN : B.surface.project z ∈ N.support)
      (hzD : B.surface.project z ∈ D.region) (γ : Γ),
      let H := carrierSubgroup B.surface rfl l D.region z hzD
      ¬IsCyclic H ∧ Subgroup.closure ({(P : SL(2, ℝ)), (γ : SL(2, ℝ))} : Set SL(2, ℝ)) = H := by
  intro B l z
  let p := OrbitSurface.projection Γ
  have hEdge (i : Fin 3) {t : ℝ} (ht : t ∈ Icc 0 (L i)) : p (a i t) ∈ N.support := by
    rw [hSupport]
    exact mem_iUnion.mpr ⟨i,t,ht,rfl⟩
  have hzN : p z ∈ N.support := hEdge 0 ⟨le_rfl,(hL 0).le⟩
  have hzD : p z ∈ D.region := interior_subset (D.support_interior hzN)
  have hConn : IsPreconnected N.support := by
    rw [hSupport]
    apply isPreconnected_iUnion
    · refine ⟨p z,mem_iInter.mpr (fun i => ?_)⟩
      fin_cases i
      · exact ⟨0,⟨le_rfl,(hL 0).le⟩,rfl⟩
      · exact ⟨L 1,⟨(hL 1).le,le_rfl⟩,
          (congrArg p h10).trans (OrbitSurface.projection_smul Γ P z)⟩
      · exact ⟨L 2,⟨(hL 2).le,le_rfl⟩,congrArg p h20⟩
    · intro i
      exact isPreconnected_Icc.image _ ((OrbitSurface.continuous_projection Γ).comp
        (hIso i).continuous).continuousOn
  let : PreconnectedSpace N.support := isPreconnected_iff_preconnectedSpace.mp hConn
  let A := (segmentPath (a 0) (hIso 0).continuous (L 0)).cast rfl h01.symm
  let C := (segmentPath (a 1) (hIso 1).continuous (L 1)).cast rfl h10.symm
  have hRead (i : Fin 3) (t : unitInterval) :
      N.curve (hRecord.index i)
        (N.start (hRecord.index i) + (t : ℝ) *
          (N.finish (hRecord.index i) - N.start (hRecord.index i))) =
        p (a i ((t : ℝ) * L i)) := by
    have hs : N.start (hRecord.index i) = 0 := congrFun hRecord.start_eq i
    have hf' : N.finish (hRecord.index i) = L i := congrFun hRecord.finish_eq i
    have hc : N.curve (hRecord.index i) = p ∘ a i := congrFun hRecord.curve_eq i
    rw [hs,hf',hc]
    simp
  obtain ⟨γ,hGen⟩ := carrierSubgroup_generators_of_two_edge_period B.surface rfl l N D
    hRecord.index z (a 1 0) hzN hzD P A C (fun t => (hRead 0 t).symm)
    (fun t => (hRead 1 t).symm) hNe
  let H := carrierSubgroup B.surface rfl l D.region z hzD
  change Subgroup.closure ({(P : SL(2, ℝ)), (γ : SL(2, ℝ))} : Set SL(2, ℝ)) = H at hGen
  have hP : (P : SL(2, ℝ)) ∈ H := by
    rw [← hGen]
    exact Subgroup.subset_closure (Or.inl rfl)
  have hAt (i : Fin 3) (t : unitInterval) : (t : ℝ) * L i ∈ Icc 0 (L i) :=
    ⟨mul_nonneg t.property.1 (hL i).le,mul_le_of_le_one_left (hL i).le t.property.2⟩
  have hA : JoinedIn (p ⁻¹' D.region) z (a 0 (L 0)) :=
    ⟨segmentPath (a 0) (hIso 0).continuous (L 0),fun t => by
      change p (a 0 ((t : ℝ) * L 0)) ∈ D.region
      exact interior_subset (D.support_interior (hEdge 0 (hAt 0 t)))⟩
  let E : Path (a 0 (L 0)) (η • z) := {
    toFun t := η • a 2 ((t : ℝ) * L 2)
    continuous_toFun := ((hIso 2).continuous.comp (continuous_subtype_val.mul_const _)).const_smul η
    source' := by simpa using h02.symm
    target' := by simp [z,h20] }
  have hE : JoinedIn (p ⁻¹' D.region) (a 0 (L 0)) (η • z) := by
    refine ⟨E,fun t => ?_⟩
    change OrbitSurface.projection Γ (η • a 2 ((t : ℝ) * L 2)) ∈ D.region
    rw [OrbitSurface.projection_smul Γ η]
    exact interior_subset (D.support_interior (hEdge 2 (hAt 2 t)))
  have hη : (η : SL(2, ℝ)) ∈ H :=
    ⟨η,mem_carrierDeckGroup_of_joinedIn B.surface rfl l D.region z hzD η (hA.trans hE),rfl⟩
  refine ⟨hConn,hzN,hzD,γ,?_,hGen⟩
  intro hC
  let : IsCyclic H := hC
  apply hNon
  apply Subtype.ext
  exact congrArg (fun d : H => (d : SL(2, ℝ))) (mul_comm ⟨P,hP⟩ ⟨η,hη⟩)

end WP.V5.Stage1.LeafNeighborhood
