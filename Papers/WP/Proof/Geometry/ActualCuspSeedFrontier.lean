import Papers.WP.Proof.Geometry.ActualCuspSpineCarrier
import Papers.WP.Proof.Geometry.ActualRefinedRootCarrierEquality
import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.MovingEdgeActualRootEuler
import Papers.WP.Proof.Topology.ActualTorusCuspGenerators
import Papers.WP.Proof.Geometry.CoherentPrimitiveTransport.Simple
import Papers.WP.Proof.Geometry.ActualContactEdgeDeformation
import Papers.WP.Proof.Local.DisjointCarriers.PrescribedEmptyCutMarking

/-! The original contact spine supplies a short simple cuff on every
positive-rank complete finite-area surface with a unit cusp. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Topology
open scoped UpperHalfPlane MatrixGroups ENNReal NNReal

namespace WP.Geometry.HyperbolicModel.FiniteCut

open CompleteFiniteType ConvexDomain PrimitiveAxisBridge Axial.AxisClassification
open WP.Geometry.HyperbolicCusps WP.Critical.ShortConfiguration
open WP.External.ShortRegularNeighborhoodGeometry
open WP.V5.Stage1.LeafNeighborhood WP.V5.Stage1.CoherentLift WP.V5.Stage1.CarrierMonodromy
open WP.V5.Stage1.SourceLoops WP.V5.Stage1.StrongTrace WP.V5.Local.Statements
open WP.V5.Stage1.PrimitiveTransport

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

set_option maxHeartbeats 1800000 in
-- The paired core comparison retains the original chosen lift and physical area.
/-- On the original unit-cusp surface, a true first-contact frontier gives
the bounded simple starting cuff for the quantitative pants construction. -/
theorem exists_actual_unit_cusp_simple_pants_seed
    (hf : OrbitSurface.area Γ univ ≠ ⊤) (P : Γ) (hP : P ∈ primitiveParabolics Γ)
    (hUnit : (P : SL(2, ℝ)) = unipotent 1 ∨ (P : SL(2, ℝ)) = -unipotent 1)
    (hRank : 0 < pantsDimension (completeBorderedGeometry Γ hf).genus
      (completeBorderedGeometry Γ hf).cusps) :
    ∃ c : Classes.Primitive Γ, Classes.length Γ c ≤ 2 * ((OrbitSurface.area Γ univ).toReal + 1) ∧
      InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis)
        (Ico 0 (Classes.length Γ c)) := by
  classical
  obtain ⟨η,a,L,N,D,hNon,hIso,hL,h01,h10,h02,h20,hNe,hSupport,hColl,⟨G⟩,hLen⟩ :=
    exists_actual_cusp_contact_network Γ P hP hUnit hf
  obtain ⟨hConn,hzN,hzD,γ,hNC,hGen⟩ := actual_cusp_contact_spine_carrier
    Γ hf P η hNon N D a L hIso hL h01 h10 h02 h20 hNe hSupport G
  let B := completeBorderedGeometry Γ hf
  let l := completeBorderedGeometry_originalMatrixLift Γ hf
  let z := a 0 0
  let H := carrierSubgroup B.surface rfl l D.region z hzD
  change Subgroup.closure ({(P : SL(2, ℝ)), (γ : SL(2, ℝ))} : Set SL(2, ℝ)) = H at hGen
  let CY := WP.Topology.FiniteCyclicInterval.classics
  let K := essentialGeodesics B N D CY rfl (sourceLoopStraightening B rfl l)
  have hNE : K.Nonempty := by
    by_contra hEmpty
    have hOld : ∀ b ∈ K, primitiveEquiv B.surface rfl B.curves l b ∈
        (∅ : Finset (Classes.Primitive Γ)) := by
      intro b hb
      exact (hEmpty ⟨b,hb⟩).elim
    have hz : z ∈ cutOpen Γ ∅ := by simp [cutOpen,upstairsCut,cutTrace]
    have hs : ∀ c ∈ (∅ : Finset (Classes.Primitive Γ)),
        InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis)
          (Ico 0 (Classes.length Γ c)) := by simp
    have hd : ∀ c ∈ (∅ : Finset (Classes.Primitive Γ)), ∀ d ∈ (∅ : Finset (Classes.Primitive Γ)),
        c ≠ d → Disjoint (Classes.trace Γ c) (Classes.trace Γ d) := by simp
    have hSub : H ≤ pieceGroup Γ ∅ z := by
      rw [pieceGroup_empty]
      exact carrierSubgroup_le B.surface rfl l D.region z hzD
    let : PreconnectedSpace N.support := isPreconnected_iff_preconnectedSpace.mp hConn
    let t : Finset SL(2, ℝ) := {(P : SL(2, ℝ)), (γ : SL(2, ℝ))}
    have hTwo : t.card ≤ 2 :=
      (Finset.card_insert_le (P : SL(2, ℝ)) {(γ : SL(2, ℝ))}).trans_eq (by simp)
    have ht : Subgroup.closure (t : Set SL(2, ℝ)) = H := by simpa [t] using hGen
    let Q := OriginalBD.borderedGeometry Γ ∅ z hz hf hs hd
    have hEuler : Q.negativeEuler + 1 ≤ t.card :=
      actual_refined_root_negativeEuler_add_one_le_matrix_generators B rfl l N D CY z hzD
        hColl hzN t ht hNC ∅ hz hs hd hSub hOld
    have hEu : Q.negativeEuler = 1 := by
      have hp : 2 < 2*Q.genus + Q.cusps + Q.boundaries :=
        OriginalBD.geometric_stability Γ ∅ z hz hf hs hd
      have he := Q.euler_eq
      omega
    have hAQ : Q.surface.area univ = OrbitSurface.area Γ univ := empty_cut_canonical_area Γ z
    have hArea : OrbitSurface.area Γ univ = ENNReal.ofReal (2 * Real.pi) := by
      rw [← hAQ,Q.gauss_bonnet,hEu]
      simp
    have hB : B.negativeEuler = 1 := by
      have h := congrArg ENNReal.toReal (B.gauss_bonnet.symm.trans hArea)
      rw [ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal (by positivity)] at h
      exact_mod_cast (show (B.negativeEuler : ℝ) = 1 by nlinarith only [h,Real.pi_pos])
    let : Finite (ParabolicCuspClass Γ) := finite_parabolicCuspClass Γ hf
    let c : ParabolicCuspClass Γ := Quotient.mk _ ⟨P,hP⟩
    let : Nonempty (ParabolicCuspClass Γ) := ⟨c⟩
    have hn : 0 < B.cusps := Nat.card_pos
    have hBE := B.euler_eq
    have hBound : B.boundaries = 0 := completeBorderedGeometry_boundaries_zero Γ hf
    have hRank' : 0 < 3 * B.genus + B.cusps - 3 := hRank
    have hCusp : B.cusps = 1 := by omega
    have hG : B.genus = 1 := by omega
    have hQGenus : Q.genus = 1 := by
      apply WP.V5.Stage1.DisjointCarriers.empty_cut_geometricGenus_of_area Γ hf hCusp _ z
      rw [hArea,ENNReal.toReal_ofReal (by positivity)]
      ring
    have hAreaJ : ENNReal.ofReal (2 * Real.pi) ≤
        OrbitSurface.area (pieceGroup Γ ∅ z)
          (imageDomain (pieceGroup Γ ∅ z) (pieceDomain Γ ∅ z)) := by
      rw [← canonicalArea_univ _ _ (pieceDomain_invariant Γ ∅ z) (pieceDomain_closed Γ ∅ z),
        empty_cut_canonical_area Γ z,hArea]
    let d : H := ⟨P,by rw [← hGen]; exact Subgroup.subset_closure (Or.inl rfl)⟩
    let g : H := ⟨γ,by rw [← hGen]; exact Subgroup.subset_closure (Or.inr rfl)⟩
    let T : Finset H := {d,g}
    have hT : Subgroup.closure (T : Set H) = ⊤ := by
      apply Subgroup.map_injective H.subtype_injective
      rw [MonoidHom.map_closure,Subgroup.map_top,Subgroup.range_subtype]
      rw [show H.subtype '' (T : Set H) = {(P : SL(2, ℝ)), (γ : SL(2, ℝ))} by simp [T,d,g],hGen]
    have hCard : T.card ≤ 2 := (Finset.card_insert_le d {g}).trans_eq (by simp)
    let : PathConnectedSpace D.region := WP.V5.Stage1.RNRegion.region_pathConnected N D ⟨_,hzN⟩
    let : LocallyPathConnectedSpace ℍ :=
      Axial.CyclicCoordinates.planeCoordinates.symm.locallyPathConnectedSpace
    let : LocallyPathConnectedSpace (OrbitSurface Γ) :=
      (OrbitSurface.isOpenQuotientMap_projection Γ).isQuotientMap.locallyPathConnectedSpace
    let : LocallyPathConnectedSpace D.region := collared_neighborhood_locallyPathConnected N D hColl
    have hEq := actual_refined_root_eq_two_generator_neighborhood_subgroup B rfl l N D
      CY z hzD T hT hCard hNC ∅ hz hSub hAreaJ hOld
    let δ : pieceGroup Γ ∅ z := ⟨P,hEq.le d.property⟩
    let γ' : pieceGroup Γ ∅ z := ⟨γ,hEq.le g.property⟩
    have hGen' : Subgroup.closure ({δ,γ'} : Set (pieceGroup Γ ∅ z)) = ⊤ := by
      apply Subgroup.map_injective (pieceGroup Γ ∅ z).subtype_injective
      rw [MonoidHom.map_closure,Set.image_pair,Subgroup.map_top,Subgroup.range_subtype]
      exact hGen.trans hEq
    have hδ : δ ∈ primitiveParabolics (pieceGroup Γ ∅ z) := by
      refine ⟨fun he => hP.1 (Subtype.ext
        (congrArg (fun x : pieceGroup Γ ∅ z => (x : SL(2, ℝ))) he)),hP.2.1,?_⟩
      intro q k hk he
      have hq : (q : SL(2, ℝ)) ∈ Γ := (pieceGroup_empty Γ z).le q.property
      let q' : Γ := ⟨q,hq⟩
      exact hP.2.2 q' k hk (Subtype.ext
        (congrArg (fun x : pieceGroup Γ ∅ z => (x : SL(2, ℝ))) he))
    exact actual_finite_cut_torus_not_two_generated_by_cusp Γ ∅ z hz hf hs hd
      hEu hQGenus δ γ' hδ hGen'
  obtain ⟨b,hb⟩ := hNE
  have hLength : (∑ c ∈ K, B.curves.length c) ≤ 2 * ∑ i, L i := by
    let p (e : N.Edge) : C(ℝ × unitInterval, B.surface.Point) :=
      ⟨fun q => N.curve e q.1,(N.lipschitz e).continuous.comp continuous_fst⟩
    have h := essentialGeodesics_length_le_deformed_edges B N D CY rfl
      (sourceLoopStraightening B rfl l) p (fun _ _ => rfl)
      (fun d e hj _ => (dartPoint_one N d).trans (hj.trans (dartPoint_zero N e).symm))
      (fun _ => 1) (fun e => N.lipschitz e)
    apply h.trans_eq
    simp only [NNReal.coe_one,one_mul]
    congr 1
    rw [← G.index.sum_comp (fun e => N.finish e - N.start e)]
    apply Finset.sum_congr rfl
    intro i _
    have hp : N.finish (G.index i) = L i := congrFun G.finish_eq i
    have hq : N.start (G.index i) = 0 := congrFun G.start_eq i
    rw [hp,hq,sub_zero]
  let b' : Classes.Primitive Γ := primitiveEquiv B.surface rfl B.curves l b
  have hSingle : B.curves.length b ≤ ∑ c ∈ K, B.curves.length c :=
    Finset.single_le_sum (fun c _ => (Classes.length_pos Γ c).le) hb
  refine ⟨b',?_,(primitiveEquiv_simpleTrace_iff B rfl l b).mp
    (essentialGeodesics_simple _ _ _ _ _ _ hb)⟩
  have hRead := primitiveEquiv_length B.surface rfl B.curves l b
  change Classes.length Γ b' = B.curves.length b at hRead
  rw [hRead]
  exact hSingle.trans (hLength.trans (mul_le_mul_of_nonneg_left hLen (by norm_num)))

end WP.Geometry.HyperbolicModel.FiniteCut
