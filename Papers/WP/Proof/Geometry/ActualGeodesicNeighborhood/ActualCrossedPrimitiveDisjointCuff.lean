import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.ActualCrossedRoseFrontier
import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.MovingEdgeAugmentedCut
import Papers.WP.Proof.Geometry.ActualFinitePrimitive.Finite

/-! The genuine new rose frontier straightens to a simple original cuff
that is disjoint from both crossed original curves and every retained cuff. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge CompleteFiniteType
open WP.Critical.ShortConfiguration WP.External.ShortFillingGeometry
open WP.V5.Stage1.LeafNeighborhood WP.V5.Stage1.CoherentLift WP.V5.Stage1.SourceLoops
open WP.V5.Stage1.PrimitiveTransport WP.V5.Stage1.FinitePrimitive

variable (Γ : Subgroup SL(2, ℝ)) [IsCancelSMul Γ ℍ] [DiscreteTopology Γ]

local notation "π" => OrbitSurface.projection Γ
local notation "CY" => WP.Topology.FiniteCyclicInterval.classics

omit [DiscreteTopology Γ] in
private theorem shifted_cutLiftAxis_readout (c : Classes.Primitive Γ) (d : Γ) (r : ℝ)
    (hSimple : InjOn (π ∘ (Classes.representative Γ c).axis) (Ico 0 (Classes.length Γ c))) :
    let A : ℝ → ℍ := fun t => cutLiftAxis Γ c d (t+r)
    Isometry A ∧ (∀ t, cutLiftGenerator Γ c d • A t = A (t + Classes.length Γ c)) ∧
      InjOn (π ∘ A) (Ico 0 (Classes.length Γ c)) ∧ range (π ∘ A) = Classes.trace Γ c := by
  intro A
  let T := Classes.length Γ c
  have hT := Classes.length_pos Γ c
  have hAt (t : ℝ) : (π ∘ A) t = π ((Classes.representative Γ c).axis (t+r)) :=
    OrbitSurface.projection_smul Γ d _
  have hTrans (t : ℝ) : cutLiftGenerator Γ c d • A t = A (t + T) := by
    change (cutLiftGenerator Γ c d : SL(2, ℝ)) • cutLiftAxis Γ c d (t+r) =
      cutLiftAxis Γ c d (t + T + r)
    rw [cutLiftGenerator_translates,add_right_comm]
  have hOrigPer : Function.Periodic (π ∘ (Classes.representative Γ c).axis) T :=
    rawAxis_projected_periodic Γ (Classes.representative Γ c)
  refine ⟨(cutLiftAxis_isometry Γ c d).comp (isometry_add_right r),hTrans,?_,?_⟩
  · apply FreeLoops.injOn_Ico_of_period_congruence _ T hT
    intro u v hv
    rw [hAt,hAt] at hv
    obtain ⟨k,hk⟩ := period_congruence_of_injOn _ T hT hOrigPer hSimple (u+r) (v+r) hv
    exact ⟨k,by linarith⟩
  · ext x
    change x ∈ range (π ∘ A) ↔ x ∈ π '' range (Classes.representative Γ c).axis
    rw [← range_comp]
    constructor
    · rintro ⟨t,rfl⟩
      exact ⟨t+r,(hAt t).symm⟩
    · rintro ⟨t,rfl⟩
      exact ⟨t-r,(hAt (t-r)).trans (by simp only [sub_add_cancel,Function.comp_apply])⟩

/-- Two original single-crossing primitive curves inside an actual higher
Euler cut component have a simple geodesic disjoint from both and all retained curves. -/
theorem exists_actual_disjoint_cuff_of_single_crossing_in_higher_cut
    (hFinite : OrbitSurface.area Γ univ ≠ ⊤)
    (F : Finset (Classes.Primitive Γ))
    (hs : ∀ c ∈ F,
      InjOn (π ∘ (Classes.representative Γ c).axis) (Ico 0 (Classes.length Γ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Γ c) (Classes.trace Γ d))
    (z : ℍ) (hz : z ∈ cutOpen Γ F)
    (hEuler : 2 ≤ (OriginalBD.borderedGeometry Γ F z hz hFinite hs hd).negativeEuler)
    (a b : Classes.Primitive Γ) (hab : a ≠ b)
    (ha : InjOn (π ∘ (Classes.representative Γ a).axis) (Ico 0 (Classes.length Γ a)))
    (hb : InjOn (π ∘ (Classes.representative Γ b).axis) (Ico 0 (Classes.length Γ b)))
    (haIn : π z ∈ Classes.trace Γ a) (hbIn : π z ∈ Classes.trace Γ b)
    (hOne : (Classes.trace Γ a ∩ Classes.trace Γ b).Subsingleton)
    (haAway : Classes.trace Γ a ⊆ (cutTrace Γ F)ᶜ)
    (hbAway : Classes.trace Γ b ⊆ (cutTrace Γ F)ᶜ) :
    ∃ c : Classes.Primitive Γ, c ∉ F ∧
      InjOn (π ∘ (Classes.representative Γ c).axis) (Ico 0 (Classes.length Γ c)) ∧
      Disjoint (Classes.trace Γ c) (Classes.trace Γ a) ∧
      Disjoint (Classes.trace Γ c) (Classes.trace Γ b) ∧
      ∀ d ∈ F, Disjoint (Classes.trace Γ c) (Classes.trace Γ d) := by
  obtain ⟨_,⟨s,rfl⟩,hsz⟩ := haIn
  obtain ⟨_,⟨t,rfl⟩,htz⟩ := hbIn
  obtain ⟨f,hf⟩ := (OrbitSurface.projection_eq_iff Γ _ _).mp hsz
  obtain ⟨g,hg⟩ := (OrbitSurface.projection_eq_iff Γ _ _).mp htz
  let A (u : ℝ) := cutLiftAxis Γ a f (u+s)
  let G (u : ℝ) := cutLiftAxis Γ b g (u+t)
  have hA₀ : A 0 = z := by simpa only [A,cutLiftAxis,zero_add] using hf
  have hG₀ : G 0 = z := by simpa only [G,cutLiftAxis,zero_add] using hg
  obtain ⟨hA,hAP,hAS,hAT⟩ := shifted_cutLiftAxis_readout Γ a f s ha
  obtain ⟨hG,hGP,hGS,hGT⟩ := shifted_cutLiftAxis_readout Γ b g t hb
  change range (π ∘ A) = Classes.trace Γ a at hAT
  change range (π ∘ G) = Classes.trace Γ b at hGT
  have hNe : range A ≠ range G := by
    intro hEq
    apply hab
    apply primitive_trace_injective Γ
    rw [← hAT,← hGT,range_comp,range_comp,hEq]
  have hMeet : (Classes.trace Γ a ∩ Classes.trace Γ b).Nonempty :=
    ⟨π z,⟨_,mem_range_self s,hsz⟩,⟨_,mem_range_self t,htz⟩⟩
  obtain ⟨N,D,c,hN,hD,hc,hNew⟩ := exists_actual_crossed_rose_new_frontier Γ hFinite F z hz hs hd
    hEuler (cutLiftGenerator Γ a f) (cutLiftGenerator Γ b g) A G hA hG
    (Classes.length Γ a) (Classes.length Γ b) (Classes.length_pos Γ a) (Classes.length_pos Γ b)
    hA₀ hG₀ hAP hGP hAS hGS hNe (by rwa [hAT,hGT]) (hAT.symm ▸ haAway) (hGT.symm ▸ hbAway)
  let B := completeBorderedGeometry Γ hFinite
  let l := completeBorderedGeometry_originalMatrixLift Γ hFinite
  let H := sourceLoopStraightening B rfl l
  let e := primitiveEquiv B.surface rfl B.curves l
  let E := sourceIsometry B.surface rfl l
  have hE : (fun x : OrbitSurface Γ => E x) = id := by
    funext x
    obtain ⟨y,rfl⟩ := OrbitSurface.projection_surjective Γ x
    exact sourceIsometry_projection B.surface rfl l y
  have hSame (d : Classes.Primitive Γ) : e d = d := by
    apply primitive_trace_injective Γ
    have h := primitiveEquiv_trace B.surface rfl B.curves l d
    change (fun x : OrbitSurface Γ => E x) '' Classes.trace Γ (e d) = Classes.trace Γ d at h
    rwa [hE,image_id] at h
  have hcNew : c ∉ F := by
    change e c ∉ F at hNew
    rwa [hSame] at hNew
  have haS : SimpleTrace B a := ha
  have hbS : SimpleTrace B b := hb
  have hcS : SimpleTrace B c := essentialGeodesics_simple B N D CY rfl H hc
  have hNA : B.curves.trace a ⊆ N.support := by rw [hN,hAT,hGT]; exact subset_union_left
  have hNB : B.curves.trace b ⊆ N.support := by rw [hN,hAT,hGT]; exact subset_union_right
  have hDA := essentialGeodesics_edge_or_disjoint B N D CY rfl H haS hNA hc
  have hDB := essentialGeodesics_edge_or_disjoint B N D CY rfl H hbS hNB hc
  have hMeet' : ¬ Disjoint (B.curves.trace a) (B.curves.trace b) := by
    rwa [← not_disjoint_iff_nonempty_inter] at hMeet
  have hAc : a ≠ c := by
    intro he
    rcases hDB with hEq | hd
    · exact hab (he.trans hEq.symm)
    · exact hMeet' (he.symm ▸ hd.symm)
  have hBc : b ≠ c := by
    intro he
    exact hMeet' (he.symm ▸ hDA.resolve_left hAc)
  refine ⟨c,hcNew,hcS,(hDA.resolve_left hAc).symm,(hDB.resolve_left hBc).symm,?_⟩
  intro d hd
  have hDis : Disjoint (B.curves.trace d) D.region := by
    apply Set.disjoint_left.mpr
    intro x hxd hxD
    exact hD hxD ⟨d,hd,hxd⟩
  rcases essentialGeodesics_disjoint_of_avoiding_region B rfl H N D CY (hs d hd) hDis hc with h | h
  · exact (hcNew (h ▸ hd)).elim
  · exact h.symm

end WP.Geometry.HyperbolicModel.FiniteCut
