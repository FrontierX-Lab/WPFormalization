import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualReplacementRefinement
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualSingleCuffReplacementAxis
import Papers.WP.Proof.Local.ConformalWitness.ModelDictionaryCandidate.ActualGenusZeroParity
import Papers.WP.Proof.Local.ConformalWitness.IntersectionCandidate.StraightenedLiftCrossing
import Papers.WP.Proof.Local.ConformalWitness.RootedGeodesics.PrimitiveParameters
import Mathlib.Data.Set.Card

/-! The simple primitive replacement crosses the specified original cuff
transversely exactly twice on their actual four-ended chamber. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

open Set Function _root_.Topology
open scoped UpperHalfPlane MatrixGroups Topology unitInterval

namespace WP.V5.BoundaryRelabelProposal

open WP.Topology.PlanarJordanBridge (circleParam circleParam_surjOn)

open WP.External.PantsCluster WP.External.HyperbolicPacking WP.External.ShortLoopStraighteningGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain FreeLoops
open FiniteCut.MarkedCut FiniteCut.GlobalFactory FiniteCut.RegionCompletion
open FiniteCut.OriginalBD FiniteCut.PhysicalCuspLabels WP.Geometry.HyperbolicCusps
open WP.V5.Local.ConformalWitness.IntersectionCandidate
open WP.V5.Local.ConformalWitness.RootedGeodesics (primitive_axis_mem_trace)

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

theorem primitive_loop_trace_image (a : PrimitiveAxis (DeckGroup Δ) univ) :
    (primitiveLoop Δ a).trace = OrbitSurface.projection Δ '' range a.axis := by
  ext p
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨a.axis ((t : ℝ) * a.period),mem_range_self _,rfl⟩
  · rintro ⟨_,⟨t,rfl⟩,rfl⟩
    exact primitive_axis_mem_trace Δ a t

omit [DiscreteTopology Δ] in
theorem primitive_loop_simple_of_period_injective (a : PrimitiveAxis (DeckGroup Δ) univ)
    (ha : InjOn (OrbitSurface.projection Δ ∘ a.axis) (Ico 0 a.period)) :
    (primitiveLoop Δ a).Simple := by
  intro s hs t ht he
  have hs₀ : (s : ℝ) * a.period ∈ Ico 0 a.period :=
    ⟨mul_nonneg s.property.1 a.period_pos.le,by
      simpa only [one_mul] using mul_lt_mul_of_pos_right (show (s:ℝ) < 1 from hs.2) a.period_pos⟩
  have ht₀ : (t : ℝ) * a.period ∈ Ico 0 a.period :=
    ⟨mul_nonneg t.property.1 a.period_pos.le,by
      simpa only [one_mul] using mul_lt_mul_of_pos_right (show (t:ℝ) < 1 from ht.2) a.period_pos⟩
  exact Subtype.ext (mul_right_cancel₀ a.period_pos.ne' (ha hs₀ ht₀ he))

variable {n r k : ℕ} (κ : Fin r → Classes.Primitive Δ) (hi : Injective κ)
variable (hs : ∀ i, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ i)).axis)
  (Ico 0 (Classes.length Δ (κ i))))
variable (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)))
variable (hf : OrbitSurface.area Δ univ ≠ ⊤) (β : Fin n ≃ ParabolicCuspClass Δ) (ι : Fin k ↪ Fin r)

local notation "D" => cutData Δ κ hi hs hd hf β
local notation "K" => orderedCut Δ (κ ∘ ι)
local notation "η" => componentEquiv Δ (κ ∘ ι) (hi.comp ι.injective) (fun i => hs (ι i))
  (fun i j h => hd (ι i) (ι j) (ι.injective.ne h)) hf β
local notation "parent" => nativeOrderedParentLabel Δ κ hi hs hd hf β ι
local notation "vAt" j:max => (D).edgeVertex j
local notation "W" e:max => componentImage Δ K ((η).symm (parent (vAt (e,0))))
local notation "cuffLoop" e:max => Classes.trace Δ (κ e)

/-- A single marked planar chart reads the old cuff and the changed
cuff with their actual distinct finite end partitions. -/
structure MarkedFourPunctureCuffPair {X : Type*} [TopologicalSpace X] (old new : Set X) where
  plane : X ≃ₜ fourPuncturePlane
  oldSide : ∀ p : X, p ∈ old ↔ (plane p).val ∈ leftFourPunctureCircle
  newFrame : ℂ ≃ₜ ℂ
  newTrace : (Subtype.val ∘ plane) '' new = newFrame '' Metric.sphere (0 : ℂ) 1
  newInsideZero : ‖newFrame.symm 0‖ < 1
  newInsideOne : ‖newFrame.symm 1‖ < 1
  newOutsideMinusOne : 1 < ‖newFrame.symm (-1)‖

theorem actual_ordered_cuff_replacement_crossings_of_seam_chart
    (e : Fin r) (hOmit : ∀ j : Fin r, j ∉ range ι ↔ j = e)
    (A : (W e) ≃ₜ fourEndedUnitPlane)
    (hSeam : ∀ p : W e, p.val ∈ cuffLoop e ↔ ‖(A p).val‖ = 1) :
    ∃ a : PrimitiveAxis (DeckGroup Δ) univ,
      (primitiveLoop Δ a).Simple ∧ (primitiveLoop Δ a).trace ⊆ W e ∧
      Classes.classOf Δ a ≠ κ e ∧
      (∃ p q : OrbitSurface Δ, p ≠ q ∧
        (primitiveLoop Δ a).trace ∩ cuffLoop e = {p,q} ∧
        CrossAt (primitiveLoop Δ a).trace (cuffLoop e) p ∧
        CrossAt (primitiveLoop Δ a).trace (cuffLoop e) q) ∧
      (∃ M : MarkedFourPunctureCuffPair
        (Subtype.val ⁻¹' cuffLoop e : Set (W e))
        (Subtype.val ⁻¹' (primitiveLoop Δ a).trace : Set (W e)),
        M.plane = A.trans unitFourPuncturePlaneHomeomorph) ∧
      ∃ (κ' : Fin r → Classes.Primitive Δ) (hI : Injective κ')
        (hS : ∀ i, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ' i)).axis)
          (Ico 0 (Classes.length Δ (κ' i))))
        (hD : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ' i)) (Classes.trace Δ (κ' j))),
        κ' e = Classes.classOf Δ a ∧ κ' ∘ ι = κ ∘ ι ∧
        (cutData Δ κ' hI hS hD hf β).edgeVertex (e,0) ≠
          (cutData Δ κ' hI hS hD hf β).edgeVertex (e,1) := by
  obtain ⟨f,a,hfS,_,hHom,ha,haW,hAt,hNo,⟨p₀,q₀,hneq,hProto⟩,E,hParam,h₀,h₁,hN⟩ :=
    actual_ordered_cuff_replacement_from_seam_chart Δ κ hi hs hd hf β ι e hOmit A hSeam
  let o := Classes.representative Δ (κ e)
  let g := primitiveLoop Δ a
  let g₀ := primitiveLoop Δ o
  have hTrace : g₀.trace = cuffLoop e := primitive_loop_trace_image Δ o
  have hDistinct : Classes.classOf Δ a ≠ κ e := by
    intro he
    apply hNo
    rw [primitive_loop_trace_image,← Classes.trace_classOf,he]
  have hClass : Classes.classOf Δ a ≠ Classes.classOf Δ o := by
    rw [Classes.class_representative]
    exact hDistinct
  have hOldS : g₀.Simple := primitive_loop_simple_of_period_injective Δ o (hs e)
  have hForward : g.FreelyHomotopic f := by
    obtain ⟨H⟩ := hHom
    exact ⟨H.symm⟩
  have hRefl : g₀.FreelyHomotopic g₀ := ⟨ContinuousMap.HomotopyWith.refl _ g₀.closed⟩
  obtain ⟨i⟩ := primitive_straightening_inter_embedding Δ f g₀ hfS hOldS a o hForward hRefl
    (fun h => hClass ((Classes.class_eq_iff Δ a o).mpr h))
  have hCard : (g.trace ∩ g₀.trace).encard ≤ 2 := by
    have hTarget : (f.trace ∩ g₀.trace).encard = 2 := by
      rw [hTrace,hProto,encard_pair hneq]
    exact i.encard_le.trans_eq hTarget
  have hOldW : g₀.trace ⊆ W e := by
    rw [hTrace,native_ordered_single_cuff_chamber_decomposition Δ κ hi hs hd hf β ι e hOmit]
    exact subset_union_right
  let P := A.trans unitFourPuncturePlaneHomeomorph
  let B : W e → ℂ := Subtype.val ∘ P
  have hB : IsOpenEmbedding B := fourPuncturePlane_isOpen.isOpenEmbedding_subtypeVal.comp P.isOpenEmbedding
  have hW : IsOpen (W e) := componentImage_open Δ K _
  have hParity := simple_loops_not_single_crossing_in_plane_embedding (W e) hW B hB
    g g₀ ha hOldS haW hOldW
  have hCross (p : OrbitSurface Δ) (hp : p ∈ g.trace ∩ g₀.trace) :
      CrossAt g.trace g₀.trace p :=
    primitive_crossAt_of_distinct_class Δ a o ha hOldS hClass p hp
  have hGAt : (g.trace ∩ g₀.trace).Nonempty := hTrace.symm ▸ hAt
  obtain ⟨p,hp⟩ := hGAt
  have hOther : ∃ q ∈ g.trace ∩ g₀.trace, q ≠ p := by
    by_contra! hn
    have hEq : g.trace ∩ g₀.trace = {p} := by
      ext x
      exact ⟨fun hx => mem_singleton_iff.mpr (hn x hx),fun hx => (mem_singleton_iff.mp hx).symm ▸ hp⟩
    exact hParity ⟨p,hEq,hCross p hp⟩
  obtain ⟨q,hq,hqp⟩ := hOther
  have hSub : ({p,q} : Set (OrbitSurface Δ)) ⊆ g.trace ∩ g₀.trace := by
    intro w hw
    rcases hw with hw | hw
    · exact (mem_singleton_iff.mp hw).symm ▸ hp
    · exact (mem_singleton_iff.mp hw).symm ▸ hq
  have hEq : g.trace ∩ g₀.trace = {p,q} :=
    (((finite_singleton q).insert p).eq_of_subset_of_encard_le hSub
      (by rwa [encard_pair hqp.symm])).symm
  let c := (η).symm (parent (vAt (e,0)))
  let z := lift Δ K c
  have hSeparate : ¬ IsPreconnected (W e \ g.trace) :=
    actual_marked_replacement_complement_not_preconnected (W e) g A E hParam h₀ h₁ hN
  have hRefined := actual_ordered_replacement_refinement_has_nonloop_cuff Δ κ hi hs hd hf β ι
    e hOmit a ha z (lift_mem Δ K c) haW hSeparate
  have hMark : ∃ M : MarkedFourPunctureCuffPair
      (Subtype.val ⁻¹' cuffLoop e : Set (W e))
      (Subtype.val ⁻¹' g.trace : Set (W e)), M.plane = A.trans unitFourPuncturePlaneHomeomorph := by
    refine ⟨⟨P,fun p => (hSeam p).trans (unitFourPuncturePlaneHomeomorph_seam (A p)),
      E,?_,h₀,h₁,hN⟩,rfl⟩
    ext z
    constructor
    · rintro ⟨p,⟨t,ht⟩,rfl⟩
      obtain ⟨hp,hEq⟩ := hParam t
      have he : (⟨g.map t,hp⟩ : W e) = p := Subtype.ext ht
      refine ⟨(circleParam t.val).val,(circleParam t.val).property,?_⟩
      rwa [he] at hEq
    · rintro ⟨w,hw,rfl⟩
      obtain ⟨t,ht,hCircle⟩ := circleParam_surjOn (mem_univ (⟨w,hw⟩ : Metric.sphere (0 : ℂ) 1))
      obtain ⟨hp,hEq⟩ := hParam ⟨t,ht⟩
      refine ⟨⟨g.map ⟨t,ht⟩,hp⟩,mem_range_self _,?_⟩
      rw [hCircle] at hEq
      exact hEq.symm
  refine ⟨a,ha,haW,hDistinct,⟨p,q,hqp.symm,?_,?_,?_⟩,hMark,hRefined⟩
  · rw [← hTrace]
    exact hEq
  · rw [← hTrace]
    exact hCross p hp
  · rw [← hTrace]
    exact hCross q hq

theorem actual_ordered_cuff_replacement_geodesic_crosses_twice_with_marked_refinement
    (e : Fin r) (hOmit : ∀ j : Fin r, j ∉ range ι ↔ j = e)
    (hNe : (vAt (e,0)) ≠ (vAt (e,1)))
    (hPants : ∀ a : Fin (D).components, (D).genus a = 0 ∧ (D).boundaryCount a = 3) :
    ∃ a : PrimitiveAxis (DeckGroup Δ) univ,
      (primitiveLoop Δ a).Simple ∧ (primitiveLoop Δ a).trace ⊆ W e ∧
      Classes.classOf Δ a ≠ κ e ∧
      (∃ p q : OrbitSurface Δ, p ≠ q ∧
        (primitiveLoop Δ a).trace ∩ cuffLoop e = {p,q} ∧
        CrossAt (primitiveLoop Δ a).trace (cuffLoop e) p ∧
        CrossAt (primitiveLoop Δ a).trace (cuffLoop e) q) ∧
      Nonempty (MarkedFourPunctureCuffPair
        (Subtype.val ⁻¹' cuffLoop e : Set (W e))
        (Subtype.val ⁻¹' (primitiveLoop Δ a).trace : Set (W e))) ∧
      ∃ (κ' : Fin r → Classes.Primitive Δ) (hI : Injective κ')
        (hS : ∀ i, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ' i)).axis)
          (Ico 0 (Classes.length Δ (κ' i))))
        (hD : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ' i)) (Classes.trace Δ (κ' j))),
        κ' e = Classes.classOf Δ a ∧ κ' ∘ ι = κ ∘ ι ∧
        (cutData Δ κ' hI hS hD hf β).edgeVertex (e,0) ≠
          (cutData Δ κ' hI hS hD hf β).edgeVertex (e,1) := by
  obtain ⟨A,_,_,_,_,hSeam,_,_,_,_,_,_,_,_⟩ :=
    actual_ordered_cuff_normalized_seam_chart_with_end_readout Δ κ hi hs hd hf β ι e hOmit hNe hPants
  obtain ⟨a,ha,hInside,hClass,hCross,⟨M,_⟩,hRefinement⟩ :=
    actual_ordered_cuff_replacement_crossings_of_seam_chart Δ κ hi hs hd hf β ι e hOmit A hSeam
  exact ⟨a,ha,hInside,hClass,hCross,⟨M⟩,hRefinement⟩


theorem actual_ordered_cuff_replacement_geodesic_crosses_twice_with_refinement
    (e : Fin r) (hOmit : ∀ j : Fin r, j ∉ range ι ↔ j = e)
    (hNe : (vAt (e,0)) ≠ (vAt (e,1)))
    (hPants : ∀ a : Fin (D).components, (D).genus a = 0 ∧ (D).boundaryCount a = 3) :
    ∃ a : PrimitiveAxis (DeckGroup Δ) univ,
      (primitiveLoop Δ a).Simple ∧ (primitiveLoop Δ a).trace ⊆ W e ∧
      Classes.classOf Δ a ≠ κ e ∧
      (∃ p q : OrbitSurface Δ, p ≠ q ∧
        (primitiveLoop Δ a).trace ∩ cuffLoop e = {p,q} ∧
        CrossAt (primitiveLoop Δ a).trace (cuffLoop e) p ∧
        CrossAt (primitiveLoop Δ a).trace (cuffLoop e) q) ∧
      ∃ (κ' : Fin r → Classes.Primitive Δ) (hI : Injective κ')
        (hS : ∀ i, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ' i)).axis)
          (Ico 0 (Classes.length Δ (κ' i))))
        (hD : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ' i)) (Classes.trace Δ (κ' j))),
        κ' e = Classes.classOf Δ a ∧ κ' ∘ ι = κ ∘ ι ∧
        (cutData Δ κ' hI hS hD hf β).edgeVertex (e,0) ≠
          (cutData Δ κ' hI hS hD hf β).edgeVertex (e,1) := by
  obtain ⟨a,ha,haW,hDistinct,hCross,_,hRefined⟩ :=
    actual_ordered_cuff_replacement_geodesic_crosses_twice_with_marked_refinement
      Δ κ hi hs hd hf β ι e hOmit hNe hPants
  exact ⟨a,ha,haW,hDistinct,hCross,hRefined⟩

theorem actual_ordered_cuff_replacement_geodesic_crosses_twice
    (e : Fin r) (hOmit : ∀ j : Fin r, j ∉ range ι ↔ j = e)
    (hNe : (vAt (e,0)) ≠ (vAt (e,1)))
    (hPants : ∀ a : Fin (D).components, (D).genus a = 0 ∧ (D).boundaryCount a = 3) :
    ∃ a : PrimitiveAxis (DeckGroup Δ) univ,
      (primitiveLoop Δ a).Simple ∧ (primitiveLoop Δ a).trace ⊆ W e ∧
      Classes.classOf Δ a ≠ κ e ∧
      ∃ p q : OrbitSurface Δ, p ≠ q ∧
        (primitiveLoop Δ a).trace ∩ cuffLoop e = {p,q} ∧
        CrossAt (primitiveLoop Δ a).trace (cuffLoop e) p ∧
        CrossAt (primitiveLoop Δ a).trace (cuffLoop e) q := by
  obtain ⟨a,ha,haW,hClass,hTwo,_⟩ :=
    actual_ordered_cuff_replacement_geodesic_crosses_twice_with_refinement Δ κ hi hs hd hf β ι
      e hOmit hNe hPants
  exact ⟨a,ha,haW,hClass,hTwo⟩
#print axioms actual_ordered_cuff_replacement_crossings_of_seam_chart
#print axioms actual_ordered_cuff_replacement_geodesic_crosses_twice_with_marked_refinement
#print axioms actual_ordered_cuff_replacement_geodesic_crosses_twice_with_refinement
#print axioms actual_ordered_cuff_replacement_geodesic_crosses_twice

end WP.V5.BoundaryRelabelProposal
