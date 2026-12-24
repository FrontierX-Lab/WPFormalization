import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.ActualReturningCornerWalk
import Papers.WP.Proof.Geometry.ActualOppositeShoreReturnArcs
import Papers.WP.Proof.Geometry.HyperbolicFreeConjugacy
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualTwoArcCornerLoop
import Papers.WP.Proof.Local.ConformalWitness.RootedGeodesics.PeriodicFibers

/-! Both actual return corners lift to the original closed chamber.
The terminal deck belongs to its literal subgroup and stays the same
when read in the complete double. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology unitInterval
open scoped UpperHalfPlane MatrixGroups ENNReal unitInterval

namespace WP.Geometry.HyperbolicModel.FiniteCut

open WP.External.HyperbolicPacking WP.External.ShortRegularNeighborhoodGeometry
open WP.Critical.ShortConfiguration WP.V5.Stage1.LeafNeighborhood
open WP.External.ShortLoopStraighteningGeometry WP.External.ShortFillingGeometry
open WP.V5.Stage1.FinitePrimitive
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.CarrierMonodromy WP.V5.Stage1.SourceLoops
open WP.V5.Stage1.GeodesicNeighborhood CompleteFiniteType
open WP.V5.Stage1.CoreDoubleSeam WP.V5.Stage1.SupportRelativeCandidate
open PrimitiveAxisBridge ConvexDomain Axial FreeLoops SubgroupLoops
open WP.V5.Local.ConformalWitness.RootedGeodesics WP.V5.BoundaryRelabelProposal

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
    (Ico 0 (Classes.length Δ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
  (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "hI" => pieceDomain_invariant Δ F z
local notation "hC" => pieceDomain_closed Δ F z
local notation "hK" => pieceDomain_geodesicallyConvex Δ F z
local notation "hG" => pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz
local notation "hZ" => component_subset_interior_domain Δ F z (mem_cutComponent Δ F z hz)
local notation "E" => wallEvenSL Γ C z hZ
local notation "hB" => selected_piece_boundary_isCompact Δ F hs hd z hz
local notation "T" => seamClasses Γ C hI hC hK hG z hZ hB
local notation "π" => OrbitSurface.projection E
local notation "CY" => WP.Topology.FiniteCyclicInterval.classics



include hs hd hz

/-- A pair of physical lifts in one original closed piece with the same
doubled point differ by an actual deck of that piece. -/
theorem actual_piece_deck_of_closed_double_eq (x y : ℍ) (hx : x ∈ C) (hy : y ∈ C)
    (he : π x = π y) : ∃ q : Γ, (q : SL(2, ℝ)) • x = y := by
  let : DiscreteTopology E := wallEvenSL_discrete Γ C hI hC hK hG z hZ
  let : IsCancelSMul E ℍ := wallEvenSL_free Γ C hI hC hK hG z hZ
  have hI' : Injective (wallLeftMap Γ C z hZ) :=
    (wallOrbitMap_isometry Γ C z hZ hI hC hK hG 1
      (wallGeneratedGroup Γ C z hZ).one_mem).injective
  have hP : restrictedProjection Γ C ⟨x,hx⟩ = restrictedProjection Γ C ⟨y,hy⟩ := by
    apply hI'
    rw [wallLeftMap_restricted,wallLeftMap_restricted]
    exact he
  exact (OrbitSurface.projection_eq_iff Γ x y).mp (congrArg Subtype.val hP)

set_option maxHeartbeats 800000 in
-- The native paths in the closed chamber and the exact two quotient lifts use the same points.
/-- The actual return followed by a particular original cuff arm gives a
literal path in the cut chamber with the exact intrinsic endpoint deck. -/
theorem actual_returning_corner_physical_lift
    (c : Classes.Primitive Δ) (hc : c ∈ F) (a : ActualSignedCutReturn Δ F z c) (u : ℝ → ℍ)
    (hu : Isometry u) (hRange : range u = axisLift Δ c a.firstLift)
    (b v : ℝ) (hb : 0 < b) (hbL : b < Classes.length Δ c)
    (hv : v = 0 ∨ v = Classes.length Δ c)
    (hInj : InjOn (OrbitSurface.projection Δ ∘ u) (Ico 0 (Classes.length Δ c)))
    (hPer : Periodic (π ∘ u) (Classes.length Δ c)) (hStart : u 0 = a.segment 0)
    (hFinish : π (u b) = π (a.segment a.length)) (hClose : π (u v) = π (u 0)) :
    letI : DiscreteTopology E := wallEvenSL_discrete Γ C hI hC hK hG z hZ
    letI : IsCancelSMul E ℍ := wallEvenSL_free Γ C hI hC hK hG z hZ
    let U := π ∘ u
    let A := π ∘ a.segment
    let hU := (OrbitSurface.continuous_projection E).comp hu.continuous
    let hA := (OrbitSurface.continuous_projection E).comp a.isometry.continuous
    let hP₀ : A 0 = U 0 := congrArg π hStart.symm
    let hP₁ : A a.length = U b := hFinish.symm
    let P := affinePhasePath A hA 0 a.length
    let Q := (affinePhasePath U hU b v).cast hP₁ (hP₀.trans hClose.symm)
    ∃ (q d : Γ) (F₀ : C(I, ℍ))
      (hEnd : F₀ 1 = (d : SL(2, ℝ)) • F₀ 0),
      F₀ 0 = a.segment 0 ∧ range F₀ ⊆ C ∧
      (∀ t : I, t.val ≤ 1/2 → F₀ t = a.segment (2*t.val*a.length)) ∧
      (∀ t : I, 1/2 ≤ t.val →
        F₀ t = (q : SL(2, ℝ)) • u (b+(2*t.val-1)*(v-b))) ∧
      (projectedLoop Δ F₀ ⟨d,pieceGroup_le Δ F z d.property⟩ hEnd).Simple ∧
      projectedLoop E F₀ (wallEvenSLInclusion Γ C z hZ d) hEnd = twoArmClosedLoop P Q := by
  dsimp only
  let : DiscreteTopology E := wallEvenSL_discrete Γ C hI hC hK hG z hZ
  let : IsCancelSMul E ℍ := wallEvenSL_free Γ C hI hC hK hG z hZ
  have hUdom (t : ℝ) : u t ∈ C := (hC).frontier_subset
    (a.first_frontier (hRange ▸ mem_range_self _))
  have hAdom (t : ℝ) (ht : t ∈ Icc 0 a.length) : a.segment t ∈ C := by
    apply hK a.segment a.isometry 0 a.length
      ((hC).frontier_subset (a.first_frontier a.first))
      ((hC).frontier_subset (a.last_frontier a.last)) t
    rwa [uIcc_of_le a.length_pos.le]
  obtain ⟨q,hq⟩ := actual_piece_deck_of_closed_double_eq Δ F hs hd z hz
    (u b) (a.segment a.length) (hUdom b) (hAdom _ ⟨a.length_pos.le,le_rfl⟩) hFinish
  obtain ⟨p,hp⟩ := actual_piece_deck_of_closed_double_eq Δ F hs hd z hz
    (u 0) (u v) (hUdom 0) (hUdom v) hClose.symm
  let d := q*p
  let P := affinePhasePath a.segment a.isometry.continuous 0 a.length
  let U (t : ℝ) := (q : SL(2, ℝ)) • u t
  have hU : Continuous U := (continuous_const_smul (q : SL(2, ℝ))).comp hu.continuous
  have hUstart : a.segment a.length = U b := hq.symm
  let Q := (affinePhasePath U hU b v).cast hUstart rfl
  let F₀ := (P.trans Q).toContinuousMap
  have hEnd : F₀ 1 = (d : SL(2, ℝ)) • F₀ 0 := by
    change (P.trans Q) 1 = (d : SL(2, ℝ)) • (P.trans Q) 0
    rw [(P.trans Q).source,(P.trans Q).target]
    rw [show U v = (q : SL(2, ℝ)) • u v from rfl,← hp,hStart,Subgroup.coe_mul,mul_smul]
  have hFirst (t : I) (ht : t.val ≤ 1/2) : F₀ t = a.segment (2*t.val*a.length) := by
    change (P.trans Q) t = _
    rw [Path.trans_apply,dite_eq_left ht]
    change a.segment (0+2*t.val*(a.length-0)) = _
    rw [zero_add,sub_zero]
  have hSecond (t : I) (ht : 1/2 ≤ t.val) :
      F₀ t = U (b+(2*t.val-1)*(v-b)) := by
    rcases eq_or_lt_of_le ht with hEq | hGt
    · rw [hFirst t hEq.ge,← hEq]
      norm_num
      exact hq.symm
    · change (P.trans Q) t = _
      rw [Path.trans_apply,dite_eq_right hGt.not_ge]
      rfl
  have hInit : F₀ 0 = a.segment 0 := (P.trans Q).source
  have hDom : range F₀ ⊆ C := by
    rintro _ ⟨t,rfl⟩
    by_cases ht : t.val ≤ 1/2
    · rw [hFirst t ht]
      exact hAdom _ ⟨mul_nonneg (mul_nonneg (by norm_num) t.property.1) a.length_pos.le,
        mul_le_of_le_one_left a.length_pos.le (by linarith)⟩
    · rw [hSecond t (lt_of_not_ge ht).le]
      exact hI q _ (hUdom _)
  let π₀ := OrbitSurface.projection Δ
  let L := Classes.length Δ c
  have hL : 0 < L := Classes.length_pos Δ c
  have hPer₀ : Periodic (π₀ ∘ u) L := by
    intro t
    exact actual_closed_piece_ambient_projection_eq_of_double_eq Δ F hs hd z hz
      (u (t+L)) (u t) (hUdom _) (hUdom _) (hPer t)
  let f (r : I) := b+r.val*(v-b)
  have hSpan (r : I) : f r ∈ Icc 0 L := by
    rcases hv with h | h <;> dsimp [f] <;> rw [h]
    · constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr r.property.2) hb.le,
        mul_nonneg r.property.1 hb.le]
    · constructor <;> nlinarith [mul_nonneg r.property.1 (sub_nonneg.mpr hbL.le),
        mul_nonneg (sub_nonneg.mpr r.property.2) (sub_nonneg.mpr hbL.le)]
  have hEnds (r t : I) : ¬ (f r = 0 ∧ f t = L) := by
    rintro ⟨hr,ht⟩
    rcases hv with h | h
    · dsimp only [f] at ht
      rw [h] at ht
      nlinarith [mul_nonneg t.property.1 hb.le]
    · dsimp only [f] at hr
      rw [h] at hr
      nlinarith [mul_nonneg r.property.1 (sub_nonneg.mpr hbL.le)]
  let q₀ : Δ := ⟨q,pieceGroup_le Δ F z q.property⟩
  have hQread (r : I) : π₀ (Q r) = π₀ (u (f r)) := OrbitSurface.projection_smul Δ q₀ _
  have hPInjective : Injective (π₀ ∘ P) := by
    intro r t he
    change π₀ (a.segment (0+r.val*(a.length-0))) =
      π₀ (a.segment (0+t.val*(a.length-0))) at he
    rw [zero_add,zero_add,sub_zero] at he
    have hBounds (s : I) : s.val*a.length ∈ Icc 0 a.length :=
      ⟨mul_nonneg s.property.1 a.length_pos.le,
        mul_le_of_le_one_left a.length_pos.le s.property.2⟩
    have h := a.simple (hBounds r) (hBounds t) he
    exact Subtype.ext (mul_right_cancel₀ a.length_pos.ne' h)
  have hQInjective : Injective (π₀ ∘ Q) := by
    intro r t he
    change π₀ (Q r) = π₀ (Q t) at he
    rw [hQread,hQread] at he
    rcases periodic_shift_closed_fibers hL hPer₀ hInj 0 (f r) (f t) (hSpan r) (hSpan t)
      (by simpa only [zero_add,Function.comp_apply] using he) with h | h | h
    · have hNe : v-b ≠ 0 := by
        rcases hv with h₀ | h₁
        · rw [h₀]
          linarith
        · rw [h₁]
          linarith
      exact Subtype.ext (mul_right_cancel₀ hNe (add_left_cancel h))
    · exact (hEnds r t h).elim
    · exact (hEnds t r ⟨h.2,h.1⟩).elim
  have hClose₀ : π₀ (U v) = π₀ (a.segment 0) := by
    apply actual_closed_piece_ambient_projection_eq_of_double_eq Δ F hs hd z hz
    · exact hI q _ (hUdom _)
    · exact hAdom _ ⟨le_rfl,a.length_pos.le⟩
    · exact (OrbitSurface.projection_smul E (wallEvenSLInclusion Γ C z hZ q) _).trans
        (hClose.trans (congrArg π hStart))
  have hMeet (w : OrbitSurface Δ) (hWP : w ∈ range (π₀ ∘ P))
      (hWQ : w ∈ range (π₀ ∘ Q)) :
      w = π₀ (a.segment 0) ∨ w = π₀ (a.segment a.length) := by
    obtain ⟨r,rfl⟩ := hWP
    by_cases hr₀ : r = 0
    · rw [hr₀]
      exact Or.inl (congrArg π₀ P.source)
    by_cases hr₁ : r = 1
    · rw [hr₁]
      exact Or.inr (congrArg π₀ P.target)
    exfalso
    obtain ⟨t,he⟩ := hWQ
    have hT : π₀ (u (f t)) ∈ Classes.trace Δ c := by
      rw [← projection_axisLift Δ c a.firstLift,← hRange]
      exact mem_image_of_mem _ (mem_range_self _)
    change π₀ (Q t) = π₀ (P r) at he
    rw [hQread] at he
    have hMid : r.val*a.length ∈ Ioo 0 a.length := ⟨
      mul_pos (lt_of_le_of_ne r.property.1 (fun h => hr₀ (Subtype.ext h.symm))) a.length_pos,
      mul_lt_of_lt_one_left a.length_pos
        (lt_of_le_of_ne r.property.2 (fun h => hr₁ (Subtype.ext h)))⟩
    have hAway := cutComponent_subset Δ F z (a.open_segment _ hMid)
    apply hAway
    refine ⟨c,hc,?_⟩
    change π₀ (a.segment (r.val*a.length)) ∈ Classes.trace Δ c
    have hPhase : P r = a.segment (r.val*a.length) := by
      change a.segment (0+r.val*(a.length-0)) = _
      rw [zero_add,sub_zero]
    exact hPhase ▸ he ▸ hT
  obtain ⟨d',hEnd',hSimple⟩ :=
    exists_actual_simple_projected_corner_loop Δ P Q hClose₀ hPInjective hQInjective hMeet
  have hSame : projectedLoop Δ F₀ d' hEnd' =
      projectedLoop Δ F₀ ⟨d,pieceGroup_le Δ F z d.property⟩ hEnd := ClosedLoop.ext_map rfl
  refine ⟨q,d,F₀,hEnd,hInit,hDom,hFirst,hSecond,hSame ▸ hSimple,?_⟩
  apply ClosedLoop.ext_map
  ext t
  change π (F₀ t) = _
  let P' := affinePhasePath (π ∘ a.segment)
    ((OrbitSurface.continuous_projection E).comp a.isometry.continuous) 0 a.length
  let Q' := (affinePhasePath (π ∘ u)
    ((OrbitSurface.continuous_projection E).comp hu.continuous) b v).cast
    hFinish.symm ((congrArg π hStart.symm).trans hClose.symm)
  change _ = (P'.trans Q') t
  by_cases ht : t.val ≤ 1/2
  · rw [hFirst t ht,Path.trans_apply,dite_eq_left ht]
    change π (a.segment (2*t.val*a.length)) = π (a.segment (0+2*t.val*(a.length-0)))
    rw [zero_add,sub_zero]
  · rw [hSecond t (lt_of_not_ge ht).le,Path.trans_apply,dite_eq_right ht]
    exact OrbitSurface.projection_smul E (wallEvenSLInclusion Γ C z hZ q) _

end WP.Geometry.HyperbolicModel.FiniteCut
