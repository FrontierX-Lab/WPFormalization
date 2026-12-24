import Papers.WP.Proof.Geometry.ActualThreeConsecutiveCutWalls
import Papers.WP.Proof.Geometry.ConvexGeodesicBoundaryCrossing
import Papers.WP.Proof.Geometry.ActualGeodesicArcSignedShore
import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.MovingEdgeCoreBoundaryDescent

/-! In the actual two-pants chamber, two successive arcs provide the
genuine lower crossing bound for an elementary A replacement. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge ConvexDomain Axial MarkedCut
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicDirichlet
open WP.External.HyperbolicPacking WP.V5.Stage1.LeafNeighborhood

variable (Δ : Subgroup SL(2, ℝ)) [IsCancelSMul Δ ℍ] [DiscreteTopology Δ]
  (F : Finset (Classes.Primitive Δ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
    (Ico 0 (Classes.length Δ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
  (c : Classes.Primitive Δ) (hc : c ∈ F)

local notation "π" => OrbitSurface.projection Δ

omit [DiscreteTopology Δ] in
include hs hc in
private theorem distinct_wall_lifts_of_two_actual_consecutive_contacts
    (u v : ℝ) (huv : u < v) (a : ℝ → ℍ) (ha : Isometry a) (g e : Δ)
    (hu : a u ∈ axisLift Δ c g) (hv : a v ∈ axisLift Δ c e)
    (hAway : a ((u + v) / 2) ∉ axisLift Δ c g) :
    Disjoint (axisLift Δ c g) (axisLift Δ c e) := by
  refine Set.disjoint_left.mpr ?_
  intro x hx hy
  have hL := axisLift_eq_of_meet Δ c (hs c hc) g e ⟨x,hx,hy⟩
  rw [axisLift_eq_normalized] at hL hu hAway
  rw [← hL] at hv
  have he := line_range_eq_of_two_points a (conjugateAxis (liftFrame Δ c g)) ha
    (isometry_conjugateAxis _) (fun h => huv.ne (ha.injective h))
    (mem_range_self u) (mem_range_self v) hu hv
  exact hAway (he ▸ mem_range_self ((u + v) / 2))

omit [DiscreteTopology Δ] in
private theorem actual_transverse_unique_wall_contact
    (g : Δ) (a : ℝ → ℍ) (ha : Isometry a) (s q : ℝ)
    (hs₀ : a s ∈ axisLift Δ c g) (hq : a q ∉ axisLift Δ c g)
    (r : ℝ) (hr : s ≠ r) : a r ∉ axisLift Δ c g := by
  let f (t : ℝ) := boundaryAxisAffine (liftFrame Δ c g) (klein (a t))
  have h (t : ℝ) : f t = 0 ↔ a t ∈ axisLift Δ c g := by
    rw [axisLift_eq_normalized]
    exact boundaryAxisAffine_zero_iff _ _
  obtain hm | hm := original_klein_wall_height_strict_mono_or_anti a ha
    (boundaryAxisAffine (liftFrame Δ c g)) s q ((h s).mpr hs₀) ((h q).not.mpr hq)
  · exact fun hr' => hr (hm.injective (((h s).mpr hs₀).trans ((h r).mpr hr').symm))
  · exact fun hr' => hr (hm.injective (((h s).mpr hs₀).trans ((h r).mpr hr').symm))

omit [DiscreteTopology Δ] in
include hs hc in
/-- An original interval joining opposite shores gives a strict
forward advance of the closing map along the original cut walls. -/
theorem actual_opposite_shore_arc_gives_nested_advance
    (a : ℝ → ℍ) (ha : Isometry a) (s t : ℝ) (hst : s < t) (g d : Δ)
    (hs₀ : a s ∈ axisLift Δ c g) (ht : a t ∈ axisLift Δ c (d * g))
    (hOff : π (a ((s + t) / 2)) ∉ Classes.trace Δ c)
    (hOpp : cutLiftSide Δ (a ((s + t) / 2)) c g ≠
      cutLiftSide Δ (a ((s + t) / 2)) c (d * g)) :
    ∃ b : Bool,
      originalOpenCutSide Δ c (d * g) b ⊆ originalOpenCutSide Δ c g b ∧
      a ((s + t) / 2) ∈ originalOpenCutSide Δ c g b ∧
      a ((s + t) / 2) ∉ originalOpenCutSide Δ c (d * g) b := by
  let q := (s+t)/2
  let r := t+1
  have hq : q ∈ Ioo s t := ⟨by dsimp [q]; linarith,by dsimp [q]; linarith⟩
  have hr : t < r := lt_add_one _
  have hQ (e : Δ) : a q ∉ axisLift Δ c e := fun h =>
    hOff ((projection_axisLift Δ c e).subset (mem_image_of_mem _ h))
  have hr₀ := actual_transverse_unique_wall_contact Δ c g a ha s q hs₀ (hQ g) r
    (hst.trans hr).ne
  have hr₁ := actual_transverse_unique_wall_contact Δ c (d * g) a ha t q ht (hQ (d * g)) r hr.ne
  let b := cutLiftSide Δ (a r) c g
  have hAhead : a q ∈ originalOpenCutSide Δ c g b :=
    (original_open_shore_of_transverse_axis_iff_parameter Δ c g a ha
      s r (hst.trans hr) hs₀ hr₀ q).mpr hq.1
  have hFlip := original_geodesic_crossing_switches_cutLiftSide Δ c (d * g) a ha
    q t r q hq.2 hr ht (hQ (d * g))
  have hSame : cutLiftSide Δ (a r) c (d * g) = b := by
    have hBool (u v : Bool) (h : v ≠ !u) : u = v := by
      cases u <;> cases v <;> simp_all
    change cutLiftSide Δ (a q) c g ≠ cutLiftSide Δ (a q) c (d * g) at hOpp
    exact hBool _ _ (by simpa only [hAhead.2,hFlip] using hOpp)
  have hD := distinct_wall_lifts_of_two_actual_consecutive_contacts Δ F hs c hc s t hst
    a ha g (d * g) hs₀ ht (hQ g)
  have hNest := original_consecutive_transverse_shores_nest Δ c g (d * g) a ha s t r hst hr
    hs₀ ht hr₀ hr₁ hD
  rw [hSame] at hNest
  refine ⟨b,hNest,hAhead,?_⟩
  rw [← hSame]
  exact (original_open_shore_of_transverse_axis_iff_parameter Δ c (d * g) a ha
    t r hr ht hr₁ q).not.mpr (not_lt_of_ge hq.2.le)

include hs hd hc in
/-- In a cut with distinct signed incident vertices, both ends of each
original consecutive returning interval have the same actual sign. -/
theorem actual_separating_cuff_consecutive_interval_same_sign
    (hDifferent : ((globalSideEquiv Δ F hs hd).symm (⟨c, hc⟩, false)).1 ≠
      ((globalSideEquiv Δ F hs hd).symm (⟨c, hc⟩, true)).1)
    (a : ℝ → ℍ) (ha : Isometry a) (s t : ℝ) (hst : s < t) (g u : Δ)
    (hs₀ : a s ∈ axisLift Δ c g) (ht : a t ∈ axisLift Δ c u)
    (hInt : ∀ q ∈ Ioo s t, π (a q) ∉ cutTrace Δ F) :
    cutLiftSide Δ (a ((s + t) / 2)) c g = cutLiftSide Δ (a ((s + t) / 2)) c u := by
  let z := a ((s + t) / 2)
  obtain ⟨hz,_,hS,hT⟩ := actual_consecutive_geodesic_arc_cut_frontier Δ F a ha s t hst hInt
    ⟨c,hc,(projection_axisLift Δ c g).subset (mem_image_of_mem _ hs₀)⟩
    ⟨c,hc,(projection_axisLift Δ c u).subset (mem_image_of_mem _ ht)⟩
  have hLine₀ := cut_lift_whole_frontier Δ F hs hd z hz c hc g (a s) hs₀ hS
  have hLine₁ := cut_lift_whole_frontier Δ F hs hd z hz c hc u (a t) ht hT
  have hV₀ := original_signed_vertex_of_frontier_lift Δ F hs hd z hz c hc g hLine₀
  have hV₁ := original_signed_vertex_of_frontier_lift Δ F hs hd z hz c hc u hLine₁
  have hV := hV₀.trans hV₁.symm
  change cutLiftSide Δ z c g = cutLiftSide Δ z c u
  generalize hA : cutLiftSide Δ z c g = b at hV ⊢
  generalize hB : cutLiftSide Δ z c u = b' at hV ⊢
  cases b <;> cases b'
  · rfl
  · exact (hDifferent hV).elim
  · exact (hDifferent hV.symm).elim
  · rfl

set_option maxHeartbeats 850000 in
-- The two actual arcs fix the signs and the two original nested walls of the straightening.
/-- Straightening the original corner cycle formed by two successive
arcs and a final old-cuff rail retains at least two distinct physical
crossings with the old separating cuff. -/
theorem actual_two_consecutive_separating_cuff_arcs_give_nested_shores
    (hDifferent : ((globalSideEquiv Δ F hs hd).symm (⟨c, hc⟩, false)).1 ≠
      ((globalSideEquiv Δ F hs hd).symm (⟨c, hc⟩, true)).1)
    (a : ℝ → ℍ) (ha : Isometry a) (s₀ s₁ s₂ : ℝ) (h₀₁ : s₀ < s₁) (h₁₂ : s₁ < s₂)
    (g u d : Δ)
    (hs₀ : a s₀ ∈ axisLift Δ c g) (hs₁ : a s₁ ∈ axisLift Δ c u)
    (hs₂ : a s₂ ∈ axisLift Δ c (d * g))
    (hInt₀ : ∀ q ∈ Ioo s₀ s₁, π (a q) ∉ cutTrace Δ F)
    (hInt₁ : ∀ q ∈ Ioo s₁ s₂, π (a q) ∉ cutTrace Δ F) :
    ∃ b : Bool,
      let U₀ := originalOpenCutSide Δ c g b
      let U₁ := originalOpenCutSide Δ c u (!b)
      let U₂ := originalOpenCutSide Δ c (d * g) b
      let q₀ := a ((s₀ + s₁) / 2)
      let q₁ := a ((s₁ + s₂) / 2)
      U₁ ⊆ U₀ ∧ U₂ ⊆ U₁ ∧ q₀ ∈ U₀ ∧ q₀ ∉ U₁ ∧ q₁ ∈ U₁ ∧ q₁ ∉ U₂ := by
  let m₀ := (s₀ + s₁) / 2
  let m₁ := (s₁ + s₂) / 2
  let r := s₂ + 1
  have hm₀ : m₀ ∈ Ioo s₀ s₁ := ⟨by dsimp [m₀]; linarith,by dsimp [m₀]; linarith⟩
  have hm₁ : m₁ ∈ Ioo s₁ s₂ := ⟨by dsimp [m₁]; linarith,by dsimp [m₁]; linarith⟩
  have hr : s₂ < r := lt_add_one _
  have hOff₀ (e : Δ) : a m₀ ∉ axisLift Δ c e := fun h =>
    hInt₀ _ hm₀ ⟨c,hc,(projection_axisLift Δ c e).subset (mem_image_of_mem _ h)⟩
  have hOff₁ (e : Δ) : a m₁ ∉ axisLift Δ c e := fun h =>
    hInt₁ _ hm₁ ⟨c,hc,(projection_axisLift Δ c e).subset (mem_image_of_mem _ h)⟩
  have hr₀ := actual_transverse_unique_wall_contact Δ c g a ha s₀ m₀ hs₀ (hOff₀ g) r
    (h₀₁.trans (h₁₂.trans hr)).ne
  have hr₁ := actual_transverse_unique_wall_contact Δ c u a ha s₁ m₀ hs₁ (hOff₀ u) r
    (h₁₂.trans hr).ne
  have hr₂ := actual_transverse_unique_wall_contact Δ c (d * g) a ha
    s₂ m₁ hs₂ (hOff₁ (d * g)) r hr.ne
  have hS₀ := actual_separating_cuff_consecutive_interval_same_sign Δ F hs hd c hc hDifferent
    a ha s₀ s₁ h₀₁ g u hs₀ hs₁ hInt₀
  have hS₁ := actual_separating_cuff_consecutive_interval_same_sign Δ F hs hd c hc hDifferent
    a ha s₁ s₂ h₁₂ u (d * g) hs₁ hs₂ hInt₁
  have hR₀ := ((original_open_shore_of_transverse_axis_iff_parameter Δ c g a ha
    s₀ r (h₀₁.trans (h₁₂.trans hr)) hs₀ hr₀ m₀).mpr hm₀.1).2
  have hR₁ := ((original_open_shore_of_transverse_axis_iff_parameter Δ c u a ha
    s₁ r (h₁₂.trans hr) hs₁ hr₁ m₁).mpr hm₁.1).2
  have hFlip₁ := original_geodesic_crossing_switches_cutLiftSide Δ c u a ha
    m₀ s₁ m₁ m₀ hm₀.2 hm₁.1 hs₁ (hOff₀ u)
  have hFlip₂ := original_geodesic_crossing_switches_cutLiftSide Δ c (d * g) a ha
    m₁ s₂ r m₁ hm₁.2 hr hs₂ (hOff₁ (d * g))
  let b := cutLiftSide Δ (a r) c g
  have hB₁ : cutLiftSide Δ (a r) c u = !b := by
    have he : b = !(cutLiftSide Δ (a r) c u) :=
      hR₀.symm.trans (hS₀.trans (hFlip₁.trans (congrArg Bool.not hR₁)))
    simpa only [Bool.not_not] using (congrArg Bool.not he).symm
  have hB₂ : cutLiftSide Δ (a r) c (d * g) = b := by
    have he : cutLiftSide Δ (a r) c u = !(cutLiftSide Δ (a r) c (d * g)) :=
      hR₁.symm.trans (hS₁.trans hFlip₂)
    rw [hB₁] at he
    simpa only [Bool.not_not] using congrArg Bool.not he.symm
  have hd₀₁ := distinct_wall_lifts_of_two_actual_consecutive_contacts Δ F hs c hc s₀ s₁
    h₀₁ a ha g u hs₀ hs₁ (hOff₀ g)
  have hd₁₂ := distinct_wall_lifts_of_two_actual_consecutive_contacts Δ F hs c hc s₁ s₂
    h₁₂ a ha u (d * g) hs₁ hs₂ (hOff₁ u)
  have hN := actual_three_ordered_transverse_cut_walls_give_nesting Δ c g u (d * g) a ha
    s₀ s₁ s₂ r h₀₁ h₁₂ hr hs₀ hs₁ hs₂ hr₀ hr₁ hr₂ hd₀₁ hd₁₂
  dsimp only at hN
  rw [hB₁,hB₂] at hN
  exact ⟨b,hN⟩

end WP.Geometry.HyperbolicModel.FiniteCut
