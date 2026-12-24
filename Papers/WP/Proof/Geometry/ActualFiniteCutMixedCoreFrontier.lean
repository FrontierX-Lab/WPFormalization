import Papers.WP.Proof.Geometry.ActualFiniteCutFiniteHorocycles

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric _root_.Topology

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge ConvexDomain Axial.AxisClassification
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicMargulis

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)

/-- Distinct original physical cut lines meeting the real working ball. The two intrinsic
sides have not been identified by a map to ambient primitive classes. -/
def finiteCutCorePhysicalLines (R : ℝ) : Finset (Set ℍ) :=
  (finite_lifts_meeting_compact Δ F (closedBall z R) (isCompact_closedBall z R)).toFinset

lemma mem_finiteCutCorePhysicalLines (R : ℝ) (L : Set ℍ) :
    L ∈ finiteCutCorePhysicalLines Δ F z R ↔ L ∈ liftLines Δ F ∧
      (L ∩ closedBall z R).Nonempty := Set.Finite.mem_toFinset _

/-- Equality in the original signed height is precisely the original metric horocycle,
not an invented boundary curve or an arbitrary positive-height replacement. -/
lemma finiteCutCoreCuspHorocycle_eq (R : ℝ) (i : finiteCutCoreParabolics Δ F z hz R) (x : ℍ) :
    dist x ((i.val : SL(2, ℝ)) • x) = 2 * finiteCutCoreDepth Δ F z hz ↔
      ((finiteCutCoreCuspFrame Δ F z hz R i)⁻¹ • x).im =
        |finiteCutCoreCuspShift Δ F z hz R i| / (2 * Real.sinh (finiteCutCoreDepth Δ F z hz)) := by
  let P := finiteCutCoreCuspFrame Δ F z hz R i
  let q := finiteCutCoreCuspShift Δ F z hz R i
  let e := finiteCutCoreDepth Δ F z hz
  have he : 0 < e := finiteCutCoreDepth_pos Δ F z hz
  have hq : q ≠ 0 := finiteCutCoreCuspShift_ne_zero Δ F z hz R i
  have hY : 0 < |q| / (2 * Real.sinh e) :=
    div_pos (abs_pos.mpr hq) (mul_pos (by norm_num) (Real.sinh_pos_iff.mpr he))
  rw [parabolic_equal_displacement_coordinate_height P i.val q
    (finiteCutCoreCuspFrame_form Δ F z hz R i) hq e he x]
  change Real.log (P⁻¹ • x).im = Real.log (|q| / (2 * Real.sinh e)) ↔ _
  exact ⟨fun h => Real.log_injOn_pos (P⁻¹ • x).im_pos hY h, congrArg Real.log⟩

variable (hf : OrbitSurface.area Δ univ ≠ ⊤)
variable (hs : ∀ c ∈ F, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
include hf hs hd

/-- Every actual frontier point is on a genuine nonidentity seam bisector, an original
physical cut line, or an actual signed parabolic horocycle. The strict outer ball adds no side. -/
theorem finiteCutMixedCoreLift_frontier_finite_curves :
    ∃ R : ℝ, 0 < R ∧ finiteCutMixedCoreLift Δ F z hz ⊆ ball z R ∧
      ∀ x ∈ frontier (finiteCutMixedCoreLift Δ F z hz),
        (∃ γ ∈ finiteCutCoreMovers Δ F z R, dist x z = dist x (γ • z)) ∨
        (∃ L ∈ finiteCutCorePhysicalLines Δ F z R, x ∈ L) ∨
        ∃ i : finiteCutCoreParabolics Δ F z hz R,
          dist x ((i.val : SL(2, ℝ)) • x) = 2 * finiteCutCoreDepth Δ F z hz := by
  classical
  obtain ⟨R, hR, hball, he⟩ := finiteCutMixedCoreLift_mixed_inequalities Δ F z hz hf hs hd
  refine ⟨R, hR, hball, ?_⟩
  intro x hxF
  have hxL := (finiteCutMixedCoreLift_compact Δ F z hz hf hs hd).isClosed.frontier_subset hxF
  have hxB := hball hxL
  have hxclosed := ball_subset_closedBall hxB
  have hxdata := (he x hxclosed).mp hxL
  by_cases hseam : ∃ γ ∈ finiteCutCoreMovers Δ F z R, dist x z = dist x (γ • z)
  · exact Or.inl hseam
  by_cases hxFC : x ∈ frontier (pieceDomain Δ F z)
  · have hxcut := pieceDomain_frontier_subset_cut Δ F z hz hxFC
    obtain ⟨L, hL⟩ := mem_iUnion.mp ((upstairsCut_eq_union Δ F).subset hxcut)
    obtain ⟨hLF, hxLine⟩ := mem_iUnion.mp hL
    exact Or.inr (Or.inl ⟨L, (mem_finiteCutCorePhysicalLines Δ F z R L).mpr
      ⟨hLF, x, hxLine, hxclosed⟩, hxLine⟩)
  by_cases hcusp : ∃ i : finiteCutCoreParabolics Δ F z hz R,
      ((finiteCutCoreCuspFrame Δ F z hz R i)⁻¹ • x).im =
        |finiteCutCoreCuspShift Δ F z hz R i| / (2 * Real.sinh (finiteCutCoreDepth Δ F z hz))
  · obtain ⟨i, hi⟩ := hcusp
    exact Or.inr (Or.inr ⟨i, (finiteCutCoreCuspHorocycle_eq Δ F z hz R i x).mpr hi⟩)
  have hxI : x ∈ interior (pieceDomain Δ F z) := by
    by_contra hn
    exact hxFC ⟨subset_closure hxdata.1, hn⟩
  let N := (ball z R ∩ interior (pieceDomain Δ F z)) ∩
    (⋂ γ : finiteCutCoreMovers Δ F z R, {w : ℍ | dist w z < dist w (γ.val • z)}) ∩
    (⋂ i : finiteCutCoreParabolics Δ F z hz R,
      {w : ℍ | ((finiteCutCoreCuspFrame Δ F z hz R i)⁻¹ • w).im <
        |finiteCutCoreCuspShift Δ F z hz R i| / (2 * Real.sinh (finiteCutCoreDepth Δ F z hz))})
  have hNopen : IsOpen N := by
    apply ((isOpen_ball.inter isOpen_interior).inter ?_).inter ?_
    · apply isOpen_iInter_of_finite
      intro γ
      exact isOpen_lt (continuous_id.dist continuous_const)
        (continuous_id.dist continuous_const)
    · apply isOpen_iInter_of_finite
      intro i
      exact isOpen_lt (UpperHalfPlane.continuous_im.comp
        (continuous_const_smul (finiteCutCoreCuspFrame Δ F z hz R i)⁻¹)) continuous_const
  have hxN : x ∈ N := by
    refine ⟨⟨⟨hxB, hxI⟩, mem_iInter.mpr ?_⟩, mem_iInter.mpr ?_⟩
    · intro γ
      exact lt_of_le_of_ne (hxdata.2.1 γ.val γ.property)
        (fun heq => hseam ⟨γ.val, γ.property, heq⟩)
    · intro i
      exact lt_of_le_of_ne (hxdata.2.2 i) (fun heq => hcusp ⟨i, heq⟩)
  have hNL : N ⊆ finiteCutMixedCoreLift Δ F z hz := by
    rintro w ⟨⟨⟨hwB, hwI⟩, hwS⟩, hwH⟩
    apply (he w (ball_subset_closedBall hwB)).mpr
    exact ⟨interior_subset hwI, fun γ hγ => (mem_iInter.mp hwS ⟨γ, hγ⟩).le,
      fun i => (mem_iInter.mp hwH i).le⟩
  exact (hxF.2 (interior_maximal hNL hNopen hxN)).elim

omit hf hs hd in
/-- The same mixed-curve theorem also explicitly certifies every seam label nontrivial. -/
theorem finiteCutCoreMover_site_ne (R : ℝ) (γ : pieceGroup Δ F z)
    (hγ : γ ∈ finiteCutCoreMovers Δ F z R) : (γ : SL(2, ℝ)) • z ≠ z := by
  intro he
  exact ((mem_finiteCutCoreMovers Δ F z R γ).mp hγ).1 (IsCancelSMul.eq_one_of_smul he)

end WP.Geometry.HyperbolicModel.FiniteCut
