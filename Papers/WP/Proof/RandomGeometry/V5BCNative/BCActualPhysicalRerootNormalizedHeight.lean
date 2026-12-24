import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualPhysicalRerootGridHeight
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualPhysicalContourGridPhase
import Mathlib.Algebra.Order.GroupWithZero.OrderIso
import Mathlib.Order.Interval.Set.OrderIso

/-! The original real-time lifetime recoding gives the exact normalized
height values at all grid corners of the genuinely rerooted angular tree. -/

noncomputable section
set_option autoImplicit false

open Set
open scoped unitInterval

namespace WP.V5.Brownian.BC

open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry FiniteForestCoding
open WP.V5.Brownian.TangentCoding WP.V5.Brownian.MeasuredReroot

/-- Extend the literal normalized physical lifetime constantly beyond
its unit duration. -/
def finiteNormalizedRealContourHeight (t : FiniteTree) : C(ℝ, ℝ) :=
  extendDurationPath zero_le_one (finiteNormalizedContourHeight t)

private def verticalHeightScale (t : FiniteTree) : ℝ :=
  (Real.sqrt ((t.1.numLeaves : ℝ) + 1))⁻¹

private theorem verticalHeightScale_pos (t : FiniteTree) : 0 < verticalHeightScale t := by
  unfold verticalHeightScale
  positivity

private theorem finiteNormalizedRealContourHeight_read (t : FiniteTree) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    finiteNormalizedRealContourHeight t x = verticalHeightScale t *
      contourHeightAt (decode t.1 t.2) ((finiteContourEdgeVisits t).length * x) := by
  change finiteNormalizedContourHeight t (projIcc 0 1 zero_le_one x) = _
  rw [projIcc_of_mem zero_le_one hx]
  rfl

theorem finiteNormalizedRealContourHeight_rooted (t : FiniteTree) :
    finiteNormalizedRealContourHeight t ∈ rootedUnitContourLifetimes := by
  obtain ⟨h0,h1,hPos⟩ := finiteContourHeightPath_rooted t
  have hRead (i : I) : finiteNormalizedRealContourHeight t i =
      verticalHeightScale t * finiteContourHeightPath t i := by
    change finiteNormalizedContourHeight t (projIcc 0 1 zero_le_one (i : ℝ)) = _
    rw [projIcc_of_mem zero_le_one i.property]
    rfl
  refine ⟨?_,?_,fun x hx => ?_⟩
  · rw [show finiteNormalizedRealContourHeight t 0 = _ from hRead (0 : I),h0,mul_zero]
  · rw [show finiteNormalizedRealContourHeight t 1 = _ from hRead (1 : I),h1,mul_zero]
  · exact (hRead ⟨x,hx⟩).symm ▸ mul_nonneg (verticalHeightScale_pos t).le (hPos ⟨x,hx⟩)

private theorem sInf_mul_image {A : Set ℝ} (hA : IsCompact A) (hne : A.Nonempty)
    {c : ℝ} (hc : 0 ≤ c) : sInf ((fun z => c*z) '' A) = c * sInf A := by
  have hCont : Continuous (fun z : ℝ => c*z) := continuous_const.mul continuous_id
  have hMem := hA.sInf_mem hne
  have hIn : c * sInf A ∈ (fun z => c*z) '' A := ⟨_,hMem,rfl⟩
  refine le_antisymm (csInf_le (hA.image hCont).bddBelow hIn) (le_csInf ⟨_,hIn⟩ ?_)
  rintro _ ⟨z,hz,rfl⟩
  exact mul_le_mul_of_nonneg_left (csInf_le hA.bddBelow hz) hc

private theorem mul_image_uIcc {D a b : ℝ} (hD : 0 < D) :
    (fun x => D*x) '' uIcc a b = uIcc (D*a) (D*b) := by
  let e : ℝ ≃o ℝ := OrderIso.mulLeft₀ D hD
  have hMap (x y : ℝ) (h : x ≤ y) : (fun q => D*q) '' uIcc x y = uIcc (D*x) (D*y) := by
    rw [uIcc_of_le h,uIcc_of_le (mul_le_mul_of_nonneg_left h hD.le)]
    exact e.image_Icc x y
  rcases le_total a b with h | h
  · exact hMap a b h
  · rw [uIcc_comm a b,uIcc_comm (D*a) (D*b)]
    exact hMap b a h

private theorem finiteNormalizedRealContourHeight_grid_cost (t : FiniteTree)
    (a b : PhysicalContourRank t) :
    let H := contourHeightAt (decode t.1 t.2)
    intervalLabelCost (finiteNormalizedRealContourHeight t) (contourGridPhase a)
      (contourGridPhase b) = verticalHeightScale t *
      (H (a.val : ℝ) + H (b.val : ℝ) - 2 * sInf (H '' uIcc (a.val : ℝ) (b.val : ℝ))) := by
  intro H
  let D := ((finiteContourEdgeVisits t).length : ℝ)
  let A := contourGridPhase a
  let B := contourGridPhase b
  let e := finiteNormalizedRealContourHeight t
  let c := verticalHeightScale t
  have hD : 0 < D := Nat.cast_pos.mpr a.isLt.bot_lt
  have hA : D * (A : ℝ) = (a.val : ℝ) := by
    change D * ((a.val : ℝ)/D) = _
    field_simp
  have hB : D * (B : ℝ) = (b.val : ℝ) := by
    change D * ((b.val : ℝ)/D) = _
    field_simp
  have hTime : (fun x => D*x) '' uIcc (A : ℝ) (B : ℝ) = uIcc (a.val : ℝ) (b.val : ℝ) := by
    rw [mul_image_uIcc hD,hA,hB]
  have hRead : EqOn e (fun x => c * H (D*x)) (uIcc (A : ℝ) (B : ℝ)) := by
    intro x hx
    rw [uIcc] at hx
    exact finiteNormalizedRealContourHeight_read t
      ⟨(le_min A.property.1 B.property.1).trans hx.1,hx.2.trans (max_le A.property.2 B.property.2)⟩
  have hImg : e '' uIcc (A : ℝ) (B : ℝ) =
      (fun x => c*x) '' (H '' uIcc (a.val : ℝ) (b.val : ℝ)) := by
    rw [← hTime,Set.image_image,Set.image_image]
    exact hRead.image_eq
  have hMin : sInf ((fun z => c*z) '' (H '' uIcc (a.val : ℝ) (b.val : ℝ))) =
      c * sInf (H '' uIcc (a.val : ℝ) (b.val : ℝ)) :=
    sInf_mul_image (isCompact_uIcc.image (continuous_contourHeightAt _))
      ((nonempty_uIcc : (uIcc (a.val : ℝ) (b.val : ℝ)).Nonempty).image H)
      (verticalHeightScale_pos t).le
  change e A + e B - 2 * sInf (e '' uIcc (A : ℝ) (B : ℝ)) = _
  rw [hRead left_mem_uIcc,hRead right_mem_uIcc]
  change c * H (D * A) + c * H (D * B) - 2 * sInf (e '' uIcc (A : ℝ) (B : ℝ)) =
    c * (H (a.val : ℝ) + H (b.val : ℝ) - 2 * sInf (H '' uIcc (a.val : ℝ) (b.val : ℝ)))
  rw [hA,hB,hImg,hMin]
  ring

/-- The value of the true rerooted finite lifetime at a grid corner equals
the old real-time lifetime recoded at that same original physical leaf. -/
theorem finiteNormalizedContourHeight_reroot_grid (t : FiniteTree) (k : ℕ)
    (r : PhysicalContourRank t)
    (hr : afterLeafSuccessorsVertices t.1 k (physicalContourIndexedDart t r).1 = .inl ())
    (i : PhysicalContourRank (physicalLeafReroot t k)) :
    finiteNormalizedContourHeight (physicalLeafReroot t k) (contourGridPhase i) =
      recodeUnitContourLifetime (contourGridPhase r) (finiteNormalizedRealContourHeight t)
        (contourGridPhase i) := by
  let U := physicalLeafReroot t k
  let j := physicalLeafRerootOldRank t k r i
  let e := finiteNormalizedRealContourHeight t
  have hRoot : e ∈ rootedUnitContourLifetimes := finiteNormalizedRealContourHeight_rooted t
  have hDur : (0 : ℝ) < (finiteContourEdgeVisits U).length := by exact_mod_cast i.isLt.bot_lt
  have hTime : (finiteContourEdgeVisits U).length * (contourGridPhase i : ℝ) = (i.val : ℝ) := by
    change ((finiteContourEdgeVisits U).length : ℝ) *
      ((i.val : ℝ)/((finiteContourEdgeVisits U).length : ℝ)) = _
    field_simp
  have hScale : verticalHeightScale U = verticalHeightScale t := by
    unfold verticalHeightScale
    change (Real.sqrt (((afterLeafSuccessors t.1 k).numLeaves : ℝ) + 1))⁻¹ = _
    rw [afterLeafSuccessors_numLeaves]
  change finiteNormalizedContourHeight U (contourGridPhase i) =
    recodeUnitContourLifetime (contourGridPhase r) e (contourGridPhase i)
  rw [recodeUnitContourLifetime_apply_mem _ _ e hRoot,rerootedUnitContourLifetime,
    rotatedUnitContourLabels_apply]
  change finiteNormalizedContourHeight U (contourGridPhase i) =
    intervalLabelCost e (contourGridPhase r)
      (finiteContourRotate (contourGridPhase r) (contourGridPhase i))
  have hPhase := physicalLeafReroot_grid_phase t k r i
  have hCost := intervalLabelCost_eq_of_equalContourPhases e hRoot
    (s := contourGridPhase r) (s' := contourGridPhase r) (t' := contourGridPhase j) rfl hPhase
  rw [hCost]
  change finiteNormalizedContourHeight U (contourGridPhase i) =
    intervalLabelCost (finiteNormalizedRealContourHeight t) (contourGridPhase r) (contourGridPhase j)
  rw [finiteNormalizedRealContourHeight_grid_cost t r j]
  change verticalHeightScale U *
      contourHeightAt (decode U.1 U.2) ((finiteContourEdgeVisits U).length * (contourGridPhase i : ℝ)) = _
  rw [hTime,hScale,physicalLeafReroot_grid_height t k r hr i]

end WP.V5.Brownian.BC
