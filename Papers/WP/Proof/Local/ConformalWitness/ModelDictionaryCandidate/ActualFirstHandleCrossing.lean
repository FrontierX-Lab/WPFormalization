import Vendor.SurfaceClassification.WeightedCircle
import Mathlib.Analysis.Complex.Basic
import Papers.WP.Proof.Topology.StandardModelHalfAtlas
import Papers.WP.Proof.Local.ConformalWitness.ModelDictionaryCandidate.Specification

noncomputable section

namespace WP.Topology.CanonicalOrientableBoundary

open LeanEval.Topology.ClassificationOfSurfaces
open Complex

private def firstHandleWeights (n : ℕ) : List ℕ := [1, 1, 1, n - 3]

private theorem firstHandleWeights_pos (n : ℕ) (hn : 4 ≤ n) :
    WeightedCircle.Positive (firstHandleWeights n) := by
  unfold WeightedCircle.Positive
  intro w hw
  simp [firstHandleWeights] at hw
  rcases hw with h | h <;> subst w <;> omega

/-- The oriented circle reparameterization from four orthogonal directions to the
first four outgoing rays of the stock central vertex. -/
private def firstHandleDirectionHomeomorph (n : ℕ) (hn : 4 ≤ n) : Circle ≃ₜ Circle :=
  (WeightedCircle.circleHomeomorph (firstHandleWeights n)
      (firstHandleWeights_pos n hn) (by simp [firstHandleWeights])).trans
    (Homeomorph.mulLeft (Circle.exp (2 * Real.pi / n)))

private def axisDirection (i : Fin 4) : Circle :=
  Circle.exp (2 * Real.pi / 4 * i.val)

private def handleDirection (n : ℕ) (i : Fin 4) : Circle :=
  Circle.exp (2 * Real.pi / n * (i.val + 1))

private theorem firstHandleDirectionHomeomorph_axis (n : ℕ) (hn : 4 ≤ n) (i : Fin 4) :
    firstHandleDirectionHomeomorph n hn (axisDirection i) = handleDirection n i := by
  let j : Fin (firstHandleWeights n).length := ⟨i.val, by exact i.isLt⟩
  have hp := WeightedCircle.circleHomeomorph_exp_index_add'
    (firstHandleWeights n) (firstHandleWeights_pos n hn) (by simp [firstHandleWeights])
    j (0 : unitInterval)
  have hs : (firstHandleWeights n).sum = n := by simp [firstHandleWeights]; omega
  have ht : ((firstHandleWeights n).take j).sum = i.val := by
    fin_cases i <;> rfl
  have hp' : WeightedCircle.circleHomeomorph (firstHandleWeights n)
      (firstHandleWeights_pos n hn) (by simp [firstHandleWeights]) (axisDirection i) =
        Circle.exp (2 * Real.pi / n * i.val) := by
    have hZero : ((0 : unitInterval) : ℝ) = 0 := rfl
    have hLen : ((firstHandleWeights n).length : ℝ) = 4 := by
      exact_mod_cast (show (firstHandleWeights n).length = 4 from rfl)
    have hVal : (j.val : ℝ) = (i.val : ℝ) := rfl
    have hAngle : 2 * Real.pi / (firstHandleWeights n).length *
        (j.val + ((0 : unitInterval) : ℝ)) = 2 * Real.pi / 4 * i.val := by
      rw [hLen, hVal, hZero, add_zero]
    rw [hs, ht, hAngle, hZero, mul_zero, add_zero] at hp
    exact hp
  change Circle.exp (2 * Real.pi / n) *
    WeightedCircle.circleHomeomorph (firstHandleWeights n)
      (firstHandleWeights_pos n hn) (by simp [firstHandleWeights]) (axisDirection i) = _
  rw [hp', ← Circle.exp_add]
  unfold handleDirection
  congr 1
  ring

private theorem axisDirection_zero : (axisDirection 0 : ℂ) = 1 := by
  simp [axisDirection]

private theorem axisDirection_one : (axisDirection 1 : ℂ) = I := by
  rw [show axisDirection 1 = Circle.exp (Real.pi / 2) by
    unfold axisDirection
    congr 1
    norm_num
    ring]
  simpa only [Circle.coe_exp, Complex.ofReal_div, Complex.ofReal_ofNat] using
    Complex.exp_pi_div_two_mul_I

private theorem axisDirection_two : (axisDirection 2 : ℂ) = -1 := by
  rw [show axisDirection 2 = Circle.exp Real.pi by
    unfold axisDirection
    congr 1
    norm_num
    ring]
  exact Complex.exp_pi_mul_I

private theorem axisDirection_three : (axisDirection 3 : ℂ) = -I := by
  rw [show axisDirection 3 = Circle.exp (Real.pi + Real.pi / 2) by
    unfold axisDirection
    congr 1
    norm_num
    ring, Circle.exp_add, Circle.coe_mul]
  change Complex.exp (Real.pi * I) * Complex.exp ((Real.pi / 2 : ℝ) * I) = -I
  rw [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_mul_I,
    Complex.exp_pi_div_two_mul_I, neg_one_mul]

private theorem radialMap_smul_circle (h : Circle ≃ₜ Circle) (r : ℝ) (hr : 0 ≤ r)
    (u : Circle) : Circle.radialMap h (r • (u : ℂ)) = r • (h u : ℂ) := by
  rcases hr.eq_or_lt with h0 | h0
  · subst r
    simp
  have hn : ‖r • (u : ℂ)‖ = r := by
    rw [norm_smul, Circle.norm_coe, Real.norm_eq_abs, abs_of_pos h0, mul_one]
  have hz : r • (u : ℂ) ≠ 0 := by
    rw [← norm_ne_zero_iff, hn]
    exact h0.ne'
  have hu : Circle.direction (r • (u : ℂ)) hz = u := by
    apply Subtype.ext
    rw [Circle.coe_direction, hn, Complex.real_smul]
    exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr h0.ne')
  rw [Circle.radialMap_of_ne h hz, hn, hu, Complex.real_smul]

/-- The chart change straightens the four actual first-handle rays. -/
def firstHandleRadialCoordinates (n : ℕ) (hn : 4 ≤ n) : ℂ ≃ₜ ℂ where
  toFun := Circle.radialMap (firstHandleDirectionHomeomorph n hn).symm
  invFun := Circle.radialMap (firstHandleDirectionHomeomorph n hn)
  left_inv := Circle.radialMap_symm_apply (firstHandleDirectionHomeomorph n hn).symm
  right_inv := Circle.radialMap_symm_apply (firstHandleDirectionHomeomorph n hn)
  continuous_toFun := Circle.continuous_radialMap _
  continuous_invFun := Circle.continuous_radialMap _

@[simp] theorem firstHandleRadialCoordinates_zero (n : ℕ) (hn : 4 ≤ n) :
    firstHandleRadialCoordinates n hn 0 = 0 :=
  Circle.radialMap_zero _

private theorem firstHandleRadialCoordinates_map (n : ℕ) (hn : 4 ≤ n)
    (i : Fin 4) (r : ℝ) (hr : 0 ≤ r) :
    firstHandleRadialCoordinates n hn (r • (handleDirection n i : ℂ)) =
      r • (axisDirection i : ℂ) := by
  change Circle.radialMap (firstHandleDirectionHomeomorph n hn).symm
    (r • (handleDirection n i : ℂ)) = _
  rw [radialMap_smul_circle _ _ hr, ← firstHandleDirectionHomeomorph_axis n hn i,
    Homeomorph.symm_apply_apply]

private theorem firstHandleRadialCoordinates_norm (n : ℕ) (hn : 4 ≤ n) (z : ℂ) :
    ‖firstHandleRadialCoordinates n hn z‖ = ‖z‖ :=
  Circle.norm_radialMap _ _

private theorem realAxis_as_rays {z : ℂ} (hz : ‖z‖ ≤ 1) :
    z.im = 0 ↔ ∃ r : unitInterval, z = r.val • (axisDirection 0 : ℂ) ∨
      z = r.val • (axisDirection 2 : ℂ) := by
  rw [axisDirection_zero, axisDirection_two]
  constructor
  · intro h
    have ha : |z.re| ≤ 1 := (Complex.abs_re_le_norm z).trans hz
    by_cases hn : 0 ≤ z.re
    · refine ⟨⟨z.re, hn, (abs_le.mp ha).2⟩, Or.inl ?_⟩
      apply Complex.ext <;> simp [Complex.real_smul, h]
    · refine ⟨⟨-z.re, by linarith, by linarith [(abs_le.mp ha).1]⟩, Or.inr ?_⟩
      apply Complex.ext <;> simp [Complex.real_smul, h]
  · rintro ⟨r, h | h⟩ <;> simp [h, Complex.real_smul]

private theorem imaginaryAxis_as_rays {z : ℂ} (hz : ‖z‖ ≤ 1) :
    z.re = 0 ↔ ∃ r : unitInterval, z = r.val • (axisDirection 1 : ℂ) ∨
      z = r.val • (axisDirection 3 : ℂ) := by
  rw [axisDirection_one, axisDirection_three]
  constructor
  · intro h
    have ha : |z.im| ≤ 1 := (Complex.abs_im_le_norm z).trans hz
    by_cases hn : 0 ≤ z.im
    · refine ⟨⟨z.im, hn, (abs_le.mp ha).2⟩, Or.inl ?_⟩
      apply Complex.ext <;> simp [Complex.real_smul, h, Complex.mul_re, Complex.mul_im]
    · refine ⟨⟨-z.im, by linarith, by linarith [(abs_le.mp ha).1]⟩, Or.inr ?_⟩
      apply Complex.ext <;> simp [Complex.real_smul, h, Complex.mul_re, Complex.mul_im]
  · rintro ⟨r, h | h⟩ <;> simp [h, Complex.real_smul, Complex.mul_re]

def firstHandleRay (n : ℕ) (i : Fin 4) (r : unitInterval) : ℂ :=
  r.val • (handleDirection n i : ℂ)

private theorem firstHandleRadialCoordinates_eq_iff (n : ℕ) (hn : 4 ≤ n)
    (z : ℂ) (r : unitInterval) (i : Fin 4) :
    z = firstHandleRay n i r ↔
      firstHandleRadialCoordinates n hn z = r.val • (axisDirection i : ℂ) := by
  change z = r.val • (handleDirection n i : ℂ) ↔
    firstHandleRadialCoordinates n hn z = r.val • (axisDirection i : ℂ)
  rw [← firstHandleRadialCoordinates_map n hn i r.val r.property.1]
  exact (firstHandleRadialCoordinates n hn).injective.eq_iff.symm

theorem firstHandleRadialCoordinates_axes (n : ℕ) (hn : 4 ≤ n) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ((firstHandleRadialCoordinates n hn z).im = 0 ↔
      ∃ r : unitInterval, z = firstHandleRay n 0 r ∨ z = firstHandleRay n 2 r) ∧
    ((firstHandleRadialCoordinates n hn z).re = 0 ↔
      ∃ r : unitInterval, z = firstHandleRay n 1 r ∨ z = firstHandleRay n 3 r) := by
  have hw : ‖firstHandleRadialCoordinates n hn z‖ ≤ 1 := by
    rwa [firstHandleRadialCoordinates_norm]
  exact ⟨by simpa only [← firstHandleRadialCoordinates_eq_iff] using realAxis_as_rays hw,
    by simpa only [← firstHandleRadialCoordinates_eq_iff] using imaginaryAxis_as_rays hw⟩

end WP.Topology.CanonicalOrientableBoundary


noncomputable section

open Set Metric _root_.Topology
open LeanEval.Topology.ClassificationOfSurfaces
open LeanEval.Topology.ClassificationOfSurfaces.NormalForm
open WP.Topology.CanonicalOrientableEuler
open WP.Topology.CanonicalOrientableBoundary
open WP.Topology.PartialMatchingClassification
open WP.Topology.CanonicalOrientableBoundary.UniformMatching
open WP.V5.Local.ConformalWitness.NonseparatingCurves
open WP.V5.Local.ConformalWitness.IntersectionCandidate
open WP.External.ShortLoopStraighteningGeometry

namespace WP.Topology.CanonicalOrientableBoundary

private theorem centralTrace_outgoing (p b : ℕ) (hv : 1 ≤ p ∨ 1 ≤ b)
    (e : Edge p b) (he : mate p b (position e) ≠ position e)
    (hloop : start e = finish e) (r : unitInterval) :
    Quot.mk (OrientableRel p b) (cornerSectorPoint p b (position e) r 1) ∈
      (loopOfArc p b hv e hloop).trace ∧
    Quot.mk (OrientableRel p b) (cornerSectorPoint p b (mate p b (position e)) r 1) ∈
      (loopOfArc p b hv e hloop).trace := by
  constructor
  · exact ⟨sectorOffset r, congrArg (Quot.mk (OrientableRel p b))
      (cornerSectorPoint_outgoing p b (position e) r).symm⟩
  · refine ⟨unitInterval.symm (sectorOffset r), ?_⟩
    change Quot.mk (OrientableRel p b)
      ((matching p b).arc (position e) (unitInterval.symm (sectorOffset r))) = _
    rw [cornerSectorPoint_outgoing]
    apply (stockQuotient_eq_iff_normal p b hv _ _).mpr
    exact Or.inr (Or.inl ⟨position e, he, unitInterval.symm (sectorOffset r),
      rfl, by
        rw [unitInterval.symm_symm]
        rfl⟩)

private theorem centralTrace_eq_outgoing (p b : ℕ) (hv : 1 ≤ p ∨ 1 ≤ b)
    (e : Edge p b) (he : mate p b (position e) ≠ position e)
    (hloop : start e = finish e)
    (v : Corner p b) (r t : unitInterval) (hTrace :
      Quot.mk (OrientableRel p b) (cornerSectorPoint p b v r t) ∈
        (loopOfArc p b hv e hloop).trace) :
    r = 0 ∨
    Quot.mk (OrientableRel p b) (cornerSectorPoint p b v r t) =
      Quot.mk (OrientableRel p b) (cornerSectorPoint p b (position e) r 1) ∨
    Quot.mk (OrientableRel p b) (cornerSectorPoint p b v r t) =
      Quot.mk (OrientableRel p b) (cornerSectorPoint p b (mate p b (position e)) r 1) := by
  by_cases hr : r = 0
  · exact Or.inl hr
  right
  obtain ⟨s, hq⟩ := hTrace
  change Quot.mk (OrientableRel p b) ((matching p b).arc (position e) s) = _ at hq
  have hn : ‖(cornerSectorPoint p b v r t).val‖ = 1 :=
    (stockQuotient_norm_eq p b hv hq.symm).trans (stockArc_norm p b (position e) s)
  obtain ⟨i, a, ha, ha0, ha1, hi⟩ := cornerSectorPoint_original_ray p b v r t hr hn
  have hArc := (stockArc_interior_quotient_fiber p b hv i a ha0 ha1
    ((matching p b).arc (position e) s)).mp (by rw [← ha, hq])
  have hiEq : i = position e ∨ i = mate p b (position e) := by
    rcases hArc with h | ⟨_, h⟩
    · exact Or.inl (stockArc_interior_raw_fiber p b hv i (position e) a s ha0 ha1 h.symm).1
    · obtain ⟨ha0', ha1'⟩ := symm_off_endpoints a ha0 ha1
      have hm := (stockArc_interior_raw_fiber p b hv (mate p b i) (position e)
        (unitInterval.symm a) s ha0' ha1' h.symm).1
      exact Or.inr (((mate_involutive p b) i).symm.trans (congrArg (mate p b) hm))
  rcases hi with ⟨rfl, rfl, _⟩ | ⟨rfl, hvEq, _⟩
  · rcases hiEq with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · subst v
    have hrev : mate p b (mate p b i) ≠ mate p b i := by
      rw [(mate_involutive p b) i]
      rcases hiEq with rfl | rfl
      · exact he.symm
      · rwa [(mate_involutive p b) (position e)]
    have hSeam := (cornerSectorPoint_paired p b (mate p b i) hrev r).symm
    rw [(mate_involutive p b) i] at hSeam
    rcases hiEq with rfl | rfl
    · exact Or.inr hSeam
    · rw [(mate_involutive p b) (position e)] at hSeam
      exact Or.inl hSeam

private theorem centralTrace_coordinate_iff (p b : ℕ) (hv : 1 ≤ p ∨ 1 ≤ b)
    (e : Edge p b) (he : mate p b (position e) ≠ position e)
    (hStart : label p b (position e) = none)
    (hMate : label p b (mate p b (position e)) = none) (hloop : start e = finish e)
    (E : range (closedVertexProjection p b) ≃ₜ range (closedVertexCoordinates p b))
    (hE : ∀ a, (E ⟨closedVertexProjection p b a, mem_range_self a⟩).val =
      closedVertexCoordinates p b a) (x : range (closedVertexProjection p b)) :
    x.val ∈ (loopOfArc p b hv e hloop).trace ↔
      ∃ r : unitInterval,
        (E x).val = closedSectorCoordinate p b (position e) r 1 ∨
        (E x).val = closedSectorCoordinate p b (mate p b (position e)) r 1 := by
  let out (v : Corner p b) (hv : label p b v = none) (r : unitInterval) :=
    (⟨⟨v, hv⟩, r, 1⟩ : ClosedVertexParameters p b)
  have hOut (v : Corner p b) (hv : label p b v = none) (r : unitInterval) :
      (E ⟨closedVertexProjection p b (out v hv r), mem_range_self _⟩).val =
        closedSectorCoordinate p b v r 1 :=
    hE (out v hv r)
  obtain ⟨a, ha⟩ := x.property
  have hx : (⟨closedVertexProjection p b a, mem_range_self a⟩ :
      range (closedVertexProjection p b)) = x := Subtype.ext ha
  have hc : (E x).val = closedVertexCoordinates p b a := by rw [← hx, hE]
  rcases a with ⟨⟨v, hv'⟩, r, t⟩
  have ha' : Quot.mk (OrientableRel p b) (cornerSectorPoint p b v r t) = x.val := ha
  constructor
  · intro h
    rw [← ha'] at h
    rcases centralTrace_eq_outgoing p b hv e he hloop v r t h with h0 | ho | ho
    · have hc0 : (E x).val = 0 := by
        simpa [h0, closedVertexCoordinates, closedSectorCoordinate] using hc
      exact ⟨0, Or.inl (by simp [hc0, closedSectorCoordinate])⟩
    · refine ⟨r, Or.inl ?_⟩
      rw [← hOut (position e) hStart r]
      exact congrArg (fun z => (E z).val) (Subtype.ext (ha'.symm.trans ho))
    · refine ⟨r, Or.inr ?_⟩
      rw [← hOut (mate p b (position e)) hMate r]
      exact congrArg (fun z => (E z).val) (Subtype.ext (ha'.symm.trans ho))
  · rintro ⟨s, h | h⟩
    · rw [← hOut (position e) hStart s] at h
      have h' := E.injective (Subtype.ext h)
      rw [congrArg Subtype.val h']
      exact (centralTrace_outgoing p b hv e he hloop s).1
    · rw [← hOut (mate p b (position e)) hMate s] at h
      have h' := E.injective (Subtype.ext h)
      rw [congrArg Subtype.val h']
      exact (centralTrace_outgoing p b hv e he hloop s).2

private theorem firstHandleRank (p b : ℕ) (hp : 0 < p) (k : Fin 4) :
    closedLinkRank p b (H p b ⟨0, hp⟩ k) = (4 - k.val) % 4 := by
  unfold closedLinkRank
  rw [orientableHandlePosition_val, zero_mul, zero_add]
  rw [ite_eq_left (by have := k.isLt; omega), Nat.div_eq_of_lt k.isLt,
    Nat.mod_eq_of_lt k.isLt, mul_zero, zero_add]
  rfl

private theorem firstHandleSectorCoordinate (p b : ℕ) (hp : 0 < p) (k : Fin 4)
    (r : unitInterval) :
    closedSectorCoordinate p b (H p b ⟨0, hp⟩ k) r 1 =
      firstHandleRay (4 * p + b) ⟨(4 - k.val) % 4, Nat.mod_lt _ (by decide)⟩ r := by
  unfold closedSectorCoordinate firstHandleRay handleDirection
  rw [firstHandleRank]
  let k' := (4 - k.val) % 4
  change r.val • (Real.fourierChar (((k' : ℝ) + 1) / (4 * p + b : ℕ)) : ℂ) =
    r.val • (Circle.exp (2 * Real.pi / (4 * p + b : ℕ) * ((k' : ℝ) + 1)) : ℂ)
  rw [Real.fourierChar_apply']
  have hAngle : 2 * Real.pi * (((k' : ℝ) + 1) / (4 * p + b : ℕ)) =
      2 * Real.pi / (4 * p + b : ℕ) * ((k' : ℝ) + 1) := by ring
  rw [hAngle]

/-- An actual centered chart for the literal first handle loops of every
positive-genus stock quotient. -/
theorem stockFirstHandle_crossAt (p b : ℕ) (hp : 0 < p) :
    CrossAt (loopOfArc p b (Or.inl hp) (.a ⟨0, hp⟩) rfl).trace
      (loopOfArc p b (Or.inl hp) (.b ⟨0, hp⟩) rfl).trace
      (vertex p b (Or.inl hp) none) := by
  let hv : 1 ≤ p ∨ 1 ≤ b := Or.inl hp
  obtain ⟨U, hU, hMem, hUK⟩ := exists_open_subset_closedVertex_carrier p b hv
  obtain ⟨E, hE⟩ := exists_closedVertex_compactSectorHomeomorph p b hv
  let x : ClosedVertexParameters p b := ⟨⟨base p b hv, label_base p b hv⟩, 0, 0⟩
  have hx : closedVertexProjection p b x = vertex p b hv none := by
    simp [x, closedVertexProjection, vertex, representative, cornerPoint]
  let a : range (closedVertexProjection p b) := ⟨closedVertexProjection p b x, mem_range_self x⟩
  have ha : (E a).val = 0 :=
    (hE x).trans (by simp [x, closedVertexCoordinates, closedSectorCoordinate])
  have hball : ball (0 : ℂ) 1 ⊆ range (closedVertexCoordinates p b) := by
    rw [closedVertexCoordinates_range p b hv]
    exact ball_subset_closedBall
  obtain ⟨c, hc, hCoords⟩ := exists_openChart_of_carrier_homeomorph E hU isOpen_ball hUK
    hball a (by rwa [show a.val = vertex p b hv none from hx]) (by rw [ha]; exact mem_ball_self zero_lt_one)
  have ha' : a.val = vertex p b hv none := hx
  have hCenter : c a.val = 0 := by
    obtain ⟨h, hh⟩ := hCoords a.val hc
    exact hh.trans ha
  let S := firstHandleRadialCoordinates (4 * p + b) (by omega)
  let L := Complex.equivRealProdCLM.toHomeomorph
  let chart := c.trans (S.trans L).toOpenPartialHomeomorph
  have hSource (z : Model p b) : z ∈ chart.source ↔ z ∈ c.source := by
    simp [chart]
  have hApply (z : Model p b) : chart z = ((S (c z)).re, (S (c z)).im) := rfl
  have hA : mate p b (position (.a ⟨0, hp⟩)) = H p b ⟨0, hp⟩ 2 :=
    mate_H p b ⟨0, hp⟩ 0
  have hB : mate p b (position (.b ⟨0, hp⟩)) = H p b ⟨0, hp⟩ 3 :=
    mate_H p b ⟨0, hp⟩ 1
  have hUnequal (i j : Fin 4) (h : i ≠ j) :
      H p b ⟨0, hp⟩ i ≠ H p b ⟨0, hp⟩ j := by
    intro he
    apply h
    apply Fin.ext
    have he' := congrArg Fin.val he
    simpa [orientableHandlePosition_val] using he'
  have hNeA : mate p b (position (.a ⟨0, hp⟩)) ≠ position (.a ⟨0, hp⟩) := by
    rw [hA]; exact hUnequal 2 0 (by decide)
  have hNeB : mate p b (position (.b ⟨0, hp⟩)) ≠ position (.b ⟨0, hp⟩) := by
    rw [hB]; exact hUnequal 3 1 (by decide)
  refine ⟨chart, (hSource _).mpr (ha' ▸ hc), ?_, ?_⟩
  · rw [← ha', hApply, hCenter]
    simp [S]
  · intro z hz
    obtain ⟨hzK, hzC⟩ := hCoords z ((hSource _).mp hz)
    have hNorm : ‖c z‖ ≤ 1 := by
      rw [hzC]
      exact mem_closedBall_zero_iff.mp
        ((closedVertexCoordinates_range p b hv).subset (E ⟨z, hzK⟩).property)
    have hAxes := firstHandleRadialCoordinates_axes (4 * p + b) (by omega) (c z) hNorm
    have haTrace := centralTrace_coordinate_iff p b hv (.a ⟨0, hp⟩) hNeA
      (label_H p b ⟨0, hp⟩ 0) (hA.symm ▸ label_H p b ⟨0, hp⟩ 2) rfl E hE ⟨z, hzK⟩
    have hbTrace := centralTrace_coordinate_iff p b hv (.b ⟨0, hp⟩) hNeB
      (label_H p b ⟨0, hp⟩ 1) (hB.symm ▸ label_H p b ⟨0, hp⟩ 3) rfl E hE ⟨z, hzK⟩
    rw [hApply]
    constructor
    · rw [haTrace]
      change (∃ r : unitInterval,
        (E ⟨z, hzK⟩).val = closedSectorCoordinate p b (H p b ⟨0, hp⟩ 0) r 1 ∨
        (E ⟨z, hzK⟩).val = closedSectorCoordinate p b (mate p b (position (.a ⟨0, hp⟩))) r 1) ↔ _
      rw [hA, ← hzC]
      simp only [firstHandleSectorCoordinate]
      exact hAxes.1.symm
    · rw [hbTrace]
      change (∃ r : unitInterval,
        (E ⟨z, hzK⟩).val = closedSectorCoordinate p b (H p b ⟨0, hp⟩ 1) r 1 ∨
        (E ⟨z, hzK⟩).val = closedSectorCoordinate p b (mate p b (position (.b ⟨0, hp⟩))) r 1) ↔ _
      rw [hB, ← hzC]
      simp only [firstHandleSectorCoordinate]
      exact (exists_congr fun _ => or_comm).trans hAxes.2.symm

end WP.Topology.CanonicalOrientableBoundary
