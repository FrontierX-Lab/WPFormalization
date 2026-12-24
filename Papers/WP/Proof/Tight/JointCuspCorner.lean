import Papers.WP.Proof.Tight.JointCuspAxisTest
import Papers.WP.Proof.Local.GenuineCutModuli.ActualMixedPeripheralLength

/-! Strict length saving at a lifted corner, including boundary cycles. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.CuspCorner
open Set Function MeasureTheory External
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.CutTree WP.V5.Local.CuspLabels
open WP.V5.Local.MarkedReference WP.V5.Stage1.DisjointCarriers
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.BoundaryRelabelProposal WP.V5.Local.CoreMarking WP.V5.ActualCutFibre WP.V5.ReindexedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
open TightMoments WP.V5.Stage1.CoherentLift
open Protected CuspDefect CuspShore

open PrunedWeights WP.V5.Local.BorderedWP CuspAxisTest

open WP.V5.Local.BasedCarrier
open WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicModel.Axial.Uniqueness (axis_eq_shift mem_range_axis_iff)

lemma determinant (s t : ℝ) :
    let x := Real.cosh s
    let y := Real.cosh t
    let z := Real.cosh (s + t)
    1 + 2 * x * y * z - x ^ 2 - y ^ 2 - z ^ 2 = 0 := by
  dsimp only
  rw [Real.cosh_add]
  linear_combination (Real.cosh t ^ 2 - 1) * Real.cosh_sq_sub_sinh_sq s +
    Real.sinh s ^ 2 * Real.cosh_sq_sub_sinh_sq t

set_option maxHeartbeats 1200000 in
-- The Gram determinant factors into the two nonzero transverse factors.
theorem vertical (p q z : ℍ) (hp : p.re = z.re) (hq : q.re ≠ z.re) (hz : p ≠ z) :
    dist q z < dist q p + dist p z := by
  refine lt_of_le_of_ne (dist_triangle q p z) ?_
  intro h
  have he := determinant (dist q p) (dist p z)
  dsimp only at he
  rw [← h] at he
  have h₀ : (1 + 2 * Real.cosh (dist q p) * Real.cosh (dist p z) * Real.cosh (dist q z) -
      Real.cosh (dist q p) ^ 2 - Real.cosh (dist p z) ^ 2 - Real.cosh (dist q z) ^ 2) =
      (q.re - z.re) ^ 2 * (p.im ^ 2 - z.im ^ 2) ^ 2 /
        (4 * q.im ^ 2 * p.im ^ 2 * z.im ^ 2) := by
    rw [UpperHalfPlane.cosh_dist', UpperHalfPlane.cosh_dist', UpperHalfPlane.cosh_dist', hp]
    have h₁ := p.im_pos
    have h₂ := q.im_pos
    have h₃ := z.im_pos
    field_simp
    ring
  have h₁ : p.im ^ 2 ≠ z.im ^ 2 := by
    intro hi
    exact hz (UpperHalfPlane.ext_re_im hp (by nlinarith [p.im_pos, z.im_pos]))
  have h₂ := sub_ne_zero.mpr hq
  have h₃ := sub_ne_zero.mpr h₁
  rw [he] at h₀
  have hh := p.im_pos
  have hi := q.im_pos
  have hj := z.im_pos
  exact (ne_of_gt (by positivity : 0 < (q.re - z.re) ^ 2 * (p.im ^ 2 - z.im ^ 2) ^ 2 /
    (4 * q.im ^ 2 * p.im ^ 2 * z.im ^ 2))) h₀.symm

lemma normalize {R : SurfaceGroup} (a : PSLAxis R) :
    ∃ P : SL(2,ℝ), ∀ t, a.axis t = P • WP.Geometry.HyperbolicModel.Axial.axis t := by
  obtain ⟨A,hA⟩ := QuotientGroup.mk_surjective (a.deck : PSL2)
  have hAx : IsAxial (QuotientGroup.mk A : PSL2) := hA.symm ▸
    ⟨a.axis,a.isometry,a.period,a.period_pos,a.translates⟩
  have hHyper := (isAxial_mk_iff A).mp hAx
  have hMove (t : ℝ) : A • a.axis t = a.axis (t+a.period) := by
    change (QuotientGroup.mk A : PSL2) • a.axis t = _
    rw [hA,a.translates]
  obtain ⟨s,hs⟩ := axis_eq_shift A hHyper a.axis a.isometry a.period a.period_pos hMove
  let P := conjugator A hHyper * WP.Geometry.HyperbolicModel.Axial.diagonal s
  refine ⟨P,fun t => ?_⟩
  rw [hs]
  change conjugator A hHyper • WP.Geometry.HyperbolicModel.Axial.axis (t+s) =
    (conjugator A hHyper * WP.Geometry.HyperbolicModel.Axial.diagonal s) •
      WP.Geometry.HyperbolicModel.Axial.axis t
  rw [mul_smul,WP.Geometry.HyperbolicModel.Axial.diagonal_axis]

theorem strict {R : SurfaceGroup} (a : PSLAxis R) (p q z : ℍ)
    (hp : p ∈ Set.range a.axis) (hq : q ∉ Set.range a.axis) (hz : z ∈ Set.range a.axis)
    (hne : p ≠ z) : dist q z < dist q p + dist p z := by
  obtain ⟨P, hP⟩ := normalize a
  let f : ℍ → ℍ := fun x => P⁻¹ • x
  have hf : Isometry f := isometry_smul ℍ P⁻¹
  have hv (x : ℍ) : x ∈ Set.range a.axis ↔ (f x).re = 0 := by
    rw [← mem_range_axis_iff]
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨s, by rw [hP]; exact (inv_smul_smul P _).symm⟩
    rintro ⟨s, hs⟩
    exact ⟨s, by rw [hP, hs]; exact smul_inv_smul P _⟩
  have ht := vertical (f p) (f q) (f z) (((hv p).mp hp).trans ((hv z).mp hz).symm)
    (fun e => hq ((hv q).mpr (e.trans ((hv z).mp hz)))) (hf.injective.ne hne)
  simpa only [hf.dist_eq] using ht

lemma upper (a : PSL2) (p : ℍ) : physicalLength a ≤ dist p (a • p) :=
  csInf_le ⟨0, by rintro _ ⟨x, rfl⟩; exact dist_nonneg⟩ ⟨p, rfl⟩

theorem exchange {R : SurfaceGroup} (w : PSLAxis R) (a b k : PSL2) (p q : ℍ)
    (hp : p ∈ Set.range w.axis) (hq : q ∉ Set.range w.axis)
    (hz : a • k • q ∈ Set.range w.axis) (hne : p ≠ a • k • q) :
    physicalLength (a * k) + physicalLength (b * k⁻¹) <
      (dist p (k • q) + dist p (a • k • q)) + (dist p q + dist p (b • q)) := by
  have h₀ := upper (a * k) q
  rw [mul_smul] at h₀
  have h₁ := h₀.trans_lt (strict w p q _ hp hq hz hne)
  have h₂ := upper (b * k⁻¹) (k • q)
  rw [mul_smul, inv_smul_smul] at h₂
  have h₃ := h₂.trans (dist_triangle _ p _)
  rw [dist_comm (k • q) p] at h₃
  rw [dist_comm q p] at h₁
  linarith only [h₁, h₃]

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n}
  {A : Fin n → ℝ} (ρ : MarkedRepresentation P A)

lemma cycle (c : Cycle P) (a : Deck R.val) (h : c.val = referenceUnorientedWord a) :
    cycleLength (toMarkedClass ρ) c = physicalLength (ρ.val.hom a) := by
  change cycleLength (toMarkedClass ρ) c = referenceWordLength ρ (referenceUnorientedWord a)
  rw [← h]
  by_cases h₀ : ∃ j, boundary P j = c
  · obtain ⟨j, rfl⟩ := h₀
    rw [boundary_length]
    exact (original_mixed_peripheral_physicalLength ρ j).symm
  exact cycleLength_interior ρ c h₀

lemma reduce (m : ℕ) (a b : Deck R.val) (h : word P m b = word P m 1) :
    word P m (a * b) = word P m a := by
  apply Quot.sound
  exact Or.inr (Subgroup.Normal.conj_mem inferInstance _ ((word_one P m b).mp h) a)

theorem shorter (w : PSLAxis (markedImage ρ)) (a b k : Deck R.val) (p q : ℍ)
    (hp : p ∈ Set.range w.axis) (hq : q ∉ Set.range w.axis)
    (hz : ρ.val.hom a • ρ.val.hom k • q ∈ Set.range w.axis)
    (hne : p ≠ ρ.val.hom a • ρ.val.hom k • q)
    (c d : Cycle P) (hc : c.val = referenceUnorientedWord (a * k))
    (hd : d.val = referenceUnorientedWord (b * k⁻¹)) :
    cycleLength (toMarkedClass ρ) c + cycleLength (toMarkedClass ρ) d <
      (dist p (ρ.val.hom k • q) + dist p (ρ.val.hom a • ρ.val.hom k • q)) +
        (dist p q + dist p (ρ.val.hom b • q)) := by
  rw [cycle ρ c _ hc, cycle ρ d _ hd, map_mul, map_mul, map_inv]
  exact exchange w _ _ _ _ _ hp hq hz hne

end WP.V5.GenuineChildCut.CuspCorner
end
