import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedContourTriangleLowerBound
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginJointArea
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginStrictTreeSection

/-! The original radius-two lower count bounds the defect of the
actual conditional area-time CDF in (75). -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

open Set MeasureTheory Filter ProbabilityTheory
open scoped UpperHalfPlane MatrixGroups ENNReal unitInterval

namespace WP.V5.Brownian.BC

open Classical.ConditionalTransport Common WP.V5.Brownian.BC.Geometry FiniteWPAreaLaw
open WP.V5.Local WP.V5.Local.Representation

/-- Interval lower bounds for a probability kernel control both sides
of its uniform CDF defect by complementing intervals. -/
theorem raw_cdf_defect_le_of_interval_lower {Ω : Type*} [MeasurableSpace Ω]
    (q : Kernel Ω I) [IsMarkovKernel q] (ω : Ω) (r : ℝ) (hr : 0 ≤ r)
    (hLower : ∀ s u : I, (u:ℝ)-(s:ℝ)-r ≤ (q ω).real (Icc s u)) :
    cdfDefect q ω ≤ r := by
  unfold cdfDefect
  apply csSup_le (s := {b : ℝ | ∃ t : I, b = |(q ω).real (Iic t)-(t:ℝ)|}) ⟨_,0,rfl⟩
  rintro _ ⟨t,rfl⟩
  apply abs_le.mpr
  constructor
  · have hLo := hLower (0:I) t
    rw [show Icc (0:I) t = Iic t by
      ext x
      exact ⟨And.right,fun hx => ⟨bot_le,hx⟩⟩] at hLo
    change (t:ℝ)-0-r ≤ _ at hLo
    linarith only [hLo]
  · by_cases hT : (t:ℝ) < 1
    · apply le_of_forall_pos_le_add
      intro ε hε
      let δ := min ε ((1-(t:ℝ))/2)
      have hδ : 0 < δ := lt_min hε (by linarith only [hT])
      have hδε : δ ≤ ε := min_le_left _ _
      have hδt : δ ≤ (1-(t:ℝ))/2 := min_le_right _ _
      let a : I := ⟨(t:ℝ)+δ,by linarith only [t.property.1,hδ],by linarith only [hδt,hT]⟩
      have hat : t < a := by change (t:ℝ) < (t:ℝ)+δ; linarith only [hδ]
      have hDis : Disjoint (Iic t) (Icc a (1:I)) := by
        apply Set.disjoint_left.mpr
        exact fun _ hx hy => not_le_of_gt hat (hy.1.trans hx)
      have hMass : (q ω).real (Iic t) + (q ω).real (Icc a (1:I)) ≤ 1 := by
        rw [←measureReal_union hDis measurableSet_Icc]
        exact measureReal_le_one
      have hLo := hLower a (1:I)
      change 1-((t:ℝ)+δ)-r ≤ _ at hLo
      linarith only [hMass,hLo,hδε]
    · have ht : (t:ℝ) = 1 := le_antisymm t.property.2 (le_of_not_gt hT)
      linarith only [ht,hr,measureReal_le_one (μ := q ω) (s := Iic t)]

private theorem developedContourTime_mem_interval {a : I → ℝ} (ha : StrictMono a)
    {x : ℝ} {s u : I} (hx : x ∈ Icc (a s) (a u)) : developedContourTime a x ∈ Icc s u := by
  exact ⟨le_sSup hx.1,sSup_le (fun _ hy => ha.le_iff_le.mp (hy.trans hx.2))⟩

/-- The actual raw area-time law has uniform CDF defect at most the
original radius-two count error. The one geometric input is the exact
incidence of each original triangle in the specified abscissa interval. -/
theorem actual_fullAreaContourTimeKernel_cdfDefect_le_count_error
    {Ω : Type*} [MeasurableSpace Ω] (F : ClassicalFiniteGeometrySource)
    (tree : Ω → StrictFiniteTree 0) (hTree : Measurable tree)
    (abscissa : StrictFiniteTree 0 → I → ℝ) (hA : ∀ t, StrictMono (abscissa t))
    (hAbscissa : ∀ u, Measurable (fun t => abscissa t u)) (ω : Ω) :
    let t := tree ω
    let R := F.realize t
    let Γ := finiteCofiniteGroup F ∘ tree
    let hΓ := (measurable_finiteCofiniteGroup F).comp hTree
    let x (w : Ω × ℍ) := (((finiteOriginUnitFrame (tree w.1) (F.realize (tree w.1)))⁻¹) •
        finiteOriginLift F (tree w.1,w.2)).re
    let contourTime (w : Ω × ℍ) := developedContourTime (abscissa (tree w.1)) (x w)
    (∀ (s u : I) (v : Vertex (.inl t.val)),
      (∀ e : Edge (.inl t.val), finiteContourEdgeWithinTwo t.val v e →
        finiteContourEdgeFullyVisited t.val e s u) →
      ∀ᵐ z ∂triangleProbability,
        x (ω,R.geometry.atlas.chart v • z.val) ∈ Icc (abscissa t s) (abscissa t u)) →
    cdfDefect (fullAreaContourTimeKernel Γ hΓ contourTime) ω ≤
      (16*(contourStackHeight (decode t.val.1 t.val.2):ℝ)+2)/(2*(t.val.1.numLeaves:ℝ)) := by
  intro t R Γ hΓ x contourTime hIncidence
  let B := (finiteOriginUnitFrame t R)⁻¹
  let j : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
  let readout (q : OrbitSurface (Γ ω).val) := developedContourTime (abscissa t)
    ((B • finiteOriginLift F (t,originCuspSection R.cusps j q)).re)
  have hContour : Measurable contourTime :=
    (measurable_finiteOriginContourTime F abscissa (fun t => (hA t).monotone) hAbscissa).comp
      ((hTree.comp measurable_fst).prodMk measurable_snd)
  have hRead : Measurable readout := by
    change Measurable ((fun z : ℍ => contourTime (ω,z)) ∘ originCuspSection R.cusps j)
    exact (hContour.comp (measurable_const.prodMk measurable_id)).comp
      (measurable_originCuspSection R.cusps j)
  have hUp (z : ℍ) : contourTime (ω,z) = readout (projection (Γ ω).val z) := by
    let a := originCuspSection R.cusps j (projection (Γ ω).val z)
    have he : finiteOriginLift F (t,a) = finiteOriginLift F (t,z) := by
      apply finiteOriginLift_eq_of_mem_originSection F (t,a)
        (finiteOriginLift_mem_originSection F (t,z))
      exact (projection_finiteOriginLift F (t,z)).trans
        (projection_originCuspSection R.cusps j (projection (Γ ω).val z)).symm
    change developedContourTime (abscissa t) (B • finiteOriginLift F (t,z)).re =
      developedContourTime (abscissa t) (B • finiteOriginLift F (t,a)).re
    rw [he]
  let raw := fullAreaContourTimeKernel Γ hΓ contourTime
  let : IsMarkovKernel raw := fullAreaContourTimeKernel_isMarkov Γ hΓ contourTime hContour
  let d := 16*(contourStackHeight (decode t.val.1 t.val.2):ℝ)+2
  let N := (2:ℝ)*(t.val.1.numLeaves:ℝ)
  have hN : 0 < N := mul_pos (by norm_num) (Nat.cast_pos.mpr t.val.1.numLeaves_pos)
  change cdfDefect raw ω ≤ d/N
  apply raw_cdf_defect_le_of_interval_lower raw ω (d/N) (by dsimp only [d]; positivity)
  intro s u
  have hIncluded (v : Vertex (.inl t.val))
      (hV : ∀ e : Edge (.inl t.val), finiteContourEdgeWithinTwo t.val v e →
        finiteContourEdgeFullyVisited t.val e s u) :
      ∀ᵐ z ∂triangleProbability,
        readout (projection (Γ ω).val (R.geometry.atlas.chart v • z.val)) ∈ Icc s u := by
    filter_upwards [hIncidence s u v hV] with z hz
    rw [←hUp]
    exact developedContourTime_mem_interval (hA t) hz
  obtain ⟨k,hCount,hMass⟩ := strict_fullAreaContourTimeKernel_quantitative_of_radius_two_incidence
    F tree hΓ contourTime hContour ω s u readout hRead (Eventually.of_forall hUp) hIncluded
  have hMassReal : (k:ℝ)/N ≤ (raw ω).real (Icc s u) := by
    simpa [raw,N,measureReal_def,ENNReal.toReal_mul,ENNReal.toReal_inv,div_eq_inv_mul] using
      ENNReal.toReal_mono (measure_ne_top (raw ω) (Icc s u)) hMass
  apply (show (u:ℝ)-(s:ℝ)-d/N ≤ (k:ℝ)/N from ?_).trans hMassReal
  have hCount' : N*((u:ℝ)-(s:ℝ)) ≤ (k:ℝ)+d := by
    simpa only [d,N,add_assoc] using hCount
  apply (le_div_iff₀ hN).mpr
  rw [sub_mul,div_mul_cancel₀ _ hN.ne',mul_comm ((u:ℝ)-(s:ℝ)) N]
  linarith only [hCount']

end WP.V5.Brownian.BC
