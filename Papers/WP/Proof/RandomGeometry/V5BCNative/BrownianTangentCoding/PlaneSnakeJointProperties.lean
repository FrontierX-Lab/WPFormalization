import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.PlaneSnakeProperSource

/-! Joint Borel support of the original plane root and label fibre
identities, used when the plane source is carried by a larger coupling. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1600000

open Set Metric MeasureTheory ProbabilityTheory

namespace WP.V5.Brownian.TangentCoding

private abbrev PlaneSample := PlaneSnakeTransientLifetime × C(ℝ, ℝ)

theorem measurableSet_planeSnakeTreeLabels : MeasurableSet {p : PlaneSample |
    ∀ s t : ℝ, planeTreeSame p.1.val.val s t → p.2 s = p.2 t} := by
  obtain ⟨F, hClosed, hF⟩ := planeTreeSame_eq_union_closed
  let I (n : ℕ) := Icc (-(n : ℝ)) (n : ℝ)
  let lift (n : ℕ) (p : PlaneSample × (I n × I n)) : NonnegativeLifetimePath × (ℝ × ℝ) :=
    (⟨p.1.1.val.val, p.1.1.val.property.1⟩, ((p.2.1 : ℝ), (p.2.2 : ℝ)))
  let bad (n m k : ℕ) : Set (PlaneSample × (I n × I n)) :=
    {p | lift n p ∈ F m ∧ (1 : ℝ) / (k + 1) ≤ dist (p.1.2 p.2.1) (p.1.2 p.2.2)}
  have hLift (n : ℕ) : Continuous (lift n) := by
    have hX : Continuous (fun p : PlaneSample × (I n × I n) => p.1.1.val.val) := by fun_prop
    exact (hX.subtype_mk _).prodMk (by fun_prop)
  have hBad (n m k : ℕ) : IsClosed (bad n m k) := by
    have hDist : Continuous (fun p : PlaneSample × (I n × I n) => dist (p.1.2 p.2.1) (p.1.2 p.2.2)) := by
      fun_prop
    exact ((hClosed m).preimage (hLift n)).inter (isClosed_le continuous_const hDist)
  have hAll : {p : PlaneSample | ∀ s t : ℝ, planeTreeSame p.1.val.val s t → p.2 s = p.2 t} =
      (⋃ n, ⋃ m, ⋃ k, Prod.fst '' bad n m k)ᶜ := by
    ext p
    constructor
    · intro hp hFalse
      obtain ⟨n, hn⟩ := mem_iUnion.mp hFalse
      obtain ⟨m, hm⟩ := mem_iUnion.mp hn
      obtain ⟨k, ⟨⟨v, s, t⟩, hv, rfl⟩⟩ := mem_iUnion.mp hm
      have hMem : lift n (v, s, t) ∈ ⋃ j, F j := mem_iUnion.mpr ⟨m, hv.1⟩
      rw [← hF] at hMem
      have hEq := hp s t hMem
      have hDist := hv.2
      rw [hEq, dist_self] at hDist
      exact (not_le_of_gt (by positivity : 0 < (1 : ℝ) / (k + 1))) hDist
    · intro hp s t hSame
      by_contra hne
      obtain ⟨n, hn⟩ := exists_nat_ge (max |s| |t|)
      let s₀ : I n := ⟨s, abs_le.mp ((le_max_left _ _).trans hn)⟩
      let t₀ : I n := ⟨t, abs_le.mp ((le_max_right _ _).trans hn)⟩
      have hMarked : lift n (p, s₀, t₀) ∈ ⋃ j, F j := by rw [← hF]; exact hSame
      obtain ⟨m, hm⟩ := mem_iUnion.mp hMarked
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (dist_pos.mpr hne)
      exact hp (mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨m, mem_iUnion.mpr
        ⟨k, (p, s₀, t₀), ⟨hm, hk.le⟩, rfl⟩⟩⟩)
  rw [hAll]
  apply MeasurableSet.compl
  refine MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun k => ?_
  let _ : CompactSpace (I n) := isCompact_iff_compactSpace.mp isCompact_Icc
  exact (isClosedMap_fst_of_compactSpace _ (hBad n m k)).measurableSet

/-- One almost-sure joint event supplies both the zero root and every
literal lifetime-tree fibre identity on the original plane paths. -/
theorem planeSnakeLifetimeLabelLaw_ae_root_and_treeLabels (ν : ProbabilityMeasure PlaneSnakeTransientLifetime) :
    ∀ᵐ p : PlaneSample ∂(planeSnakeLifetimeLabelLaw ν).toMeasure, p.2 0 = 0 ∧
      ∀ s t : ℝ, planeTreeSame p.1.val.val s t → p.2 s = p.2 t := by
  let K : Kernel PlaneSnakeTransientLifetime C(ℝ, ℝ) := planeSnakeLabelKernel.comap Subtype.val measurable_subtype_coe
  let _ : IsMarkovKernel K := Kernel.IsMarkovKernel.comap _ measurable_subtype_coe
  change ∀ᵐ p : PlaneSample ∂ν.toMeasure ⊗ₘ K, p.2 0 = 0 ∧
    ∀ s t : ℝ, planeTreeSame p.1.val.val s t → p.2 s = p.2 t
  have hRoot : MeasurableSet {p : PlaneSample | p.2 0 = 0} :=
    measurableSet_eq_fun ((ContinuousMap.measurable_eval 0).comp measurable_snd) measurable_const
  refine (Measure.ae_compProd_iff (hRoot.inter measurableSet_planeSnakeTreeLabels)).mpr ?_
  exact ae_of_all _ fun X => (planeSnakeLabelKernel_ae_root_label X.val).and (planeSnakeLabelKernel_ae_treeLabels X.val)

end WP.V5.Brownian.TangentCoding
