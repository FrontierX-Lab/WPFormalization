import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalNormalizedContourAllRoots

/-! Joint evaluations of the original rerooted continuous path, including
finite requests spanning its contour seam. -/

noncomputable section
set_option autoImplicit false

open Set Finset MeasureTheory
open scoped unitInterval

namespace WP.V5.Brownian.MeasuredReroot

open WP.V5.Brownian.TangentCoding

/-- The tagged matrix statement applies to any finite collection of
physical times, with repeated labels and any prescribed root. -/
theorem normalizedExcursionRadialBridgeLaw_finite_distances {α : Type*} [Finite α]
    (t : α → I) (ht : ∀ j, (t j : ℝ) < 1) (r : I) (hr : (r : ℝ) < 1) :
    normalizedExcursionRadialBridgeLaw.toMeasure.map (contourDistanceMatrix t) =
      normalizedExcursionRadialBridgeLaw.toMeasure.map
        (contourDistanceMatrix (relativeContourTime r ∘ t)) := by
  classical
  let : Fintype α := Fintype.ofFinite α
  let third : I := ⟨1 / 3, by norm_num, by norm_num⟩
  let twoThirds : I := ⟨2 / 3, by norm_num, by norm_num⟩
  let Q : Finset I := {0, third, twoThirds}
  let U : Finset I := (Finset.univ.image t) ∪ insert r Q
  have h01 : (0 : I) ≠ third := by
    intro h
    have h' := congrArg (fun v : I => (v : ℝ)) h
    norm_num [third] at h'
  have h02 : (0 : I) ≠ twoThirds := by
    intro h
    have h' := congrArg (fun v : I => (v : ℝ)) h
    norm_num [twoThirds] at h'
  have h12 : third ≠ twoThirds := by
    intro h
    have h' := congrArg (fun v : I => (v : ℝ)) h
    norm_num [third, twoThirds] at h'
  have hQ : Q.card = 3 := by simp [Q, h01, h02, h12]
  have hLower : 3 ≤ U.card := by
    rw [← hQ]
    exact Finset.card_le_card (fun i hi => Finset.mem_union_right _ (Finset.mem_insert_of_mem hi))
  let n := U.card - 3
  have hCard : U.card = n + 3 := (Nat.sub_add_cancel hLower).symm
  let a := U.orderEmbOfFin hCard
  let index (v : I) (hv : v ∈ U) : Fin (n + 3) := (U.orderIsoOfFin hCard).symm ⟨v, hv⟩
  have hIndex (v : I) (hv : v ∈ U) : a (index v hv) = v := by
    change ((U.orderIsoOfFin hCard) ((U.orderIsoOfFin hCard).symm _)).val = _
    rw [OrderIso.apply_symm_apply]
  have hZero : (0 : I) ∈ U := Finset.mem_union_right _
    (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hZeroIndex : a 0 = 0 := le_antisymm ((a.monotone (Fin.zero_le (index 0 hZero))).trans
    (hIndex 0 hZero).le) (a 0).property.1
  have hBound (i : Fin (n + 3)) : (a i : ℝ) < 1 := by
    have h := U.orderEmbOfFin_mem hCard i
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
      change t j = a i at hj
      rw [← hj]
      exact ht j
    · rcases Finset.mem_insert.mp h with h | h
      · rw [h]; exact hr
      · simp only [Q, Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h | h
        · rw [h]; norm_num
        · rw [h]; norm_num [third]
        · rw [h]; norm_num [twoThirds]
  let v (j : α) := index (t j) (Finset.mem_union_left _
    (Finset.mem_image_of_mem t (Finset.mem_univ j)))
  let k := index r (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
  let R (M : Fin (n + 3) → Fin (n + 3) → ℝ) (i j : α) := M (v i) (v j)
  have hR : Measurable R :=
    measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j =>
      (measurable_pi_apply (v j)).comp (measurable_pi_apply (v i))
  have h := congrArg (Measure.map R)
    (normalizedExcursionRadialBridgeLaw_allRoots_distances n a a.strictMono hZeroIndex hBound k)
  rw [Measure.map_map hR (measurable_contourDistanceMatrix a),
    Measure.map_map hR (measurable_contourDistanceMatrix _)] at h
  have hV (j : α) : a (v j) = t j := hIndex _ _
  have hK : a k = r := hIndex _ _
  have hLeft : R ∘ contourDistanceMatrix a = contourDistanceMatrix t := by
    funext e i j
    change intervalLabelCost e (a (v i) : ℝ) (a (v j) : ℝ) = _
    rw [hV, hV]
    rfl
  have hRight : R ∘ contourDistanceMatrix (relativeContourTime (a k) ∘ a) =
      contourDistanceMatrix (relativeContourTime r ∘ t) := by
    funext e i j
    change intervalLabelCost e (relativeContourTime (a k) (a (v i)) : ℝ)
      (relativeContourTime (a k) (a (v j)) : ℝ) = _
    rw [hV, hV, hK]
    rfl
  rwa [hLeft, hRight] at h

private theorem complement_contourTime_coe (r : I) :
    (finiteContourRotationComplement r : ℝ) = 1 - (r : ℝ) := rfl

private theorem relativeContourTime_complement (r t : I) (ht : (t : ℝ) < 1) :
    relativeContourTime (relativeContourTime 0 r)
        (relativeContourTime (finiteContourRotationComplement r) t) = t := by
  apply Subtype.ext
  change Int.fract (Int.fract ((t : ℝ) - (finiteContourRotationComplement r : ℝ)) -
    Int.fract ((r : ℝ) - 0)) = (t : ℝ)
  rw [Int.fract_fract_sub_fract, complement_contourTime_coe]
  have h : (t : ℝ) - (1 - (r : ℝ)) - ((r : ℝ) - 0) = (t : ℝ) - 1 := by ring
  rw [h, Int.fract_sub_one, Int.fract_eq_self.mpr ⟨t.property.1, ht⟩]

private theorem normalized_recode_eval_is_distance (r t : I) (e : C(ℝ, ℝ))
    (he : e ∈ rootedUnitContourLifetimes) :
    recodeUnitContourLifetime r e t =
      intervalLabelCost e (relativeContourTime 0 r : ℝ)
        (relativeContourTime (finiteContourRotationComplement r) t : ℝ) := by
  rw [recodeUnitContourLifetime_apply_mem r t e he]
  change rotatedUnitContourLabels r (intervalLabelCost e r) t = _
  rw [rotatedUnitContourLabels_apply]
  change intervalLabelCost e (r : ℝ) (finiteContourRotate r t : ℝ) = _
  apply intervalLabelCost_eq_of_equalContourPhases e he
  · change Int.fract (r : ℝ) = Int.fract (Int.fract ((r : ℝ) - 0))
    rw [sub_zero, Int.fract_fract]
  · change Int.fract (if (r : ℝ) + t ≤ 1 then (r : ℝ) + t else (r : ℝ) + t - 1) =
      Int.fract (Int.fract ((t : ℝ) - (finiteContourRotationComplement r : ℝ)))
    rw [Int.fract_fract, complement_contourTime_coe]
    have h : (t : ℝ) - (1 - (r : ℝ)) = (r : ℝ) + t - 1 := by ring
    rw [h, Int.fract_sub_one]
    split
    · rfl
    · exact Int.fract_sub_one _

private theorem intervalLabelCost_from_zero (e : C(ℝ, ℝ))
    (he : e ∈ rootedUnitContourLifetimes) (t : I) :
    intervalLabelCost e 0 t = e (t : ℝ) := by
  change e 0 + e (t : ℝ) - 2 * sInf ((e : ℝ → ℝ) '' uIcc 0 (t : ℝ)) = e (t : ℝ)
  rw [uIcc_of_le t.property.1, he.1]
  have hZero : (0 : ℝ) ∈ (e : ℝ → ℝ) '' Icc 0 (t : ℝ) :=
    ⟨0, ⟨le_rfl, t.property.1⟩, he.1⟩
  have h : sInf ((e : ℝ → ℝ) '' Icc 0 (t : ℝ)) = 0 :=
    le_antisymm (csInf_le (isCompact_Icc.image e.continuous).bddBelow hZero)
      (le_csInf ⟨0, hZero⟩ fun _ hz => by
        obtain ⟨x, hx, rfl⟩ := hz
        exact he.2.2 x ⟨hx.1, hx.2.trans t.property.2⟩)
  rw [h]
  ring

/-- Every finite collection of evaluations on the half-open unit duration
has its original joint law under the full contour rerooting at any time. -/
theorem normalizedExcursionRadialBridgeLaw_recode_finite_evals {α : Type*} [Finite α]
    (r : I) (t : α → I) (ht : ∀ j, (t j : ℝ) < 1) :
    normalizedExcursionRadialBridgeLaw.toMeasure.map
        (fun e j => recodeUnitContourLifetime r e (t j : ℝ)) =
      normalizedExcursionRadialBridgeLaw.toMeasure.map (fun e j => e (t j : ℝ)) := by
  let a := relativeContourTime 0 r
  let b (j : α) := relativeContourTime (finiteContourRotationComplement r) (t j)
  let T : Option α → I := fun j => j.elim a b
  let read (M : Option α → Option α → ℝ) (j : α) := M none (some j)
  let μ := normalizedExcursionRadialBridgeLaw.toMeasure
  have hT (j : Option α) : (T j : ℝ) < 1 := by
    cases j with
    | none => exact relativeContourTime_lt_one 0 r
    | some k => exact relativeContourTime_lt_one _ (t k)
  have hr := relativeContourTime_lt_one 0 r
  have hRead : Measurable read :=
    measurable_pi_iff.mpr fun j => (measurable_pi_apply (some j)).comp (measurable_pi_apply none)
  have h := congrArg (Measure.map read)
    (normalizedExcursionRadialBridgeLaw_finite_distances T hT a hr)
  rw [Measure.map_map hRead (measurable_contourDistanceMatrix T),
    Measure.map_map hRead (measurable_contourDistanceMatrix _)] at h
  have hE : ∀ᵐ e ∂μ, e ∈ rootedUnitContourLifetimes := by
    filter_upwards [ae_endpoints_normalizedExcursionRadialBridgeLaw,
      ae_holder_normalizedExcursionRadialBridgeLaw] with e he hNon
    exact ⟨he.1, he.2, hNon.1⟩
  have hLeft (e : C(ℝ, ℝ)) (he : e ∈ rootedUnitContourLifetimes) :
      (fun j => recodeUnitContourLifetime r e (t j : ℝ)) =
        (read ∘ contourDistanceMatrix T) e := by
    funext j
    exact normalized_recode_eval_is_distance r (t j) e he
  have hRight (e : C(ℝ, ℝ)) (he : e ∈ rootedUnitContourLifetimes) :
      (read ∘ contourDistanceMatrix (relativeContourTime a ∘ T)) e = fun j => e (t j : ℝ) := by
    funext j
    change intervalLabelCost e (relativeContourTime a a : ℝ) (relativeContourTime a (b j) : ℝ) = _
    rw [relativeContourTime_self, relativeContourTime_complement r (t j) (ht j)]
    exact intervalLabelCost_from_zero e he (t j)
  exact (Measure.map_congr (hE.mono hLeft)).trans (h.trans (Measure.map_congr (hE.mono hRight)))

end WP.V5.Brownian.MeasuredReroot
