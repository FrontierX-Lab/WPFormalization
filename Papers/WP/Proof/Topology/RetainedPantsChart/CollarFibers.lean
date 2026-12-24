import Papers.WP.Proof.Topology.RetainedPantsChart.CollarCoordinates

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Metric Function Topology
open scoped unitInterval

namespace WP.Topology.RetainedPantsChart
open LeanEval.Topology.ClassificationOfSurfaces
open LeanEval.Topology.ClassificationOfSurfaces.NormalForm
open WP.Topology.StandardOrientable
open WP.Topology.CanonicalOrientableBoundary
open WP.Topology.CanonicalOrientableBoundary.UniformMatching
open WP.Topology.PartialMatchingClassification

abbrev StockPants := Quot (OrientableRel 0 3)
private abbrev Disk := Complex.ClosedUnitDisc
private abbrev valid : 1 ≤ 0 ∨ 1 ≤ 3 := Or.inr (by decide)

private theorem stockArc_polar (j : Fin 3) (k : Fin 3) (t : I) :
    (matching 0 3).arc (B 0 3 j k) t =
      diskPolar (planarBoundaryBlockParameter 3 (by decide) j k t) 1 := by
  rw [diskPolar_unit_boundary]
  unfold FiniteSideMatching.arc
  congr 1
  rw [orientableBoundaryPosition_val, orientableBoundaryWord_length]
  simp [planarBoundaryBlockParameter]
  push_cast
  ring

private def collarQuarter (d : I) : I :=
  ⟨d.val / 4, div_nonneg d.property.1 (by norm_num), by linarith [d.property.2]⟩

private theorem collarQuarter_ne_zero {d : I} (hd : d ≠ 0) : collarQuarter d ≠ 0 := by
  intro h
  apply hd
  apply Subtype.ext
  have he := congrArg Subtype.val h
  change d.val / 4 = 0 at he
  change d.val = 0
  linarith

private theorem collarQuarter_ne_one (d : I) : collarQuarter d ≠ 1 := by
  intro h
  have he := congrArg Subtype.val h
  change d.val / 4 = 1 at he
  linarith [d.property.2]

@[simp] theorem collarRawPoint_depth_zero (j : Fin 3) (s : I) :
    collarRawPoint j s 0 = (matching 0 3).arc (B 0 3 j 1) s := by
  rw [stockArc_polar]
  have hf : freeIntervalDistance (collarLocalAngle s 0) = 0 := by
    change freeIntervalDistance (1 - 0 / 4 + (1 + 0 / 2) * s.val) = 0
    have h₀ := s.property.1
    have h₁ := s.property.2
    unfold freeIntervalDistance
    rw [max_eq_left (max_le (by linarith) (by linarith))]
  have hRadius : collarRadius s 0 = 1 := Subtype.ext (by
    change 1 - 0 / 4 + freeIntervalDistance (collarLocalAngle s 0) = 1
    rw [hf]
    norm_num)
  have hAngle : collarAngle j s 0 = planarBoundaryBlockParameter 3 (by decide) j 1 s := Subtype.ext (by
    simp [collarAngle, collarLocalAngle, planarBoundaryBlockParameter]
    <;> ring)
  rw [collarRawPoint, hRadius, hAngle]

/-- The left end of each transverse collar is on the first original c side. -/
theorem collarRawPoint_left (j : Fin 3) (d : I) :
    collarRawPoint j 0 d = (matching 0 3).arc (B 0 3 j 0) (unitInterval.symm (collarQuarter d)) := by
  rw [stockArc_polar]
  have hx : collarLocalAngle 0 d = 1 - d.val / 4 := by
    change 1 - d.val / 4 + (1 + d.val / 2) * 0 = _
    ring
  have hf : freeIntervalDistance (collarLocalAngle 0 d) = d.val / 4 := by
    rw [hx, freeIntervalDistance]
    have hi : max (1 - (1 - d.val / 4)) (1 - d.val / 4 - 2) = 1 - (1 - d.val / 4) :=
      max_eq_left (by linarith [d.property.1])
    rw [hi, max_eq_right (by linarith [d.property.1])]
    ring
  have hRadius : collarRadius 0 d = 1 := Subtype.ext (by
    change 1 - d.val / 4 + freeIntervalDistance (collarLocalAngle 0 d) = 1
    rw [hf]
    ring)
  have hAngle : collarAngle j 0 d = planarBoundaryBlockParameter 3 (by decide) j 0
      (unitInterval.symm (collarQuarter d)) := Subtype.ext (by
    simp [collarAngle, planarBoundaryBlockParameter, hx, collarQuarter]
    <;> ring)
  rw [collarRawPoint, hRadius, hAngle]

/-- The right end is on the paired c side, at its reversed parameter. -/
theorem collarRawPoint_right (j : Fin 3) (d : I) :
    collarRawPoint j 1 d = (matching 0 3).arc (B 0 3 j 2) (collarQuarter d) := by
  rw [stockArc_polar]
  have hx : collarLocalAngle 1 d = 2 + d.val / 4 := by
    change 1 - d.val / 4 + (1 + d.val / 2) * 1 = _
    ring
  have hf : freeIntervalDistance (collarLocalAngle 1 d) = d.val / 4 := by
    rw [hx, freeIntervalDistance]
    have hi : max (1 - (2 + d.val / 4)) (2 + d.val / 4 - 2) = 2 + d.val / 4 - 2 :=
      max_eq_right (by linarith [d.property.1])
    rw [hi, max_eq_right (by linarith [d.property.1])]
    ring
  have hRadius : collarRadius 1 d = 1 := Subtype.ext (by
    change 1 - d.val / 4 + freeIntervalDistance (collarLocalAngle 1 d) = 1
    rw [hf]
    ring)
  have hAngle : collarAngle j 1 d = planarBoundaryBlockParameter 3 (by decide) j 2 (collarQuarter d) :=
    Subtype.ext (by
      change (3 * (j.val : ℝ) + collarLocalAngle 1 d) / 9 = (3 * (j.val : ℝ) + 2 + d.val / 4) / (3 * 3)
      rw [hx]
      ring)
  rw [collarRawPoint, hRadius, hAngle]

def collarPoint (j : Fin 3) (s d : I) : StockPants := Quot.mk _ (collarRawPoint j s d)

theorem continuous_collarPoint (j : Fin 3) : Continuous (fun p : I × I => collarPoint j p.1 p.2) :=
  continuous_quot_mk.comp (continuous_collarRawPoint j)

@[simp] theorem collarPoint_depth_zero (j : Fin 3) (s : I) : collarPoint j s 0 = freeArc 0 3 j s := by
  unfold collarPoint freeArc
  rw [collarRawPoint_depth_zero]

theorem collarPoint_join (j : Fin 3) (d : I) : collarPoint j 0 d = collarPoint j 1 d := by
  unfold collarPoint
  rw [collarRawPoint_left, collarRawPoint_right]
  have hm : mate 0 3 (B 0 3 j 0) = B 0 3 j 2 := by rw [mate_B]; rfl
  have hn : mate 0 3 (B 0 3 j 0) ≠ B 0 3 j 0 := by
    rw [hm]
    intro h
    have hv := congrArg Fin.val h
    simp only [orientableBoundaryPosition_val] at hv
    omega
  apply (stockQuotient_eq_iff_normal 0 3 valid _ _).mpr
  exact Or.inr (Or.inl ⟨B 0 3 j 0, hn, unitInterval.symm (collarQuarter d), rfl,
    by
      change (matching 0 3).arc (B 0 3 j 2) (collarQuarter d) =
        (matching 0 3).arc (mate 0 3 (B 0 3 j 0)) (unitInterval.symm (unitInterval.symm (collarQuarter d)))
      rw [hm, unitInterval.symm_symm]⟩)

private theorem fiber_at_free_endpoints (j : Fin 3) (z : Disk)
    (h : Quot.mk (OrientableRel 0 3) z = freeArc 0 3 j 0) :
    z = collarRawPoint j 0 0 ∨ z = collarRawPoint j 1 0 := by
  obtain ⟨v, rfl, hv⟩ := exists_rawCorner_of_projection_eq 0 3 valid (B 0 3 j 1) h
  have hLabel := (cornerPoint_eq_iff 0 3 valid _ _).mp hv
  rcases corner_decomposition 0 3 v with ⟨i, k, _⟩ | ⟨i, k, rfl⟩
  · exact Fin.elim0 i
  fin_cases k
  · simp [label_B] at hLabel
  · have hi : i = j := by simpa [label_B] using hLabel
    subst i
    exact Or.inl (collarRawPoint_depth_zero j 0).symm
  · have hi : i = j := by simpa [label_B] using hLabel
    subst i
    right
    have hNext : next (B 0 3 j 1) = B 0 3 j 2 := next_B_inner 0 3 j (1 : Fin 2)
    rw [collarRawPoint_depth_zero, arc_join, ← next_eq_finRotate, hNext]
    apply congrArg (fun k : Fin 3 => (matching 0 3).arc (B 0 3 j k) 0)
    apply Fin.ext
    decide

/-- The paired endpoint is the only distinct raw point in a collar fiber. -/
theorem collarPoint_raw_fiber (j : Fin 3) (s d : I) (z : Disk)
    (h : collarPoint j s d = Quot.mk (OrientableRel 0 3) z) :
    ∃ t : I, EndpointFiber s t ∧ z = collarRawPoint j t d := by
  by_cases hd : d = 0
  · subst d
    rw [collarPoint_depth_zero] at h
    by_cases hs0 : s = 0
    · subst s
      rcases fiber_at_free_endpoints j z h.symm with h0 | h1
      · exact ⟨0, Or.inl rfl,h0⟩
      · exact ⟨1, Or.inr (Or.inl ⟨rfl,rfl⟩),h1⟩
    by_cases hs1 : s = 1
    · subst s
      rw [freeArc_join 0 3 valid] at h
      rcases fiber_at_free_endpoints j z h.symm with h0 | h1
      · exact ⟨0, Or.inr (Or.inr ⟨rfl,rfl⟩),h0⟩
      · exact ⟨1, Or.inl rfl,h1⟩
    have hf := (stockArc_interior_quotient_fiber 0 3 valid (B 0 3 j 1) s hs0 hs1 z).mp h
    rcases hf with h | ⟨hn, _⟩
    · exact ⟨s,Or.inl rfl,h.trans (collarRawPoint_depth_zero j s).symm⟩
    · exact (hn (by rw [mate_B]; rfl)).elim
  have hq₀ := collarQuarter_ne_zero hd
  have hq₁ := collarQuarter_ne_one d
  by_cases hs0 : s = 0
  · subst s
    rw [collarPoint, collarRawPoint_left] at h
    have hs := symm_off_endpoints (collarQuarter d) hq₀ hq₁
    rcases (stockArc_interior_quotient_fiber 0 3 valid (B 0 3 j 0) _ hs.1 hs.2 z).mp h with
      h | ⟨_,h⟩
    · exact ⟨0,Or.inl rfl,h.trans (collarRawPoint_left j d).symm⟩
    · rw [mate_B, unitInterval.symm_symm] at h
      exact ⟨1,Or.inr (Or.inl ⟨rfl,rfl⟩),h.trans (collarRawPoint_right j d).symm⟩
  by_cases hs1 : s = 1
  · subst s
    rw [collarPoint, collarRawPoint_right] at h
    rcases (stockArc_interior_quotient_fiber 0 3 valid (B 0 3 j 2) _ hq₀ hq₁ z).mp h with
      h | ⟨_,h⟩
    · exact ⟨1,Or.inl rfl,h.trans (collarRawPoint_right j d).symm⟩
    · rw [mate_B] at h
      exact ⟨0,Or.inr (Or.inr ⟨rfl,rfl⟩),h.trans (collarRawPoint_left j d).symm⟩
  have hr : ‖(collarRawPoint j s d).val‖ < 1 := by
    rw [collarRawPoint,norm_diskPolar]
    exact collarRadius_lt_one s d hs0 hs1 hd
  exact ⟨s,Or.inl rfl,(stockQuotient_eq_of_interior 0 3 valid hr h).symm⟩

theorem collarPoint_eq_iff (j : Fin 3) (s d t e : I) :
    collarPoint j s d = collarPoint j t e ↔ d = e ∧ EndpointFiber s t := by
  constructor
  · intro h
    obtain ⟨u,hu,hw⟩ := collarPoint_raw_fiber j s d _ h
    obtain ⟨hue,hed⟩ := collarRawPoint_eq j hw
    subst u
    exact ⟨hed.symm,hu⟩
  · rintro ⟨rfl,h⟩
    rcases h with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rfl
    · exact collarPoint_join j d
    · exact (collarPoint_join j d).symm

private theorem stockPairedArc_notMem_free (v : Corner 0 3) (s : I) (h0 : s ≠ 0) (h1 : s ≠ 1)
    (hv : mate 0 3 v ≠ v) :
    Quot.mk (OrientableRel 0 3) ((matching 0 3).arc v s) ∉ freeSideSet 0 3 := by
  intro he
  have he' : Quot.mk (OrientableRel 0 3) (sideCollarPoint 0 3 v s 0) ∈ freeSideSet 0 3 := by
    rwa [sideCollarPoint_zero]
  exact hv ((stockSideCollar_mem_freeSideSet_iff 0 3 valid v s 0 h0 h1).mp he').2

theorem collarPoint_mem_freeSideSet_iff (j : Fin 3) (s d : I) :
    collarPoint j s d ∈ freeSideSet 0 3 ↔ d = 0 := by
  constructor
  · intro h
    by_contra hd
    have hq₀ := collarQuarter_ne_zero hd
    have hq₁ := collarQuarter_ne_one d
    have hMate₀ : mate 0 3 (B 0 3 j 0) ≠ B 0 3 j 0 := by
      intro he
      rw [mate_B] at he
      change B 0 3 j 2 = B 0 3 j 0 at he
      have hv := congrArg Fin.val he
      simp only [orientableBoundaryPosition_val] at hv
      omega
    have hMate₂ : mate 0 3 (B 0 3 j 2) ≠ B 0 3 j 2 := by
      intro he
      rw [mate_B] at he
      change B 0 3 j 0 = B 0 3 j 2 at he
      have hv := congrArg Fin.val he
      simp only [orientableBoundaryPosition_val] at hv
      omega
    by_cases hs0 : s = 0
    · subst s
      rw [collarPoint,collarRawPoint_left] at h
      have hs := symm_off_endpoints (collarQuarter d) hq₀ hq₁
      exact stockPairedArc_notMem_free _ _ hs.1 hs.2 hMate₀ h
    by_cases hs1 : s = 1
    · subst s
      rw [collarPoint,collarRawPoint_right] at h
      exact stockPairedArc_notMem_free _ _ hq₀ hq₁ hMate₂ h
    obtain ⟨i,t,ht⟩ := mem_iUnion.mp h
    have hNorm := stockQuotient_norm_eq 0 3 valid ht
    change ‖((matching 0 3).arc (B 0 3 i 1) t).val‖ = ‖(collarRawPoint j s d).val‖ at hNorm
    rw [stockArc_norm,collarRawPoint,norm_diskPolar] at hNorm
    exact (collarRadius_lt_one s d hs0 hs1 hd).ne hNorm.symm
  · rintro rfl
    rw [collarPoint_depth_zero]
    exact mem_iUnion.mpr ⟨j,mem_range_self s⟩

end WP.Topology.RetainedPantsChart
