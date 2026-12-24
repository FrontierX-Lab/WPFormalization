import Papers.WP.Proof.Local.ConformalWitness.OriginalSmoothDomainConsumers
import Papers.WP.Proof.External.Classical.ActualScalarPlanarSard
import Papers.WP.Proof.Spectral.ActualJointEnergyTail
import Papers.WP.Proof.Topology.RetainedPantsChart.CollarCoordinates
import Papers.WP.Proof.Local.ConformalWitness.ModelDictionaryCandidate.PlanarCapping
import Papers.WP.Proof.Topology.RetainedPantsChart.PlanarNormalization
import Papers.WP.Proof.External.PlanarBoundaryCapping

/-! Extend the retained collar coordinates to any positive number of boundary circles. -/

noncomputable section
set_option autoImplicit false
open Set Metric Function Topology
open scoped unitInterval

namespace WP.Topology.PlanarCaps
open WP.Topology.PlanarJordanBridge WP.Topology.SimpleLoopPrimitive
open WP.Topology.StandardOrientable
open WP.Topology.CanonicalOrientableBoundary
open WP.Topology.PartialMatchingClassification
open LeanEval.Topology.ClassificationOfSurfaces

open WP.Topology.RetainedPantsChart
open private Disk freeIntervalDistance_nonneg freeIntervalDistance_le_iff collarLocalAngle_bounds
    from Papers.WP.Proof.Topology.RetainedPantsChart.CollarCoordinates
variable {b : ℕ}

private abbrev width (b : ℕ) : ℝ := 3 * ((b + 1 : ℕ) : ℝ)

private theorem width_pos (b : ℕ) : 0 < width b := by unfold width; positivity

private theorem collarAngle_bounds (j : Fin (b + 1)) (s d : I) :
    0 < (3 * (j.val : ℝ) + collarLocalAngle s d) / (width b) ∧
      (3 * (j.val : ℝ) + collarLocalAngle s d) / (width b) < 1 := by
  have hj₀ : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
  have hj₁ : (j.val : ℝ) + 1 ≤ ((b + 1 : ℕ) : ℝ) := by exact_mod_cast j.isLt
  obtain ⟨l, u⟩ := collarLocalAngle_bounds s d
  have hd := d.property.2
  refine ⟨div_pos (by linarith) (width_pos _), (div_lt_one (width_pos _)).mpr ?_⟩
  unfold width
  linarith

def collarAngle (j : Fin (b + 1)) (s d : I) : I :=
  ⟨_, (collarAngle_bounds j s d).1.le, (collarAngle_bounds j s d).2.le⟩

theorem collarAngle_pos (j : Fin (b + 1)) (s d : I) : 0 < (collarAngle j s d : ℝ) :=
  (collarAngle_bounds j s d).1

theorem collarAngle_lt_one (j : Fin (b + 1)) (s d : I) : (collarAngle j s d : ℝ) < 1 :=
  (collarAngle_bounds j s d).2

def collarRawPoint (j : Fin (b + 1)) (s d : I) : Disk := diskPolar (collarAngle j s d) (collarRadius
    s d)

theorem continuous_collarRawPoint (j : Fin (b + 1)) : Continuous (fun p : I × I => collarRawPoint j
    p.1 p.2) := by
  have hLoc : Continuous (fun p : I × I => collarLocalAngle p.1 p.2) := by
    unfold collarLocalAngle
    fun_prop
  have hA : Continuous (fun p : I × I => collarAngle j p.1 p.2) := by
    apply Continuous.subtype_mk
    change Continuous (fun p : I × I => (3 * (j.val : ℝ) + collarLocalAngle p.1 p.2) / (width b))
    exact (continuous_const.add hLoc).div_const _
  have hR : Continuous (fun p : I × I => collarRadius p.1 p.2) := by
    apply Continuous.subtype_mk
    change Continuous (fun p : I × I => 1 - p.2.val / 4 + freeIntervalDistance (collarLocalAngle
      p.1 p.2))
    unfold freeIntervalDistance
    fun_prop
  exact continuous_diskPolar.comp (hA.prodMk hR)

/-- Inverse depth expressed in the original polar coordinates. -/
def rawCollarHeight (j : Fin (b + 1)) (t r : I) : ℝ :=
  4 * (1 - r.val + freeIntervalDistance ((width b) * t.val - 3 * (j.val : ℝ)))

theorem rawCollarHeight_nonneg (j : Fin (b + 1)) (t r : I) : 0 ≤ rawCollarHeight j t r := by
  unfold rawCollarHeight
  linarith [r.property.2, freeIntervalDistance_nonneg ((width b) * t.val - 3 * (j.val : ℝ))]

theorem continuous_rawCollarHeight (j : Fin (b + 1)) : Continuous (fun p : I × I => rawCollarHeight
    j p.1 p.2) := by
  unfold rawCollarHeight freeIntervalDistance
  fun_prop

theorem rawCollarHeight_collar (j : Fin (b + 1)) (s d : I) :
    rawCollarHeight j (collarAngle j s d) (collarRadius s d) = d.val := by
  change 4 * (1 - (1 - d.val / 4 + freeIntervalDistance (collarLocalAngle s d)) +
      freeIntervalDistance ((width b) * ((3 * (j.val : ℝ) + collarLocalAngle s d) / (width b)) - 3
        * (j.val : ℝ))) = d.val
  rw [mul_div_cancel₀ _ (width_pos b).ne', add_sub_cancel_left]
  ring

theorem collarRawPoint_eq (j : Fin (b + 1)) {s d t e : I} (h : collarRawPoint j s d = collarRawPoint
    j t e) :
    s = t ∧ d = e := by
  have hc := diskPolar_eq_coords (collarAngle_pos j s d) (collarAngle_lt_one j s d)
    (collarRadius_pos s d) h
  have hde : d = e := Subtype.ext (by
    rw [← rawCollarHeight_collar j s d, ← rawCollarHeight_collar j t e, hc.1, hc.2])
  subst e
  have he := congrArg Subtype.val hc.1
  change (3 * (j.val : ℝ) + collarLocalAngle s d) / (width b) =
    (3 * (j.val : ℝ) + collarLocalAngle t d) / (width b) at he
  rw [div_left_inj' (width_pos b).ne'] at he
  have he' : (1 + d.val / 2) * s.val = (1 + d.val / 2) * t.val := by
    unfold collarLocalAngle at he
    linarith
  have hd : (1 + d.val / 2 : ℝ) ≠ 0 := by linarith [d.property.1]
  exact ⟨Subtype.ext (mul_left_cancel₀ hd he'),rfl⟩

/-- Any point passing the polar width bound has both inverse coordinates. -/
theorem exists_collar_coords (j : Fin (b + 1)) (t r : I) (h : rawCollarHeight j t r ≤ 1) :
    ∃ s d : I, collarAngle j s d = t ∧ collarRadius s d = r ∧ d.val = rawCollarHeight j t r := by
  let x := (width b) * t.val - 3 * (j.val : ℝ)
  let d : I := ⟨rawCollarHeight j t r, rawCollarHeight_nonneg j t r, h⟩
  have he : (d : ℝ) / 4 = 1 - r.val + freeIntervalDistance x := by
    change rawCollarHeight j t r / 4 = _
    unfold rawCollarHeight x
    ring
  have hxD : freeIntervalDistance x ≤ d.val / 4 := by linarith [r.property.2]
  obtain ⟨_, hl, hu⟩ := freeIntervalDistance_le_iff.mp hxD
  have hden : 0 < 1 + d.val / 2 := by linarith [d.property.1]
  let s : I := ⟨(x - (1 - d.val / 4)) / (1 + d.val / 2),
    div_nonneg (sub_nonneg.mpr hl) hden.le,
    (div_le_one hden).mpr (by linarith only [hu])⟩
  have hx : collarLocalAngle s d = x := by
    change 1 - d.val / 4 + (1 + d.val / 2) * ((x - (1 - d.val / 4)) / (1 + d.val / 2)) = x
    rw [mul_comm (1 + d.val / 2), div_mul_cancel₀ _ hden.ne']
    ring
  refine ⟨s,d,Subtype.ext ?_,Subtype.ext ?_,rfl⟩
  · change (3 * (j.val : ℝ) + collarLocalAngle s d) / (width b) = t.val
    rw [hx]
    unfold x
    rw [add_sub_cancel, mul_div_cancel_left₀ _ (width_pos b).ne']
  · change 1 - d.val / 4 + freeIntervalDistance (collarLocalAngle s d) = r.val
    rw [hx, he]
    ring


open LeanEval.Topology.ClassificationOfSurfaces
open LeanEval.Topology.ClassificationOfSurfaces.NormalForm
open WP.Topology.StandardOrientable
open WP.Topology.CanonicalOrientableBoundary
open WP.Topology.CanonicalOrientableBoundary.UniformMatching
open WP.Topology.PartialMatchingClassification

abbrev Polygon (b : ℕ) := Quot (OrientableRel 0 (b + 1))
private abbrev Disk := Complex.ClosedUnitDisc

private theorem stockArc_polar (j : Fin (b + 1)) (k : Fin 3) (t : I) :
    (matching 0 (b + 1)).arc (B 0 (b + 1) j k) t =
      diskPolar (planarBoundaryBlockParameter (b + 1) (Nat.succ_pos b) j k t) 1 := by
  rw [diskPolar_unit_boundary]
  unfold FiniteSideMatching.arc
  congr 1
  rw [orientableBoundaryPosition_val, orientableBoundaryWord_length]
  simp [planarBoundaryBlockParameter]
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

@[simp] theorem collarRawPoint_depth_zero (j : Fin (b + 1)) (s : I) :
    collarRawPoint j s 0 = (matching 0 (b + 1)).arc (B 0 (b + 1) j 1) s := by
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
  have hAngle : collarAngle j s 0 = planarBoundaryBlockParameter (b + 1) (Nat.succ_pos b) j 1 s :=
    Subtype.ext (by
    simp [width, collarAngle, collarLocalAngle, planarBoundaryBlockParameter]
    ring)
  rw [collarRawPoint, hRadius, hAngle]

/-- The left end of each transverse collar is on the first original c side. -/
theorem collarRawPoint_left (j : Fin (b + 1)) (d : I) :
    collarRawPoint j 0 d = (matching 0 (b + 1)).arc (B 0 (b + 1) j 0) (unitInterval.symm
      (collarQuarter d)) := by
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
  have hAngle : collarAngle j 0 d = planarBoundaryBlockParameter (b + 1) (Nat.succ_pos b) j 0
      (unitInterval.symm (collarQuarter d)) := Subtype.ext (by
    simp [width, collarAngle, planarBoundaryBlockParameter, hx, collarQuarter]
    )
  rw [collarRawPoint, hRadius, hAngle]

/-- The right end is on the paired c side, at its reversed parameter. -/
theorem collarRawPoint_right (j : Fin (b + 1)) (d : I) :
    collarRawPoint j 1 d = (matching 0 (b + 1)).arc (B 0 (b + 1) j 2) (collarQuarter d) := by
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
  have hAngle : collarAngle j 1 d = planarBoundaryBlockParameter (b + 1) (Nat.succ_pos b) j 2
    (collarQuarter d) :=
    Subtype.ext (by
      change (3 * (j.val : ℝ) + collarLocalAngle 1 d) / (width b) = (3 * (j.val : ℝ) + 2 + d.val /
        4) / (width b)
      rw [hx]
      ring)
  rw [collarRawPoint, hRadius, hAngle]

def collarPoint (j : Fin (b + 1)) (s d : I) : (Polygon b) := Quot.mk _ (collarRawPoint j s d)

theorem continuous_collarPoint (j : Fin (b + 1)) : Continuous (fun p : I × I => collarPoint j p.1
    p.2) :=
  continuous_quot_mk.comp (continuous_collarRawPoint j)

@[simp] theorem collarPoint_depth_zero (j : Fin (b + 1)) (s : I) : collarPoint j s 0 = freeArc 0
    (b + 1) j s := by
  unfold collarPoint freeArc
  rw [collarRawPoint_depth_zero]

theorem collarPoint_join (j : Fin (b + 1)) (d : I) : collarPoint j 0 d = collarPoint j 1 d := by
  unfold collarPoint
  rw [collarRawPoint_left, collarRawPoint_right]
  have hm : mate 0 (b + 1) (B 0 (b + 1) j 0) = B 0 (b + 1) j 2 := by rw [mate_B]; rfl
  have hn : mate 0 (b + 1) (B 0 (b + 1) j 0) ≠ B 0 (b + 1) j 0 := by
    rw [hm]
    intro h
    have hv := congrArg Fin.val h
    simp only [orientableBoundaryPosition_val] at hv
    omega
  apply (stockQuotient_eq_iff_normal 0 (b + 1) (Or.inr (Nat.succ_pos b)) _ _).mpr
  exact Or.inr (Or.inl ⟨B 0 (b + 1) j 0, hn, unitInterval.symm (collarQuarter d), rfl,
    by
      change (matching 0 (b + 1)).arc (B 0 (b + 1) j 2) (collarQuarter d) =
        (matching 0 (b + 1)).arc (mate 0 (b + 1) (B 0 (b + 1) j 0)) (unitInterval.symm
          (unitInterval.symm (collarQuarter d)))
      rw [hm, unitInterval.symm_symm]⟩)

private theorem fiber_at_free_endpoints (j : Fin (b + 1)) (z : Disk)
    (h : Quot.mk (OrientableRel 0 (b + 1)) z = freeArc 0 (b + 1) j 0) :
    z = collarRawPoint j 0 0 ∨ z = collarRawPoint j 1 0 := by
  obtain ⟨v, rfl, hv⟩ := exists_rawCorner_of_projection_eq 0 (b + 1) (Or.inr (Nat.succ_pos b)) (B 0
    (b + 1) j 1) h
  have hLabel := (cornerPoint_eq_iff 0 (b + 1) (Or.inr (Nat.succ_pos b)) _ _).mp hv
  rcases corner_decomposition 0 (b + 1) v with ⟨i, k, _⟩ | ⟨i, k, rfl⟩
  · exact Fin.elim0 i
  fin_cases k
  · simp [label_B] at hLabel
  · have hi : i = j := by simpa [label_B] using hLabel
    subst i
    exact Or.inl (collarRawPoint_depth_zero j 0).symm
  · have hi : i = j := by simpa [label_B] using hLabel
    subst i
    right
    have hNext : next (B 0 (b + 1) j 1) = B 0 (b + 1) j 2 := next_B_inner 0 (b + 1) j (1 : Fin 2)
    rw [collarRawPoint_depth_zero, arc_join, ← next_eq_finRotate, hNext]
    apply congrArg (fun k : Fin 3 => (matching 0 (b + 1)).arc (B 0 (b + 1) j k) 0)
    apply Fin.ext
    decide

/-- The paired endpoint is the only distinct raw point in a collar fiber. -/
theorem collarPoint_raw_fiber (j : Fin (b + 1)) (s d : I) (z : Disk)
    (h : collarPoint j s d = Quot.mk (OrientableRel 0 (b + 1)) z) :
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
      rw [freeArc_join 0 (b + 1) (Or.inr (Nat.succ_pos b))] at h
      rcases fiber_at_free_endpoints j z h.symm with h0 | h1
      · exact ⟨0, Or.inr (Or.inr ⟨rfl,rfl⟩),h0⟩
      · exact ⟨1, Or.inl rfl,h1⟩
    have hf := (stockArc_interior_quotient_fiber 0 (b + 1) (Or.inr (Nat.succ_pos b)) (B 0 (b + 1)
      j 1)
      s hs0 hs1 z).mp h
    rcases hf with h | ⟨hn, _⟩
    · exact ⟨s,Or.inl rfl,h.trans (collarRawPoint_depth_zero j s).symm⟩
    · exact (hn (by rw [mate_B]; rfl)).elim
  have hq₀ := collarQuarter_ne_zero hd
  have hq₁ := collarQuarter_ne_one d
  by_cases hs0 : s = 0
  · subst s
    rw [collarPoint, collarRawPoint_left] at h
    have hs := symm_off_endpoints (collarQuarter d) hq₀ hq₁
    rcases (stockArc_interior_quotient_fiber 0 (b + 1) (Or.inr (Nat.succ_pos b)) (B 0 (b + 1) j 0) _
      hs.1 hs.2 z).mp h with
      h | ⟨_,h⟩
    · exact ⟨0,Or.inl rfl,h.trans (collarRawPoint_left j d).symm⟩
    · rw [mate_B, unitInterval.symm_symm] at h
      exact ⟨1,Or.inr (Or.inl ⟨rfl,rfl⟩),h.trans (collarRawPoint_right j d).symm⟩
  by_cases hs1 : s = 1
  · subst s
    rw [collarPoint, collarRawPoint_right] at h
    rcases (stockArc_interior_quotient_fiber 0 (b + 1) (Or.inr (Nat.succ_pos b)) (B 0 (b + 1) j 2) _
      hq₀ hq₁ z).mp h with
      h | ⟨_,h⟩
    · exact ⟨1,Or.inl rfl,h.trans (collarRawPoint_right j d).symm⟩
    · rw [mate_B] at h
      exact ⟨0,Or.inr (Or.inr ⟨rfl,rfl⟩),h.trans (collarRawPoint_left j d).symm⟩
  have hr : ‖(collarRawPoint j s d).val‖ < 1 := by
    rw [collarRawPoint,norm_diskPolar]
    exact collarRadius_lt_one s d hs0 hs1 hd
  exact ⟨s,Or.inl rfl,(stockQuotient_eq_of_interior 0 (b + 1) (Or.inr (Nat.succ_pos b)) hr h).symm⟩

theorem collarPoint_eq_iff (j : Fin (b + 1)) (s d t e : I) :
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

private theorem stockPairedArc_notMem_free (v : Corner 0 (b + 1)) (s : I) (h0 : s ≠ 0) (h1 : s ≠ 1)
    (hv : mate 0 (b + 1) v ≠ v) :
    Quot.mk (OrientableRel 0 (b + 1)) ((matching 0 (b + 1)).arc v s) ∉ freeSideSet 0 (b + 1) := by
  intro he
  have he' : Quot.mk (OrientableRel 0 (b + 1)) (sideCollarPoint 0 (b + 1) v s 0) ∈ freeSideSet 0
    (b + 1) := by
    rwa [sideCollarPoint_zero]
  exact hv ((stockSideCollar_mem_freeSideSet_iff 0 (b + 1) (Or.inr (Nat.succ_pos b)) v s 0 h0 h1).mp
    he').2

theorem collarPoint_mem_freeSideSet_iff (j : Fin (b + 1)) (s d : I) :
    collarPoint j s d ∈ freeSideSet 0 (b + 1) ↔ d = 0 := by
  constructor
  · intro h
    by_contra hd
    have hq₀ := collarQuarter_ne_zero hd
    have hq₁ := collarQuarter_ne_one d
    have hMate₀ : mate 0 (b + 1) (B 0 (b + 1) j 0) ≠ B 0 (b + 1) j 0 := by
      intro he
      rw [mate_B] at he
      change B 0 (b + 1) j 2 = B 0 (b + 1) j 0 at he
      have hv := congrArg Fin.val he
      simp only [orientableBoundaryPosition_val] at hv
      omega
    have hMate₂ : mate 0 (b + 1) (B 0 (b + 1) j 2) ≠ B 0 (b + 1) j 2 := by
      intro he
      rw [mate_B] at he
      change B 0 (b + 1) j 0 = B 0 (b + 1) j 2 at he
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
    have hNorm := stockQuotient_norm_eq 0 (b + 1) (Or.inr (Nat.succ_pos b)) ht
    change ‖((matching 0 (b + 1)).arc (B 0 (b + 1) i 1) t).val‖ =
      ‖(collarRawPoint j s d).val‖ at hNorm
    rw [stockArc_norm,collarRawPoint,norm_diskPolar] at hNorm
    exact (collarRadius_lt_one s d hs0 hs1 hd).ne hNorm.symm
  · rintro rfl
    rw [collarPoint_depth_zero]
    exact mem_iUnion.mpr ⟨j,mem_range_self s⟩


open LeanEval.Topology.ClassificationOfSurfaces
open LeanEval.Topology.ClassificationOfSurfaces.NormalForm
open WP.Topology.StandardOrientable
open WP.Topology.CanonicalOrientableBoundary
open WP.Topology.CanonicalOrientableBoundary.UniformMatching
open WP.Topology.PartialMatchingClassification
open WP.Topology.PlanarJordanBridge WP.Topology.SimpleLoopPrimitive

abbrev UnitCircle := Metric.sphere (0 : ℂ) 1

private theorem circleParam_normalized (t : I) :
    circleParam (normalizeEndpoint t).val = circleParam t.val := by
  by_cases ht : t = 1
  · subst t
    simpa [normalizeEndpoint] using circleParam_closes
  · simp [normalizeEndpoint, ht]

private theorem circleParam_endpointFiber (s t : I) :
    circleParam s.val = circleParam t.val ↔ EndpointFiber s t := by
  constructor
  · intro he
    have hn : normalizeEndpoint s = normalizeEndpoint t := Subtype.ext <|
      circleParam_injOn ⟨(normalizeEndpoint s).property.1, (normalizeEndpoint_mem s).2⟩
        ⟨(normalizeEndpoint t).property.1, (normalizeEndpoint_mem t).2⟩ (by
          rwa [circleParam_normalized, circleParam_normalized])
    by_cases hs : s = 1 <;> by_cases ht : t = 1
    · exact Or.inl (hs.trans ht.symm)
    · have ht0 : t = 0 := by simpa [normalizeEndpoint, hs, ht] using hn.symm
      exact Or.inr (Or.inr ⟨hs,ht0⟩)
    · have hs0 : s = 0 := by simpa [normalizeEndpoint, hs, ht] using hn
      exact Or.inr (Or.inl ⟨hs0,ht⟩)
    · exact Or.inl (by simpa [normalizeEndpoint, hs, ht] using hn)
  · rintro (rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · rfl
    · change circleParam 0 = circleParam 1
      exact circleParam_closes
    · change circleParam 1 = circleParam 0
      exact circleParam_closes.symm

private theorem exists_circleParam (z : UnitCircle) : ∃ s : I, circleParam s.val = z := by
  obtain ⟨s, hs, he⟩ := circleParam_surjOn (mem_univ z)
  exact ⟨⟨s,hs⟩,he⟩

/-- The cylinder map induced by the genuine angular parameter on the stock quotient. -/
def collarCylinder (j : Fin (b + 1)) (p : UnitCircle × I) : (Polygon b) :=
  collarPoint j ((exists_circleParam p.1).choose) p.2

@[simp] theorem collarCylinder_circleParam (j : Fin (b + 1)) (s d : I) :
    collarCylinder j (circleParam s.val, d) = collarPoint j s d := by
  let z := circleParam s.val
  have hφ := (exists_circleParam z).choose_spec
  apply (collarPoint_eq_iff j _ _ _ _).mpr
  exact ⟨rfl, (circleParam_endpointFiber _ _).mp hφ⟩

private def cylinderParam (q : I × I) : UnitCircle × I := (circleParam q.1.val,q.2)

private theorem cylinderParam_quotient : IsQuotientMap cylinderParam := by
  have h₁ : Continuous (fun q : I × I => circleParam q.1.val) :=
    continuous_circleParam.comp (continuous_subtype_val.comp continuous_fst)
  have hC : Continuous cylinderParam := h₁.prodMk continuous_snd
  have hS : Surjective cylinderParam := by
    rintro ⟨z,d⟩
    obtain ⟨s,hs⟩ := exists_circleParam z
    exact ⟨(s,d), Prod.ext hs rfl⟩
  exact hC.isClosedMap.isQuotientMap hC hS

theorem continuous_collarCylinder (j : Fin (b + 1)) : Continuous (collarCylinder j) := by
  apply cylinderParam_quotient.continuous_iff.mpr
  have he : collarCylinder j ∘ cylinderParam = (fun p : I × I => collarPoint j p.1 p.2) :=
    funext (fun p => collarCylinder_circleParam j p.1 p.2)
  rw [he]
  exact continuous_collarPoint j

theorem collarCylinder_injective (j : Fin (b + 1)) : Injective (collarCylinder j) := by
  rintro ⟨x,d⟩ ⟨y,e⟩ h
  obtain ⟨s,hs⟩ := exists_circleParam x
  obtain ⟨t,ht⟩ := exists_circleParam y
  rw [← hs, ← ht] at h
  rw [collarCylinder_circleParam, collarCylinder_circleParam] at h
  obtain ⟨hde,hst⟩ := (collarPoint_eq_iff j s d t e).mp h
  exact Prod.ext (hs.symm.trans (((circleParam_endpointFiber s t).mpr hst).trans ht)) hde

/-- The collar with a strict depth bound, including the original free boundary. -/
def openCollar (j : Fin (b + 1)) (δ : ℝ) : Set (Polygon b) :=
  {x | ∃ s : UnitCircle, ∃ d : I, d.val < δ ∧ collarCylinder j (s,d) = x}

/-- The whole compact collar up to the specified transverse depth. -/
def closedCollar (j : Fin (b + 1)) (δ : ℝ) : Set (Polygon b) :=
  {x | ∃ s : UnitCircle, ∃ d : I, d.val ≤ δ ∧ collarCylinder j (s,d) = x}

theorem closedCollar_compact (j : Fin (b + 1)) (δ : ℝ) : IsCompact (closedCollar j δ) := by
  let B : Set (UnitCircle × I) := {p | p.2.val ≤ δ}
  have hB : IsClosed B := isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const
  have he : closedCollar j δ = collarCylinder j '' B := by
    ext x
    simp only [closedCollar, Set.mem_ofPred_eq, Set.mem_image, B, Prod.exists]
  rw [he]
  exact hB.isCompact.image (continuous_collarCylinder j)

theorem isOpen_openCollar (j : Fin (b + 1)) (δ : ℝ) (hδ : δ ≤ 1) : IsOpen (openCollar j δ) := by
  let F (p : I × I) : (Polygon b) := Quot.mk (OrientableRel 0 (b + 1)) (diskPolar p.1 p.2)
  have hP : IsQuotientMap (fun p : I × I => diskPolar p.1 p.2) :=
    continuous_diskPolar.isClosedMap.isQuotientMap continuous_diskPolar diskPolar_surjective
  have hF : IsQuotientMap F := isQuotientMap_quot_mk.comp hP
  have hPre : F ⁻¹' openCollar j δ = {p : I × I | rawCollarHeight j p.1 p.2 < δ} := by
    ext p
    rcases p with ⟨t,r⟩
    change (∃ s : UnitCircle, ∃ d : I,
      d.val < δ ∧ collarCylinder j (s,d) = Quot.mk (OrientableRel 0 (b + 1)) (diskPolar t r)) ↔
        rawCollarHeight j t r < δ
    constructor
    · rintro ⟨s,d,hd,hq⟩
      obtain ⟨s',hs'⟩ := exists_circleParam s
      rw [← hs', collarCylinder_circleParam] at hq
      obtain ⟨u,_,hu⟩ := collarPoint_raw_fiber j s' d _ hq
      have hcoords := diskPolar_eq_coords (collarAngle_pos j u d) (collarAngle_lt_one j u d)
        (collarRadius_pos u d) hu.symm
      rw [← hcoords.1,← hcoords.2,rawCollarHeight_collar]
      exact hd
    · intro h
      obtain ⟨s,d,hs,hr,hd⟩ := exists_collar_coords j t r (h.le.trans hδ)
      refine ⟨circleParam s.val,d,by rwa [hd],?_⟩
      rw [collarCylinder_circleParam,collarPoint,collarRawPoint,hs,hr]
  apply hF.isOpen_preimage.mp
  rw [hPre]
  exact isOpen_lt (continuous_rawCollarHeight j) continuous_const

theorem collarCylinder_at_zero (j : Fin (b + 1)) :
    Set.range (fun s : UnitCircle => collarCylinder j (s,0)) = freeCircleSet 0 (b + 1) j := by
  ext z
  constructor
  · rintro ⟨s,rfl⟩
    obtain ⟨s',rfl⟩ := exists_circleParam s
    exact ⟨s',((collarCylinder_circleParam j s' 0).trans (collarPoint_depth_zero j s')).symm⟩
  · rintro ⟨t,rfl⟩
    exact ⟨circleParam t.val,(collarCylinder_circleParam j t 0).trans (collarPoint_depth_zero j t)⟩

theorem collarCylinder_mem_freeSideSet_iff (j : Fin (b + 1)) (s : UnitCircle) (d : I) :
    collarCylinder j (s,d) ∈ freeSideSet 0 (b + 1) ↔ d = 0 := by
  obtain ⟨t,rfl⟩ := exists_circleParam s
  rw [collarCylinder_circleParam,collarPoint_mem_freeSideSet_iff]


open LeanEval.Topology.ClassificationOfSurfaces
open WP.Topology.StandardOrientable
open WP.Topology.CanonicalOrientableBoundary

local instance : T2Space (Polygon b) := orientable_quotient_t2 0 (b + 1) (Or.inr (Nat.succ_pos b))

def collarClosedCoordinates (j : Fin (b + 1)) : (UnitCircle × I) ≃ₜ closedCollar j 1 := by
  have hRange : Set.range (collarCylinder j) = closedCollar j 1 := by
    ext x
    change (∃ p : UnitCircle × I, collarCylinder j p = x) ↔
      ∃ s : UnitCircle, ∃ d : I, d.val ≤ 1 ∧ collarCylinder j (s,d) = x
    constructor
    · rintro ⟨⟨s,d⟩,he⟩
      exact ⟨s,d,d.property.2,he⟩
    · rintro ⟨s,d,_,he⟩
      exact ⟨(s,d),he⟩
  exact ((continuous_collarCylinder j).isClosedEmbedding (collarCylinder_injective
    j)).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr hRange)

@[simp] theorem collarClosedCoordinates_val (j : Fin (b + 1)) (p : UnitCircle × I) :
    (collarClosedCoordinates j p).val = collarCylinder j p := rfl

private def stretchDepth (d : I) : I :=
  ⟨(1 + d.val) / 2, by linarith [d.property.1], by linarith [d.property.2]⟩

private theorem continuous_stretchDepth : Continuous stretchDepth := by
  apply Continuous.subtype_mk
  exact (continuous_const.add continuous_subtype_val).div_const _

private theorem stretchDepth_injective : Injective stretchDepth := by
  intro x y h
  apply Subtype.ext
  have he := congrArg Subtype.val h
  change (1 + x.val) / 2 = (1 + y.val) / 2 at he
  linarith

private theorem stretchDepth_ge (d : I) : (1 / 2 : ℝ) ≤ (stretchDepth d : ℝ) := by
  change 1 / 2 ≤ (1 + d.val) / 2
  linarith [d.property.1]

open _root_.Classical in
/-- Push a free boundary to the mid-depth inside its original collar,
leaving the complement of the collar fixed. -/
def stretchStockCollar (j : Fin (b + 1)) (x : (Polygon b)) : (Polygon b) :=
  if hx : x ∈ closedCollar j 1 then
    let p := (collarClosedCoordinates j).symm ⟨x,hx⟩
    collarCylinder j (p.1,stretchDepth p.2)
  else x

theorem stretchStockCollar_on (j : Fin (b + 1)) (s : UnitCircle) (d : I) :
    stretchStockCollar j (collarCylinder j (s,d)) = collarCylinder j (s,stretchDepth d) := by
  have h : collarCylinder j (s,d) ∈ closedCollar j 1 := ⟨s,d,d.property.2,rfl⟩
  rw [stretchStockCollar, dite_eq_left h]
  have he : (⟨collarCylinder j (s,d),h⟩ : closedCollar j 1) =
      collarClosedCoordinates j (s,d) := Subtype.ext rfl
  rw [he, Homeomorph.symm_apply_apply]

def halfDepth : I := ⟨1/2, by norm_num, by norm_num⟩

@[simp] theorem halfDepth_val : halfDepth.val = 1/2 := rfl

theorem stretchStockCollar_on_zero (j : Fin (b + 1)) (s : UnitCircle) :
    stretchStockCollar j (collarCylinder j (s,0)) = collarCylinder j (s,halfDepth) := by
  rw [stretchStockCollar_on]
  have he : stretchDepth 0 = halfDepth := by
    apply Subtype.ext
    change (1 + (0 : ℝ)) / 2 = 1/2
    norm_num
  rw [he]

theorem openCollar_subset_closedCollar (j : Fin (b + 1)) {r s : ℝ} (h : r ≤ s) :
    openCollar j r ⊆ closedCollar j s := by
  rintro x ⟨p,d,hd,he⟩
  exact ⟨p,d,hd.le.trans h,he⟩

theorem stretchStockCollar_eq_self (j : Fin (b + 1)) {x : (Polygon b)} (hx : x ∉ openCollar j 1) :
    stretchStockCollar j x = x := by
  by_cases h : x ∈ closedCollar j 1
  · obtain ⟨s,d,hd,rfl⟩ := h
    have he : d = 1 := Subtype.ext <| le_antisymm hd <| not_lt.mp fun h' => hx ⟨s,d,h',rfl⟩
    subst d
    have hOne : stretchDepth 1 = 1 := by
      apply Subtype.ext
      change (1 + (1 : ℝ)) / 2 = 1
      norm_num
    rw [stretchStockCollar_on,hOne]
  · rw [stretchStockCollar,dite_eq_right h]

theorem continuous_stretchStockCollar (j : Fin (b + 1)) : Continuous (stretchStockCollar j) := by
  let U := closedCollar j 1
  let V := (openCollar j 1)ᶜ
  have hU : IsClosed U := (closedCollar_compact j 1).isClosed
  have hV : IsClosed V := (isOpen_openCollar j 1 le_rfl).isClosed_compl
  have hCover : U ∪ V = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ openCollar j 1
    · exact Or.inl (openCollar_subset_closedCollar j le_rfl hx)
    · exact Or.inr hx
  have hOnU : ContinuousOn (stretchStockCollar j) U := by
    rw [continuousOn_iff_continuous_domRestrict]
    have he : U.domRestrict (stretchStockCollar j) =
        (fun p : UnitCircle × I => collarCylinder j (p.1,stretchDepth p.2)) ∘
          (collarClosedCoordinates j).symm := by
      funext x
      change stretchStockCollar j x.val = _
      rw [stretchStockCollar, dite_eq_left x.property]
      rfl
    rw [he]
    exact ((continuous_collarCylinder j).comp (continuous_fst.prodMk
      (continuous_stretchDepth.comp continuous_snd))).comp (collarClosedCoordinates
        j).symm.continuous
  have hOnV : ContinuousOn (stretchStockCollar j) V :=
    continuous_id.continuousOn.congr (fun _ hx => stretchStockCollar_eq_self j hx)
  exact continuousOn_univ.mp (hCover ▸ (hOnU.union_of_isClosed hOnV hU hV))

theorem stretchStockCollar_injective (j : Fin (b + 1)) : Injective (stretchStockCollar j) := by
  intro x y h
  by_cases hx : x ∈ closedCollar j 1
  · obtain ⟨s,d,_,rfl⟩ := hx
    rw [stretchStockCollar_on] at h
    by_cases hy : y ∈ closedCollar j 1
    · obtain ⟨t,e,_,rfl⟩ := hy
      rw [stretchStockCollar_on] at h
      have he := collarCylinder_injective j h
      have hst : s = t := congrArg Prod.fst he
      have hde : d = e := stretchDepth_injective (congrArg Prod.snd he)
      rw [hst,hde]
    · rw [stretchStockCollar,dite_eq_right hy] at h
      exact (hy ⟨s,stretchDepth d,(stretchDepth d).property.2,h⟩).elim
  · rw [stretchStockCollar,dite_eq_right hx] at h
    by_cases hy : y ∈ closedCollar j 1
    · obtain ⟨t,e,_,rfl⟩ := hy
      rw [stretchStockCollar_on] at h
      exact (hx ⟨t,stretchDepth e,(stretchDepth e).property.2,h.symm⟩).elim
    · rwa [stretchStockCollar,dite_eq_right hy] at h

theorem range_stretchStockCollar (j : Fin (b + 1)) :
    range (stretchStockCollar j) = (openCollar j (1/2))ᶜ := by
  ext x
  constructor
  · rintro ⟨w,rfl⟩
    by_cases hw : w ∈ closedCollar j 1
    · obtain ⟨s,d,_,rfl⟩ := hw
      rw [stretchStockCollar_on]
      rintro ⟨t,e,he,hh⟩
      have hde : e = stretchDepth d := congrArg Prod.snd (collarCylinder_injective j hh)
      exact (not_lt.mpr (stretchDepth_ge d)) (hde ▸ he)
    · rw [stretchStockCollar,dite_eq_right hw]
      exact fun h => hw (openCollar_subset_closedCollar j (by norm_num) h)
  · intro hx
    by_cases hx' : x ∈ closedCollar j 1
    · obtain ⟨s,d,_,rfl⟩ := hx'
      have h : (1 / 2 : ℝ) ≤ d.val := not_lt.mp fun h => hx ⟨s,d,h,rfl⟩
      let e : I := ⟨2 * d.val - 1, by linarith, by linarith [d.property.2]⟩
      have he : stretchDepth e = d := Subtype.ext (by
        change (1 + (2 * d.val - 1)) / 2 = d.val
        ring)
      exact ⟨collarCylinder j (s,e),by rw [stretchStockCollar_on,he]⟩
    · exact ⟨x,by rw [stretchStockCollar,dite_eq_right hx']⟩

/-- The outer complement of the inner closed collar is the image of the
original points after stretching, with the new frontier removed. -/
theorem closedCollar_eq_open_union_level (j : Fin (b + 1)) (δ : I) :
    closedCollar j δ.val = openCollar j δ.val ∪ range (fun s : UnitCircle => collarCylinder j
      (s,δ)) := by
  ext x
  constructor
  · rintro ⟨s,d,hd,rfl⟩
    by_cases h : d = δ
    · subst d
      exact Or.inr (mem_range_self s)
    · exact Or.inl ⟨s,d,lt_of_le_of_ne hd (fun h' => h (Subtype.ext h')),rfl⟩
  · rintro (⟨s,d,hd,he⟩ | ⟨s,rfl⟩)
    · exact ⟨s,d,hd.le,he⟩
    · exact ⟨s,δ,le_rfl,rfl⟩


open LeanEval.Topology.ClassificationOfSurfaces
open WP.Topology.StandardOrientable WP.Topology.CanonicalOrientableBoundary
open WP.Topology.PlanarJordanBridge


abbrev originalCapping : (Polygon b) → SphereRepresentative := planarCapping (b + 1) (Nat.succ_pos
    b)
abbrev originalCapCenter (j : Fin (b + 1)) : SphereRepresentative := planarCapCenter (b + 1)
    (Nat.succ_pos b) j

theorem originalCapping_continuous : Continuous (originalCapping (b := b)) :=
    continuous_planarCapping (b + 1) (Nat.succ_pos b)

theorem originalCapping_surjective : Surjective (originalCapping (b := b)) :=
    surjective_planarCapping (b + 1) (Nat.succ_pos b)

theorem originalCapCenter_injective : Injective (originalCapCenter (b := b)) :=
    planarCapCenter_injective (b + 1) (Nat.succ_pos b)

private theorem originalCapping_quotient : IsQuotientMap (originalCapping (b := b)) :=
  originalCapping_continuous.isClosedMap.isQuotientMap originalCapping_continuous
    originalCapping_surjective

private theorem cappingFiber_stays_in_layer (j : Fin (b + 1)) (s : UnitCircle) (d : I)
    (y : Polygon b)
    (he : originalCapping (collarCylinder j (s, d)) = originalCapping y) :
    ∃ t : UnitCircle, collarCylinder j (t, d) = y := by
  by_cases hd : d = 0
  · subst d
    have hx : collarCylinder j (s,0) ∈ freeCircleSet 0 (b + 1) j :=
      collarCylinder_at_zero j ▸ mem_range_self s
    have hcap := (planarCapping_eq_center_iff (b + 1) (Nat.succ_pos b) j _).mpr hx
    have hy := (planarCapping_eq_center_iff (b + 1) (Nat.succ_pos b) j y).mp (he.symm.trans hcap)
    rw [← collarCylinder_at_zero j] at hy
    exact hy
  · have hx : collarCylinder j (s,d) ∉ freeSideSet 0 (b + 1) := fun h =>
      hd ((collarCylinder_mem_freeSideSet_iff j s d).mp h)
    exact ⟨s,eq_of_planarCapping_eq_of_notMem_freeSideSet (b + 1) (Nat.succ_pos b) hx he⟩

def removedCap (j : Fin (b + 1)) : Set SphereRepresentative := originalCapping '' openCollar j (1/2)

def closedCap (j : Fin (b + 1)) : Set SphereRepresentative := originalCapping '' closedCollar j
    (1/2)

def retainedSphereRegion (j : Fin (b + 1)) : Set SphereRepresentative := (removedCap j)ᶜ

def capBoundaryPoint (j : Fin (b + 1)) (s : UnitCircle) : SphereRepresentative :=
  originalCapping (collarCylinder j (s,halfDepth))

def capBoundary (j : Fin (b + 1)) : Set SphereRepresentative := range (capBoundaryPoint j)

theorem continuous_capBoundaryPoint (j : Fin (b + 1)) : Continuous (capBoundaryPoint j) :=
  originalCapping_continuous.comp ((continuous_collarCylinder j).comp (continuous_id.prodMk
    continuous_const))

theorem capBoundaryPoint_injective (j : Fin (b + 1)) : Injective (capBoundaryPoint j) := by
  intro s t h
  have hN : collarCylinder j (s,halfDepth) ∉ freeSideSet 0 (b + 1) := by
    intro he
    have hh := (collarCylinder_mem_freeSideSet_iff j s halfDepth).mp he
    have hval := congrArg Subtype.val hh
    change (1/2 : ℝ) = 0 at hval
    norm_num at hval
  exact congrArg Prod.fst (collarCylinder_injective j
    (eq_of_planarCapping_eq_of_notMem_freeSideSet (b + 1) (Nat.succ_pos b) hN h))

theorem preimage_removedCap (j : Fin (b + 1)) :
    originalCapping ⁻¹' removedCap j = openCollar j (1/2) := by
  ext x
  constructor
  · rintro ⟨_,⟨s,d,hd,rfl⟩,he⟩
    obtain ⟨t,ht⟩ := cappingFiber_stays_in_layer j s d x he
    exact ⟨t,d,hd,ht⟩
  · intro hx
    exact mem_image_of_mem _ hx

theorem removedCap_open (j : Fin (b + 1)) : IsOpen (removedCap j) := by
  apply (originalCapping_quotient (b := b)).isOpen_preimage.mp
  rw [preimage_removedCap]
  exact isOpen_openCollar j _ (by norm_num)

theorem retainedSphereRegion_closed (j : Fin (b + 1)) : IsClosed (retainedSphereRegion j) :=
  (removedCap_open j).isClosed_compl

theorem retainedSphereRegion_compact (j : Fin (b + 1)) : IsCompact (retainedSphereRegion j) :=
  (retainedSphereRegion_closed j).isCompact

theorem closedCap_closed (j : Fin (b + 1)) : IsClosed (closedCap j) :=
  ((closedCollar_compact j _).image originalCapping_continuous).isClosed

private theorem closedCap_eq_union (j : Fin (b + 1)) : closedCap j = removedCap j ∪ capBoundary
    j := by
  unfold closedCap removedCap capBoundary
  have h : closedCollar j (1/2) = openCollar j (1/2) ∪
      range (fun s : UnitCircle => collarCylinder j (s,halfDepth)) :=
    closedCollar_eq_open_union_level j halfDepth
  rw [h, image_union, ← Set.range_comp]
  rfl

theorem capBoundary_subset_region (j : Fin (b + 1)) : capBoundary j ⊆ retainedSphereRegion j := by
  rintro _ ⟨s,rfl⟩ h
  change originalCapping (collarCylinder j (s,halfDepth)) ∈ removedCap j at h
  have h' : collarCylinder j (s,halfDepth) ∈ openCollar j (1/2) := by
    have hh : collarCylinder j (s,halfDepth) ∈ originalCapping ⁻¹' removedCap j := h
    rwa [preimage_removedCap] at hh
  obtain ⟨u,d,hd,he⟩ := h'
  have e : d = halfDepth := congrArg Prod.snd (collarCylinder_injective j he)
  subst d
  exact (lt_irrefl _ hd)

private theorem capBoundary_subset_closure_removed (j : Fin (b + 1)) :
    capBoundary j ⊆ closure (removedCap j) := by
  rintro _ ⟨s,rfl⟩
  let f (d : I) := originalCapping (collarCylinder j (s,d))
  have hCont : Continuous f := originalCapping_continuous.comp
    ((continuous_collarCylinder j).comp (continuous_const.prodMk continuous_id))
  have hNonempty : (Iio halfDepth).Nonempty := ⟨0,by change (0 : ℝ) < 1/2; norm_num⟩
  have hm : halfDepth ∈ closure (Iio halfDepth) := by
    rw [closure_Iio' hNonempty]
    exact self_mem_Iic
  apply closure_mono (t := removedCap j) (s := f '' Iio halfDepth) _
    (image_closure_subset_closure_image hCont (mem_image_of_mem _ hm))
  rintro _ ⟨d,hd,rfl⟩
  exact ⟨collarCylinder j (s,d),⟨s,d,hd,rfl⟩,rfl⟩

/-- The exact frontier of the compact complementary region is the actual mid-collar circle. -/
theorem frontier_retainedSphereRegion (j : Fin (b + 1)) :
    frontier (retainedSphereRegion j) = capBoundary j := by
  rw [frontier_eq_closure_inter_closure, (retainedSphereRegion_closed j).closure_eq]
  change retainedSphereRegion j ∩ closure ((removedCap j)ᶜᶜ) = capBoundary j
  rw [compl_compl]
  refine Subset.antisymm ?_ ?_
  · rintro x ⟨hr,hx⟩
    have hc : x ∈ closedCap j :=
      closure_minimal (fun _ h' => (closedCap_eq_union j).symm ▸ Or.inl h') (closedCap_closed j) hx
    exact ((closedCap_eq_union j) ▸ hc).resolve_left hr
  · intro x hx
    exact ⟨capBoundary_subset_region j hx, capBoundary_subset_closure_removed j hx⟩

theorem originalCapCenter_mem_removedCap (j : Fin (b + 1)) : originalCapCenter j ∈ removedCap
    j := by
  let s : UnitCircle := circleParam 0
  have hs : collarCylinder j (s,0) ∈ freeCircleSet 0 (b + 1) j := collarCylinder_at_zero j ▸
    mem_range_self s
  exact ⟨collarCylinder j (s,0), ⟨s,0,by change (0 : ℝ) < 1/2; norm_num,rfl⟩,
    (planarCapping_eq_center_iff (b + 1) (Nat.succ_pos b) j _).mpr hs⟩

theorem freeCircleSet_disjoint {j k : Fin (b + 1)} (h : j ≠ k) :
    Disjoint (freeCircleSet 0 (b + 1) j) (freeCircleSet 0 (b + 1) k) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨s, hs⟩ ⟨t, ht⟩
  exact h ((freeArc_eq_iff 0 (b + 1) (Or.inr (Nat.succ_pos b)) j k s t).mp (hs.trans ht.symm)).1

theorem originalCapCenter_notMem_closedCap {j k : Fin (b + 1)} (hk : k ≠ j) : originalCapCenter k ∉
    closedCap j := by
  rintro ⟨_,⟨s,d,_,rfl⟩,he⟩
  have hs := (planarCapping_eq_center_iff (b + 1) (Nat.succ_pos b) k (collarCylinder j (s,d))).mp he
  have hd := (collarCylinder_mem_freeSideSet_iff j s d).mp (mem_iUnion.mpr ⟨k,hs⟩)
  subst d
  have hs' : collarCylinder j (s,0) ∈ freeCircleSet 0 (b + 1) j := collarCylinder_at_zero j ▸
    mem_range_self s
  exact (Set.disjoint_left.mp (freeCircleSet_disjoint hk)) hs hs'

theorem originalCapCenter_mem_region_interior {j k : Fin (b + 1)} (hk : k ≠ j) :
    originalCapCenter k ∈ interior (retainedSphereRegion j) := by
  apply interior_maximal _ (closedCap_closed j).isOpen_compl
    (originalCapCenter_notMem_closedCap hk)
  exact compl_subset_compl.mpr (fun _ h => (closedCap_eq_union j).symm ▸ Or.inl h)


open WP.Topology.CanonicalOrientableBoundary
open LeanEval.Topology.ClassificationOfSurfaces (SphereRepresentative)

private def spherePlane (q : SphereRepresentative) : ({q}ᶜ : Set SphereRepresentative) ≃ₜ ℂ := by
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2+1) := ⟨by simp⟩
  let e := stereographic' 2 q
  let E : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).trans (ContinuousLinearEquiv.finTwoArrow
      ℝ ℝ)
  exact ((Homeomorph.setCongr (stereographic'_source q).symm).trans
    e.toHomeomorphSourceTarget).trans
    ((Homeomorph.setCongr (stereographic'_target q)).trans
      ((Homeomorph.Set.univ _).trans (E.toHomeomorph.trans
        Complex.equivRealProdCLM.symm.toHomeomorph)))

private abbrev sphereChartDomain (j : Fin (b + 1)) : Set SphereRepresentative := {originalCapCenter
    j}ᶜ

private theorem region_in_chart (j : Fin (b + 1)) : retainedSphereRegion j ⊆ sphereChartDomain
    j := by
  intro x hx h
  have he := mem_singleton_iff.mp h
  exact hx (he.symm ▸ originalCapCenter_mem_removedCap j)

private abbrev stereo (j : Fin (b + 1)) : sphereChartDomain j ≃ₜ ℂ := spherePlane (originalCapCenter
    j)

private def regionToSphereChart (j : Fin (b + 1)) (p : retainedSphereRegion j) : sphereChartDomain j
    :=
  ⟨p.val,region_in_chart j p.property⟩

private def regionToPlane (j : Fin (b + 1)) (p : retainedSphereRegion j) : ℂ :=
  stereo j (regionToSphereChart j p)

private theorem regionToPlane_continuous (j : Fin (b + 1)) : Continuous (regionToPlane j) :=
  (stereo j).continuous.comp (continuous_subtype_val.subtype_mk _)

private theorem regionToPlane_injective (j : Fin (b + 1)) : Injective (regionToPlane j) := by
  intro x y h
  exact Subtype.ext (congrArg (fun w : sphereChartDomain j => w.val) ((stereo j).injective h))

private def planarRegion (j : Fin (b + 1)) : Set ℂ := range (regionToPlane j)

private def sphereRegionToPlanar (j : Fin (b + 1)) : retainedSphereRegion j ≃ₜ planarRegion j := by
  letI : CompactSpace (retainedSphereRegion j) := isCompact_iff_compactSpace.mp
    (retainedSphereRegion_compact j)
  exact ((regionToPlane_continuous j).isClosedEmbedding (regionToPlane_injective
    j)).isEmbedding.toHomeomorph

private theorem planarRegion_compact (j : Fin (b + 1)) : IsCompact (planarRegion j) := by
  let : CompactSpace (retainedSphereRegion j) := isCompact_iff_compactSpace.mp
    (retainedSphereRegion_compact j)
  exact isCompact_range (regionToPlane_continuous j)

private theorem stereo_preimage_region (j : Fin (b + 1)) :
    stereo j ⁻¹' planarRegion j = Subtype.val ⁻¹' retainedSphereRegion j := by
  ext x
  constructor
  · rintro ⟨y,hy⟩
    have he : regionToSphereChart j y = x := (stereo j).injective hy
    change x.val ∈ retainedSphereRegion j
    rw [← he]
    exact y.property
  · intro hx
    change ∃ y : retainedSphereRegion j, regionToPlane j y = stereo j x
    exact ⟨⟨x.val,hx⟩,rfl⟩

private theorem stereo_preimage_frontier (j : Fin (b + 1)) :
    stereo j ⁻¹' frontier (planarRegion j) = Subtype.val ⁻¹' capBoundary j := by
  have hO : IsOpenMap (Subtype.val : sphereChartDomain j → SphereRepresentative) :=
    (isOpen_compl_singleton : IsOpen (sphereChartDomain j)).isOpenMap_subtype_val
  rw [(stereo j).isOpenMap.preimage_frontier_eq_frontier_preimage (stereo j).continuous,
    stereo_preimage_region, ← hO.preimage_frontier_eq_frontier_preimage continuous_subtype_val,
    frontier_retainedSphereRegion]

private theorem stereo_preimage_interior (j : Fin (b + 1)) :
    stereo j ⁻¹' interior (planarRegion j) = Subtype.val ⁻¹' interior (retainedSphereRegion j) := by
  have hO : IsOpenMap (Subtype.val : sphereChartDomain j → SphereRepresentative) :=
    (isOpen_compl_singleton : IsOpen (sphereChartDomain j)).isOpenMap_subtype_val
  rw [(stereo j).isOpenMap.preimage_interior_eq_interior_preimage (stereo j).continuous,
    stereo_preimage_region, ← hO.preimage_interior_eq_interior_preimage continuous_subtype_val]

private def planarBoundaryMap (j : Fin (b + 1)) : C(UnitCircle,ℂ) :=
  ⟨fun s => stereo j ⟨capBoundaryPoint j s,region_in_chart j (capBoundary_subset_region j
    (mem_range_self s))⟩,
    (stereo j).continuous.comp ((continuous_capBoundaryPoint j).subtype_mk _)⟩

private theorem planarBoundaryMap_injective (j : Fin (b + 1)) : Injective (planarBoundaryMap
    j) := by
  intro x y h
  exact capBoundaryPoint_injective j (congrArg (fun w : sphereChartDomain j => w.val) ((stereo
    j).injective h))

private theorem planarBoundaryMap_range (j : Fin (b + 1)) : range (planarBoundaryMap j) = frontier
    (planarRegion j) := by
  ext z
  obtain ⟨x,rfl⟩ := (stereo j).surjective z
  change (∃ y, planarBoundaryMap j y = stereo j x) ↔
    x ∈ stereo j ⁻¹' frontier (planarRegion j)
  rw [stereo_preimage_frontier]
  change (∃ y, planarBoundaryMap j y = stereo j x) ↔ x.val ∈ capBoundary j
  constructor
  · rintro ⟨s,hs⟩
    exact ⟨s,congrArg Subtype.val ((stereo j).injective hs)⟩
  · rintro ⟨s,h⟩
    exact ⟨s,congrArg (stereo j) (Subtype.ext h)⟩

private theorem planarRegion_interior_nonempty (j : Fin (b + 1)) : (interior (planarRegion
    j)).Nonempty := by
  let x := collarCylinder j (circleParam 0, 1)
  have hN : x ∉ freeSideSet 0 (b + 1) := by
    intro h
    exact one_ne_zero ((collarCylinder_mem_freeSideSet_iff j _ _).mp h)
  have h : originalCapping x ∈ interior (retainedSphereRegion j) := by
    apply interior_maximal _ (closedCap_closed j).isOpen_compl
    · rintro ⟨_, ⟨s,d,hd,rfl⟩,he⟩
      have hxy := eq_of_planarCapping_eq_of_notMem_freeSideSet (b + 1) (Nat.succ_pos b) hN he.symm
      have h1 : (1 : I) = d := congrArg Prod.snd (collarCylinder_injective j hxy)
      subst d
      change (1 : ℝ) ≤ 1/2 at hd
      norm_num at hd
    exact compl_subset_compl.mpr (fun _ h' => (closedCap_eq_union j).symm ▸ Or.inl h')
  let q : sphereChartDomain j := ⟨originalCapping x, region_in_chart j (interior_subset h)⟩
  refine ⟨stereo j q,?_⟩
  change q ∈ stereo j ⁻¹' interior (planarRegion j)
  rw [stereo_preimage_interior]
  exact h

/-- The retained spherical region has a closed disk chart matching its true frontier. -/
theorem exists_sphere_region_disk_chart (j : Fin (b + 1)) :
    ∃ e : retainedSphereRegion j ≃ₜ ClosedPantsDisk,
      ∀ p, p.val ∈ capBoundary j ↔ ‖(e p).val‖ = 1 := by
  obtain ⟨e,he⟩ := exists_planar_frontier_disk_chart (planarRegion j)
    (planarRegion_compact j) (planarRegion_interior_nonempty j) (planarBoundaryMap j)
    (planarBoundaryMap_injective j) (planarBoundaryMap_range j)
  refine ⟨(sphereRegionToPlanar j).trans e, fun p => ?_⟩
  rw [Homeomorph.trans_apply, ← he]
  change p.val ∈ capBoundary j ↔ regionToSphereChart j p ∈ stereo j ⁻¹' frontier (planarRegion j)
  rw [stereo_preimage_frontier]
  rfl


theorem stretch_on_other_circle {j k : Fin (b + 1)} (hk : k ≠ j) {x : (Polygon b)}
    (hx : x ∈ freeCircleSet 0 (b + 1) k) : stretchStockCollar j x = x := by
  apply stretchStockCollar_eq_self
  rintro ⟨s,d,_,rfl⟩
  have hd := (collarCylinder_mem_freeSideSet_iff j s d).mp (mem_iUnion.mpr ⟨k,hx⟩)
  subst d
  have hx' : collarCylinder j (s,0) ∈ freeCircleSet 0 (b + 1) j := by
    rw [← collarCylinder_at_zero]
    exact mem_range_self s
  exact (Set.disjoint_left.mp (freeCircleSet_disjoint hk)) hx hx'

def cappedStretch (j : Fin (b + 1)) (x : (Polygon b)) : SphereRepresentative :=
  originalCapping (stretchStockCollar j x)

theorem range_cappedStretch (j : Fin (b + 1)) : range (cappedStretch j) = retainedSphereRegion
    j := by
  have hcomp : cappedStretch j = originalCapping ∘ stretchStockCollar j := rfl
  rw [hcomp, Set.range_comp, range_stretchStockCollar]
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩ h
    exact hy ((Set.ext_iff.mp (preimage_removedCap j) y).mp h)
  · intro hx
    obtain ⟨y,rfl⟩ := originalCapping_surjective (b := b) x
    exact ⟨y,fun hy => hx ((Set.ext_iff.mp (preimage_removedCap j) y).mpr hy),rfl⟩


abbrev Boundary (b : ℕ) := freeSideSet 0 (b + 1)

private def freeComponents (j : Fin (b + 1)) : Set (Boundary b) := {x | x.val ∈ freeCircleSet 0 (b
    + 1) j}

private theorem freeComponents_eq_sigma_image (j : Fin (b + 1)) :
    freeComponents j = freeSideHomeomorph 0 (b + 1) (Or.inr (Nat.succ_pos b)) ''
      range (@Sigma.mk (Fin (b + 1)) (fun _ => AddCircle (1 : ℝ)) j) := by
  ext x
  constructor
  · intro hx
    let p : freeCircleSet 0 (b + 1) j := ⟨x.val,hx⟩
    let v := (freeCircleHomeomorph 0 (b + 1) (Or.inr (Nat.succ_pos b)) j).symm p
    refine ⟨⟨j,v⟩,mem_range_self v,Subtype.ext ?_⟩
    change (freeCircleHomeomorph 0 (b + 1) (Or.inr (Nat.succ_pos b)) j v).val = x.val
    exact congrArg Subtype.val ((freeCircleHomeomorph 0 (b + 1) (Or.inr (Nat.succ_pos b))
      j).apply_symm_apply p)
  · rintro ⟨_,⟨w,rfl⟩,rfl⟩
    exact (freeCircleHomeomorph 0 (b + 1) (Or.inr (Nat.succ_pos b)) j w).property

private theorem freeComponents_clopen (j : Fin (b + 1)) : IsClopen (freeComponents j) := by
  rw [freeComponents_eq_sigma_image]
  exact ⟨(freeSideHomeomorph 0 (b + 1) (Or.inr (Nat.succ_pos b))).isClosedMap _
    isClosed_range_sigmaMk,
    (freeSideHomeomorph 0 (b + 1) (Or.inr (Nat.succ_pos b))).isOpenMap _ isOpen_range_sigmaMk⟩

private theorem freeComponents_disjoint : Pairwise (fun j k : Fin (b + 1) => Disjoint
    (freeComponents j)
    (freeComponents k)) := by
  intro j k hjk
  apply Set.disjoint_left.mpr
  rintro x ⟨s,hs⟩ ⟨t,ht⟩
  exact hjk ((freeArc_eq_iff 0 (b + 1) (Or.inr (Nat.succ_pos b)) j k s t).mp (hs.trans ht.symm)).1

private theorem freeComponents_union : ⋃ j : Fin (b + 1), freeComponents j = univ := by
  apply eq_univ_of_forall
  intro x
  obtain ⟨j,hj⟩ := mem_iUnion.mp x.property
  exact mem_iUnion.mpr ⟨j,hj⟩

private theorem freeComponents_connected (j : Fin (b + 1)) : IsConnected (freeComponents j) := by
  rw [freeComponents_eq_sigma_image, ← Set.range_comp]
  exact isConnected_range ((freeSideHomeomorph 0 (b + 1) (Or.inr (Nat.succ_pos b))).continuous.comp
    continuous_sigmaMk)

/-- The physical boundary components of the original stock model. -/
def freeComponentIndex : ConnectedComponents (Boundary b) ≃ Fin (b + 1) :=
  ConnectedComponents.equivOfIsClopenOfIsConnected
    freeComponents_clopen freeComponents_disjoint freeComponents_union freeComponents_connected

theorem freeComponentIndex_of_mem (x : (Boundary b)) {j : Fin (b + 1)}
    (hx : x.val ∈ freeCircleSet 0 (b + 1) j) : freeComponentIndex (b := b) (ConnectedComponents.mk
      x) = j :=
  ConnectedComponents.equivOfIsClopenOfIsConnected_mk
      freeComponents_clopen freeComponents_disjoint freeComponents_union freeComponents_connected
        x hx


end WP.Topology.PlanarCaps

end

/-! Fill selected boundary circles of the polygon by the prescribed disks. -/

noncomputable section
set_option autoImplicit false

open Set Metric Function Topology
open scoped unitInterval

namespace WP.Topology.PlanarCaps
open WP.Topology.StandardOrientable WP.Topology.CanonicalOrientableBoundary
open LeanEval.Topology.ClassificationOfSurfaces
variable {b : ℕ}
local instance : T2Space (Polygon b) := orientable_quotient_t2 0 (b + 1) (Or.inr (Nat.succ_pos b))

abbrev ParameterDisk := {v : ℂ // ‖v‖ ≤ 1}
abbrev rim (j : Fin (b + 1)) := freeCircleSet 0 (b + 1) j
abbrev edge (j : Fin (b + 1)) (s : UnitCircle) := collarCylinder j (s, 0)

private theorem edge_mem (j : Fin (b + 1)) (s : UnitCircle) : edge j s ∈ rim j := by
  rw [rim, ← collarCylinder_at_zero]
  exact mem_range_self s

private def radial (s : UnitCircle) (t : I) : ParameterDisk :=
  ⟨(t : ℝ) • s.val, by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg t.property.1, mem_sphere_zero_iff_norm.mp
      s.property, mul_one]
    exact t.property.2⟩

private theorem radial_norm (s : UnitCircle) (t : I) : ‖(radial s t).val‖ = t.val := by
  change ‖(t : ℝ) • s.val‖ = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg t.property.1,
    mem_sphere_zero_iff_norm.mp s.property, mul_one]

private theorem radial_eq {s t : UnitCircle} {d e : I} :
    radial s d = radial t e ↔ d = e ∧ (d = 0 ∨ s = t) := by
  constructor
  · intro h
    have hd : d = e := Subtype.ext (by rw [← radial_norm s d, h, radial_norm])
    subst e
    refine ⟨rfl, or_iff_not_imp_left.mpr fun h0 ↦ ?_⟩
    exact Subtype.ext (smul_right_injective ℂ
      (show d.val ≠ 0 from fun hn ↦ h0 (Subtype.ext hn)) (congrArg Subtype.val h))
  · rintro ⟨rfl, rfl | rfl⟩
    · apply Subtype.ext
      simp [radial]
    · rfl

private theorem radial_onto (p : ParameterDisk) : ∃ s d, radial s d = p := by
  by_cases h : p.val = 0
  · refine ⟨WP.Topology.PlanarJordanBridge.circleParam 0, 0, Subtype.ext ?_⟩
    simp [radial, h]
  have hp := norm_pos_iff.mpr h
  let s : UnitCircle := ⟨‖p.val‖⁻¹ • p.val, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne'])⟩
  exact ⟨s, ⟨‖p.val‖, norm_nonneg _, p.property⟩, Subtype.ext (smul_inv_smul₀ hp.ne' _)⟩

def SameRim (S : Set (Fin (b + 1))) (x y : Polygon b) : Prop :=
  x = y ∨ ∃ k ∈ S, x ∈ rim k ∧ y ∈ rim k

private theorem rim_unique {S : Set (Fin (b + 1))} {x y : Polygon b} {k : Fin (b + 1)}
    (hk : k ∉ S) (hx : x ∈ rim k) (he : SameRim S x y) : x = y := by
  rcases he with h | ⟨j, hj, hx', _⟩
  · exact h
  · exact False.elim (disjoint_left.mp (freeCircleSet_disjoint
      (show k ≠ j from fun h ↦ hk (h.symm ▸ hj))) hx hx')

variable {X : Type} [TopologicalSpace X]

private theorem edge_injective (j : Fin (b + 1)) : Injective (edge j) :=
  fun _ _ h ↦ congrArg Prod.fst (collarCylinder_injective j h)

private theorem match_edge {D : ParameterDisk → X} (hD : IsClosedEmbedding D)
    {f : Polygon b → X} (hf : Continuous f) {j : Fin (b + 1)}
    (he : Injective (f ∘ edge j))
    (h : D '' {v | ‖v.val‖ = 1} = f '' rim j) :
    ∃ e : UnitCircle ≃ₜ UnitCircle, ∀ s, D (radial (e s) 1) = f (edge j s) := by
  have ht (s : UnitCircle) : ∃ t : UnitCircle, D (radial t 1) = f (edge j s) := by
    obtain ⟨p, hp, hp'⟩ := (Set.ext_iff.mp h _).mpr ⟨edge j s, edge_mem j s, rfl⟩
    obtain ⟨t, d, rfl⟩ := radial_onto p
    change ‖(radial t d).val‖ = 1 at hp
    rw [radial_norm] at hp
    have hd : d = 1 := Subtype.ext hp
    exact ⟨t, hd ▸ hp'⟩
  choose g hg using ht
  have hi : Injective g := by
    intro s t heq
    apply he
    change f (edge j s) = f (edge j t)
    rw [← hg, ← hg, heq]
  have hs : Surjective g := by
    intro t
    obtain ⟨x, hx, hxt⟩ := (Set.ext_iff.mp h _).mp ⟨radial t 1, radial_norm _ _, rfl⟩
    rw [rim, ← collarCylinder_at_zero] at hx
    obtain ⟨s, rfl⟩ := hx
    exact ⟨s, ((radial_eq.mp (hD.injective ((hg s).trans hxt))).2.resolve_left one_ne_zero)⟩
  have hcont : Continuous (fun s ↦ radial (g s) 1) := by
    apply hD.isEmbedding.continuous_iff.mpr
    have eq : D ∘ (fun s ↦ radial (g s) 1) = f ∘ edge j := funext hg
    rw [eq]
    exact hf.comp ((continuous_collarCylinder j).comp (continuous_id.prodMk continuous_const))
  have hgc : Continuous g := by
    apply IsEmbedding.subtypeVal.continuous_iff.mpr
    simpa [Function.comp_def, radial] using hcont.subtype_val
  let e := Equiv.ofBijective g ⟨hi, hs⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := e) hgc, hg⟩

private def hdpt (d : I) : I := ⟨d.val / 2, by linarith [d.property.1],
    by linarith [d.property.2]⟩

private def innerBand (j : Fin (b + 1)) (p : UnitCircle × I) :=
  collarCylinder j (p.1, hdpt p.2)

private theorem band_injective (j : Fin (b + 1)) : Injective (innerBand j) := by
  rintro ⟨s, d⟩ ⟨t, e⟩ h
  have he : (s, hdpt d) = (t, hdpt e) := collarCylinder_injective j h
  obtain ⟨rfl, hh⟩ := Prod.mk.inj he
  have h' : d.val / 2 = e.val / 2 := congrArg Subtype.val hh
  exact Prod.ext rfl (Subtype.ext (by change d.val = e.val; linarith))

private theorem band_paste (j : Fin (b + 1)) {x : Polygon b} {s : UnitCircle} {d : I}
    (h : stretchStockCollar j x = innerBand j (s, d)) : d = 1 ∧ x = edge j s := by
  have h' : innerBand j (s, d) ∉ openCollar j (1 / 2) := by
    rw [← h]
    exact (Set.ext_iff.mp (range_stretchStockCollar j) _).mp ⟨x, rfl⟩
  have hd : d = 1 := by
    have hh : ¬ d.val / 2 < 1 / 2 := fun hlt ↦ h' ⟨s, hdpt d, hlt, rfl⟩
    exact Subtype.ext (by change d.val = 1; linarith [d.property.2])
  subst d
  refine ⟨rfl, stretchStockCollar_injective j ?_⟩
  rw [h, edge, stretchStockCollar_on_zero]
  rfl

private theorem covers_polygon (j : Fin (b + 1)) (x : Polygon b) :
    (∃ y, stretchStockCollar j y = x) ∨ ∃ p, innerBand j p = x := by
  by_cases h : x ∈ openCollar j (1 / 2)
  · obtain ⟨s, d, hd, rfl⟩ := h
    let e : I := ⟨2 * d.val, by linarith [d.property.1], by linarith⟩
    have he : hdpt e = d := Subtype.ext (by change 2 * d.val / 2 = d.val; ring)
    exact Or.inr ⟨(s, e), congrArg (fun t ↦ collarCylinder j (s, t)) he⟩
  · exact Or.inl ((Set.ext_iff.mp (range_stretchStockCollar j) _).mpr h)

private theorem extend_band (j : Fin (b + 1)) (f : Polygon b → X) (hf : Continuous f)
    (D : ParameterDisk → X) (hD : Continuous D) (e : UnitCircle ≃ₜ UnitCircle)
    (hm : ∀ s, D (radial (e s) 1) = f (edge j s)) :
    ∃ g : Polygon b → X, Continuous g ∧
      (∀ x, g (stretchStockCollar j x) = f x) ∧
      (∀ s d, g (innerBand j (s, d)) = D (radial (e s) d)) := by
  let p := Sum.elim (stretchStockCollar j) (innerBand j)
  let q := Sum.elim f (fun st : UnitCircle × I ↦ D (radial (e st.1) st.2))
  have hc : Continuous p := by
    apply (continuous_stretchStockCollar j).sumElim
    apply (continuous_collarCylinder j).comp
    refine continuous_fst.prodMk ?_
    unfold hdpt
    fun_prop
  have hs : Surjective p := by
    intro x
    rcases covers_polygon j x with ⟨y, hy⟩ | ⟨z, hz⟩
    · exact ⟨Sum.inl y, hy⟩
    · exact ⟨Sum.inr z, hz⟩
  have hq : Continuous q := by
    apply hf.sumElim
    apply hD.comp
    unfold radial
    fun_prop
  have he : ∀ x y, p x = p y → q x = q y := by
    rintro (x | ⟨s, d⟩) (y | ⟨t, u⟩) h
    · exact congrArg f (stretchStockCollar_injective j h)
    · obtain ⟨rfl, rfl⟩ := band_paste j (x := x) (s := t) (d := u) h
      exact (hm t).symm
    · obtain ⟨rfl, rfl⟩ := band_paste j (x := y) (s := s) (d := d) h.symm
      exact hm s
    · exact congrArg (fun a ↦ q (Sum.inr a)) (band_injective j
        (show innerBand j (s, d) = innerBand j (t, u) from h))
  obtain ⟨a, ha⟩ := hs.hasRightInverse
  have hh : (q ∘ a) ∘ p = q := funext fun x ↦ he _ _ (ha _)
  have hp := hc.isClosedMap.isQuotientMap hc hs
  refine ⟨q ∘ a, hp.continuous_iff.mpr (hh.symm ▸ hq), ?_, ?_⟩
  · exact fun x ↦ congrFun hh (Sum.inl x)
  · exact fun s d ↦ congrFun hh (Sum.inr (s, d))

private theorem band_zero (j : Fin (b + 1)) (s : UnitCircle) : innerBand j (s, 0) = edge j s := by
  have h : hdpt 0 = 0 := Subtype.ext (by change (0 : ℝ) / 2 = 0; norm_num)
  exact congrArg (fun t ↦ collarCylinder j (s, t)) h

private theorem band_rim {s : UnitCircle} {d : I} {j k : Fin (b + 1)}
    (h : innerBand j (s, d) ∈ rim k) : d = 0 ∧ j = k := by
  have hh := (collarCylinder_mem_freeSideSet_iff j s (hdpt d)).mp (mem_iUnion.mpr ⟨k, h⟩)
  have hd : d = 0 := Subtype.ext (by
    have h' : d.val / 2 = 0 := congrArg Subtype.val hh
    change d.val = 0
    linarith)
  subst d
  refine ⟨rfl, Classical.byContradiction fun hk ↦ ?_⟩
  rw [band_zero] at h
  exact disjoint_left.mp (freeCircleSet_disjoint hk) (edge_mem j s) h

private theorem stretch_rim (j k : Fin (b + 1)) (x : Polygon b) :
    stretchStockCollar j x ∈ rim k ↔ k ≠ j ∧ x ∈ rim k := by
  by_cases hk : k = j
  · subst k
    simp only [ne_eq, not_true_eq_false, false_and, iff_false]
    intro h
    rw [rim, ← collarCylinder_at_zero] at h
    obtain ⟨s, hs⟩ := h
    have hn := (Set.ext_iff.mp (range_stretchStockCollar j) _).mp ⟨x, rfl⟩
    exact hn ⟨s, 0, by change (0 : ℝ) < 1 / 2; norm_num, hs⟩
  · constructor
    · intro h
      have he := stretchStockCollar_injective j (stretch_on_other_circle hk h)
      exact ⟨hk, he ▸ h⟩
    · exact fun h ↦ (stretch_on_other_circle hk h.2).symm ▸ h.2

private theorem add_disk {S : Set (Fin (b + 1))} {j : Fin (b + 1)} (hj : j ∉ S)
    (D : ParameterDisk → X) (hD : IsClosedEmbedding D)
    (f : Polygon b → X) (hf : Continuous f) (hker : ∀ x y, f x = f y ↔ SameRim S x y)
    (hseam : range f ∩ range D = D '' {v | ‖v.val‖ = 1})
    (hedge : D '' {v | ‖v.val‖ = 1} = f '' rim j) :
    ∃ g : Polygon b → X, Continuous g ∧ range g = range f ∪ range D ∧
      (∀ x y, g x = g y ↔ SameRim (insert j S) x y) ∧
      ∀ k, k ≠ j → ∀ x ∈ rim k, g x = f x := by
  have hi : Injective (f ∘ edge j) := fun _ _ h ↦
    edge_injective j (rim_unique hj (edge_mem _ _) ((hker _ _).mp h))
  obtain ⟨e, he⟩ := match_edge hD hf hi hedge
  obtain ⟨g, hg, ho, hn⟩ := extend_band j f hf D hD.continuous e he
  have hfix (k : Fin (b + 1)) (hk : k ≠ j) (x : Polygon b) (hx : x ∈ rim k) : g x = f x := by
    simpa only [stretch_on_other_circle hk hx] using ho x
  have hmixed (x : Polygon b) (s : UnitCircle) (d : I)
      (h : g (stretchStockCollar j x) = g (innerBand j (s, d))) :
      stretchStockCollar j x = innerBand j (s, d) := by
    rw [ho, hn] at h
    obtain ⟨p, hp, hp'⟩ := (Set.ext_iff.mp hseam _).mp
      ⟨⟨x, h⟩, mem_range_self (radial (e s) d)⟩
    have h1 : d = 1 := Subtype.ext (by rw [← radial_norm (e s) d, ← hD.injective hp']; exact hp)
    subst d
    have hx := rim_unique hj (edge_mem j s) ((hker _ _).mp (h.trans (he s)).symm)
    rw [← hx, edge, stretchStockCollar_on_zero]
    rfl
  refine ⟨g, hg, ?_, ?_, hfix⟩
  · apply Subset.antisymm
    · rintro _ ⟨x, rfl⟩
      rcases covers_polygon j x with ⟨y, rfl⟩ | ⟨⟨s, d⟩, rfl⟩
      · exact Or.inl ⟨y, (ho y).symm⟩
      · exact Or.inr ⟨_, (hn s d).symm⟩
    · rintro _ (⟨x, rfl⟩ | ⟨p, rfl⟩)
      · exact ⟨_, ho x⟩
      · obtain ⟨s, d, rfl⟩ := radial_onto p
        obtain ⟨t, rfl⟩ := e.surjective s
        exact ⟨_, hn t d⟩
  intro x y
  constructor
  · intro h
    rcases covers_polygon j x with ⟨x, rfl⟩ | ⟨⟨s, d⟩, rfl⟩ <;>
      rcases covers_polygon j y with ⟨y, rfl⟩ | ⟨⟨t, u⟩, rfl⟩
    · rw [ho, ho, hker] at h
      rcases h with rfl | ⟨k, hk, hx, hy⟩
      · exact Or.inl rfl
      have hne : k ≠ j := fun h' ↦ hj (h' ▸ hk)
      exact Or.inr ⟨k, mem_insert_of_mem _ hk, (stretch_rim j k x).mpr ⟨hne, hx⟩,
        (stretch_rim j k y).mpr ⟨hne, hy⟩⟩
    · exact Or.inl (hmixed x t u h)
    · exact Or.inl (hmixed y s d h.symm).symm
    · rw [hn, hn] at h
      obtain ⟨rfl, hd⟩ := radial_eq.mp (hD.injective h)
      rcases hd with rfl | hs
      · rw [band_zero, band_zero]
        exact Or.inr ⟨j, mem_insert _ _, edge_mem j s, edge_mem j t⟩
      · rw [e.injective hs]
        exact Or.inl rfl
  · rintro (rfl | ⟨k, hk, hx, hy⟩)
    · rfl
    rcases mem_insert_iff.mp hk with rfl | hk
    · rw [rim, ← collarCylinder_at_zero] at hx hy
      obtain ⟨s, rfl⟩ := hx
      obtain ⟨t, rfl⟩ := hy
      change g (edge _ s) = g (edge _ t)
      rw [← band_zero, ← band_zero, hn, hn]
      exact congrArg D (radial_eq.mpr ⟨rfl, Or.inl rfl⟩)
    · have hne : k ≠ j := fun h ↦ hj (h ▸ hk)
      rw [hfix k hne x hx, hfix k hne y hy, hker]
      exact Or.inr ⟨k, hk, hx, hy⟩

private theorem attach_all {ι : Type} [Finite ι]
    (j : ι → Fin (b + 1)) (hj : Injective j) (D : ι → ParameterDisk → X)
    (hD : ∀ i, IsClosedEmbedding (D i))
    (hp : Pairwise fun i k ↦ Disjoint (range (D i)) (range (D k)))
    (a : Polygon b → X) (ha : Continuous a) (hi : Injective a)
    (hs : ∀ i, range a ∩ range (D i) = D i '' {v | ‖v.val‖ = 1})
    (he : ∀ i, range a ∩ range (D i) = a '' rim (j i)) :
    ∃ f : Polygon b → X, Continuous f ∧ range f = range a ∪ ⋃ i, range (D i) ∧
      ∀ x y, f x = f y ↔ SameRim (range j) x y := by
  classical
  let L (S : Set ι) := range a ∪ ⋃ i ∈ S, range (D i)
  have aux (S : Set ι) (hS : S.Finite) :
      ∃ f : Polygon b → X, Continuous f ∧ range f = L S ∧
        (∀ x y, f x = f y ↔ SameRim (j '' S) x y) ∧
        ∀ i ∉ S, ∀ x ∈ rim (j i), f x = a x := by
    induction S, hS using Set.Finite.induction_on with
    | empty =>
      exact ⟨a, ha, by simp [L], fun x y ↦ by simp [SameRim, hi.eq_iff],
        fun _ _ _ _ ↦ rfl⟩
    | @insert i S hn _ ih =>
      obtain ⟨f, hf, hr, hk, hfix⟩ := ih
      have hmeet : range f ∩ range (D i) = range a ∩ range (D i) := by
        rw [hr]
        refine Subset.antisymm ?_ (inter_subset_inter_left _ ?_)
        · rintro x ⟨hx, hd⟩
          refine ⟨?_, hd⟩
          rcases hx with hx | hx
          · exact hx
          obtain ⟨k, hks, hxk⟩ := mem_iUnion₂.mp hx
          exact False.elim (disjoint_left.mp
            (hp (show i ≠ k from fun h ↦ hn (h.symm ▸ hks))) hd hxk)
        · exact subset_union_left
      have hfix' : f '' rim (j i) = a '' rim (j i) := Set.EqOn.image_eq (hfix i hn)
      have hn' : j i ∉ j '' S := fun ⟨k, hks, hki⟩ ↦ hn (hj hki ▸ hks)
      obtain ⟨g, hg, hgR, hgK, hgF⟩ := add_disk hn' (D i) (hD i) f hf hk
        (hmeet.trans (hs i)) ((hs i).symm.trans ((he i).trans hfix'.symm))
      refine ⟨g, hg, ?_, ?_, ?_⟩
      · rw [hgR, hr]
        simp only [L, Set.biUnion_insert]
        exact union_right_comm _ _ _ |>.trans (union_assoc _ _ _)
      · rw [image_insert_eq]
        exact hgK
      · intro k hkn x hx
        have hne : j k ≠ j i := fun h ↦ hkn (mem_insert_iff.mpr (Or.inl (hj h)))
        exact (hgF _ hne x hx).trans (hfix k (fun h ↦ hkn (mem_insert_of_mem _ h)) x hx)
  obtain ⟨f, hf, hr, hk, _⟩ := aux univ (Set.toFinite _)
  exact ⟨f, hf, by simpa [L] using hr, by simpa only [image_univ] using hk⟩

private theorem stretch_kernel (j : Fin (b + 1)) (x y : Polygon b) :
    cappedStretch j x = cappedStretch j y ↔ SameRim {k | k ≠ j} x y := by
  constructor
  · intro h
    by_cases hb : stretchStockCollar j x ∈ freeSideSet 0 (b + 1)
    · obtain ⟨k, hk⟩ := mem_iUnion.mp hb
      obtain ⟨hne, hx⟩ := (stretch_rim j k x).mp hk
      have he : cappedStretch j x = originalCapCenter k :=
        (planarCapping_eq_center_iff _ (Nat.succ_pos b) k _).mpr hk
      have hy : stretchStockCollar j y ∈ rim k :=
        (planarCapping_eq_center_iff _ (Nat.succ_pos b) k _).mp (h.symm.trans he)
      exact Or.inr ⟨k, hne, hx, ((stretch_rim j k y).mp hy).2⟩
    · exact Or.inl (stretchStockCollar_injective j
        (eq_of_planarCapping_eq_of_notMem_freeSideSet _ (Nat.succ_pos b) hb h))
  · rintro (rfl | ⟨k, hne, hx, hy⟩)
    · rfl
    exact ((planarCapping_eq_center_iff _ (Nat.succ_pos b) k _).mpr
      ((stretch_rim j k x).mpr ⟨hne, hx⟩)).trans
        ((planarCapping_eq_center_iff _ (Nat.succ_pos b) k _).mpr
          ((stretch_rim j k y).mpr ⟨hne, hy⟩)).symm

private theorem same_fiber_chart {P Y : Type} [TopologicalSpace P] [CompactSpace P]
    [TopologicalSpace Y] [T2Space Y] [T2Space X]
    (f : P → X) (g : P → Y) (hf : Continuous f) (hg : Continuous g)
    (he : ∀ x y, f x = f y ↔ g x = g y) : Nonempty (range f ≃ₜ range g) := by
  let p := rangeFactorization f
  let q := rangeFactorization g
  have hp : Continuous p := hf.subtype_mk _
  have hq : Continuous q := hg.subtype_mk _
  have hps : Surjective p := by
    rintro ⟨_, x, rfl⟩
    exact ⟨x, rfl⟩
  have hqs : Surjective q := by
    rintro ⟨_, x, rfl⟩
    exact ⟨x, rfl⟩
  have h (x y : P) : p x = p y ↔ q x = q y := by
    rw [Subtype.ext_iff, Subtype.ext_iff]
    exact he x y
  obtain ⟨s, hs⟩ := hps.hasRightInverse
  have eq : (q ∘ s) ∘ p = q := funext fun x ↦ (h _ _).mp (hs _)
  have ht : Continuous (q ∘ s) := (hp.isClosedMap.isQuotientMap hp hps).continuous_iff.mpr
    (eq.symm ▸ hq)
  have hi : Injective (q ∘ s) := by
    intro a c hh
    exact (hs a).symm.trans (((h _ _).mpr hh).trans (hs c))
  have hsu : Surjective (q ∘ s) := by
    intro a
    obtain ⟨w, rfl⟩ := hqs a
    exact ⟨p w, congrFun eq w⟩
  let : CompactSpace (range f) := isCompact_iff_compactSpace.mp (isCompact_range hf)
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ ⟨hi, hsu⟩) ht⟩

private theorem label_chart {K : Set X} {B : Set K} (M : PairModel K B 0 (b + 1)) :
    ∃ a : Polygon b → X, Continuous a ∧ Injective a ∧ range a = K ∧
      ∃ u : ConnectedComponents B ≃ Fin (b + 1), ∀ k,
        (fun p : B ↦ p.val.val) '' {p | u (ConnectedComponents.mk p) = k} = a '' rim k := by
  let e : K ≃ₜ Polygon b := M.homeomorph.trans
    (orientableModelHomeomorph 0 (b + 1) (Or.inr (Nat.succ_pos b)))
  have he (x : K) : x ∈ B ↔ e x ∈ Boundary b :=
    (M.mem_boundary_iff x).trans (orientableModel_boundary _ _ (Or.inr (Nat.succ_pos b)) _)
  let a : Polygon b → X := fun x ↦ (e.symm x).val
  let g := e.subtype he
  let u := (componentsEquiv g).trans freeComponentIndex
  have hu (p : B) {k : Fin (b + 1)} (hp : e p.val ∈ rim k) :
      u (ConnectedComponents.mk p) = k := by
    change freeComponentIndex (ConnectedComponents.mk (g p)) = k
    exact freeComponentIndex_of_mem (g p) hp
  refine ⟨a, continuous_subtype_val.comp e.symm.continuous, Subtype.val_injective.comp
    e.symm.injective, ?_, u, ?_⟩
  · ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact (e.symm t).property
    · intro h
      exact ⟨e ⟨x, h⟩, congrArg Subtype.val (e.symm_apply_apply _)⟩
  intro k
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨l, hl⟩ := mem_iUnion.mp ((he p.val).mp p.property)
    have hlk : l = k := (hu p hl).symm.trans hp
    subst l
    exact ⟨e p.val, hl, congrArg Subtype.val (e.symm_apply_apply _)⟩
  · rintro ⟨t, ht, rfl⟩
    have h : e (e.symm t) ∈ rim k := by rwa [Homeomorph.apply_symm_apply]
    exact ⟨⟨e.symm t, (he _).mpr (mem_iUnion.mpr ⟨k, h⟩)⟩, hu _ h, rfl⟩

set_option maxHeartbeats 800000 in
-- Keep all attached disks and the marked boundary labels on the same compact pair.
/-- Fill every boundary except the distinguished circle, for the original PairModel. -/
theorem actual_planar_boundary_capping : PlanarBoundaryCapping := by
  intro X top hT K B ι fin _ hM lab D hD hp hs he
  rw [Nat.add_comm] at hM
  obtain ⟨M⟩ := hM
  obtain ⟨a, ha, hi, hr, u, hu⟩ := label_chart M
  let l := lab.symm.trans u
  let j : ι → Fin (Nat.card ι + 1) := fun i ↦ l (Sum.inr i)
  let k := l (Sum.inl ())
  have hj : Injective j := fun _ _ h ↦ Sum.inr.inj (l.injective h)
  have hjk : range j = {w | w ≠ k} := by
    ext w
    constructor
    · rintro ⟨i, rfl⟩ hk
      cases l.injective hk
    · intro h
      obtain ⟨(_ | i), rfl⟩ := l.surjective w
      · exact False.elim (h rfl)
      · exact ⟨i, rfl⟩
  have hlink (i : ι) : range a ∩ range (D i) = a '' rim (j i) := by
    rw [hr, he, ← hu]
    congr 1
    ext p
    exact lab.eq_symm_apply.symm.trans u.injective.eq_iff.symm
  obtain ⟨f, hf, hfr, hk⟩ := attach_all j hj D hD hp a ha hi
    (fun i ↦ by rw [hr, hs]) hlink
  rw [hr] at hfr
  rw [hjk] at hk
  have hc : Continuous (cappedStretch k) :=
    originalCapping_continuous.comp (continuous_stretchStockCollar k)
  obtain ⟨E⟩ := same_fiber_chart f (cappedStretch k) hf hc
    (fun x y ↦ (hk x y).trans (stretch_kernel k x y).symm)
  obtain ⟨e, _⟩ := exists_sphere_region_disk_chart k
  have hd : closedBall (0 : ℂ) 1 = {z | ‖z‖ ≤ 1} := by
    ext z
    simp
  exact ⟨(Homeomorph.setCongr hfr.symm).trans
    (E.trans ((Homeomorph.setCongr (range_cappedStretch k)).trans
      (e.trans (Homeomorph.setCongr hd))))⟩

end WP.Topology.PlanarCaps

end

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open WP WP.External WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic (jointTheory)
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.GenuineChildCut
local notation "G₀" => Cutting.commonGeometry Sparse.Cubic.geometric_higher
local notation "I₀" => (G₀).toIntersectionRealization
local notation "h₀" => actual_joint_cohomological_comparison
local notation "H₀" => actualHyperbolicCurveGeometryOfCohomologicalComparison I₀ h₀
local notation "A₀" => actualWPAmbientRealizationOfCohomologicalComparison I₀ h₀
local notation "T₀" => actualCanonicalWPMulticurveTopology I₀ h₀
local notation "AC₀" => actual_canonical_WP_ambient_curve_compatibility I₀ h₀
local notation "B₀" => actual_wp_source_bundle_of_cohomological_comparison I₀ h₀
local notation "W₀" => actualCanonicalPositiveWPSource I₀ h₀
local notation "J₀" => (exists_actual_canonical_positive_WP_bordered_slices I₀ h₀).choose
local notation "K₀" => actualCanonicalWPCuts I₀ h₀
local notation "R₀" => actualCanonicalWPRestriction I₀ h₀
local notation "μ₀" => actual_canonical_WP_mirzakhaniIntegration I₀ h₀

open Filter MeasureTheory Set ProbabilityTheory
open scoped UpperHalfPlane MatrixGroups ENNReal NNReal Topology Manifold ContDiff

open WP.V5.Local.ConformalWitness.AnchoredHull WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Geometry.ConformalNormal WP.V5.Local.ConformalWitness.FiniteCuspCap
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge WP.Geometry.HyperbolicModel.FiniteCut
open WP.Geometry.HyperbolicModel.ConvexDomain WP.V5.Stage1.FermiCollar
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.Statements WP.V5.Local.BorderedSource WP.V5.Local.InvariantLaw
open WP.V5.Local.SurfaceRooting WP.V5.Local.BasedCarrier WP.V5.Stage1 WP.V5.Stage1.NativeQuotient
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.V5.Local.HyperbolicLaw
open WP.V5.MeasuredGeometry WP.V5.Brownian.BC.Geometry
open WP.Topology.StandardOrientable
open WP.V5.Brownian.BC WP.V5.Brownian.BC.Common WP.V5.Brownian.BC.VertexRoot
open WP.V5.Brownian.BC.InfiniteAreaClassLaw WP.V5.Brownian.BC.WPQStarClassCoupling
open WP.Probability.SpineClassicalProposal


namespace WP.V5.Local.ConformalWitness.AnchoredHull

set_option maxHeartbeats 2700000 in
-- Reduce the original law and the marked slices on the same positive WP family.
/-- The native filled surface is simply connected and noncompact under the actual IRS. -/
theorem joint_filled_topology (lam : ℝ) (hlam : 0 < lam) :
    ∃ μ : Measure SurfaceGroup,
      IsProbabilityMeasure μ ∧ IsSurfaceIRS μ ∧
      AnnealedAt (B₀) quotientClassicalGeometry lam
        (unframedQuotientLaw quotientClassicalGeometry μ) ∧
      QuenchedAt (B₀) quotientClassicalGeometry lam
        (unframedQuotientLaw quotientClassicalGeometry μ) ∧
      ∀ᵐ Γ ∂μ, ∀ l : SL2Lift (Deck Γ),
        ¬ CompactSpace (NativeFilledPoint Γ l) ∧
        SimplyConnectedSpace (NativeFilledPoint Γ l) ∧
        letI := CoherentLift.lift_discrete (Deck Γ) l
        letI := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
        letI := CoherentLift.lift_free (Deck Γ) l
        let π₀ := WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group
        let areaLift := WP.Geometry.HyperbolicModel.OrbitSurface.area l.group
        ∀ c : Classes.Primitive l.group,
          InjOn (π₀ ∘ (Classes.representative l.group c).axis) (Ico 0 (Classes.length l.group c)) →
          ∃ z : ℍ, π₀ z ∉ Classes.trace l.group c ∧
            let V := connectedComponentIn (Classes.trace l.group c)ᶜ (π₀ z)
            let J := pieceGroup l.group {c} z
            let C := pieceDomain l.group {c} z
            areaLift V ≠ ⊤ ∧ 2 ≤ Nat.card (WP.Geometry.HyperbolicCusps.ParabolicCuspClass J) ∧
            (areaLift V).toReal = 2 * Real.pi *
              ((Nat.card (WP.Geometry.HyperbolicCusps.ParabolicCuspClass J) : ℝ) - 1) ∧
            Nonempty ((oldPoint J '' imageDomain J C ∪ AddedCenters J : Set (FilledPoint J)) ≃ₜ
              ClosedParameterDisk 1) ∧
            ∀ y ∉ Classes.trace l.group c,
              areaLift (connectedComponentIn (Classes.trace l.group c)ᶜ y) ≠ ⊤ →
              connectedComponentIn (Classes.trace l.group c)ᶜ y = V :=
  exists_original_wp_irs_with_filled_topology_of_planar_sard A₀ T₀ AC₀ B₀ W₀ μ₀
    (markedBoundarySource J₀).slices lam hlam WP.Topology.PlanarCaps.actual_planar_boundary_capping
    WP.External.Classical.scalarPlanarSard_actual

end WP.V5.Local.ConformalWitness.AnchoredHull
