import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualPositiveBandCompactLifts
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualMovingCompactDisplacement
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualMarkedPositiveWaistWall

/-! All radial and displacement thresholds can be fixed throughout a
compact neighborhood of any positive original waist. -/

noncomputable section
set_option autoImplicit false
open Set Metric Filter
open WP.Geometry.HyperbolicModel Axial Classification
open WP.V5.Task2.CriticalMoving
open scoped MatrixGroups UpperHalfPlane NNReal Topology

namespace WP.V5.Spectral.SchulzeExact

/-- A true standard band around any positive original waist has a
common compact set of lifts and fixed strictly interior cutoff depths. -/
theorem exists_actual_uniform_positive_waist_band (s₀ : ℝ≥0) (h₀ : 0 < s₀.val) :
    ∃ (T : Set ℝ≥0) (K : Set ℍ) (R a b ε : ℝ),
      IsCompact T ∧ T ∈ 𝓝 s₀ ∧ IsCompact K ∧ 0 < R ∧ 0 < b ∧ b < a ∧ 0 < ε ∧
      ∀ (s : T), 0 < s.val.val ∧
        R ≤ Real.arsinh (1 / Real.sinh (s.val.val / 2)) ∧ a < s.val.val * Real.sinh R ∧
        (∀ (hA : 2 < |Matrix.trace (literalPinchingMarkedWord s.val.val).val|) (x : ℍ),
          infDist x (range (hyperbolicAxis (literalPinchingMarkedWord s.val.val) hA)) ≤ R →
          OrbitSurface.projection (sourceGroup s.val) x ∈
            OrbitSurface.projection (sourceGroup s.val) '' K) ∧
        (∀ x ∈ K, ∀ g : sourceGroup s.val, g ≠ 1 → ε ≤ dist x ((g : SL(2, ℝ)) • x)) := by
  let l : ℝ≥0 := ⟨s₀.val / 2,(half_pos h₀).le⟩
  let S : ℝ := s₀.val + 1
  let u : ℝ≥0 := ⟨S,by dsimp [S]; positivity⟩
  let T₀ := Icc l u
  have hT₀ : IsCompact T₀ := isCompact_Icc
  have hSPos : 0 < S := by dsimp [S]; positivity
  have hl₀ : l < s₀ := by exact half_lt_self h₀
  have hu₀ : s₀ < u := by exact lt_add_one _
  have hT₀mem : T₀ ∈ 𝓝 s₀ := mem_of_superset (Ioo_mem_nhds hl₀ hu₀) Ioo_subset_Icc_self
  have hPos (s : T₀) : 0 < s.val.val := (half_pos h₀).trans_le s.property.1
  have hUpper (s : T₀) : s.val.val ≤ S := s.property.2
  let R := Real.arsinh (1 / Real.sinh (S / 2))
  have hR : 0 < R := Real.arsinh_pos_iff.mpr (one_div_pos.mpr (Real.sinh_pos_iff.mpr
    (half_pos hSPos)))
  have hA (s : T₀) : 2 < |Matrix.trace (literalPinchingMarkedWord s.val.val).val| :=
    actual_literal_positive_marked_hyperbolic s.val (fun h => (hPos s).ne' (congrArg Subtype.val h))
  have hLen (s : T₀) : translationLength (literalPinchingMarkedWord s.val.val) = s.val.val :=
    actual_literal_positive_marked_length s.val (hPos s)
  obtain ⟨K,hK,hLift⟩ := exists_compact_literal_positive_waist_band_lifts T₀ hT₀ hPos S R hUpper
    hR.le hA hLen
  obtain ⟨ε,hε,hGap⟩ := exists_local_original_compact_displacement_gap s₀ K hK
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hT₀mem hGap)
  let T := closedBall s₀ (r/2)
  let a := (s₀.val / 4) * Real.sinh R
  let b := a / 2
  have hSinh : 0 < Real.sinh R := Real.sinh_pos_iff.mpr hR
  have ha : 0 < a := mul_pos (by positivity) hSinh
  refine ⟨T,K,R,a,b,ε,isCompact_closedBall _ _,closedBall_mem_nhds _ (half_pos hr),hK,hR,
    half_pos ha,half_lt_self ha,hε,?_⟩
  intro s
  have hs' : s.val ∈ ball s₀ r :=
    mem_ball.mpr ((mem_closedBall.mp s.property).trans_lt (half_lt_self hr))
  have hs := hball hs'
  let t : T₀ := ⟨s.val,hs.1⟩
  refine ⟨hPos t,?_,?_,fun _ x hx => hLift t x hx,hs.2⟩
  · apply Real.arsinh_le_arsinh.mpr
    exact one_div_le_one_div_of_le (Real.sinh_pos_iff.mpr (half_pos (hPos t)))
      ((Real.sinh_le_sinh).mpr (div_le_div_of_nonneg_right (hUpper t) (by norm_num)))
  · have hLower : s₀.val / 2 ≤ t.val.val := t.property.1
    apply mul_lt_mul_of_pos_right _ hSinh
    linarith

end WP.V5.Spectral.SchulzeExact
