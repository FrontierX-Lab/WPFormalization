import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Restrict

/-! Actual unnormalized finite-measure restriction. The error is the ORIGINAL
limiting measure of a shrinking radial shell; no desired convergence is a field. -/
noncomputable section
set_option autoImplicit false
open Set Metric MeasureTheory
open scoped ENNReal
namespace WP.V5.MeasuredGeometry.CompactBallRestriction

theorem preimage_thickening_image_isometry {A B : Type*} [MetricSpace A] [MetricSpace B]
    (f : A → B) (hf : Isometry f) (ε : ℝ) (S : Set A) :
    f ⁻¹' thickening ε (f '' S) = thickening ε S := by
  ext x
  simp only [mem_preimage, mem_thickening_iff]
  constructor
  · rintro ⟨_,⟨y,hy,rfl⟩,hxy⟩
    exact ⟨y,hy,by simpa only [hf.dist_eq] using hxy⟩
  · rintro ⟨y,hy,hxy⟩
    exact ⟨f y,⟨y,hy,rfl⟩,by simpa only [hf.dist_eq] using hxy⟩

theorem levyProkhorovEDist_le_map_isometry {A B : Type*}
    [MetricSpace A] [MetricSpace B] [MeasurableSpace A] [MeasurableSpace B]
    [OpensMeasurableSpace A] [OpensMeasurableSpace B]
    (f : A → B) (hf : Isometry f) (hm : MeasurableEmbedding f) (μ ν : Measure A) :
    levyProkhorovEDist μ ν ≤ levyProkhorovEDist (μ.map f) (ν.map f) := by
  apply levyProkhorovEDist_le_of_forall
  intro ε S hε _ hS
  have himage : MeasurableSet (f '' S) := hm.measurableSet_image.mpr hS
  have hleft := left_measure_le_of_levyProkhorovEDist_lt hε himage
  have hright := right_measure_le_of_levyProkhorovEDist_lt hε himage
  rw [hm.map_apply, hm.map_apply, preimage_image_eq _ hf.injective,
    preimage_thickening_image_isometry f hf] at hleft hright
  exact ⟨hleft,hright⟩

variable {Z : Type*} [MetricSpace Z]

def radialShell (b : Z) (r δ : ℝ) : Set Z :=
  closedBall b (r+2*δ) \ ball b (r-2*δ)

theorem thickening_ball_outside_subset_shell (a b : Z) (r δ : ℝ) (hδ : 0 < δ)
    (hab : dist a b ≤ δ) :
    thickening δ (closedBall a r) \ closedBall b r ⊆ radialShell b r δ := by
  rintro z ⟨hz,hout⟩
  obtain ⟨w,hw,hzw⟩ := mem_thickening_iff.mp hz
  have h1 := dist_triangle z w b
  have h2 := dist_triangle w a b
  change dist w a ≤ r at hw
  change ¬ dist z b ≤ r at hout
  refine ⟨?_,?_⟩
  · change dist z b ≤ r+2*δ
    linarith
  · change ¬ dist z b < r-2*δ
    linarith

theorem thickening_inner_ball_subset (a b : Z) (r δ : ℝ) (hab : dist a b ≤ δ) :
    thickening δ (closedBall b (r-2*δ)) ⊆ closedBall a r := by
  intro z hz
  obtain ⟨w,hw,hzw⟩ := mem_thickening_iff.mp hz
  have h1 := dist_triangle z w a
  have h2 := dist_triangle w b a
  rw [dist_comm b] at h2
  change dist w b ≤ r-2*δ at hw
  change dist z a ≤ r
  linarith

theorem ball_outside_inner_subset_shell (b : Z) (r δ : ℝ) (hδ : 0 < δ) :
    closedBall b r \ closedBall b (r-2*δ) ⊆ radialShell b r δ := by
  rintro z ⟨hz,hout⟩
  change dist z b ≤ r at hz
  change ¬ dist z b ≤ r-2*δ at hout
  refine ⟨?_,?_⟩
  · change dist z b ≤ r+2*δ
    linarith
  · change ¬ dist z b < r-2*δ
    linarith

variable [MeasurableSpace Z] [OpensMeasurableSpace Z]

theorem restriction_measure_bounds (μ ν : Measure Z) (a b : Z) (r δ : ℝ)
    (hδ : 0 < δ) (hab : dist a b ≤ δ)
    (hLP : levyProkhorovEDist μ ν < ENNReal.ofReal δ) (B : Set Z) (hB : MeasurableSet B) :
    (μ.restrict (closedBall a r)) B ≤
      (ν.restrict (closedBall b r)) (thickening δ B) +
        (ENNReal.ofReal δ + ν (radialShell b r δ)) ∧
    (ν.restrict (closedBall b r)) B ≤
      (μ.restrict (closedBall a r)) (thickening δ B) +
        (ENNReal.ofReal δ + ν (radialShell b r δ)) := by
  let S := closedBall a r
  let T := closedBall b r
  let I := closedBall b (r-2*δ)
  have hS : MeasurableSet S := isClosed_closedBall.measurableSet
  have hT : MeasurableSet T := isClosed_closedBall.measurableSet
  have hI : MeasurableSet I := isClosed_closedBall.measurableSet
  constructor
  · have hlp := left_measure_le_of_levyProkhorovEDist_lt hLP (hB.inter hS)
    rw [ENNReal.toReal_ofReal hδ.le] at hlp
    have hn : ν (thickening δ (B ∩ S)) ≤
        ν (thickening δ B ∩ T) + ν (radialShell b r δ) := by
      rw [← measure_inter_add_sdiff (thickening δ (B ∩ S)) hT]
      apply add_le_add
      · apply measure_mono
        exact inter_subset_inter_left _ (thickening_subset_of_subset δ inter_subset_left)
      · apply measure_mono
        exact fun z hz => thickening_ball_outside_subset_shell a b r δ hδ hab
          ⟨thickening_subset_of_subset δ inter_subset_right hz.1,hz.2⟩
    rw [Measure.restrict_apply hB,Measure.restrict_apply isOpen_thickening.measurableSet]
    exact hlp.trans ((add_le_add hn le_rfl).trans_eq (by ac_rfl))
  · have hlp := right_measure_le_of_levyProkhorovEDist_lt hLP (hB.inter hI)
    rw [ENNReal.toReal_ofReal hδ.le] at hlp
    have hn : μ (thickening δ (B ∩ I)) ≤ μ (thickening δ B ∩ S) := by
      apply measure_mono
      exact fun z hz => ⟨thickening_subset_of_subset δ inter_subset_left hz,
        thickening_inner_ball_subset a b r δ hab
          (thickening_subset_of_subset δ inter_subset_right hz)⟩
    have hshell : ν ((B ∩ T) \ I) ≤ ν (radialShell b r δ) := by
      apply measure_mono
      exact fun _ hz => ball_outside_inner_subset_shell b r δ hδ ⟨hz.1.2,hz.2⟩
    have hfirst : ν ((B ∩ T) ∩ I) ≤ ν (B ∩ I) :=
      measure_mono (fun _ hz => ⟨hz.1.1,hz.2⟩)
    rw [Measure.restrict_apply hB,Measure.restrict_apply isOpen_thickening.measurableSet]
    calc
      ν (B ∩ T) = ν ((B ∩ T) ∩ I) + ν ((B ∩ T) \ I) :=
        (measure_inter_add_sdiff (B ∩ T) hI).symm
      _ ≤ ν (B ∩ I) + ν (radialShell b r δ) := add_le_add hfirst hshell
      _ ≤ (μ (thickening δ B ∩ S) + ENNReal.ofReal δ) + ν (radialShell b r δ) :=
        add_le_add (hlp.trans (add_le_add hn le_rfl)) le_rfl
      _ = μ (thickening δ B ∩ S) + (ENNReal.ofReal δ + ν (radialShell b r δ)) := add_assoc _ _ _

theorem restricted_levyProkhorovEDist_le (μ ν : Measure Z) (a b : Z) (r δ : ℝ)
    (hδ : 0 < δ) (hab : dist a b ≤ δ)
    (hLP : levyProkhorovEDist μ ν < ENNReal.ofReal δ) :
    levyProkhorovEDist (μ.restrict (closedBall a r)) (ν.restrict (closedBall b r)) ≤
      ENNReal.ofReal δ + ν (radialShell b r δ) := by
  apply levyProkhorovEDist_le_of_forall
  intro ε B hε hεfin hB
  have hδε : ENNReal.ofReal δ ≤ ε := (le_add_of_nonneg_right (show 0 ≤ ν (radialShell b r δ) from bot_le)).trans hε.le
  have hrad : δ ≤ ε.toReal := by
    simpa only [ENNReal.toReal_ofReal hδ.le] using ENNReal.toReal_mono hεfin.ne hδε
  obtain ⟨hleft,hright⟩ := restriction_measure_bounds μ ν a b r δ hδ hab hLP B hB
  constructor
  · exact hleft.trans (add_le_add (measure_mono (thickening_mono hrad B)) hε.le)
  · exact hright.trans (add_le_add (measure_mono (thickening_mono hrad B)) hε.le)

end WP.V5.MeasuredGeometry.CompactBallRestriction
