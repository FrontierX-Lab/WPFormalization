import Papers.WP.Proof.Geometry.CircularPrincipalCut
import Papers.WP.Proof.Geometry.PlanarCornerConeGerms
import Mathlib.Analysis.Complex.Angle
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

noncomputable section
open Set MeasureTheory InnerProductGeometry
open WP.Geometry.CircularSectors WP.Geometry.EuclideanConvexFan

namespace WP.Geometry.ConeAnglePartitions

/-- The true ordinary angle parameter, retaining exactly the principal half-open turn. -/
def coneAngleSet (a b : ℂ) : Set ℝ :=
  {θ | θ ∈ Ioc (-Real.pi) Real.pi ∧ Complex.exp (θ * Complex.I) ∈ positiveCone a b}

theorem cone_generators_ne_zero {a b : ℂ} (hab : 0 < cross a b) : a ≠ 0 ∧ b ≠ 0 := by
  constructor <;> intro he <;> rw [he] at hab <;> simp [cross] at hab

theorem quotient_im_pos_of_cross_pos {a b : ℂ} (hab : 0 < cross a b) : 0 < (b / a).im := by
  have ha := (cone_generators_ne_zero hab).1
  rw [Complex.div_im]
  simpa only [cross, sub_div, mul_comm] using div_pos hab (Complex.normSq_pos.mpr ha)

theorem principal_arg_exp (θ : ℝ) (hθ : θ ∈ Ioc (-Real.pi) Real.pi) :
    (Complex.exp (θ * Complex.I)).arg = θ := by
  rw [Complex.arg_exp_mul_I]
  apply (toIocMod_eq_self _).mpr
  change -Real.pi < θ ∧ θ ≤ -Real.pi + 2 * Real.pi
  exact ⟨hθ.1, by linarith [hθ.2]⟩

/-- Exact wrapping interval, including both principal endpoints and the global cut. -/
theorem coneAngleSet_eq {a b : ℂ} (hab : 0 < cross a b) :
    coneAngleSet a b = if a.arg ≤ b.arg then Icc a.arg b.arg
      else Icc a.arg Real.pi ∪ Ioc (-Real.pi) b.arg := by
  have hn := cone_generators_ne_zero hab
  have hpos := quotient_im_pos_of_cross_pos hab
  have hiff (θ : ℝ) (hθ : θ ∈ Ioc (-Real.pi) Real.pi) :
      Complex.exp (θ * Complex.I) ∈ positiveCone a b ↔
        if a.arg ≤ b.arg then a.arg ≤ θ ∧ θ ≤ b.arg else a.arg ≤ θ ∨ θ ≤ b.arg := by
    rw [← mem_properCircularSector_iff_positiveCone _ _ _ hn.1 (Complex.exp_ne_zero _) hpos,
      properSector_iff_principalCircularInterval _ _ _ hn.1 hn.2 (Complex.exp_ne_zero _) hpos]
    change (if _ then _ else _) ↔ _
    rw [principal_arg_exp θ hθ]
  ext θ
  by_cases hh : a.arg ≤ b.arg
  · rw [ite_eq_left hh]
    constructor
    · rintro ⟨hθ, hm⟩
      simpa only [ite_eq_left hh, mem_Icc] using (hiff θ hθ).mp hm
    · intro h
      have hθ : θ ∈ Ioc (-Real.pi) Real.pi :=
        ⟨(Complex.neg_pi_lt_arg a).trans_le h.1, h.2.trans (Complex.arg_le_pi b)⟩
      exact ⟨hθ, (hiff θ hθ).mpr (by simpa only [ite_eq_left hh, mem_Icc] using h)⟩
  · rw [ite_eq_right hh]
    constructor
    · rintro ⟨hθ, hm⟩
      have h : a.arg ≤ θ ∨ θ ≤ b.arg := by simpa only [ite_eq_right hh] using (hiff θ hθ).mp hm
      exact h.elim (fun ha => Or.inl ⟨ha, hθ.2⟩) (fun hb => Or.inr ⟨hθ.1, hb⟩)
    · rintro (h | h)
      · have hθ : θ ∈ Ioc (-Real.pi) Real.pi :=
          ⟨(Complex.neg_pi_lt_arg a).trans_le h.1, h.2⟩
        exact ⟨hθ, (hiff θ hθ).mpr (by simp only [ite_eq_right hh]; exact Or.inl h.1)⟩
      · have hθ : θ ∈ Ioc (-Real.pi) Real.pi :=
          ⟨h.1, h.2.trans (Complex.arg_le_pi b)⟩
        exact ⟨hθ, (hiff θ hθ).mpr (by simp only [ite_eq_right hh]; exact Or.inr h.2)⟩

theorem measurableSet_coneAngleSet {a b : ℂ} (hab : 0 < cross a b) :
    MeasurableSet (coneAngleSet a b) := by
  rw [coneAngleSet_eq hab]
  split_ifs
  · exact measurableSet_Icc
  · exact measurableSet_Icc.union measurableSet_Ioc

/-- A positive proper cone has its ordinary angle as the genuine counterclockwise width. -/
theorem angle_eq_principal_width {a b : ℂ} (hab : 0 < cross a b) :
    angle a b = if a.arg ≤ b.arg then b.arg - a.arg
      else 2 * Real.pi + b.arg - a.arg := by
  have hn := cone_generators_ne_zero hab
  have him := quotient_im_pos_of_cross_pos hab
  have hlow : 0 < (b / a).arg := by
    have hnonneg := Complex.arg_nonneg_iff.mpr him.le
    have hne : (b / a).arg ≠ 0 := fun he => him.ne' (Complex.arg_eq_zero_iff.mp he).2
    exact lt_of_le_of_ne hnonneg (Ne.symm hne)
  have hcut := arg_div_principal_cut b a hn.2 hn.1
  have ha := Complex.arg_le_pi a
  have hb := Complex.arg_le_pi b
  have hla := Complex.neg_pi_lt_arg a
  have hlb := Complex.neg_pi_lt_arg b
  rw [angle_comm a b, Complex.angle_eq_abs_arg hn.2 hn.1, abs_of_pos hlow]
  split_ifs at hcut ⊢ <;> linarith

/-- The true principal angular set has exactly the ordinary Euclidean angle as length. -/
theorem volume_coneAngleSet {a b : ℂ} (hab : 0 < cross a b) :
    volume (coneAngleSet a b) = ENNReal.ofReal (angle a b) := by
  rw [coneAngleSet_eq hab, angle_eq_principal_width hab]
  split_ifs with hh
  · exact Real.volume_Icc
  · have hd : Disjoint (Icc a.arg Real.pi) (Ioc (-Real.pi) b.arg) := by
      apply Set.disjoint_left.mpr
      intro θ ha hb
      exact hh (ha.1.trans hb.2)
    rw [measure_union hd measurableSet_Ioc, Real.volume_Icc, Real.volume_Ioc,
      ← ENNReal.ofReal_add (sub_nonneg.mpr (Complex.arg_le_pi a))
        (sub_nonneg.mpr (Complex.neg_pi_lt_arg b).le)]
    congr 1
    ring

end WP.Geometry.ConeAnglePartitions
