import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinTriangleNeighborhood
import Mathlib.Analysis.Convex.StrictConvexSpace

/-! The compact model tile and its three literal sides in the actual Klein disk. -/

noncomputable section

open Set Metric Filter
open scoped Topology
open WP.Geometry.EuclideanConvexFan

namespace WP.V5.Brownian.BC

/-- The compact Klein hull of the original ordered triangle. -/
def actualFiniteWPStandardKleinHull : Set ℂ :=
  convexHull ℝ (range triangleKleinCorner)

/-- Its closed side, retaining the two ideal endpoints. -/
def actualFiniteWPStandardKleinSide (j : Fin 3) : Set ℂ :=
  segment ℝ (triangleKleinCorner j) (triangleKleinCorner (j + 1))

local notation "Hull" => actualFiniteWPStandardKleinHull
local notation "Side" => actualFiniteWPStandardKleinSide

theorem actual_finite_wp_standard_klein_corners :
    range triangleKleinCorner = ({-Complex.I, 1, Complex.I} : Set ℂ) := by
  ext q
  constructor
  · rintro ⟨j,rfl⟩
    fin_cases j <;> simp [triangleKleinCorner]
  · rintro (rfl | rfl | rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩

theorem actual_finite_wp_standard_klein_hull_iff (q : ℂ) :
    q ∈ Hull ↔ 0 ≤ q.re ∧ q.re + q.im ≤ 1 ∧ q.re - q.im ≤ 1 := by
  rw [actualFiniteWPStandardKleinHull,actual_finite_wp_standard_klein_corners,
    klein_triangle_hull_iff _ _ _ q (by norm_num [orient,cross])]
  have h1 : orient (1 : ℂ) Complex.I q = 1 - q.re - q.im := by simp [orient,cross]; ring
  have h2 : orient (-Complex.I) (1 : ℂ) q = 1 - q.re + q.im := by simp [orient,cross]; ring
  rw [h1,h2,show orient Complex.I (-Complex.I) q = 2 * q.re by simp [orient,cross]; ring]
  constructor <;> rintro ⟨hA,hB,hC⟩ <;>
    exact ⟨by linarith,by linarith,by linarith⟩

theorem actual_finite_wp_standard_klein_hull_closed : IsClosed Hull := by
  have hEq : Hull = {q : ℂ | 0 ≤ q.re} ∩
      ({q : ℂ | q.re + q.im ≤ 1} ∩ {q : ℂ | q.re - q.im ≤ 1}) := by
    ext q
    exact actual_finite_wp_standard_klein_hull_iff q
  rw [hEq]
  exact (isClosed_le continuous_const Complex.continuous_re).inter
    ((isClosed_le (Complex.continuous_re.add Complex.continuous_im) continuous_const).inter
    (isClosed_le (Complex.continuous_re.sub Complex.continuous_im) continuous_const))

theorem actual_finite_wp_standard_klein_hull_disk : Hull ⊆ closedBall (0 : ℂ) 1 :=
  convexHull_min (by
    rintro _ ⟨j,rfl⟩
    rw [mem_closedBall_zero_iff,triangleKleinCorner_norm]) (convex_closedBall _ _)

private theorem strict_mem_interior {q : ℂ} (h0 : 0 < q.re)
    (h1 : q.re + q.im < 1) (h2 : q.re - q.im < 1) : q ∈ interior Hull := by
  let U := {z : ℂ | 0 < z.re} ∩
    ({z : ℂ | z.re + z.im < 1} ∩ {z : ℂ | z.re - z.im < 1})
  have hU : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt (Complex.continuous_re.add Complex.continuous_im) continuous_const).inter
      (isOpen_lt (Complex.continuous_re.sub Complex.continuous_im) continuous_const))
  apply interior_maximal (t := U) _ hU ⟨h0,h1,h2⟩
  intro z hz
  obtain ⟨hA,hB,hC⟩ : 0 < z.re ∧ z.re + z.im < 1 ∧ z.re - z.im < 1 := hz
  exact (actual_finite_wp_standard_klein_hull_iff z).mpr ⟨hA.le,hB.le,hC.le⟩

private theorem interior_has_strict_inequalities {q : ℂ} (hq : q ∈ interior Hull) :
    0 < q.re ∧ q.re + q.im < 1 ∧ q.re - q.im < 1 := by
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hq)
  have hPlus : q + (ε / 2 : ℝ) ∈ Hull := hBall <| by
    rw [mem_ball,dist_eq_norm]
    simpa [abs_of_pos hε] using (show ε / 2 < ε by linarith)
  have hMinus : q - (ε / 2 : ℝ) ∈ Hull := hBall <| by
    rw [mem_ball,dist_eq_norm]
    simpa [abs_of_pos hε] using (show ε / 2 < ε by linarith)
  have hL := (actual_finite_wp_standard_klein_hull_iff _).mp hMinus
  have hR := (actual_finite_wp_standard_klein_hull_iff _).mp hPlus
  simp only [Complex.add_re,Complex.add_im,Complex.sub_re,Complex.ofReal_re,
    Complex.ofReal_im,add_zero] at hL hR
  exact ⟨by linarith [hL.1],by linarith [hR.2.1],by linarith [hR.2.2]⟩

theorem actual_finite_wp_standard_klein_hull_interior_nonempty : (interior Hull).Nonempty := by
  refine ⟨(1 / 2 : ℝ),strict_mem_interior ?_ ?_ ?_⟩ <;> norm_num

theorem actual_finite_wp_standard_klein_side_iff (j : Fin 3) (q : ℂ) :
    q ∈ Side j ↔ q ∈ Hull ∧
      if j = 0 then q.re - q.im = 1 else if j = 1 then q.re + q.im = 1 else q.re = 0 := by
  rw [actualFiniteWPStandardKleinSide,segment_eq_image,actual_finite_wp_standard_klein_hull_iff]
  fin_cases j
  · change (∃ t ∈ Icc (0 : ℝ) 1, (1 - t) • (-Complex.I) + t • (1 : ℂ) = q) ↔
      (0 ≤ q.re ∧ q.re + q.im ≤ 1 ∧ q.re - q.im ≤ 1) ∧ q.re - q.im = 1
    constructor
    · rintro ⟨r,hr,rfl⟩
      obtain ⟨h0,h1⟩ := hr
      simp only [Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,
        Complex.neg_re,Complex.neg_im,Complex.one_re,Complex.one_im,Complex.I_re,
        Complex.I_im,smul_eq_mul]
      exact ⟨⟨by linarith,by linarith,by linarith⟩,by ring⟩
    · rintro ⟨⟨h0,h1,_⟩,he⟩
      refine ⟨q.re,⟨h0,by linarith⟩,Complex.ext ?_ ?_⟩
      · simp
      · simp; linarith
  · change (∃ t ∈ Icc (0 : ℝ) 1, (1 - t) • (1 : ℂ) + t • Complex.I = q) ↔
      (0 ≤ q.re ∧ q.re + q.im ≤ 1 ∧ q.re - q.im ≤ 1) ∧ q.re + q.im = 1
    constructor
    · rintro ⟨r,hr,rfl⟩
      obtain ⟨h0,h1⟩ := hr
      simp only [Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,
        Complex.one_re,Complex.one_im,Complex.I_re,
        Complex.I_im,smul_eq_mul]
      exact ⟨⟨by linarith,by linarith,by linarith⟩,by ring⟩
    · rintro ⟨⟨h0,_,h2⟩,he⟩
      refine ⟨q.im,⟨by linarith,by linarith⟩,Complex.ext ?_ ?_⟩
      · simp; linarith
      · simp
  · change (∃ t ∈ Icc (0 : ℝ) 1, (1 - t) • Complex.I + t • (-Complex.I) = q) ↔
      (0 ≤ q.re ∧ q.re + q.im ≤ 1 ∧ q.re - q.im ≤ 1) ∧ q.re = 0
    constructor
    · rintro ⟨r,hr,rfl⟩
      obtain ⟨h0,h1⟩ := hr
      simp only [Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,
        Complex.neg_re,Complex.neg_im,Complex.I_re,
        Complex.I_im,smul_eq_mul]
      exact ⟨⟨by linarith,by linarith,by linarith⟩,by ring⟩
    · rintro ⟨⟨_,h1,h2⟩,he⟩
      refine ⟨(1 - q.im) / 2,⟨by linarith,by linarith⟩,Complex.ext ?_ ?_⟩ <;>
        simp <;> linarith

theorem actual_finite_wp_standard_klein_frontier :
    frontier Hull = ⋃ j, Side j := by
  ext q
  rw [frontier,actual_finite_wp_standard_klein_hull_closed.closure_eq,Set.mem_sdiff,mem_iUnion]
  constructor
  · rintro ⟨hQ,hInt⟩
    obtain ⟨h0,h1,h2⟩ := (actual_finite_wp_standard_klein_hull_iff q).mp hQ
    by_cases he0 : q.re - q.im = 1
    · exact ⟨0,(actual_finite_wp_standard_klein_side_iff 0 q).mpr ⟨hQ,he0⟩⟩
    by_cases he1 : q.re + q.im = 1
    · exact ⟨1,(actual_finite_wp_standard_klein_side_iff 1 q).mpr ⟨hQ,he1⟩⟩
    by_cases he2 : q.re = 0
    · exact ⟨2,(actual_finite_wp_standard_klein_side_iff 2 q).mpr ⟨hQ,he2⟩⟩
    exact (hInt (strict_mem_interior (lt_of_le_of_ne h0 (Ne.symm he2))
      (lt_of_le_of_ne h1 he1) (lt_of_le_of_ne h2 he0))).elim
  · rintro ⟨j,hJ⟩
    obtain ⟨hQ,hE⟩ := (actual_finite_wp_standard_klein_side_iff j q).mp hJ
    refine ⟨hQ,fun hInt => ?_⟩
    obtain ⟨h0,h1,h2⟩ := interior_has_strict_inequalities hInt
    fin_cases j
    · exact h2.ne (by simpa using hE)
    · exact h1.ne (by simpa using hE)
    · exact h0.ne' (by simpa using hE)

theorem actual_finite_wp_standard_klein_sides_meet_at_ideal {j k : Fin 3}
    (hjk : j ≠ k) {q : ℂ} (hj : q ∈ Side j) (hk : q ∈ Side k) : ‖q‖ = 1 := by
  have hJ := ((actual_finite_wp_standard_klein_side_iff j q).mp hj).2
  have hK := ((actual_finite_wp_standard_klein_side_iff k q).mp hk).2
  fin_cases j <;> fin_cases k <;> first
  | exact (hjk rfl).elim
  | have hQ : q = 1 := by apply Complex.ext <;> simp at hJ hK ⊢ <;> linarith
    simp [hQ]
  | have hQ : q = -Complex.I := by apply Complex.ext <;> simp at hJ hK ⊢ <;> linarith
    simp [hQ]
  | have hQ : q = Complex.I := by apply Complex.ext <;> simp at hJ hK ⊢ <;> linarith
    simp [hQ]

end WP.V5.Brownian.BC
