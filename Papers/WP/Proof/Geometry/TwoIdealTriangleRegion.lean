import Papers.WP.Proof.Geometry.TwoIdealTriangleParameters
import Papers.WP.Proof.Geometry.SemiIdealBoundary

noncomputable section
open scoped UpperHalfPlane
open Set MeasureTheory

namespace WP.Geometry.HyperbolicGaussBonnet

/-- The original open geodesic triangle with ideal endpoints 0 and infinity,
and finite vertex p on the right vertical side. No area is built into this set. -/
def zeroInfinityTriangle (p : ℍ) : Set ℍ :=
  {z | 0 < z.re ∧ z.re < p.re ∧
    zeroInfinityRadius p ^ 2 < (z.re - zeroInfinityRadius p) ^ 2 + z.im ^ 2}

/-- Its genuine closed version in the original upper half-plane. -/
def closedZeroInfinityTriangle (p : ℍ) : Set ℍ :=
  {z | 0 ≤ z.re ∧ z.re ≤ p.re ∧
    zeroInfinityRadius p ^ 2 ≤ (z.re - zeroInfinityRadius p) ^ 2 + z.im ^ 2}

theorem zeroInfinityTriangle_eq_semiIdealTriangle (p : ℍ) (hp : 0 < p.re) :
    zeroInfinityTriangle p = semiIdealTriangle (zeroInfinityRadius p)
      (zeroInfinityRadius p) (zeroInfinityAngle p) Real.pi := by
  have hright : zeroInfinityRadius p +
      zeroInfinityRadius p * Real.cos (zeroInfinityAngle p) = p.re :=
    congrArg Complex.re (circleCurve_zeroInfinity_finite_vertex p hp)
  ext z
  simp only [zeroInfinityTriangle, semiIdealTriangle, Real.cos_pi, mul_neg_one,
    add_neg_cancel, hright]

theorem closedZeroInfinityTriangle_eq_closedSemiIdealTriangle (p : ℍ) (hp : 0 < p.re) :
    closedZeroInfinityTriangle p = closedSemiIdealTriangle (zeroInfinityRadius p)
      (zeroInfinityRadius p) (zeroInfinityAngle p) Real.pi := by
  have hright : zeroInfinityRadius p +
      zeroInfinityRadius p * Real.cos (zeroInfinityAngle p) = p.re :=
    congrArg Complex.re (circleCurve_zeroInfinity_finite_vertex p hp)
  ext z
  simp only [closedZeroInfinityTriangle, closedSemiIdealTriangle, Real.cos_pi,
    mul_neg_one, add_neg_cancel, hright]

theorem isOpen_zeroInfinityTriangle (p : ℍ) (hp : 0 < p.re) :
    IsOpen (zeroInfinityTriangle p) := by
  rw [zeroInfinityTriangle_eq_semiIdealTriangle p hp]
  exact isOpen_semiIdealTriangle _ _ _ _

theorem isClosed_closedZeroInfinityTriangle (p : ℍ) (hp : 0 < p.re) :
    IsClosed (closedZeroInfinityTriangle p) := by
  rw [closedZeroInfinityTriangle_eq_closedSemiIdealTriangle p hp]
  exact isClosed_closedSemiIdealTriangle _ _ _ _

theorem closedZeroInfinityTriangle_ae_eq (p : ℍ) (hp : 0 < p.re) :
    closedZeroInfinityTriangle p =ᵐ[volume] zeroInfinityTriangle p := by
  rw [closedZeroInfinityTriangle_eq_closedSemiIdealTriangle p hp,
    zeroInfinityTriangle_eq_semiIdealTriangle p hp]
  exact closedSemiIdealTriangle_ae_eq _ _ _ _ (zeroInfinityRadius_pos p hp).le

theorem finite_vertex_mem_closedZeroInfinityTriangle (p : ℍ) (hp : 0 < p.re) :
    p ∈ closedZeroInfinityTriangle p :=
  ⟨hp.le, le_rfl, (zeroInfinity_circle_identity p hp).ge⟩

/-- The two vertical boundaries are genuine isometric lines for the original metric. -/
theorem zeroInfinity_vertical_geodesics (p : ℍ) :
    (∃ γ : ℝ → ℍ, Isometry γ ∧ range γ = {z : ℍ | z.re = 0}) ∧
    (∃ γ : ℝ → ℍ, Isometry γ ∧ range γ = {z : ℍ | z.re = p.re}) :=
  ⟨vertical_isometric_line 0, vertical_isometric_line p.re⟩

/-- The circular boundary through p and the ideal endpoint 0 is a true Poincare geodesic. -/
theorem zeroInfinity_circle_geodesic (p : ℍ) (hp : 0 < p.re) :
    ∃ γ : ℝ → ℍ, Isometry γ ∧ range γ =
      {z : ℍ | (z.re - zeroInfinityRadius p) ^ 2 + z.im ^ 2 = zeroInfinityRadius p ^ 2} :=
  semicircle_isometric_line _ _ (zeroInfinityRadius_pos p hp)

/-- The actual upper circle arc from the finite vertex toward its real endpoint 0
is contained in the closed triangle, with the same original circular boundary equation. -/
theorem zeroInfinity_circle_arc_mem (p : ℍ) (hp : 0 < p.re) (t : ℝ)
    (hθ : zeroInfinityAngle p ≤ t) (ht : t < Real.pi) :
    let z : ℍ := ⟨circleCurve (zeroInfinityRadius p) (zeroInfinityRadius p) t,
      mul_pos (zeroInfinityRadius_pos p hp)
        (Real.sin_pos_of_pos_of_lt_pi ((zeroInfinityAngle_mem p hp).1.trans_le hθ) ht)⟩
    z ∈ closedZeroInfinityTriangle p := by
  dsimp only
  have hR := zeroInfinityRadius_pos p hp
  have hc : Real.cos t ≤ Real.cos (zeroInfinityAngle p) :=
    Real.strictAntiOn_cos.antitoneOn
      ⟨(zeroInfinityAngle_mem p hp).1.le, (zeroInfinityAngle_mem p hp).2.le⟩
      ⟨((zeroInfinityAngle_mem p hp).1.trans_le hθ).le, ht.le⟩ hθ
  have hright : zeroInfinityRadius p +
      zeroInfinityRadius p * Real.cos (zeroInfinityAngle p) = p.re :=
    congrArg Complex.re (circleCurve_zeroInfinity_finite_vertex p hp)
  change 0 ≤ zeroInfinityRadius p + zeroInfinityRadius p * Real.cos t ∧
    zeroInfinityRadius p + zeroInfinityRadius p * Real.cos t ≤ p.re ∧
    zeroInfinityRadius p ^ 2 ≤
      (zeroInfinityRadius p + zeroInfinityRadius p * Real.cos t - zeroInfinityRadius p) ^ 2 +
        (zeroInfinityRadius p * Real.sin t) ^ 2
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [Real.neg_one_le_cos t]
  · nlinarith
  · simpa only [add_sub_cancel_left] using (circle_identity (zeroInfinityRadius p) t).ge

/-- The upward vertical boundary ray starts at p and stays in this same closed region. -/
theorem zeroInfinity_upward_boundary_mem (p z : ℍ) (hp : 0 < p.re)
    (hx : z.re = p.re) (hy : p.im ≤ z.im) : z ∈ closedZeroInfinityTriangle p := by
  change 0 ≤ z.re ∧ z.re ≤ p.re ∧
    zeroInfinityRadius p ^ 2 ≤ (z.re - zeroInfinityRadius p) ^ 2 + z.im ^ 2
  refine ⟨by simpa only [hx] using hp.le, hx.le, ?_⟩
  rw [hx]
  nlinarith [zeroInfinity_circle_identity p hp, p.im_pos, z.im_pos]

/-- A polynomial form useful for matching an actual Klein fan without new regions. -/
theorem mem_closedZeroInfinityTriangle_iff (p z : ℍ) :
    z ∈ closedZeroInfinityTriangle p ↔
      0 ≤ z.re ∧ z.re ≤ p.re ∧
        0 ≤ z.re ^ 2 + z.im ^ 2 - 2 * zeroInfinityRadius p * z.re := by
  change (0 ≤ z.re ∧ z.re ≤ p.re ∧
    zeroInfinityRadius p ^ 2 ≤ (z.re - zeroInfinityRadius p) ^ 2 + z.im ^ 2) ↔ _
  constructor <;> rintro ⟨hx, hy, hc⟩ <;> refine ⟨hx, hy, ?_⟩ <;> nlinarith

end WP.Geometry.HyperbolicGaussBonnet
