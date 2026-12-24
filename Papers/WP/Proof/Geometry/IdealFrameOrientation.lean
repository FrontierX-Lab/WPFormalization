import Papers.WP.Proof.Geometry.IdealEndpointSLFrame
import Papers.WP.Proof.Geometry.DeterminantGeometry

noncomputable section
open scoped UpperHalfPlane MatrixGroups
open Set
open WP.Geometry.EuclideanConvexFan

namespace WP.Geometry.HyperbolicGaussBonnet

set_option maxHeartbeats 0 in
-- Clearing the three genuine denominators leaves this finite polynomial identity.
/-- Source-level reuse of the independently proved polygon orientation identity,
with imports narrowed to avoid old/canonical tangent-module collisions. -/
theorem idealFrame_cross_action_identity (g : GL (Fin 2) ℝ) (a b c : ℂ)
    (ha : kleinActionDenom g a ≠ 0) (hb : kleinActionDenom g b ≠ 0)
    (hc : kleinActionDenom g c ≠ 0) :
    kleinActionDenom g a * kleinActionDenom g b * kleinActionDenom g c *
      cross (kleinAction g b - kleinAction g a) (kleinAction g c - kleinAction g a) =
      8 * g.val.det ^ 3 * cross (b - a) (c - a) := by
  simp only [kleinAction, fractionalAffine, cross, Complex.sub_re, Complex.sub_im,
    Complex.smul_re, Complex.smul_im, smul_eq_mul]
  field_simp
  dsimp only [kleinActionDenom, kleinActionNumer]
  rw [Matrix.det_fin_two]
  ring

theorem idealFrame_orientation_scaled (S : SL(2, ℝ)) (p : ℍ) :
    kleinActionDenom (Matrix.SpecialLinearGroup.mapGL ℝ S) (-Complex.I) *
      kleinActionDenom (Matrix.SpecialLinearGroup.mapGL ℝ S) Complex.I *
      kleinActionDenom (Matrix.SpecialLinearGroup.mapGL ℝ S) (klein p) *
      orient (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) (-Complex.I))
        (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) Complex.I) (klein (S • p)) =
      -16 * (klein p).re := by
  let g := Matrix.SpecialLinearGroup.mapGL ℝ S
  have h := idealFrame_cross_action_identity g (-Complex.I) Complex.I (klein p)
    (slKleinDenom_ideal_pos S).1.ne' (slKleinDenom_ideal_pos S).2.ne'
    (kleinActionDenom_pos g _ (klein_norm_lt_one p)).ne'
  have hd : g.val.det = 1 := by simp [g]
  have hb : cross (Complex.I - -Complex.I) (klein p - -Complex.I) = -2 * (klein p).re := by
    simp only [cross, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
      Complex.I_re, Complex.I_im, neg_zero, sub_zero, zero_mul]
    ring
  rw [kleinAction_klein, hd, one_pow, mul_one, hb] at h
  have hs : g • p = S • p := rfl
  rw [hs] at h
  dsimp only [g] at h
  change _ * _ * _ * cross (_ - _) (_ - _) = _
  convert h using 1
  ring

/-- The true ordered side condition:0→u and infinity→v with positive standard real
coordinate corresponds precisely to negative Euclidean orientation of(u,v,K(q)). -/
theorem idealFrame_orientation_negative_iff (S : SL(2, ℝ)) (p : ℍ) :
    orient (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) (-Complex.I))
      (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) Complex.I) (klein (S • p)) < 0 ↔
      0 < p.re := by
  let C := kleinActionDenom (Matrix.SpecialLinearGroup.mapGL ℝ S) (-Complex.I) *
    kleinActionDenom (Matrix.SpecialLinearGroup.mapGL ℝ S) Complex.I *
    kleinActionDenom (Matrix.SpecialLinearGroup.mapGL ℝ S) (klein p)
  have hC : 0 < C := mul_pos (mul_pos (slKleinDenom_ideal_pos S).1
    (slKleinDenom_ideal_pos S).2)
    (kleinActionDenom_pos _ _ (klein_norm_lt_one p))
  have hEq := idealFrame_orientation_scaled S p
  have hre : 0 < (klein p).re ↔ 0 < p.re := by
    change 0 < 2 * p.re / kleinDenom p ↔ _
    rw [lt_div_iff₀ (kleinDenom_pos p)]
    constructor <;> intro h <;> linarith
  constructor
  · intro h
    have hh := mul_neg_of_pos_of_neg hC h
    rw [hEq] at hh
    exact hre.mp (by linarith)
  · intro h
    have hh : C * orient
        (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) (-Complex.I))
        (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) Complex.I) (klein (S • p)) < 0 := by
      rw [hEq]
      linarith [hre.mpr h]
    by_contra hn
    exact (not_le_of_gt hh) (mul_nonneg hC.le (le_of_not_gt hn))

theorem exists_ordered_ideal_frame_positive (u v : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hne : u ≠ v) (q : ℍ) (hside : orient u v (klein q) < 0) :
    ∃ S : SL(2, ℝ), ∃ p : ℍ, 0 < p.re ∧ S • p = q ∧
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) (-Complex.I) = u ∧
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) Complex.I = v := by
  let S := arbitraryIdealFrame u v hu hv hne
  let p := S⁻¹ • q
  have hq : S • p = q := by dsimp only [p]; simp
  have he := arbitraryIdealFrame_endpoints u v hu hv hne
  have hpos : 0 < p.re := (idealFrame_orientation_negative_iff S p).mp (by
    rw [he.1, he.2, hq]
    exact hside)
  exact ⟨S, p, hpos, hq, he.1, he.2⟩

/-- No side assumption is hidden: a nondegenerate actual triangle permits exchanging
the two ideal labels, while keeping its exact unordered original convex hull. -/
theorem exists_ideal_frame_positive (u v : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (q : ℍ)
    (hnd : orient u v (klein q) ≠ 0) :
    ∃ S : SL(2, ℝ), ∃ p : ℍ, 0 < p.re ∧ S • p = q ∧
      ((kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) (-Complex.I) = u ∧
        kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) Complex.I = v) ∨
       (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) (-Complex.I) = v ∧
        kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) Complex.I = u)) := by
  have hne : u ≠ v := by
    intro h
    exact hnd (by rw [h]; simp [orient])
  rcases hnd.lt_or_gt with hneg | hpos
  · obtain ⟨S, p, hp, hq, h₀, hI⟩ := exists_ordered_ideal_frame_positive u v hu hv hne q hneg
    exact ⟨S, p, hp, hq, Or.inl ⟨h₀, hI⟩⟩
  · have hrev : orient v u (klein q) < 0 := by rw [orient_reverse]; linarith
    obtain ⟨S, p, hp, hq, h₀, hI⟩ :=
      exists_ordered_ideal_frame_positive v u hv hu hne.symm q hrev
    exact ⟨S, p, hp, hq, Or.inr ⟨h₀, hI⟩⟩

end WP.Geometry.HyperbolicGaussBonnet
