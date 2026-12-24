import Papers.WP.Proof.Critical.ActualNonsimpleSupport.Existence
import Math.Geometry.PoincareAreaBasic

/-! Positive complexity and exact physical normalization from the SAME
existing intrinsic data. No positive-complexity or nonannularity field is
assumed: a genuine interior ball has positive original hyperbolic area. -/
noncomputable section
universe u v
namespace WP.V5.Stage1.NonsimpleArea
open Set MeasureTheory WP.External.HyperbolicPacking WP.External.ShortFillingGeometry

/-- Nonempty actual interior forces positive inherited physical area. -/
theorem area_pos_of_intrinsicInterior_nonempty (B : BorderedGeometry.{u,v})
    (hI : (intrinsicInterior B).Nonempty) : 0 < B.surface.area univ := by
  obtain ⟨p, z, hz, _he⟩ := hI
  obtain ⟨r, hr, _hsub, _hiso, harea⟩ := B.surface.local_area z hz
  have hvol := (WP.Geometry.HyperbolicArea.volume_ball_pos_lt_top z r hr).1
  have he := harea (Metric.ball z r) Set.Subset.rfl measurableSet_ball
  exact lt_of_lt_of_le (he.symm ▸ hvol) (measure_mono (Set.subset_univ _))

/-- This is derived from actual local area and Gauss--Bonnet, not the weak
numeric BorderedGeometry.euler_negative inequality alone. -/
theorem negativeEuler_pos_of_intrinsicInterior_nonempty (B : BorderedGeometry.{u,v})
    (hI : (intrinsicInterior B).Nonempty) : 0 < B.negativeEuler := by
  have hp := area_pos_of_intrinsicInterior_nonempty B hI
  by_contra hn
  have hz : B.negativeEuler = 0 := by omega
  rw [B.gauss_bonnet, hz] at hp
  simp at hp

/-- Every full original single-curve piece has the exact stable carrier
complexity, the sharp physical lower length bound, and positive actual slots. -/
theorem single_curve_piece_normalization (B : BorderedGeometry.{u,v})
    (γ : B.curves.Primitive) (Q : SingleCurvePieceData B γ) :
    1 ≤ Q.piece.model.negativeEuler ∧
      Q.piece.model.negativeEuler =
        2 * Q.piece.model.genus + Q.piece.model.cusps + Q.piece.model.boundaries - 2 ∧
      0 < Q.piece.model.surface.area univ ∧
      Real.pi * (Q.piece.model.negativeEuler : ℝ) / 2 ≤ B.curves.length γ ∧
      ∀ j : Fin Q.piece.model.boundaries,
        0 < Q.piece.model.curves.length (Q.piece.boundary.curve j) := by
  have hI : (intrinsicInterior Q.piece.model).Nonempty := by
    obtain ⟨p, hp⟩ := WP.Critical.ShortConfiguration.primitive_trace_nonempty B γ
    obtain ⟨q, hq, _he⟩ := Q.contains hp
    exact ⟨q, hq⟩
  have hm := negativeEuler_pos_of_intrinsicInterior_nonempty Q.piece.model hI
  have heuler := Q.piece.model.euler_eq
  have harea : (Q.piece.model.surface.area univ).toReal =
      2 * Real.pi * (Q.piece.model.negativeEuler : ℝ) := by
    rw [Q.piece.model.gauss_bonnet, ENNReal.toReal_ofReal (by positivity)]
  have hlength := Q.area_le
  rw [harea] at hlength
  refine ⟨by omega, by omega, area_pos_of_intrinsicInterior_nonempty _ hI, ?_, ?_⟩
  · nlinarith
  · intro j
    exact (Q.piece.model.curves.representative (Q.piece.boundary.curve j)).period_pos

end WP.V5.Stage1.NonsimpleArea
