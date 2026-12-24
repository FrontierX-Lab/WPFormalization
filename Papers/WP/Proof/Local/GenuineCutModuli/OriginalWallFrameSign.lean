import Papers.WP.Proof.Local.GenuineCutModuli.OriginalOrderedWallFrame

/-! Comparison of the actual affine chamber sign and a named physical
Möbius frame for the same original lifted geodesic. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 620000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.CutTree

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.FiniteCut
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicDirichlet

variable (Γ : SurfaceGroup) {m : ℕ} (cut : Fin m → PSLAxis Γ)

/-- Both original signed halfplanes in an arbitrary physical frame are the
same two sides of the actual chamber sign, up to its fixed coordinate choice. -/
theorem exists_wallValue_frame_sign (hs : IsSimpleCut Γ cut) (L : LiftedWall Γ cut)
    (P : SL(2,ℝ)) (hP : L.val = range (conjugateAxis P)) :
    ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ ∀ z : ℍ,
      (0 < wallValue Γ cut L z ↔ 0 < e*(P⁻¹ • z).re) := by
  let f := boundaryAxisAffine P
  let A := {z : ℍ | f (klein z) < 0}
  let B := {z : ℍ | (-f) (klein z) < 0}
  have hA : IsPreconnected A := affine_open_side_preconnected f
  have hB : IsPreconnected B := affine_open_side_preconnected (-f)
  have hZero (z : ℍ) : wallValue Γ cut L z = 0 ↔ f (klein z) = 0 :=
    (wallValue_eq_zero_iff Γ cut L z).trans (hP ▸ (boundaryAxisAffine_zero_iff P z).symm)
  have hAN (z : ℍ) (hz : z ∈ A) : wallValue Γ cut L z ≠ 0 := by
    intro he
    change f (klein z) < 0 at hz
    rw [(hZero z).mp he] at hz
    exact (lt_irrefl 0) hz
  have hBN (z : ℍ) (hz : z ∈ B) : wallValue Γ cut L z ≠ 0 := by
    intro he
    have h := (hZero z).mp he
    change (-f) (klein z) < 0 at hz
    simp [ContinuousAffineMap.neg_apply,h] at hz
  have hSameA (x y : ℍ) (hx : x ∈ A) (hy : y ∈ A) :
      (0 < wallValue Γ cut L x ↔ 0 < wallValue Γ cut L y) := by
    rcases same_strict_sign hA _ (wallValue_continuous Γ cut L).continuousOn hAN x y hx hy with h | h
    · exact iff_of_true h.1 h.2
    · exact iff_of_false h.1.not_gt h.2.not_gt
  have hSameB (x y : ℍ) (hx : x ∈ B) (hy : y ∈ B) :
      (0 < wallValue Γ cut L x ↔ 0 < wallValue Γ cut L y) := by
    rcases same_strict_sign hB _ (wallValue_continuous Γ cut L).continuousOn hBN x y hx hy with h | h
    · exact iff_of_true h.1 h.2
    · exact iff_of_false h.1.not_gt h.2.not_gt
  obtain ⟨_,_,_,⟨p,_,hp⟩,⟨q,_,hq⟩,_,_,_⟩ := wall_two_chambers Γ cut hs L
  have hSide (z : ℍ) (hz : wallValue Γ cut L z ≠ 0) : z ∈ A ∨ z ∈ B := by
    rcases lt_or_gt_of_ne (fun h => hz ((hZero z).mpr h)) with hn | hp
    · exact Or.inl hn
    · exact Or.inr (by change (-f) (klein z) < 0; simpa only [ContinuousAffineMap.neg_apply,neg_neg_iff_pos] using hp)
  have hInA (z : ℍ) : z ∈ A ↔ (P⁻¹ • z).re < 0 := boundaryAffine_neg_iff P z
  have hInB (z : ℍ) : z ∈ B ↔ 0 < (P⁻¹ • z).re := by
    change (-f) (klein z) < 0 ↔ _
    rw [ContinuousAffineMap.neg_apply,neg_neg_iff_pos]
    exact boundaryAffine_pos_iff P z
  have hZ (z : ℍ) (he : wallValue Γ cut L z = 0) : (P⁻¹ • z).re = 0 := by
    obtain ⟨t,rfl⟩ := hP ▸ (wallValue_eq_zero_iff Γ cut L z).mp he
    simp [conjugateAxis]
  rcases hSide p hp.ne' with hpa | hpb <;> rcases hSide q hq.ne with hqa | hqb
  · exact False.elim (hq.not_gt ((hSameA p q hpa hqa).mp hp))
  · refine ⟨-1,Or.inr rfl,fun z => ?_⟩
    rw [neg_one_mul,neg_pos]
    by_cases he : wallValue Γ cut L z = 0
    · simp [he,hZ z he]
    · rcases hSide z he with hz | hz
      · exact iff_of_true ((hSameA p z hpa hz).mp hp) ((hInA z).mp hz)
      · exact iff_of_false (fun h => hq.not_gt ((hSameB q z hqb hz).mpr h)) ((hInB z).mp hz).not_gt
  · refine ⟨1,Or.inl rfl,fun z => ?_⟩
    rw [one_mul]
    by_cases he : wallValue Γ cut L z = 0
    · simp [he,hZ z he]
    · rcases hSide z he with hz | hz
      · exact iff_of_false (fun h => hq.not_gt ((hSameA q z hqa hz).mpr h)) ((hInA z).mp hz).not_gt
      · exact iff_of_true ((hSameB p z hpb hz).mp hp) ((hInB z).mp hz)
  · exact False.elim (hq.not_gt ((hSameB p q hpb hqb).mp hp))

end WP.V5.Local.CutTree
