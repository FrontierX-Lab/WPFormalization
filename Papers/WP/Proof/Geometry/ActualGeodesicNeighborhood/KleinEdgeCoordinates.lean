import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.KleinEdgeParameter
import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.RibbonVertexSector

/-! One actual lifted oriented edge has common affine Klein coordinates
with the literal floor (t,0) and clockwise transverse direction. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Topology
open scoped UpperHalfPlane unitInterval

namespace WP.V5.Stage1.GeodesicNeighborhood

open WP.Geometry.HyperbolicModel WP.Geometry.EuclideanConvexFan
open WP.Geometry.HyperbolicGaussBonnet

private theorem edgeCrossClockwise (u : ℂ) : cross u (-(u * Complex.I)) = -‖u‖ ^ 2 := by
  simp only [cross,Complex.neg_re,Complex.neg_im,Complex.mul_re,Complex.mul_im,
    Complex.I_re,Complex.I_im,mul_zero,mul_one,zero_add,sub_self,zero_sub,
    Complex.sq_norm,Complex.normSq_apply]
  ring

/-- The common affine frame sends the initial and final edge lifts to
(0,0) and (1,0) and its positive second coordinate is clockwise. -/
def kleinOrientedEdgeFrame (A B : ℂ) (hAB : A ≠ B) : ℂ ≃ₜ (ℝ × ℝ) :=
  let u := B - A
  let v := -(u * Complex.I)
  have hCross : cross u v ≠ 0 := by
    rw [edgeCrossClockwise]
    exact neg_ne_zero.mpr (pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hAB.symm)))
  let C := cornerLinearHomeomorph u v hCross
  { toFun := fun z => C.symm (z - A)
    invFun := fun p => A + C p
    left_inv := by
      intro z
      change A + C (C.symm (z - A)) = z
      rw [C.apply_symm_apply]
      abel
    right_inv := by
      intro p
      change C.symm (A + C p - A) = p
      rw [add_comm A,add_sub_cancel_right,C.symm_apply_apply]
    continuous_toFun := C.symm.continuous.comp (continuous_id.sub continuous_const)
    continuous_invFun := continuous_const.add C.continuous }

theorem kleinOrientedEdgeFrame_apply_floor (A B : ℂ) (hAB : A ≠ B) (t : ℝ) :
    kleinOrientedEdgeFrame A B hAB (A + t • (B-A)) = (t,0) := by
  apply (kleinOrientedEdgeFrame A B hAB).symm.injective
  rw [Homeomorph.symm_apply_apply]
  change A + t • (B-A) = A + (t • (B-A) + (0 : ℝ) • (-( (B-A) * Complex.I)))
  simp

/-- Strict right-hand side of the actual oriented edge line in these
coordinates, including for any deck-transported vertex half-corner. -/
theorem kleinOrientedEdgeFrame_snd_pos_iff (A B : ℂ) (hAB : A ≠ B) (z : ℂ) :
    0 < (kleinOrientedEdgeFrame A B hAB z).2 ↔ cross (B-A) (z-A) < 0 := by
  change 0 < cross (B-A) (z-A) / cross (B-A) (-((B-A)*Complex.I)) ↔ _
  rw [edgeCrossClockwise]
  have h : -(‖B - A‖ ^ 2) < 0 := neg_lt_zero.mpr
    (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hAB.symm)))
  rw [div_pos_iff]
  simp [not_lt.mpr h.le,h]

/-- Affine normalization of the entire actual oriented geodesic edge,
with the original edge parameter carried by a homeomorphism. -/
theorem exists_actual_klein_oriented_edge_coordinates
    (a : ℝ → ℍ) (ha : Isometry a) (s t : ℝ) (hst : s < t) :
    ∃ (D : ℂ ≃ₜ (ℝ × ℝ)) (P : Set.Icc s t ≃ₜ I),
      D (klein (a s)) = (0,0) ∧ D (klein (a t)) = (1,0) ∧
      (∀ p, D (klein (a p.val)) = ((P p).val,0)) ∧
      ∀ z, 0 < (D z).2 ↔ cross (klein (a t) - klein (a s)) (z - klein (a s)) < 0 := by
  have hne : klein (a s) ≠ klein (a t) := fun he => hst.ne (ha.injective (klein_injective he))
  let D := kleinOrientedEdgeFrame (klein (a s)) (klein (a t)) hne
  obtain ⟨P,hP,_,_⟩ := exists_actual_klein_edge_parameter a ha s t hst
  refine ⟨D,P,?_,?_,?_,fun z => kleinOrientedEdgeFrame_snd_pos_iff _ _ _ z⟩
  · simpa only [zero_smul,add_zero] using kleinOrientedEdgeFrame_apply_floor _ _ hne 0
  · have he : klein (a s) + (1 : ℝ) • (klein (a t) - klein (a s)) = klein (a t) := by
      rw [one_smul]
      abel
    rw [←he]
    exact kleinOrientedEdgeFrame_apply_floor _ _ hne 1
  · intro p
    rw [hP]
    exact kleinOrientedEdgeFrame_apply_floor _ _ hne _

end WP.V5.Stage1.GeodesicNeighborhood
