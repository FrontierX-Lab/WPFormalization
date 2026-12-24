import Papers.WP.Proof.Geometry.ProjectiveRelativeCotangentFibers
import Papers.WP.Proof.Geometry.FourPointMarkedDifferential

noncomputable section
namespace WP.Geometry.ProjectiveNodal
open Set

def complexDualModelEquiv : (ℂ →L[ℂ] ℂ) ≃L[ℂ] ℂ :=
  (LinearMap.toContinuousLinearMap.symm.trans
    (LinearMap.ringLmapEquivSelf ℂ ℂ ℂ)).toContinuousLinearEquiv

theorem complexDualModelEquiv_apply (f : ℂ →L[ℂ] ℂ) :
    complexDualModelEquiv f = f 1 := rfl

def markedCotangentCoordinateAt (a : Fin 4) (i : Fin 3) (b : PLine)
    (hb : b ∈ range (basePatch i)) : MarkedCotangentFiber a b ≃L[ℂ] ℂ :=
  ((markedVerticalCoordinateAt a i b hb).arrowCongr
    (ContinuousLinearEquiv.refl ℂ ℂ)).trans complexDualModelEquiv

theorem markedCotangentCoordinateAt_apply (a : Fin 4) (i : Fin 3) (b : PLine)
    (hb : b ∈ range (basePatch i)) (α : MarkedCotangentFiber a b) :
    markedCotangentCoordinateAt a i b hb α =
      α ((markedVerticalCoordinateAt a i b hb).symm 1) := rfl

theorem markedCotangentCoordinateAt_evaluation (a : Fin 4) (i : Fin 3) (b : PLine)
    (hb : b ∈ range (basePatch i)) (α : MarkedCotangentFiber a b)
    (v : fourPointVerticalTangent (fourPointSection a b)) :
    α v = markedCotangentCoordinateAt a i b hb α * markedVerticalCoordinateAt a i b hb v := by
  let e := markedVerticalCoordinateAt a i b hb
  have he : e.symm (e v • (1 : ℂ)) = v := by simp
  conv_lhs => rw [← he, map_smul, map_smul]
  change e v * α (e.symm 1) = α (e.symm 1) * e v
  exact mul_comm _ _

/-- Transition coefficient for the actual vertical tangent coordinates, directed i → j. -/
def markedVerticalTransitionScalar (a : Fin 4) (i j : Fin 3) (b : PLine)
    (hi : b ∈ range (basePatch i)) (hj : b ∈ range (basePatch j)) : ℂ :=
  markedVerticalCoordinateAt a j b hj ((markedVerticalCoordinateAt a i b hi).symm 1)

theorem markedVerticalTransitionScalar_ne_zero (a : Fin 4) (i j : Fin 3) (b : PLine)
    (hi : b ∈ range (basePatch i)) (hj : b ∈ range (basePatch j)) :
    markedVerticalTransitionScalar a i j b hi hj ≠ 0 := by
  change (markedVerticalCoordinateAt a j b hj)
    ((markedVerticalCoordinateAt a i b hi).symm 1) ≠ 0
  simp

theorem markedVerticalCoordinate_transition (a : Fin 4) (i j : Fin 3) (b : PLine)
    (hi : b ∈ range (basePatch i)) (hj : b ∈ range (basePatch j))
    (v : fourPointVerticalTangent (fourPointSection a b)) :
    markedVerticalCoordinateAt a j b hj v =
      markedVerticalTransitionScalar a i j b hi hj * markedVerticalCoordinateAt a i b hi v := by
  let e := markedVerticalCoordinateAt a i b hi
  have he : e.symm (e v • (1 : ℂ)) = v := by simp
  conv_lhs => rw [← he, map_smul, map_smul]
  change e v * markedVerticalTransitionScalar a i j b hi hj =
    markedVerticalTransitionScalar a i j b hi hj * e v
  exact mul_comm _ _

theorem markedVerticalTransitionScalar_inverse (a : Fin 4) (i j : Fin 3) (b : PLine)
    (hi : b ∈ range (basePatch i)) (hj : b ∈ range (basePatch j)) :
    markedVerticalTransitionScalar a j i b hj hi =
      (markedVerticalTransitionScalar a i j b hi hj)⁻¹ := by
  have he := markedVerticalCoordinate_transition a i j b hi hj
    ((markedVerticalCoordinateAt a j b hj).symm 1)
  rw [ContinuousLinearEquiv.apply_symm_apply] at he
  change 1 = markedVerticalTransitionScalar a i j b hi hj *
    markedVerticalTransitionScalar a j i b hj hi at he
  exact eq_inv_of_mul_eq_one_right he.symm

/-- Covectors transform by the reciprocal of the actual tangent transition. -/
theorem markedCotangentCoordinate_transition (a : Fin 4) (i j : Fin 3) (b : PLine)
    (hi : b ∈ range (basePatch i)) (hj : b ∈ range (basePatch j))
    (α : MarkedCotangentFiber a b) :
    markedCotangentCoordinateAt a j b hj α =
      (markedVerticalTransitionScalar a i j b hi hj)⁻¹ *
        markedCotangentCoordinateAt a i b hi α := by
  rw [markedCotangentCoordinateAt_apply]
  rw [markedCotangentCoordinateAt_evaluation a i b hi]
  change markedCotangentCoordinateAt a i b hi α * markedVerticalTransitionScalar a j i b hj hi = _
  rw [markedVerticalTransitionScalar_inverse, mul_comm]

theorem markedVerticalTransitionScalar_cocycle (a : Fin 4) (i j k : Fin 3) (b : PLine)
    (hi : b ∈ range (basePatch i)) (hj : b ∈ range (basePatch j))
    (hk : b ∈ range (basePatch k)) :
    markedVerticalTransitionScalar a i k b hi hk =
      markedVerticalTransitionScalar a j k b hj hk * markedVerticalTransitionScalar a i j b hi hj :=
  markedVerticalCoordinate_transition a j k b hj hk ((markedVerticalCoordinateAt a i b hi).symm 1)

end WP.Geometry.ProjectiveNodal
