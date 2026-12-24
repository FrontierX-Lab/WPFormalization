import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassMarkedLocalPoleRing
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassAffineCoordinates
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassLaurentShapes

/-! Low pole shapes in the actual marked local ring of the original short model. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open HomogeneousLocalization

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

variable (R : Type) [CommRing R] [IsLocalRing R] (A B : R)

private abbrev S := chartRing R A B 1
private abbrev M := ShortCubicMarkedLocalRing R A B
private abbrev L := ShortCubicMarkedPuncturedRing R A B
private abbrev t := shortCubic_markedLocalParameter R A B
private abbrev a := algebraMap (S R A B) (M R A B)
private abbrev l := algebraMap (M R A B) (L R A B)
private abbrev ε := shortCubic_markedLocalEvaluation R A B
private abbrev g := a R A B (shortCubic_markedPoleFactor R A B)

/-- The actual Z-chart coordinate ring restricts along the original Y/Z overlap. -/
def shortCubic_affineToMarkedPunctured : zChartAlgebra A B →+* L R A B :=
  ((shortCubic_overlapToMarkedPunctured R A B).comp (affineIntoMarkOverlap R A B)).comp
    (zChartEquiv R A B).symm.toRingHom

private abbrev ρ := shortCubic_affineToMarkedPunctured R A B

omit [IsLocalRing R] in
private theorem ground_overlap (r : R) :
    affineIntoMarkOverlap R A B (chartGround R A B 2 r) =
      markIntoAffineOverlap R A B (chartGround R A B 1 r) := by
  unfold chartGround markIntoAffineOverlap affineIntoMarkOverlap
  simp only [RingHom.comp_apply, awayMap_fromZeroRingHom]

theorem shortCubic_affineToMarkedPunctured_ground (r : R) :
    ρ R A B (algebraMap R (zChartAlgebra A B) r) =
      l R A B (a R A B (chartGround R A B 1 r)) := by
  rw [← zChartEquiv_ground R A B r]
  change shortCubic_overlapToMarkedPunctured R A B
    (affineIntoMarkOverlap R A B ((zChartEquiv R A B).symm
      (zChartEquiv R A B (chartGround R A B 2 r)))) = _
  rw [RingEquiv.symm_apply_apply, ground_overlap, shortCubic_overlapToMarkedPunctured_mark]

theorem shortCubic_affineToMarkedPunctured_clears_coordinates :
    l R A B (t R A B) ^ 2 * ρ R A B (zChartAlgebraX A B) = l R A B (g R A B) ∧
      l R A B (t R A B) ^ 3 * ρ R A B (zChartAlgebraY A B) = l R A B (g R A B) := by
  let Q := shortCubic_overlapToMarkedPunctured R A B
  have hX : ρ R A B (zChartAlgebraX A B) =
      Q (affineIntoMarkOverlap R A B (chartCoordinate R A B 2 0)) := by
    have h := zChartEquiv_coordinate_overRing R A B 0
    change zChartEquiv R A B (chartCoordinate R A B 2 0) = zChartAlgebraX A B at h
    rw [← h]
    change Q (affineIntoMarkOverlap R A B ((zChartEquiv R A B).symm
      (zChartEquiv R A B (chartCoordinate R A B 2 0)))) = _
    rw [RingEquiv.symm_apply_apply]
  have hY : ρ R A B (zChartAlgebraY A B) =
      Q (affineIntoMarkOverlap R A B (chartCoordinate R A B 2 1)) := by
    have h := zChartEquiv_coordinate_overRing R A B 1
    change zChartEquiv R A B (chartCoordinate R A B 2 1) = zChartAlgebraY A B at h
    rw [← h]
    change Q (affineIntoMarkOverlap R A B ((zChartEquiv R A B).symm
      (zChartEquiv R A B (chartCoordinate R A B 2 1)))) = _
    rw [RingEquiv.symm_apply_apply]
  rw [hX, hY]
  obtain ⟨hx, hy⟩ := shortCubic_markedPoleFactor_clears_coordinates R A B
  exact ⟨by simpa only [Q, map_mul, map_pow, shortCubic_overlapToMarkedPunctured_mark] using
      congrArg Q hx,
    by simpa only [Q, map_mul, map_pow, shortCubic_overlapToMarkedPunctured_mark] using
      congrArg Q hy⟩

/-- Regularization at the actual marked stalk detects the original three low-pole coefficients. -/
theorem shortCubic_affine_poleProfile (n : ℕ) (hn : n ≤ 3) (f : zChartAlgebra A B)
    (hf : ∃ v : M R A B, l R A B v = l R A B (t R A B) ^ n * ρ R A B f) :
    ∃ c s d : R, f = algebraMap R (zChartAlgebra A B) c +
      algebraMap R (zChartAlgebra A B) s * zChartAlgebraX A B +
        algebraMap R (zChartAlgebra A B) d * zChartAlgebraY A B ∧ (n < 3 → d = 0) := by
  let : Algebra R (M R A B) := ((a R A B).comp (chartGround R A B 1)).toAlgebra
  let : Algebra R (L R A B) := ((l R A B).comp ((a R A B).comp (chartGround R A B 1))).toAlgebra
  let J : M R A B →ₐ[R] L R A B := ⟨l R A B, fun _ => rfl⟩
  let E : M R A B →ₐ[R] R := ⟨ε R A B, fun r => by
    change ε R A B (a R A B (chartGround R A B 1 r)) = r
    rw [shortCubic_markedLocalEvaluation_ground, markChartEvaluation_ground]⟩
  let P : zChartAlgebra A B →ₐ[R] L R A B :=
    ⟨ρ R A B, shortCubic_affineToMarkedPunctured_ground R A B⟩
  have hG : E (g R A B) = 1 := by
    change ε R A B (a R A B (shortCubic_markedPoleFactor R A B)) = 1
    rw [shortCubic_markedLocalEvaluation_ground, shortCubic_markedPoleFactor_evaluation]
  obtain ⟨hx, hy⟩ := shortCubic_affineToMarkedPunctured_clears_coordinates R A B
  exact zChartAlgebra_laurentShape_through_three J (shortCubic_markedPunctured_injective R A B) E P
    (t R A B) (g R A B) (g R A B) (shortCubic_markedLocalParameter_evaluation R A B) hG hG
    hx hy n hn f hf

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
