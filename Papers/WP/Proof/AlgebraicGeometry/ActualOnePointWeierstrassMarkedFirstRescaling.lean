import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassMarkedFirstNeighbourhood
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassAmbientRescaling

/-! The original quartic and sextic action on the first neighborhood of the mark. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MvPolynomial
open scoped DualNumber WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

variable (R : Type*) [CommRing R] (A B : R) (u : Rˣ)

private abbrev A' := (u : R) ^ 4 * A
private abbrev B' := (u : R) ^ 6 * B
private abbrev S := normalizedChartRing R A B 1
private abbrev T := normalizedChartRing R (A' R A u) (B' R B u) 1
private abbrev m := Ideal.Quotient.mk (normalizedChartIdeal R A B 1)

private theorem ambientRescale_Y : ambientRescale u (X (1 : Fin 3)) = X 1 := by
  change eval₂Hom C _ (X (1 : Fin 3)) = X 1
  rw [eval₂Hom_X']
  change C (1 : R) * X 1 = X 1
  simp

private def markedChartRescale : T R A B u →+* S R A B := by
  let g := (m R A B).comp (ambientRescale u)
  have h : normalizedChartIdeal R (A' R A u) (B' R B u) 1 ≤ RingHom.ker g := by
    rw [normalizedChartIdeal, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · change m R A B (ambientRescale u (X 1 - 1)) = 0
      rw [map_sub, ambientRescale_Y, map_one]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self (0 : Fin 2)))
    · change m R A B (ambientRescale u (equation R (A' R A u) (B' R B u))) = 0
      rw [ambientRescale_equation, map_mul]
      change _ * Ideal.Quotient.mk (normalizedChartIdeal R A B 1) (equation R A B) = 0
      rw [normalizedChart_equation, mul_zero]
  exact Ideal.Quotient.lift _ g (fun _ hp => h hp)

private theorem markedChartRescale_ground (r : R) : markedChartRescale R A B u (algebraMap R
  (T R A B u) r) =
    algebraMap R (S R A B) r := by
  change m R A B (ambientRescale u (C r)) = _
  rw [ambientRescale_C]
  rfl

private theorem markedChartRescale_x :
    markedChartRescale R A B u (normalizedChartVariable R (A' R A u) (B' R B u) 1 0) =
      algebraMap R (S R A B) (↑u⁻¹ : R) * normalizedChartVariable R A B 1 0 := by
  change m R A B (eval₂Hom C _ (X (0 : Fin 3))) = _
  rw [eval₂Hom_X']
  change m R A B (C (↑u⁻¹ : R) * X 0) = _
  rw [map_mul]
  rfl

private theorem markedChartRescale_z :
    markedChartRescale R A B u (normalizedChartVariable R (A' R A u) (B' R B u) 1 2) =
      algebraMap R (S R A B) ((↑u⁻¹ : R) ^ 3) * normalizedChartVariable R A B 1 2 := by
  change m R A B (eval₂Hom C _ (X (2 : Fin 3))) = _
  rw [eval₂Hom_X']
  change m R A B (C ((↑u⁻¹ : R) ^ 3) * X 2) = _
  rw [map_mul]
  rfl

private theorem markedChartRescale_eval :
    (normalizedMarkedEvaluation R A B).comp (markedChartRescale R A B u) =
      normalizedMarkedEvaluation R (A' R A u) (B' R B u) := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro r
    change normalizedMarkedEvaluation R A B (markedChartRescale R A B u (algebraMap R (T R A
      B u) r)) =
      normalizedMarkedEvaluation R (A' R A u) (B' R B u) (algebraMap R (T R A B u) r)
    rw [markedChartRescale_ground, normalizedMarkedEvaluation_ground,
      normalizedMarkedEvaluation_ground]
  · intro i
    change normalizedMarkedEvaluation R A B (markedChartRescale R A B u
      (normalizedChartVariable R (A' R A u) (B' R B u) 1 i)) =
      normalizedMarkedEvaluation R (A' R A u) (B' R B u) (normalizedChartVariable R (A' R A
        u) (B' R B u) 1 i)
    rw [normalizedMarkedEvaluation_variable]
    fin_cases i
    · change normalizedMarkedEvaluation R A B (markedChartRescale R A B u
        (normalizedChartVariable R (A' R A u) (B' R B u) 1 0)) = 0
      rw [markedChartRescale_x, map_mul, normalizedMarkedEvaluation_variable]
      exact mul_zero _
    · change normalizedMarkedEvaluation R A B (markedChartRescale R A B u
        (normalizedChartVariable R (A' R A u) (B' R B u) 1 1)) = 1
      simp only [normalizedChartVariable_self, map_one]
    · change normalizedMarkedEvaluation R A B (markedChartRescale R A B u
        (normalizedChartVariable R (A' R A u) (B' R B u) 1 2)) = 0
      rw [markedChartRescale_z, map_mul, normalizedMarkedEvaluation_variable]
      exact mul_zero _

private abbrev originalQ := Ideal.Quotient.mk ((markedChartIdeal R A B) ^ 2)
private abbrev changedQ := Ideal.Quotient.mk ((markedChartIdeal R (A' R A u) (B' R B u)) ^ 2)

private theorem markedChartRescale_square : (markedChartIdeal R (A' R A u) (B' R B u)) ^ 2 ≤
    RingHom.ker ((originalQ R A B).comp (markedChartRescale R A B u)) := by
  have h (r : T R A B u) (hr : r ∈ markedChartIdeal R (A' R A u) (B' R B u)) :
      markedChartRescale R A B u r ∈ markedChartIdeal R A B :=
    (RingHom.congr_fun (markedChartRescale_eval R A B u) r).trans hr
  rw [pow_two, Ideal.mul_le]
  intro r hr s hs
  change originalQ R A B (markedChartRescale R A B u (r * s)) = 0
  rw [map_mul]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  rw [pow_two]
  exact Ideal.mul_mem_mul (h r hr) (h s hs)

/-- Pullback by the original weighted change on the actual first marked neighborhood. -/
def markedChartFirstRescale : MarkedChartFirstRing R (A' R A u) (B' R B u) →ₐ[R]
  MarkedChartFirstRing R A B where
  toRingHom := Ideal.Quotient.lift _ _ (fun _ h => markedChartRescale_square R A B u h)
  commutes' r := by
    change originalQ R A B (markedChartRescale R A B u (algebraMap R (T R A B u) r)) = _
    rw [markedChartRescale_ground]
    rfl

/-- The pullback of the actual cotangent parameter is multiplied by the inverse rescaling unit. -/
theorem markedChartFirstRescale_parameter :
    markedChartFirstEquiv R A B (markedChartFirstRescale R A B u
      (changedQ R A B u (normalizedChartVariable R (A' R A u) (B' R B u) 1 0))) =
      algebraMap R (DualNumber R) (↑u⁻¹ : R) * DualNumber.eps := by
  change markedChartFirstEquiv R A B (originalQ R A B (markedChartRescale R A B u
    (normalizedChartVariable R (A' R A u) (B' R B u) 1 0))) = _
  rw [markedChartRescale_x, map_mul, map_mul, markedChartFirstEquiv_parameter]
  change markedChartFirstEquiv R A B (algebraMap R (MarkedChartFirstRing R A B) (↑u⁻¹ : R)) *
    DualNumber.eps = _
  rw [AlgEquiv.commutes]

theorem markedChartFirstRescale_fst
    (t : MarkedChartFirstRing R (A' R A u) (B' R B u)) :
    (markedChartFirstEquiv R A B (markedChartFirstRescale R A B u t)).fst =
      (markedChartFirstEquiv R (A' R A u) (B' R B u) t).fst := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective t
  change (markedChartFirstEquiv R A B (originalQ R A B (markedChartRescale R A B u a))).fst =
    (markedChartFirstEquiv R (A' R A u) (B' R B u) (changedQ R A B u a)).fst
  rw [markedChartFirstEquiv_fst_quotient, markedChartFirstEquiv_fst_quotient]
  exact RingHom.congr_fun (markedChartRescale_eval R A B u) a

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
