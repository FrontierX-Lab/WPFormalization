import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeRealTop

/-! The same top form, alternating in the real weight differentials. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.Hodge.Character

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {n : ℕ}

private theorem weight_update [DecidableEq (Fin n)] (w : Fin n → V →L[ℝ] ℝ)
    (a : Fin n → V →L[ℂ] ℂ) (x : Fin (n + n) → V) (i : Fin n) (b : V →L[ℝ] ℝ) :
    (Matrix.of fun j k => stack (Function.update w i b) a j (x k)) =
      (Matrix.of fun j k => stack w a j (x k)).updateRow (Fin.castAdd n i)
        (fun k => (b (x k) : ℂ)) := by
  ext j k
  refine Fin.addCases (fun t => ?_) (fun t => ?_) j
  · simp only [Matrix.of_apply, stack, Matrix.updateRow_apply, Fin.castAdd_inj,
      Fin.append_left]
    by_cases h : t = i
    · rw [h, Function.update_self, ite_eq_left rfl]
      rfl
    rw [Function.update_of_ne h, ite_eq_right h]
  · have h : Fin.natAdd n t ≠ Fin.castAdd n i := by
      intro e
      have t' : n + t.val = i.val := congrArg Fin.val e
      omega
    simp only [Matrix.of_apply, stack, Matrix.updateRow_apply, ite_eq_right h,
      Fin.append_right]

private def complexWeights : (V →L[ℝ] ℝ) [⋀^Fin n]→ₗ[ℝ]
    ((⋀[ℂ]^n (V →L[ℂ] ℂ)) →ₗ[ℂ] (V [⋀^Fin (n + n)]→L[ℝ] ℂ)) where
  toFun := complexTop
  map_update_add' w i b c := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro a
    apply ContinuousAlternatingMap.ext
    intro x
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.add_apply,
      ContinuousAlternatingMap.add_apply, complexTop_simple, weight_update]
    have h : (fun k => ((b + c) (x k) : ℂ)) =
        (fun k => (b (x k) : ℂ)) + (fun k => (c (x k) : ℂ)) := by
      funext k
      simp
    rw [h, Matrix.det_updateRow_add]
  map_update_smul' w i r b := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro a
    apply ContinuousAlternatingMap.ext
    intro x
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.smul_apply,
      ContinuousAlternatingMap.smul_apply, complexTop_simple, weight_update]
    have h : (fun k => ((r • b) (x k) : ℂ)) = (r : ℂ) • (fun k => (b (x k) : ℂ)) := by
      funext k
      simp
    rw [h, Matrix.det_updateRow_smul, Complex.real_smul]
  map_eq_zero_of_eq' w i j h ne := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro a
    apply ContinuousAlternatingMap.ext
    intro x
    change complexTop w (exteriorPower.ιMulti ℂ n a) x = 0
    rw [complexTop_simple]
    apply Matrix.det_zero_of_row_eq (show Fin.castAdd n i ≠ Fin.castAdd n j from
      mt Fin.castAdd_inj.mp ne)
    funext k
    simp only [Matrix.of_apply, stack, Fin.append_left, h]

private def realProject (c : ℂ) (T : ⋀[ℂ]^n (V →L[ℂ] ℂ)) :
    ((⋀[ℂ]^n (V →L[ℂ] ℂ)) →ₗ[ℂ] (V [⋀^Fin (n + n)]→L[ℝ] ℂ)) →ₗ[ℝ]
      (V [⋀^Fin (n + n)]→L[ℝ] ℝ) where
  toFun L := (Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ c)).compContinuousAlternatingMap
    (L T)
  map_add' L M := by
    apply ContinuousAlternatingMap.ext
    intro x
    change (c * (L T x + M T x)).re = (c * L T x).re + (c * M T x).re
    rw [mul_add, Complex.add_re]
  map_smul' r L := by
    apply ContinuousAlternatingMap.ext
    intro x
    change (c * (r • L T x)).re = r • (c * L T x).re
    rw [mul_smul_comm, Complex.smul_re]

/-- The weight differentials occur in alternating order, with no factorial. -/
def weightTop (c : ℂ) (T : ⋀[ℂ]^n (V →L[ℂ] ℂ)) :
    (V →L[ℝ] ℝ) [⋀^Fin n]→ₗ[ℝ] (V [⋀^Fin (n + n)]→L[ℝ] ℝ) :=
  (realProject c T).compAlternatingMap complexWeights

theorem weightTop_apply (c : ℂ) (T : ⋀[ℂ]^n (V →L[ℂ] ℂ)) (w : Fin n → V →L[ℝ] ℝ) :
    weightTop c T w = realTop c w T := rfl

end WP.AlgebraicGeometry.MarkedCurves.Hodge.Character
