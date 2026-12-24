import Papers.WP.Proof.Analysis.Cohomology.DegreeAssembly

/-! Continuous real-linear maps on values of the actual smooth global forms.
They commute with the genuine exterior derivative and actual atlas gluing. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WP.Geometry.ProjectiveRealCohomology
open SmoothForms ProjectiveDeRham ContinuousAlternatingMap
open scoped ContDiff

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

def smoothCoefficientMap (g : F →L[ℝ] G) (n : ℕ) :
    smoothForms E F n →ₗ[ℝ] smoothForms E G n where
  toFun w := ⟨fun z => g.compContinuousAlternatingMap (w.val z), by
    change ContDiff ℝ ∞ (fun z => g.compContinuousAlternatingMap (w.val z))
    exact (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E F G (Fin n) g).contDiff (n := ∞) |>.comp
      (smooth E F w)⟩
  map_add' a b := by
    apply Subtype.ext
    funext z
    exact _root_.map_add (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E F G (Fin n) g) _ _
  map_smul' r a := by
    apply Subtype.ext
    funext z
    exact _root_.map_smul (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E F G (Fin n) g) r _

theorem differential_smoothCoefficientMap (g : F →L[ℝ] G) (n : ℕ) (w : smoothForms E F n) :
    differential E G n (smoothCoefficientMap g n w) =
      smoothCoefficientMap g (n + 1) (differential E F n w) := by
  apply Subtype.ext
  funext z
  let P := ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E F G (Fin n) g
  have hd : fderiv ℝ (fun z => P (w.val z)) z = P.comp (fderiv ℝ w.val z) :=
    (P.hasFDerivAt.comp z ((smooth E F w).differentiable (by simp) z).hasFDerivAt).fderiv
  change alternatizeUncurryFin (fderiv ℝ (fun z => P (w.val z)) z) =
    g.compContinuousAlternatingMap (alternatizeUncurryFin (fderiv ℝ w.val z))
  rw [hd]
  apply ContinuousAlternatingMap.ext
  intro v
  change alternatizeUncurryFin (P.comp (fderiv ℝ w.val z)) v =
    g (alternatizeUncurryFin (fderiv ℝ w.val z) v)
  rw [alternatizeUncurryFin_apply, alternatizeUncurryFin_apply, _root_.map_sum]
  apply Finset.sum_congr rfl
  intro i _hi
  exact (_root_.map_zsmul g ((-1 : ℤ) ^ (i : ℕ)) _).symm

/-- Postcomposition acts on the same actual atlas-compatible form spaces. -/
def coefficientMap (g : ℂ →L[ℝ] ℂ) (n : ℕ) : atlasForms n →ₗ[ℝ] atlasForms n where
  toFun w := ⟨fun i => smoothCoefficientMap g n (w.val i), by
    intro i j z hz
    change g.compContinuousAlternatingMap ((w.val i).val z) = _
    rw [compatible w i j z hz]
    rfl⟩
  map_add' a b := by
    apply Subtype.ext
    funext i
    exact _root_.map_add (smoothCoefficientMap g n) _ _
  map_smul' r a := by
    apply Subtype.ext
    funext i
    exact _root_.map_smul (smoothCoefficientMap g n) r _

@[simp] theorem coefficientMap_apply (g : ℂ →L[ℝ] ℂ) (n : ℕ) (w : atlasForms n)
    (i : Bool) (z : ℂ) (v : Fin n → ℂ) :
    ((coefficientMap g n w).val i).val z v = g ((w.val i).val z v) := rfl

theorem differential_coefficientMap (g : ℂ →L[ℝ] ℂ) (n : ℕ) (w : atlasForms n) :
    atlasDifferential n (coefficientMap g n w) = coefficientMap g (n + 1) (atlasDifferential n w) := by
  apply Subtype.ext
  funext i
  exact differential_smoothCoefficientMap g n (w.val i)

end WP.Geometry.ProjectiveRealCohomology
