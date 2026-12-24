import Papers.WP.Proof.Analysis.Cohomology.SmoothForms

/-! Pullback of genuine smooth forms by continuous linear maps and the induced
map on the actual additive cohomology quotients. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WP.Geometry.SmoothForms
open ContinuousAlternatingMap
open scoped ContDiff
variable {E G F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The genuine pullback formula, using the given linear map in every slot. -/
def linearPullback (f : E →L[ℝ] G) (n : ℕ) :
    smoothForms G F n →ₗ[ℝ] smoothForms E F n where
  toFun w := ⟨fun x => (w.val (f x)).compContinuousLinearMap f, by
    change ContDiff ℝ ∞ (fun x => (w.val (f x)).compContinuousLinearMap f)
    exact (compContinuousLinearMapCLM (F := F) (ι := Fin n) f).contDiff (n := ∞) |>.comp
      ((smooth G F w).comp f.contDiff)⟩
  map_add' w v := by
    apply Subtype.ext
    funext x
    exact map_add (compContinuousLinearMapCLM f) (w.val (f x)) (v.val (f x))
  map_smul' r w := by
    apply Subtype.ext
    funext x
    exact map_smul (compContinuousLinearMapCLM f) r (w.val (f x))

/-- The genuine Mathlib exterior derivative commutes with this pullback. -/
theorem differential_linearPullback (f : E →L[ℝ] G) (n : ℕ)
    (w : smoothForms G F n) :
    differential E F n (linearPullback f n w) =
      linearPullback f (n + 1) (differential G F n w) := by
  apply Subtype.ext
  funext x
  change extDeriv (fun x => (w.val (f x)).compContinuousLinearMap f) x =
    (extDeriv w.val (f x)).compContinuousLinearMap f
  simpa only [ContinuousLinearMap.fderiv] using
    (extDeriv_pullback ((smooth G F w).differentiable (by simp)).differentiableAt
      (f.contDiff (n := ∞)).contDiffAt (by simp) (x := x))

def closedLinearPullback (f : E →L[ℝ] G) (n : ℕ) :
    closedForms G F n →ₗ[ℝ] closedForms E F n where
  toFun w := ⟨linearPullback f n w.val, by
    change differential E F n (linearPullback f n w.val) = 0
    rw [differential_linearPullback, w.property, _root_.map_zero]⟩
  map_add' _ _ := Subtype.ext (map_add (linearPullback f n) _ _)
  map_smul' _ _ := Subtype.ext (map_smul (linearPullback f n) _ _)

theorem linearPullback_exact (f : E →L[ℝ] G) (n : ℕ)
    (w : closedForms G F (n + 1)) (hw : w ∈ exactForms G F n) :
    closedLinearPullback f (n + 1) w ∈ exactForms E F n := by
  obtain ⟨v, hv⟩ := hw
  refine ⟨linearPullback f n v, ?_⟩
  rw [differential_linearPullback, hv]
  rfl

/-- Pullback on the genuine quotient of closed forms by exact forms. -/
def cohomologyLinearPullback (f : E →L[ℝ] G) (n : ℕ) :
    CohomologySucc G F n →ₗ[ℝ] CohomologySucc E F n :=
  (exactForms G F n).mapQ (exactForms E F n) (closedLinearPullback f (n + 1))
    (fun w hw => linearPullback_exact f n w hw)

@[simp] theorem cohomologyLinearPullback_classMap (f : E →L[ℝ] G) (n : ℕ)
    (w : closedForms G F (n + 1)) :
    cohomologyLinearPullback f n (classMap G F n w) =
      classMap E F n (closedLinearPullback f (n + 1) w) := rfl

end WP.Geometry.SmoothForms
