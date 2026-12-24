import Papers.WP.Proof.Analysis.Cohomology.SmoothProducts

/-! Genuine exterior-derivative product rules in the nontrivial degrees of the
real two-dimensional projective line. -/
noncomputable section
namespace WP.Geometry.ProjectiveWedge
open SmoothForms ProjectiveDeRham
open scoped ContDiff

theorem differential_zero_apply (f : smoothForms ℂ ℂ 0) (z : ℂ) (v : Fin 1 → ℂ) :
    (differential ℂ ℂ 0 f).val z v = fderiv ℝ (scalarCoefficient f) z (v 0) := by
  change extDeriv f.val z v = _
  rw [extDeriv_apply ((smooth ℂ ℂ f).differentiable (by simp)).differentiableAt,
    Fin.sum_univ_one]
  have he : (fun x => f.val x ((0 : Fin 1).removeNth v)) = scalarCoefficient f := by
    funext x
    apply congrArg (f.val x)
    funext k
    exact Fin.elim0 k
  rw [he]
  simp

theorem differential_one_apply (a : smoothForms ℂ ℂ 1) (z : ℂ) (v : Fin 2 → ℂ) :
    (differential ℂ ℂ 1 a).val z v =
      fderiv ℝ (fun x => a.val x (fun _ => v 1)) z (v 0) -
        fderiv ℝ (fun x => a.val x (fun _ => v 0)) z (v 1) := by
  change extDeriv a.val z v = _
  rw [extDeriv_apply ((smooth ℂ ℂ a).differentiable (by simp)).differentiableAt,
    Fin.sum_univ_two]
  have h0 : (fun x => a.val x ((0 : Fin 2).removeNth v)) =
      (fun x => a.val x (fun _ => v 1)) := by
    funext x
    apply congrArg (a.val x)
    funext k
    fin_cases k
    rfl
  have h1 : (fun x => a.val x ((1 : Fin 2).removeNth v)) =
      (fun x => a.val x (fun _ => v 0)) := by
    funext x
    apply congrArg (a.val x)
    funext k
    fin_cases k
    rfl
  rw [h0, h1]
  simp [sub_eq_add_neg]

theorem local_scalar_zero_leibniz (f g : smoothForms ℂ ℂ 0) :
    differential ℂ ℂ 0 (localScalarProduct f g) =
      localScalarProduct f (differential ℂ ℂ 0 g) +
        localScalarProduct g (differential ℂ ℂ 0 f) := by
  apply Subtype.ext
  funext z
  apply ContinuousAlternatingMap.ext
  intro v
  rw [differential_zero_apply]
  change fderiv ℝ (fun x => scalarCoefficient f x * scalarCoefficient g x) z (v 0) =
    scalarCoefficient f z * (differential ℂ ℂ 0 g).val z v +
      scalarCoefficient g z * (differential ℂ ℂ 0 f).val z v
  rw [differential_zero_apply, differential_zero_apply,
    fderiv_fun_mul ((scalarCoefficient_smooth f).differentiable (by simp)).differentiableAt
      ((scalarCoefficient_smooth g).differentiable (by simp)).differentiableAt]
  rfl

theorem local_scalar_one_leibniz (f : smoothForms ℂ ℂ 0) (a : smoothForms ℂ ℂ 1) :
    differential ℂ ℂ 1 (localScalarProduct f a) =
      localOneWedge (differential ℂ ℂ 0 f) a + localScalarProduct f (differential ℂ ℂ 1 a) := by
  apply Subtype.ext
  funext z
  apply ContinuousAlternatingMap.ext
  intro v
  rw [differential_one_apply]
  change fderiv ℝ (fun x => scalarCoefficient f x * a.val x (fun _ => v 1)) z (v 0) -
    fderiv ℝ (fun x => scalarCoefficient f x * a.val x (fun _ => v 0)) z (v 1) =
      oneWedge ((differential ℂ ℂ 0 f).val z) (a.val z) v +
        scalarCoefficient f z * (differential ℂ ℂ 1 a).val z v
  rw [oneWedge_apply, differential_zero_apply, differential_zero_apply, differential_one_apply,
    fderiv_fun_mul ((scalarCoefficient_smooth f).differentiable (by simp)).differentiableAt
      ((oneCoefficient_smooth a (v 1)).differentiable (by simp)).differentiableAt,
    fderiv_fun_mul ((scalarCoefficient_smooth f).differentiable (by simp)).differentiableAt
      ((oneCoefficient_smooth a (v 0)).differentiable (by simp)).differentiableAt]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

theorem global_scalar_zero_leibniz (f g : atlasForms 0) :
    atlasDifferential 0 (scalarProduct f g) =
      scalarProduct f (atlasDifferential 0 g) + scalarProduct g (atlasDifferential 0 f) := by
  apply Subtype.ext
  funext i
  exact local_scalar_zero_leibniz (f.val i) (g.val i)

theorem global_scalar_one_leibniz (f : atlasForms 0) (a : atlasForms 1) :
    atlasDifferential 1 (scalarProduct f a) =
      wedgeOne (atlasDifferential 0 f) a + scalarProduct f (atlasDifferential 1 a) := by
  apply Subtype.ext
  funext i
  exact local_scalar_one_leibniz (f.val i) (a.val i)

/-- The vanishing of every higher degree is a theorem about actual alternating
tensors on the tangent model, not a zero-product declaration. -/
theorem atlasForm_high_degree_eq_zero {n : ℕ} (hn : 2 < n) (w : atlasForms n) : w = 0 := by
  apply Subtype.ext
  funext i
  apply Subtype.ext
  funext z
  exact plane_high_form_zero hn ((w.val i).val z)

end WP.Geometry.ProjectiveWedge
