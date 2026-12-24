import Papers.WP.Proof.Analysis.Cohomology.LocalStokes

/-! The actual alternating two-form `dc ∧ a`, its naturality under linear
pullback, and the opposite overlap transformation of the two cutoff terms. -/
noncomputable section
namespace WP.Geometry.ProjectiveStokes
open ProjectiveDeRham ProjectiveNodal SmoothForms Filter
open scoped Topology ContDiff

def scalarWedge (b : ℂ →L[ℝ] ℝ) (a : ℂ [⋀^Fin 1]→L[ℝ] ℂ) :
    ℂ [⋀^Fin 2]→L[ℝ] ℂ :=
  ContinuousAlternatingMap.alternatizeUncurryFin (b.smulRight a)

theorem scalarWedge_apply (b : ℂ →L[ℝ] ℝ) (a : ℂ [⋀^Fin 1]→L[ℝ] ℂ)
    (v : Fin 2 → ℂ) :
    scalarWedge b a v = b (v 0) • a (fun _ => v 1) - b (v 1) • a (fun _ => v 0) := by
  rw [scalarWedge, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two]
  have h0 : (0 : Fin 2).removeNth v = (fun _ => v 1) := by
    funext k
    fin_cases k
    rfl
  have h1 : (1 : Fin 2).removeNth v = (fun _ => v 0) := by
    funext k
    fin_cases k
    rfl
  rw [h0, h1]
  simp [sub_eq_add_neg]

theorem scalarWedge_pullback (b : ℂ →L[ℝ] ℝ) (a : ℂ [⋀^Fin 1]→L[ℝ] ℂ)
    (L : ℂ →L[ℝ] ℂ) :
    (scalarWedge b a).compContinuousLinearMap L =
      scalarWedge (b.comp L) (a.compContinuousLinearMap L) := by
  ext v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, scalarWedge_apply,
    ContinuousLinearMap.comp_apply, Function.comp_def]

theorem scalarWedge_neg (b : ℂ →L[ℝ] ℝ) (a : ℂ [⋀^Fin 1]→L[ℝ] ℂ) :
    scalarWedge (-b) a = -scalarWedge b a := by
  ext v
  simp only [scalarWedge_apply, _root_.neg_apply,
    neg_smul, ContinuousAlternatingMap.neg_apply]
  abel

def cutoffWedge (c : ℂ → ℝ) (a : smoothForms ℂ ℂ 1) (z : ℂ) :
    ℂ [⋀^Fin 2]→L[ℝ] ℂ := scalarWedge (fderiv ℝ c z) (a.val z)

theorem cutoffWedge_basis (c : ℂ → ℝ) (a : smoothForms ℂ ℂ 1) (z : ℂ) :
    cutoffWedge c a z ![1, Complex.I] = cutoffResidual c a z := by
  rw [cutoffWedge, scalarWedge_apply]
  rfl

theorem cutoffDerivative_overlap (z : ℂ) (hz : z ≠ 0) :
    (fderiv ℝ infinityCutoff z⁻¹).comp (fderiv ℝ (fun x : ℂ => x⁻¹) z) =
      -fderiv ℝ finiteCutoff z := by
  have he : (infinityCutoff ∘ (fun x : ℂ => x⁻¹)) =ᶠ[𝓝 z]
      (fun x => 1 - finiteCutoff x) := by
    filter_upwards [isOpen_ne.mem_nhds hz] with x hx
    simp only [Function.comp_apply, infinityCutoff, inv_ne_zero hx, ↓reduceIte, inv_inv]
  have hh := fderiv_comp z (f := fun x : ℂ => x⁻¹)
    ((infinityCutoff_smooth.differentiable (by simp)).differentiableAt)
    ((contDiffAt_id.inv hz : ContDiffAt ℝ ∞ (fun x : ℂ => x⁻¹) z).differentiableAt (by simp))
  rw [he.fderiv_eq, fderiv_const_sub] at hh
  exact hh.symm

theorem cutoffWedge_overlap (a : atlasForms 1) (z : ℂ) (hz : z ≠ 0) :
    (cutoffWedge infinityCutoff (a.val true) z⁻¹).compContinuousLinearMap
      (fderiv ℝ (fun x : ℂ => x⁻¹) z) = -cutoffWedge finiteCutoff (a.val false) z := by
  have ha := compatible a false true z (by change z ≠ 0; exact hz)
  change (a.val false).val z = ((a.val true).val z⁻¹).compContinuousLinearMap
    (fderiv ℝ (fun x : ℂ => x⁻¹) z) at ha
  rw [cutoffWedge, scalarWedge_pullback, cutoffDerivative_overlap z hz, ← ha,
    scalarWedge_neg]
  rfl

end WP.Geometry.ProjectiveStokes
