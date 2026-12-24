import Papers.WP.Proof.Analysis.Cohomology.ChartConstants

/-! Actual P1 primitives, obtained by gluing the two smooth plane primitives.
The overlap is the connected punctured plane and the adjustment is a constant. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WP.Geometry.ProjectivePoincare
open SmoothForms ProjectiveDeRham ProjectiveWedge ProjectiveNodal Set
open scoped ContDiff

 theorem primitive_overlap_constant (a : atlasForms 1) (f0 f1 : smoothForms ℂ ℂ 0)
    (h0 : differential ℂ ℂ 0 f0 = a.val false) (h1 : differential ℂ ℂ 0 f1 = a.val true) :
    ∃ c : ℂ, ∀ z : ℂ, z ≠ 0 → scalarCoefficient f0 z = scalarCoefficient f1 z⁻¹ + c := by
  have hf0 := (scalarCoefficient_smooth f0).differentiable (by simp)
  have hf1 := (scalarCoefficient_smooth f1).differentiable (by simp)
  have hi : DifferentiableOn ℝ (fun z : ℂ => scalarCoefficient f1 z⁻¹) ({0}ᶜ) := by
    intro z hz
    exact ((hf1 z⁻¹).comp z (differentiableAt_id.inv hz)).differentiableWithinAt
  have hd : EqOn (fderiv ℝ (scalarCoefficient f0))
      (fderiv ℝ (fun z : ℂ => scalarCoefficient f1 z⁻¹)) ({0}ᶜ) := by
    intro z hz
    rw [fderiv_fun_comp z (hf1 z⁻¹) (differentiableAt_id.inv hz),
      primitive_fderiv f0 _ h0 z, primitive_fderiv f1 _ h1 z⁻¹]
    ext v
    exact congrArg (fun w : ℂ [⋀^Fin 1]→L[ℝ] ℂ => w (fun _ => v))
      (compatible a false true z (by exact hz))
  obtain ⟨c, hc⟩ := isClosed_singleton.isOpen_compl.exists_eq_add_of_fderiv_eq
    puncturedPlane_connected.isPreconnected hf0.differentiableOn hi hd
  exact ⟨c, fun z hz => hc hz⟩

 def gluedPrimitive (f0 f1 : smoothForms ℂ ℂ 0) (c : ℂ)
    (h : ∀ z : ℂ, z ≠ 0 → scalarCoefficient f0 z = scalarCoefficient f1 z⁻¹ + c) : atlasForms 0 := by
  refine ⟨(fun i : Bool => if i then functionForm (fun z => scalarCoefficient f1 z + c)
    ((scalarCoefficient_smooth f1).add contDiff_const) else f0), ?_⟩
  intro i j z hz
  apply zeroForm_ext_value
  change _ = zeroValue (((if j then functionForm (fun z => scalarCoefficient f1 z + c)
      ((scalarCoefficient_smooth f1).add contDiff_const) else f0).val (lineTransition i j z)).compContinuousLinearMap
        (fderiv ℝ (lineTransition i j) z))
  rw [zeroValue_pullback]
  cases i <;> cases j
  · rfl
  · exact h z hz
  · have hz0 : z ≠ 0 := hz
    change scalarCoefficient f1 z + c = scalarCoefficient f0 z⁻¹
    simpa using (h z⁻¹ (inv_ne_zero hz0)).symm
  · rfl

 theorem differential_gluedPrimitive (a : atlasForms 1) (f0 f1 : smoothForms ℂ ℂ 0) (c : ℂ)
    (h0 : differential ℂ ℂ 0 f0 = a.val false) (h1 : differential ℂ ℂ 0 f1 = a.val true)
    (h : ∀ z : ℂ, z ≠ 0 → scalarCoefficient f0 z = scalarCoefficient f1 z⁻¹ + c) :
    atlasDifferential 0 (gluedPrimitive f0 f1 c h) = a := by
  apply Subtype.ext
  funext i
  cases i
  · exact h0
  · apply Subtype.ext
    funext z
    apply ContinuousAlternatingMap.ext
    intro v
    change (differential ℂ ℂ 0 (functionForm (fun z => scalarCoefficient f1 z + c)
      ((scalarCoefficient_smooth f1).add contDiff_const))).val z v = (a.val true).val z v
    rw [differential_zero_apply, scalarCoefficient_functionForm, fderiv_add_const,
      primitive_fderiv f1 _ h1 z]
    change (a.val true).val z (fun _ => v 0) = (a.val true).val z v
    congr 1
    funext k
    fin_cases k
    rfl

/-- Every actual closed smooth global one-form on P1 has a genuine global
smooth primitive, with no additional decay, support or atlas hypotheses. -/
 theorem global_one_exact (a : atlasForms 1) (ha : atlasDifferential 1 a = 0) :
    ∃ f : atlasForms 0, atlasDifferential 0 f = a := by
  have h0 : differential ℂ ℂ 1 (a.val false) = 0 := congrArg (fun w : atlasForms 2 => w.val false) ha
  have h1 : differential ℂ ℂ 1 (a.val true) = 0 := congrArg (fun w : atlasForms 2 => w.val true) ha
  obtain ⟨f0, hf0⟩ := plane_one_exact (a.val false) h0
  obtain ⟨f1, hf1⟩ := plane_one_exact (a.val true) h1
  obtain ⟨c, hc⟩ := primitive_overlap_constant a f0 f1 hf0 hf1
  exact ⟨gluedPrimitive f0 f1 c hc, differential_gluedPrimitive a f0 f1 c hf0 hf1 hc⟩

end WP.Geometry.ProjectivePoincare
