import Papers.WP.Proof.External.Classical.ActualChernJumps

/-! Obtain global comparison from the local potential law for the length slices. -/

noncomputable section
set_option autoImplicit false

namespace WP.Geometry.Cohomology

variable {ι A : Type} {d n : ℕ}
  {C : OpenSmoothChartArrows ι A (RealChartPoint d)}

open OpenSmoothChartArrows

open WP.External.TopPairing

/-- A normalized local potential for the cusp form suffices. -/
theorem cusp_form_primitive {B : OpenComplexLineFrames C} (K : OpenComplexLineConnection C B)
    (w : C.closedForms 2)
    (h : LocalGaugePotential C w.val ((2 * Real.pi ^ 2) • lineGaugeJump B)) :
    ∃ η : C.forms 1, C.differential 1 η = w.val - (2 * Real.pi ^ 2) • K.curvature :=
  h.difference_exact (K.gaugePotential.scale _)

set_option maxHeartbeats 1200000 in
-- Match finite sums in the nested submodules of closed and compatible forms.
theorem length_slice_primitive {M : Fin n → OpenComplexLineFrames C}
    (J : ∀ i, OpenComplexLineConnection C (M i))
    (w Ω : C.closedForms 2) (L : Fin n → ℝ)
    (h : LocalGaugePotential C (Ω.val - w.val)
      (∑ i, (L i ^ 2 / 2) • lineGaugeJump (M i))) :
    ∃ ξ : C.forms 1, C.differential 1 ξ = Ω.val -
      (w + ∑ i, (L i ^ 2 / 2) • cotangentForm (J i)).val := by
  obtain ⟨u⟩ := exists_weighted_cotangent_potential J (fun i => L i ^ 2 / 2)
  obtain ⟨ξ, he⟩ := h.difference_exact u
  refine ⟨ξ, ?_⟩
  rw [he, sub_sub]
  change _ = Ω.val - (C.closedForms 2).subtype (w + _)
  rw [map_add, map_sum]
  simp only [map_smul]
  rfl

end WP.Geometry.Cohomology
