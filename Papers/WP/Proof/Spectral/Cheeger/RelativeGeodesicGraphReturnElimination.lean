import Papers.WP.Proof.Spectral.Cheeger.CompactGraphReturnElimination
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicChartGraphMotion
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicJointMotion

/-! Remove the two crossings of a return represented by two graphs in a
genuine original projection sheet. -/

noncomputable section
set_option autoImplicit false

open Set
open scoped ContDiff MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain

namespace WP.Spectral.RelativeGeodesic

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  {C : Set ℍ}

/-- An actual graph return can be slid past the rail with the literal
covering lift and original first coordinate. All previously positioned
points whose projections miss the sheet remain fixed upstairs. -/
theorem exists_actual_cut_graphSlide_removing_graph_return
    (Ω : Set ℍ) (hΩ : IsOpen Ω) (hInj : InjOn (OrbitSurface.projection Γ) Ω)
    (hInside : OrbitSurface.projection Γ '' Ω ⊆ interior (imageDomain Γ C))
    (Q : ℂ ≃L[ℝ] ℝ × ℝ) {a u v b : ℝ} (hau : a < u) (huv : u < v) (hvb : v < b)
    (f rail : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hRail : ContDiff ℝ ∞ rail)
    (hU : f u = rail u) (hV : f v = rail v)
    (hBetween : ∀ x ∈ Ioo u v, rail x < f x)
    (hBeforeAfter : ∀ x ∈ Icc a b, x ∉ Icc u v → f x < rail x)
    (hTrack : Q.symm '' graphSlideTrack a b f rail ⊆ ((↑) : ℍ → ℂ) '' Ω)
    (fixed : Set ℍ)
    (hFixed : Disjoint (OrbitSurface.projection Γ '' fixed) (OrbitSurface.projection Γ '' Ω)) :
    ∃ (g : ℝ → ℝ) (A : CompactCutIsotopy Γ C),
      ContDiff ℝ ∞ g ∧ EqOn f g (Ioo a b)ᶜ ∧
      (∀ x ∈ Icc a b, f x = rail x ↔ x = u ∨ x = v) ∧
      (∀ x ∈ Icc a b, g x < rail x) ∧
      (∀ (t : unitInterval) x, x ∈ Icc a b →
        A.coverLift (t, UpperHalfPlane.ofComplex (Q.symm (x, f x))) =
          UpperHalfPlane.ofComplex
            (Q.symm (x, f x + Real.smoothTransition t.val * (g x - f x)))) ∧
      (∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
        A.coverLift (1, UpperHalfPlane.ofComplex (Q.symm (x, f x))) ≠
          UpperHalfPlane.ofComplex (Q.symm (y, rail y))) ∧
      ∀ (t : unitInterval) z, z ∈ fixed → A.coverLift (t, z) = z := by
  let O := Q.symm ⁻¹' (((↑) : ℍ → ℂ) '' Ω)
  have hO : IsOpen O := (UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _ hΩ).preimage Q.symm.continuous
  obtain ⟨g, hg, hAgree, hOld, hNew, hG⟩ := exists_smooth_graph_removing_two_return_crossings
    hau huv hvb f rail hf hRail hU hV hBetween hBeforeAfter O hO (image_subset_iff.mp hTrack)
  obtain ⟨A, hOutside, hMove⟩ := exists_actual_cut_graphSlide_with_cover
    Γ Ω hΩ hInj hInside Q f g hf hg hAgree (image_subset_iff.mpr hG)
  refine ⟨g, A, hg, hAgree, hOld, hNew, hMove, ?_, ?_⟩
  · intro x hx y hy he
    have hGraphPoint (x : ℝ) (hx : x ∈ Icc a b) {k : ℝ → ℝ}
        (hk : Q.symm '' graphSlideTrack a b f k ⊆ ((↑) : ℍ → ℂ) '' Ω) :
        ((UpperHalfPlane.ofComplex (Q.symm (x, k x)) : ℍ) : ℂ) = Q.symm (x, k x) := by
      have hp : (x, k x) ∈ graphSlideTrack a b f k := by
        refine ⟨(x, 1), ⟨hx, ⟨zero_le_one, le_rfl⟩⟩, ?_⟩
        change (x, f x + 1 * (k x - f x)) = _
        rw [show f x + 1 * (k x - f x) = k x by ring]
      obtain ⟨z, _, hz⟩ := hk (mem_image_of_mem Q.symm hp)
      rw [← hz, UpperHalfPlane.ofComplex_apply]
    rw [hMove 1 x hx, show ((1 : unitInterval) : ℝ) = 1 from rfl, Real.smoothTransition.one,
      one_mul, show f x + (g x - f x) = g x by ring] at he
    have hComplex := congrArg ((↑) : ℍ → ℂ) he
    rw [hGraphPoint x hx (image_subset_iff.mpr hG), hGraphPoint y hy hTrack] at hComplex
    have hPair := Q.symm.injective hComplex
    have hxy : x = y := congrArg Prod.fst hPair
    have hValue : g x = rail y := congrArg Prod.snd hPair
    exact (hNew x hx).ne (hValue.trans (congrArg rail hxy).symm)
  · intro t z hz
    apply A.coverLift_eq_self_of_projected_fixed z _ t
    intro s
    exact hOutside s.val _ (disjoint_left.mp hFixed (mem_image_of_mem _ hz))


end WP.Spectral.RelativeGeodesic
