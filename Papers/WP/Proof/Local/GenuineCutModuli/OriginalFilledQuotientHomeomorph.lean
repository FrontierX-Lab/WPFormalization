import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualFilledReferenceSphere

/-! A homeomorphism of the original complete finite-area quotient
extends over all of its actual filled cusp centers. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.MarkedReference

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.BorderedSource
open WP.Topology

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

/-- The original finite-area quotient homeomorphism extends to its own
compactification, carrying the original added set onto itself. -/
theorem exists_original_filled_quotient_homeomorph
    (hArea : OrbitSurface.area Δ univ ≠ ⊤) (f : OrbitSurface Δ ≃ₜ OrbitSurface Δ) :
    ∃ F : FilledPoint Δ ≃ₜ FilledPoint Δ,
      (∀ x, F (oldPoint Δ x) = oldPoint Δ (f x)) ∧
      F '' AddedCenters Δ = AddedCenters Δ := by
  let _ : CompactSpace (FilledPoint Δ) := actual_cofinite_filling_compact Δ hArea
  let _ : Finite (ParabolicCuspClass Δ) := finite_parabolicCuspClass Δ hArea
  let A := AddedCenters Δ
  have hAf : A.Finite := finite_range _
  have hA : ConnectedPunctureBasis A := connectedPunctureBasis_of_complex_charts hAf
    (fun a _ => ⟨chartAt ℂ a,mem_chart_source ℂ a⟩)
  let J : OrbitSurface Δ ≃ₜ (Aᶜ : Set (FilledPoint Δ)) :=
    (oldPoint_isOpenEmbedding Δ).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr (by
      change range (oldPoint Δ) = (AddedCenters Δ)ᶜ
      rw [addedCenters_eq_compl_old,compl_compl]))
  obtain ⟨F,hOld,hMarks⟩ := homeomorph_extending_finite_punctures hAf hAf hA hA
    ((J.symm.trans f).trans J)
  refine ⟨F,fun x => ?_,hMarks⟩
  have h := hOld (J x)
  change F (oldPoint Δ x) = (J (f (J.symm (J x)))).val at h
  rw [J.symm_apply_apply] at h
  exact h

end WP.V5.Local.MarkedReference
