import Papers.WP.Proof.Local.BoundaryWords.SourceTraces

noncomputable section
set_option autoImplicit false
universe u
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.BoundaryWords
open WP.External.HyperbolicPacking

/-- The actual quotient projection is Lipschitz on its REAL domain; nothing
is asserted about its arbitrary totalization outside that domain. -/
theorem sourceProjection_domain_lipschitz (S : QuotientSurface.{u}) :
    LipschitzWith 1 (fun z : S.domain => S.project z.val) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  simp only [NNReal.coe_one,one_mul]
  have hb : BddBelow (range fun delta : S.Γ => dist z.val (delta.val w.val)) :=
    ⟨0,by rintro _ ⟨delta,rfl⟩; exact dist_nonneg⟩
  have hh := csInf_le hb (show dist z.val w.val ∈ range (fun delta : S.Γ => dist z.val (delta.val w.val))
    from ⟨1,by simp⟩)
  rw [←S.quotient_distance z.val z.property w.val w.property] at hh
  exact hh

theorem sourceProjection_continuousOn_domain (S : QuotientSurface.{u}) :
    ContinuousOn S.project S.domain := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (sourceProjection_domain_lipschitz S).continuous

end WP.V5.Local.BoundaryWords
