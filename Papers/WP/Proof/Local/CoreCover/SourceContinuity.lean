import Papers.WP.Proof.Local.CoreCover.CutClosure

noncomputable section
set_option autoImplicit false
universe u
open Set
open scoped UpperHalfPlane
namespace WP.V5.Local.CoreCover
open WP.External.HyperbolicPacking

/-- Continuity of the same literal complete source projection, derived
from its actual quotient-distance formula. No extra source map is chosen. -/
theorem source_projection_lipschitz (S : QuotientSurface.{u}) (hc : S.domain = univ) :
    LipschitzWith 1 S.project := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  rw [S.quotient_distance z (hc ▸ mem_univ z) w (hc ▸ mem_univ w)]
  have hb : BddBelow (range (fun d : S.Γ => dist z (d.val w))) :=
    ⟨0, by rintro r ⟨d,rfl⟩; exact dist_nonneg⟩
  have hi := csInf_le hb (mem_range_self (1 : S.Γ))
  simpa using hi

theorem source_projection_continuous (S : QuotientSurface.{u}) (hc : S.domain = univ) :
    Continuous S.project := (source_projection_lipschitz S hc).continuous

end WP.V5.Local.CoreCover
