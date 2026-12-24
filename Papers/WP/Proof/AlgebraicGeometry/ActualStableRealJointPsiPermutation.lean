import Papers.WP.Proof.AlgebraicGeometry.ActualRealRelabelJointClasses
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFullInclusionMixed

/-! Symmetry of actual geometric psi intersections, by comparing simultaneous restrictions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

open WP.Geometry.Cohomology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale
variable {g n : ℕ} (hr : 2 < 2 * g + n)


open Pieces

theorem compactMixed_permute (h : CompactSpace (domains hr).Orbits)
    (d : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    compactMixed hr h 0 (d ∘ σ) = compactMixed hr h 0 d := by
  let _ := h
  let R := comparisons hr
  let U := compactCover R
  obtain ⟨F, G, q, hF, hG, hp, hp'⟩ := common_psi hr U σ
  let V := hF.push U
  rw [compactMixed_zero hr h U, compactMixed_zero hr h U]
  refine (hF.mixed_eq U V (psi hr) q hp (d ∘ σ)).trans ?_
  refine (hG.mixed_eq U V (psi hr ∘ σ) q hp' (d ∘ σ)).symm.trans ?_
  exact Relabel.reindex R U (psi hr) d σ

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
