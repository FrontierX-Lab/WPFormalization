import Papers.WP.Proof.AlgebraicGeometry.ActualRealRelabelChern
import Papers.WP.Proof.AlgebraicGeometry.ActualRealRelabelMonomial

/-! A common class restricts to the original and permuted geometric psi classes. -/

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

theorem common_psi {N : ℕ} (U : (domains hr).FiniteCover N) (σ : Equiv.Perm (Fin n)) :
    let R := comparisons hr
    let S := Relabel.pairs σ R (atlas hr) hr
    ∃ (F G : OpenSmoothChartMap (realDiagram R) (realDiagram S))
      (q : Fin n → (realDiagram S).evenClass 1),
      FullInclusion R S F ∧ FullInclusion R S G ∧
      (∀ k, F.pullbackQuotient 2 (q k) = psi hr k) ∧
      (∀ k, G.pullbackQuotient 2 (q k) = psi hr (σ k)) := by
  intro R S
  let _ := finiteType hr
  let a : Relabel.Connections R := connections hr
  let c := Relabel.common σ R (atlas hr) hr U
  exact ⟨_, _, Relabel.classes S c, Relabel.full σ R (atlas hr) hr false,
    Relabel.full σ R (atlas hr) hr true, Relabel.pullback σ R (atlas hr) hr false a c,
    Relabel.pullback σ R (atlas hr) hr true a c⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
