import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFibreMeanFlat
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexMarkedCutoffSaturation

/-! A compactly supported invariant correction to a marked Hermitian metric. -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces

open Moving.FibreIntegral.Relative

variable {g n d : ℕ} {ι : Type} {Y : ι → Family g n}
    {P : Pieces Y d} {R : P.Pairs} {i j : Index Y} {x y : Model d}
    [∀ i, LocallyOfFiniteType (Y i).ground] {l : Fin n}
    (m : Hermitian.Metric (line R l)) (u : Cutoff P)

namespace LogCorrection

def adjust (i : Index Y) :=
  trace R i u.target u.support fun a => u.weight a.1 * Real.log (m.normSq u.target a.1)

theorem smooth (i : Index Y) :
    ContDiffOn ℝ ∞ (adjust m u i) (P i).coordinates.domain := by
  intro z hz
  apply ContDiffAt.contDiffWithinAt
  apply trace_smooth hz u.compact u.inside
  · intro a ha
    exact u.supported _ (left_ne_zero_of_mul ha)
  intro a
  have ht : ContDiffAt ℝ ∞ (fun w => (branch hz u.inside a w).1) z :=
    ((germ hz u.inside a).analytic.restrictScalars (𝕜 := ℝ)).contDiffAt
  have hb : (branch hz u.inside a z).1 ∈ (P u.target).coordinates.domain := by
    rw [branch_center]
    exact u.inside a.property.1
  have hf := ((m.smooth u.target).contDiffAt
    ((P u.target).coordinates.isOpen.mem_nhds hb)).log (m.positive _ _ hb).ne'
  exact (u.smooth.contDiffAt.comp z ht).mul (hf.comp z ht)

theorem sheets (hx : x ∈ (P i).coordinates.domain) :
    adjust m u i x = ∑ᶠ t : P.Sheets i u.target x u.support,
      u.weight t.1.val * Real.log (m.normSq u.target t.1.val) := by
  unfold adjust trace
  symm
  exact finsum_eq_of_bijective (sheetEquiv R hx u.inside) (Equiv.bijective _) (fun _ => rfl)

theorem invariant (hx : x ∈ (P i).coordinates.domain) (hy : y ∈ (P j).coordinates.domain)
    (a : P.curve i x ⟶ P.curve j y) : adjust m u i x = adjust m u j y := by
  rw [sheets m u hx, sheets m u hy]
  symm
  exact finsum_eq_of_bijective (precompose a u) (Equiv.bijective _) (fun _ => rfl)

def corrected (c : ℝ) : Hermitian.Metric (line R l) where
  normSq i x := m.normSq i x * Real.exp (-(c * adjust m u i x))
  positive i x hx := mul_pos (m.positive i x hx) (Real.exp_pos _)
  smooth i := (m.smooth i).mul ((contDiffOn_const.mul (smooth m u i)).neg.exp)
  compatible a x hx := by
    have hi := a.branch.source hx
    have hj := a.branch.target (a.branch.change.map_source hx)
    obtain ⟨b,_⟩ := exists_iso_of_point hi hj (a.branch.left x hx) (a.branch.right x hx)
    rw [m.compatible a x hx,mul_assoc]
    exact congrArg (fun t => _ * (_ * Real.exp (-(c * t)))) (invariant m u hi hj b)

theorem log_corrected (c : ℝ) (hx : x ∈ (P i).coordinates.domain) :
    Real.log ((corrected m u c).normSq i x) =
      Real.log (m.normSq i x) - c * adjust m u i x := by
  change Real.log (_ * Real.exp _) = _
  rw [Real.log_mul (m.positive i x hx).ne' (Real.exp_pos _).ne',Real.log_exp,sub_eq_add_neg]

end LogCorrection

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces
