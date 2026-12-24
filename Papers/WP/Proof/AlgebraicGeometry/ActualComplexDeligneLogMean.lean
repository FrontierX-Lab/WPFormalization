import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneLogFrameFlat
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexHermitianChernConnection

/-! Geometric interpolation of Hermitian metrics with smooth invariant weights. -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Hermitian

variable {d : ℕ} {I A ι : Type} [Fintype ι]
    {C : OpenSmoothChartArrows I A (Model d)} {L : OpenComplexLineFrames C}
    (m : ι → Metric L) (b : ι → I → Model d → ℝ)

def logMean
    (hb : ∀ r i, ContDiffOn ℝ ∞ (b r i) (C.chart i))
    (hi : ∀ r a x, x ∈ C.overlap a → b r (C.source a) x = b r (C.target a) (C.arrow a x))
    (hu : ∀ i x, x ∈ C.chart i → ∑ r, b r i x = 1) : Metric L where
  normSq i x := Real.exp (∑ r, b r i x * Real.log ((m r).normSq i x))
  positive _ _ _ := Real.exp_pos _
  smooth i := by
    apply ContDiffOn.exp
    exact ContDiffOn.sum fun r _ => (hb r i).mul (((m r).smooth i).log
      fun x hx => ((m r).positive i x hx).ne')
  compatible a x hx := by
    let u := Complex.normSq (L.changeFrame a x)
    have hp : 0 < u := Complex.normSq_pos.mpr (L.nonzero a x hx)
    have he : ∀ r, Real.log ((m r).normSq (C.source a) x) =
        Real.log u + Real.log ((m r).normSq (C.target a) (C.arrow a x)) := by
      intro r
      rw [(m r).compatible a x hx, Real.log_mul hp.ne'
        ((m r).positive _ _ (C.mapsTo a hx)).ne']
    simp only [he, hi _ a x hx,mul_add,Finset.sum_add_distrib]
    rw [← Finset.sum_mul,hu _ _ (C.mapsTo a hx),one_mul,Real.exp_add,Real.exp_log hp]

theorem logMean_eq
    (hb : ∀ r i, ContDiffOn ℝ ∞ (b r i) (C.chart i))
    (hi : ∀ r a x, x ∈ C.overlap a → b r (C.source a) x = b r (C.target a) (C.arrow a x))
    (hu : ∀ i x, x ∈ C.chart i → ∑ r, b r i x = 1) (i : I) (x : Model d) :
    Real.log ((logMean m b hb hi hu).normSq i x) =
      ∑ r, b r i x * Real.log ((m r).normSq i x) :=
  Real.log_exp _

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Hermitian
