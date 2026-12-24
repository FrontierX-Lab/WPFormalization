import Papers.WP.Proof.AlgebraicGeometry.ActualComplexLogProjectionPairing

/-! Fubini for a finite collection of base charts with arbitrary measurable fibre parameters.
Only the underlying chart volumes enter the hypotheses, independently of any forms. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory Filter WP.Geometry.Cohomology
open scoped ENNReal NNReal Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
open Pieces

variable {E H W : Type} [MeasurableSpace E] [MeasurableSpace H] [MeasurableSpace W]
    {M N : ℕ}

structure Slices (μ : Measure E) (ν : Measure H) (ρ : Measure W) (M N : ℕ) where
  region : Fin M → Set E
  lift : Fin M → Fin N → H × W → E
  jac : Fin M → Fin N → H × W → ℝ≥0
  measurable : ∀ i j, Measurable (lift i j)
  density : ∀ i j, Measurable (jac i j)
  volume_eq : ∀ i, μ.restrict (region i) =
    ∑ j, ((ν.prod ρ).withDensity fun z => ↑(jac i j z)).map (lift i j)

namespace Slices

variable {μ : Measure E} {ν : Measure H} {ρ : Measure W} [SFinite ν] [SFinite ρ]
    (D : Slices μ ν ρ M N)

def push (i : Fin M) (j : Fin N) (f : E → ℝ) (x : H) : ℝ :=
  ∫ y, (D.jac i j (x,y) : ℝ) * f (D.lift i j (x,y)) ∂ρ

theorem term (i : Fin M) (j : Fin N) {f : E → ℝ} (hf : Integrable f μ) :
    Integrable (D.push i j f) ν ∧
    (∫ z, f z ∂((ν.prod ρ).withDensity fun w => ↑(D.jac i j w)).map (D.lift i j)) =
      ∫ x, D.push i j f x ∂ν := by
  have h := hf.integrableOn (s := D.region i)
  rw [IntegrableOn, D.volume_eq, integrable_finsetSum_measure] at h
  have hj := h j (Finset.mem_univ j)
  have hm := (D.measurable i j).aemeasurable (μ :=
    (ν.prod ρ).withDensity fun w => ↑(D.jac i j w))
  have hi := (integrable_map_measure hj.aestronglyMeasurable hm).mp hj
  have ht := (integrable_withDensity_iff_integrable_smul (D.density i j)).mp hi
  refine ⟨ht.integral_prod_left, ?_⟩
  rw [integral_map hm hj.aestronglyMeasurable, integral_withDensity_eq_integral_smul
    (D.density i j)]
  exact integral_prod _ ht

theorem sum_push (f : Fin M → E → ℝ) (hf : ∀ i, Integrable (f i) μ)
    (hs : ∀ i z, z ∉ D.region i → f i z = 0) :
    (∑ i, ∫ z, f i z ∂μ) = ∑ j, ∫ x, ∑ i, D.push i j (f i) x ∂ν := by
  have h (i : Fin M) : (∫ z, f i z ∂μ) = ∑ j, ∫ x, D.push i j (f i) x ∂ν := by
    have hi := (hf i).integrableOn (s := D.region i)
    rw [IntegrableOn, D.volume_eq, integrable_finsetSum_measure] at hi
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (hs i), D.volume_eq,
      integral_finsetSum_measure hi]
    exact Finset.sum_congr rfl fun j _ => (D.term i j (hf i)).2
  simp_rw [h]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ =>
    (integral_finsetSum _ fun i _ => (D.term i j (hf i)).1).symm

end Slices

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
