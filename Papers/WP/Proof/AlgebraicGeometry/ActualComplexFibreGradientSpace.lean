import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibrePartitionGreen
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The real gradient space for the local energies, with the square roots of
the partition weights absorbed in the two L² components. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology Real

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

namespace FibreIntegral

namespace Plane

open scoped RealInnerProductSpace

variable {ι V : Type} [Fintype ι] [AddCommGroup V] [Module ℝ V] {C : Cover ι}

structure Tests (C : Cover ι) (V : Type) [AddCommGroup V] [Module ℝ V] where
  value : V →ₗ[ℝ] ι → ℂ → ℝ
  smooth : ∀ v i, ContDiff ℝ ∞ (value v i)
  agree : ∀ v i j z, z ∈ (C.change i j).source → value v i z = value v j (C.change i j z)

abbrev Hilbert (ι : Type) :=
  PiLp 2 (fun _ : ι => PiLp 2 (fun _ : Fin 2 => Lp ℝ 2 (volume : Measure ℂ)))

namespace Tests

variable (T : Tests C V)

def field (v : V) : Field C := ⟨T.value v, T.smooth v, T.agree v⟩

def weighted (i : ι) (a : ℂ) (v : V) (z : ℂ) :=
  Real.sqrt (C.weight i i z) * dir a (T.value v i) z

theorem finite (i : ι) (a : ℂ) (v : V) : MemLp (T.weighted i a v) 2 volume := by
  have hc : Continuous (T.weighted i a v) :=
    (C.smooth i i).continuous.sqrt.mul (smooth_dir (T.smooth v i) _).continuous
  have hs : HasCompactSupport (fun z => Real.sqrt (C.weight i i z)) :=
    (C.compact i).comp_left Real.sqrt_zero
  exact hc.memLp_of_hasCompactSupport (hs.mul_right (f' := dir a (T.value v i)))

def component (i : ι) (a : ℂ) : V →ₗ[ℝ] Lp ℝ 2 (volume : Measure ℂ) where
  toFun v := (T.finite i a v).toLp _
  map_add' v w := by
    rw [← MemLp.toLp_add]
    apply MemLp.toLp_congr
    filter_upwards with z
    simp only [weighted, map_add, Pi.add_apply,
      dir_add (T.smooth v i) (T.smooth w i), mul_add]
  map_smul' c v := by
    change _ = c • (T.finite i a v).toLp _
    rw [← MemLp.toLp_const_smul]
    apply MemLp.toLp_congr
    filter_upwards with z
    simp only [weighted, map_smul, Pi.smul_apply, dir,
      fderiv_const_smul ((T.smooth v i).differentiable (by simp) z),
      smul_apply, smul_eq_mul]
    ring

def gradient : V →ₗ[ℝ] Hilbert ι where
  toFun v := WithLp.toLp 2 fun i => WithLp.toLp 2 fun j =>
    T.component i (![1, Complex.I] j) v
  map_add' v w := by
    apply PiLp.ext
    intro i
    apply PiLp.ext
    intro j
    exact map_add _ _ _
  map_smul' c v := by
    apply PiLp.ext
    intro i
    apply PiLp.ext
    intro j
    exact map_smul _ _ _

end Tests

end Plane

end FibreIntegral

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
