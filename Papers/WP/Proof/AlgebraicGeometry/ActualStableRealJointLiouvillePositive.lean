import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLiouvilleIntegral

/-! Strict positivity in directions detected by the harmonic Beltrami differential. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory
open scoped Real
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

namespace Physical

open scoped ComplexConjugate
open ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
namespace Liouville
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


open Holonomy.Goldman

open WP.Geometry.Cohomology
open Relative

variable {ι : Type} [Fintype ι] {J : E →L[ℝ] E} {x : E} (C : Relative.Cover ι J x)


local notation "Z" => (ver E 1, ver E Complex.I)

theorem dz_smul_I {f : E → ℂ} {y : E} (hf : SmoothAt f y) (a : E × E) :
    dz a (fun p => Complex.I * f p) y = Complex.I * dz a f y := by
  have he := ((hf.differentiableAt (by simp)).hasFDerivAt.const_mul Complex.I).fderiv
  simp only [dz,rd,he,_root_.smul_apply,smul_eq_mul]
  ring

def tangent (J : E →L[ℝ] E) (φ : E × ℂ → ℝ) (u : E) :=
  mu Z (basePair J u) (asComplex φ)

theorem tangent_smooth (J : E →L[ℝ] E) {φ : E × ℂ → ℝ} (hf : ContDiff ℝ ∞ φ) (u : E) :
    ContDiff ℝ ∞ (tangent J φ u) :=
  contDiff_iff_contDiffAt.mpr fun _ =>
    dz_smooth (lift_smooth (asComplex_smooth hf.contDiffAt) _ _) _

theorem tangent_rotate (hJ : ∀ v, J (J v) = -v) {φ : E × ℂ → ℝ} (hf : ContDiff ℝ ∞ φ)
    (u : E) (p : E × ℂ) :
    tangent J φ (J u) p = Complex.I * tangent J φ u p := by
  have he : basePair J (J u) = ((basePair J u).2,-(basePair J u).1) := by
    simp [basePair,hJ,hor]
  have ha : lift Z (basePair J (J u)) (asComplex φ) =
      fun q => Complex.I * lift Z (basePair J u) (asComplex φ) q := by
    funext q
    rw [he,lift,lift,Pi.div_apply,Pi.div_apply,Pi.neg_apply,Pi.neg_apply,rotate_left]
    ring
  unfold tangent mu
  rw [ha]
  exact dz_smul_I (lift_smooth (asComplex_smooth hf.contDiffAt) _ _) _

variable {C} {A : Curvature C} {φ : ι → E × ℂ → ℝ}

theorem density_norm (hJ : ∀ v, J (J v) = -v) (hf : ∀ i, ContDiff ℝ ∞ (φ i))
    (u : E) (i : ι) (z : ℂ) :
    traceDensity C φ u (J u) i z = C.weight i i (x, z) *
      (4 * Real.exp (φ i (x, z)) * Complex.normSq (tangent J (φ i) u (x, z))) := by
  rw [traceDensity,deformation,deformation,beltrami,beltrami,trace_beta]
  change _ * (_ * (tangent J (φ i) u (x, z) * conj (tangent J (φ i) (J u) (x, z))).im) = _
  rw [tangent_rotate hJ (hf i),map_mul,Complex.conj_I,mul_left_comm _ (-Complex.I),Complex.mul_conj]
  simp

theorem positive (h : Hyperbolic A φ) (hJ : ∀ v, J (J v) = -v)
    (hw : ∀ i z, 0 ≤ C.weight i i (x, z)) (u : E)
    (hi : ∀ i, Integrable (C.square A u (J u) i))
    (hd : ∃ i z, 0 < C.weight i i (x, z) ∧ tangent J (φ i) u (x, z) ≠ 0) :
    0 < integrated C φ u (J u) := by
  have hn (i : ι) : 0 ≤ traceDensity C φ u (J u) i := by
    intro z
    rw [density_norm hJ h.1,Pi.zero_apply]
    exact mul_nonneg (hw _ _) (mul_nonneg (by positivity) (Complex.normSq_nonneg _))
  obtain ⟨i,z,hi',ht⟩ := hd
  refine Finset.sum_pos' (fun j _ => integral_nonneg (hn j)) ⟨i,Finset.mem_univ _,?_⟩
  apply (integral_pos_iff_support_of_nonneg (hn i) (h.trace_integrable _ _ _ (hi i))).mpr
  have hc : Continuous (traceDensity C φ u (J u) i) := by
    rw [show traceDensity C φ u (J u) i = _ from funext (density_norm (C := C) hJ h.1 u i)]
    have ht' := (tangent_smooth J (h.1 i) u).continuous
    have hh := (h.1 i).continuous
    have hc' := (C.smooth i i).continuous
    fun_prop
  apply hc.isOpen_support.measure_pos (μ := volume)
  refine ⟨z,?_⟩
  rw [Function.mem_support,density_norm hJ h.1]
  exact (mul_pos hi' (mul_pos (by positivity) (Complex.normSq_pos.mpr ht))).ne'

end Liouville

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
