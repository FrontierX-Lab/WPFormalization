import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSliceNear
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreSmoothPush

/-! A local criterion for smooth fibre integrals away from the moving puncture. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter Metric Set MeasureTheory
open scoped ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop

open ComplexEtale ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
namespace Slice
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {a : E} {f w : E × ℂ → ℝ}

theorem cutoff {p : E} {U : Set E} (hu : U ∈ 𝓝 p) :
    ∃ χ : E → ℝ, tsupport χ ⊆ U ∧ HasCompactSupport χ ∧ ContDiff ℝ ∞ χ ∧
      (∀ x, ‖χ x‖ ≤ 1) ∧ ∀ᶠ x in 𝓝 p, χ x = 1 := by
  obtain ⟨b, hb, hk, hd, _, h⟩ := exists_contDiff_tsupport_subset (n := ⊤) hu
  let χ (x : E) := Real.smoothTransition (2 * b x)
  have hs : tsupport χ ⊆ tsupport b := by
    apply closure_mono
    intro x hx he
    change b x = 0 at he
    exact hx (Real.smoothTransition.zero_of_nonpos (by rw [he, mul_zero]))
  refine ⟨χ, hs.trans hb, IsCompact.of_isClosed_subset hk (isClosed_tsupport χ) hs,
    Real.smoothTransition.contDiff.comp (contDiff_const.mul hd), ?_, ?_⟩
  · intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  filter_upwards [hd.continuous.continuousAt.eventually
    (lt_mem_nhds (show 1 / 2 < b p by rw [h]; norm_num))] with x hx
  change 1 / 2 < b x at hx
  exact Real.smoothTransition.one_of_one_le (by linarith)

def SmoothIntegral (a : E) (f : E × ℂ → ℝ) : Prop :=
  (∀ᶠ y in 𝓝 a, Integrable (fun z => f (y, z))) ∧ ContDiffAt ℝ ∞ (push f) a

theorem regular (hk : HasCompactSupport f)
    (h : ∀ z, ∀ᶠ p in 𝓝 (a, z), ContDiffAt ℝ ∞ f p) : SmoothIntegral a f := by
  have hu : ∀ᶠ y in 𝓝 a, ∀ z : ℂ, ContDiffAt ℝ ∞ f (y, z) := by
    have hc := hk.image continuous_snd
    filter_upwards [Forget.Fibre.System.compact_germ hc
      (p := fun p => ContDiffAt ℝ ∞ f p) (fun z _ => h z)] with y hy
    intro z
    by_cases hm : (y, z) ∈ tsupport f
    · exact (hy z (mem_image_of_mem _ hm)).self_of_nhds
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp hm)
  obtain ⟨χ, hχ, _, hd, _, he⟩ := cutoff (p := a) (U := {y | ∀ z : ℂ,
    ContDiffAt ℝ ∞ f (y, z)}) hu
  let g := fun p : E × ℂ => χ p.1 * f p
  have hg : ContDiff ℝ ∞ g := by
    apply contDiff_iff_contDiffAt.mpr
    rintro ⟨y, z⟩
    by_cases hy : y ∈ tsupport χ
    · exact (hd.comp contDiff_fst).contDiffAt.mul (hχ hy z)
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [continuous_fst.continuousAt.eventually
      (notMem_tsupport_iff_eventuallyEq.mp hy)] with q hq
    exact (congrArg (· * f q) hq).trans (zero_mul _)
  have hc : HasCompactSupport g := hk.mul_left
  have hu' : ∀ᶠ y in 𝓝 a, (fun z => f (y, z)) = fun z => g (y, z) := by
    filter_upwards [he] with y hy
    funext z
    simp only [g, hy, one_mul]
  refine ⟨?_, (Relative.push_smooth (show Test g from ⟨hg, hc⟩)).contDiffAt.congr_of_eventuallyEq
    (hu'.mono fun _ hp => congrArg (fun t : ℂ → ℝ => ∫ z, t z) hp)⟩
  filter_upwards [hu'] with y hy
  rw [hy]
  exact FibreIntegral.integrable y hg.continuous hc

end Slice
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop
