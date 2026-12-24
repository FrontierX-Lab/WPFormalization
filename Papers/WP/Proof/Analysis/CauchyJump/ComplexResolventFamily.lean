module

public import Papers.WP.Proof.Analysis.CauchyJump.CauchyTransform
public import Papers.WP.Proof.Analysis.CauchyJump.SmoothTestFamily
public import Papers.WP.Proof.Analysis.CauchyJump.SupportedComplexPairing
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

noncomputable section
open Set Filter TopologicalSpace
open scoped ContDiff Distributions Topology

namespace WP.V5.Task2.CriticalMoving.CauchyJump

private theorem contDiff_mul_inv_on_tsupport {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] {f g : P → ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (h : ∀ x ∈ tsupport f, g x ≠ 0) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ f x * (g x)⁻¹) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport f
  · exact hf.contDiffAt.mul (hg.contDiffAt.inv (h x hx))
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hx] with y hy
    rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]

def cutoffCompact (χ : SupportTest) : Compacts ℝ := ⟨tsupport χ, χ.hasCompactSupport⟩

def complexResolvent (χ : SupportTest) (v : ℂ)
    (hχ : ∀ x ∈ tsupport χ, v ≠ (x : ℂ)) : 𝓓_{cutoffCompact χ}(ℝ, ℂ) :=
  ⟨fun x ↦ (χ x : ℂ) * (v - (x : ℂ))⁻¹, by
    have hDiff : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ v - (x : ℂ)) :=
      contDiff_const.sub Complex.ofRealCLM.contDiff
    apply contDiff_mul_inv_on_tsupport (Complex.ofRealCLM.contDiff.comp χ.contDiff) hDiff
    intro x hx
    exact sub_ne_zero.mpr (hχ x ((tsupport_comp_subset (by simp) χ) hx)),
    fun x hx ↦ by
      have hχ0 : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [hχ0]⟩

@[simp]
theorem complexResolvent_apply (χ : SupportTest) (v : ℂ)
    (hχ : ∀ x ∈ tsupport χ, v ≠ (x : ℂ)) (x : ℝ) :
    complexResolvent χ v hχ x = (χ x : ℂ) * (v - (x : ℂ))⁻¹ := rfl

theorem pairing_complexResolvent {T : SupportDistribution} {v : ℂ}
    (cut : ResolventCutoff T v) :
    supportedComplexPairing T (cutoffCompact cut.test)
      (complexResolvent cut.test v cut.misses_pole) = cut.pairing := by
  have hRe : supportedProjection Complex.reCLM
      (complexResolvent cut.test v cut.misses_pole) =
        localizedResolvent cut.test v Complex.reCLM cut.misses_pole := by
    ext x
    simp [localizedResolvent_apply, resolventKernel, Complex.mul_re]
  have hIm : supportedProjection Complex.imCLM
      (complexResolvent cut.test v cut.misses_pole) =
        localizedResolvent cut.test v Complex.imCLM cut.misses_pole := by
    ext x
    simp [localizedResolvent_apply, resolventKernel, Complex.mul_im]
  rw [supportedComplexPairing_apply, hRe, hIm, ResolventCutoff.pairing]

/-- The normalized resolvent difference with a smooth cutoff in the
parameter. This extends it to a jointly smooth, fixed-support family. -/
def smoothResolventSlope (χ : SupportTest) (β : ℂ → ℝ) (v : ℂ) (p : ℂ × ℝ) : ℂ :=
  -((β p.1 * χ p.2 : ℝ) : ℂ) * ((p.1 - (p.2 : ℂ)) * (v - (p.2 : ℂ)))⁻¹

theorem contDiff_smoothResolventSlope (χ : SupportTest) (β : ℂ → ℝ) (v : ℂ)
    (hβ : ContDiff ℝ (⊤ : ℕ∞) β) (hv : ∀ x ∈ tsupport χ, v ≠ (x : ℂ))
    (hPole : ∀ z ∈ tsupport β, ∀ x ∈ tsupport χ, z ≠ (x : ℂ)) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothResolventSlope χ β v) := by
  let A : ℂ × ℝ → ℂ := fun p ↦ -((β p.1 * χ p.2 : ℝ) : ℂ)
  have hA : ContDiff ℝ (⊤ : ℕ∞) A :=
    (Complex.ofRealCLM.contDiff.comp ((hβ.comp contDiff_fst).mul
      (χ.contDiff.comp contDiff_snd))).neg
  let D : ℂ × ℝ → ℂ := fun p ↦ (p.1 - (p.2 : ℂ)) * (v - (p.2 : ℂ))
  have hC : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℂ × ℝ ↦ (p.2 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_snd
  have hD : ContDiff ℝ (⊤ : ℕ∞) D :=
    (contDiff_fst.sub hC).mul (contDiff_const.sub hC)
  apply contDiff_mul_inv_on_tsupport hA hD
  intro p hp
  have hSupport : tsupport A ⊆ (tsupport β) ×ˢ (tsupport χ) := by
    apply closure_minimal ?_ ((isClosed_tsupport β).prod (isClosed_tsupport χ))
    intro q hq
    refine ⟨?_, ?_⟩
    · apply subset_tsupport
      intro hz
      apply hq
      simp [A, hz]
    · apply subset_tsupport
      intro hx
      apply hq
      simp [A, hx]
  exact mul_ne_zero (sub_ne_zero.mpr (hPole p.1 (hSupport hp).1 p.2 (hSupport hp).2))
    (sub_ne_zero.mpr (hv p.2 (hSupport hp).2))

theorem tsupport_smoothResolventSlope (χ : SupportTest) (β : ℂ → ℝ) (v z : ℂ) :
    tsupport (fun x ↦ smoothResolventSlope χ β v (z, x)) ⊆ cutoffCompact χ := by
  apply closure_minimal ?_ (isClosed_tsupport χ)
  intro x hx
  apply subset_tsupport
  intro hzero
  apply hx
  simp [smoothResolventSlope, hzero]

end WP.V5.Task2.CriticalMoving.CauchyJump
