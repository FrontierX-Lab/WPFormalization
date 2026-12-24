module

public import Papers.WP.Proof.Analysis.CauchyJump.CompactDistributionSupport
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

noncomputable section
open Set Filter TopologicalSpace
open scoped ContDiff Distributions Topology

namespace WP.V5.Task2.CriticalMoving.CauchyJump

/-- A compact real test equal to one near a compact set, with closed support
inside the specified open set. -/
theorem exists_localized_real_test {S W : Set ℝ} (hS : IsCompact S) (hW : IsOpen W)
    (hSW : S ⊆ W) : ∃ χ : SupportTest, tsupport χ ⊆ W ∧
      ∃ U : Set ℝ, IsOpen U ∧ S ⊆ U ∧ ∀ x ∈ U, χ x = 1 := by
  obtain ⟨P, hPopen, hSP, hP⟩ := exists_isOpen_superset_and_isCompact_closure hS
  obtain ⟨V, hV, hSV, hVW⟩ := hS.exists_isOpen_closure_subset
    ((hW.inter hPopen).mem_nhdsSet.mpr fun x hx ↦ ⟨hSW hx, hSP hx⟩)
  obtain ⟨U, hU, hSU, hUV⟩ := hS.exists_isOpen_closure_subset (hV.mem_nhdsSet.mpr hSV)
  obtain ⟨f, hfd, _, hfSupp, hfOne⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := (⊤ : ℕ∞)) hV (isClosed_closure (s := U)) hUV
  have hEq : tsupport f = closure V := by rw [tsupport, hfSupp]
  have hfc : HasCompactSupport f := by
    rw [HasCompactSupport, hEq]
    exact hP.of_isClosed_subset isClosed_closure
      (hVW.trans (inter_subset_right.trans subset_closure))
  let χ : SupportTest := ⟨f, hfd, hfc, subset_univ _⟩
  refine ⟨χ, ?_, U, hU, hSU, fun x hx ↦ (hfOne x).mp (subset_closure hx)⟩
  change tsupport f ⊆ W
  rw [hEq]
  exact hVW.trans inter_subset_left

/-- The exact pointwise resolvent on the original real line. -/
def resolventKernel (v : ℂ) (x : ℝ) : ℂ := (v - (x : ℂ))⁻¹

/-- A real projection of the resolvent times a chosen compact support cutoff.
At possible poles outside the cutoff support the product vanishes locally. -/
def localizedResolvent (χ : SupportTest) (v : ℂ) (l : ℂ →L[ℝ] ℝ)
    (hχ : ∀ x ∈ tsupport χ, v ≠ (x : ℂ)) : SupportTest where
  toFun x := χ x * l (resolventKernel v x)
  contDiff' := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ tsupport χ
    · have hDiff : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : ℝ ↦ v - (y : ℂ)) x :=
        contDiffAt_const.sub Complex.ofRealCLM.contDiff.contDiffAt
      have hInv := hDiff.inv (sub_ne_zero.mpr (hχ x hx))
      exact χ.contDiff.contDiffAt.mul (l.contDiff.contDiffAt.comp x hInv)
    · have hOpen : IsOpen ((tsupport χ)ᶜ) := isClosed_tsupport χ |>.isOpen_compl
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hOpen.mem_nhds hx] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  hasCompactSupport' := χ.hasCompactSupport.mul_right
  tsupport_subset' := subset_univ _

@[simp]
theorem localizedResolvent_apply (χ : SupportTest) (v : ℂ) (l : ℂ →L[ℝ] ℝ)
    (hχ : ∀ x ∈ tsupport χ, v ≠ (x : ℂ)) (x : ℝ) :
    localizedResolvent χ v l hχ x = χ x * l (resolventKernel v x) := rfl

/-- Equal-to-one cutoffs yield the same resolvent pairing on the original
support, including exterior real values away from support. -/
theorem localizedResolvent_pairing_eq
    (T : SupportDistribution) (v : ℂ) (l : ℂ →L[ℝ] ℝ)
    (χ ψ : SupportTest) (hχ : ∀ x ∈ tsupport χ, v ≠ (x : ℂ))
    (hψ : ∀ x ∈ tsupport ψ, v ≠ (x : ℂ))
    {U V : Set ℝ} (hU : IsOpen U) (hV : IsOpen V)
    (hSU : Distribution.dsupport (fun f : SupportTest ↦ T f) ⊆ U)
    (hSV : Distribution.dsupport (fun f : SupportTest ↦ T f) ⊆ V)
    (hχone : ∀ x ∈ U, χ x = 1) (hψone : ∀ x ∈ V, ψ x = 1) :
    T (localizedResolvent χ v l hχ) = T (localizedResolvent ψ v l hψ) := by
  apply distribution_eq_of_agrees_near_support T (hU.inter hV)
    (fun _ hx ↦ ⟨hSU hx, hSV hx⟩)
  intro x hx
  simp only [localizedResolvent_apply, hχone x hx.1, hψone x hx.2]

end WP.V5.Task2.CriticalMoving.CauchyJump
