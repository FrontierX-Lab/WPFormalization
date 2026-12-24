import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDevelopedJet
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiGerm

/-! The metric and its local smooth extension are constructed directly from a developing map. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter
open scoped Topology ContDiff MatrixGroups Matrix.Norms.Elementwise

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
open WP.V5.Local WP.V5.Local.Representation

namespace Physical.Holonomy.Goldman.Periods

open Physical.Liouville
local notation "SL₂" => SL(2, ℝ)

variable {d : ℕ} {x : Model d} {p : ℂ} {q : ℂ → ℂ} {J : Model d →L[ℝ] Model d}
    {φ : Model d × ℂ → ℝ} {g : Model d × ℂ → ℂ}

local notation "Z₀" => (ver (Model d) 1, ver (Model d) Complex.I)

def RegularMap (g : Model d × ℂ → ℂ) (y : Model d × ℂ) : Prop :=
  SmoothAt g y ∧ 0 < (g y).im ∧ DifferentiableAt ℂ (fibreMap g y) y.2 ∧
    deriv (fibreMap g y) y.2 ≠ 0

def poincareLog (g : Model d × ℂ → ℂ) (y : Model d × ℂ) :=
  Real.log (Complex.normSq (dz Z₀ g y) / (2 * (g y).im ^ 2))

variable {y : Model d × ℂ}

theorem RegularMap.pull (h : RegularMap g y) :
    PullMetric (poincareLog g y) (fibreMap g y) y.2 := by
  obtain ⟨hs, hy, hd, hn⟩ := h
  refine ⟨hy, hd, ?_⟩
  have he : dz Z₀ g y = deriv (fibreMap g y) y.2 := (vertical_hol hs hd).2
  have hp := Complex.normSq_pos.mpr hn
  change 2 * Real.exp (poincareLog g y) * (g y).im ^ 2 = _
  rw [poincareLog, he, Real.exp_log (by positivity)]
  field_simp

theorem RegularMap.smooth (h : RegularMap g y) : ContDiffAt ℝ ∞ (poincareLog g) y := by
  obtain ⟨hs, hy, hd, hn⟩ := h
  have hd' := dz_smooth hs Z₀
  have h₁ := Complex.reCLM.contDiff.contDiffAt.comp _ hd'
  have h₂ := Complex.imCLM.contDiff.contDiffAt.comp _ hd'
  have h₃ := Complex.imCLM.contDiff.contDiffAt.comp _ hs
  have h₄ : ContDiffAt ℝ ∞ (fun z => Complex.normSq (dz Z₀ g z)) y := by
    simp only [Complex.normSq_apply]
    exact (h₁.mul h₁).add (h₂.mul h₂)
  have he : dz Z₀ g y = deriv (fibreMap g y) y.2 := (vertical_hol hs hd).2
  refine (h₄.div (contDiffAt_const.mul (h₃.pow 2)) ?_).log ?_
  · exact mul_ne_zero (by norm_num) (pow_ne_zero _ hy.ne')
  exact div_ne_zero (Complex.normSq_pos.mpr (he.symm ▸ hn)).ne'
    (mul_ne_zero (by norm_num) (pow_ne_zero _ hy.ne'))

theorem map_extension (h : ∀ᶠ z in 𝓝 y, RegularMap g z) :
    ∃ φ, ContDiff ℝ ∞ φ ∧ Physical.Liouville.Charts φ g y ∧ φ =ᶠ[𝓝 y] poincareLog g := by
  obtain ⟨φ, hs, he⟩ := extend_germ (h.mono fun _ ht => ht.smooth)
  refine ⟨φ, hs, ?_, he⟩
  filter_upwards [h, he] with z hz heq
  rw [heq]
  exact ⟨hz.1, hz.pull⟩

theorem log_recovered (h : Physical.Liouville.Charts φ g y) :
    φ =ᶠ[𝓝 y] poincareLog g := by
  filter_upwards [h] with z hz
  have hd := (vertical_hol hz.1 hz.2.2.1).2
  have hi : 0 < (g z).im := hz.2.1
  have he : 2 * Real.exp (φ z) * (g z).im ^ 2 =
      Complex.normSq (deriv (fun w => g (z.1, w)) z.2) := hz.2.2.2
  rw [poincareLog, hd, ← he, mul_comm 2, mul_assoc, mul_div_cancel_right₀ _ (by positivity),
    Real.log_exp]

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
