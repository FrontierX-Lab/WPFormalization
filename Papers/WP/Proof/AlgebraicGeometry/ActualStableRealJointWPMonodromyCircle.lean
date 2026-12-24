import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMonodromyPhase

/-! A disk rotation is recovered from its complex phase, with a local smooth lift. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter Metric MeasureTheory
open scoped Topology ContDiff UpperHalfPlane MatrixGroups ComplexConjugate
open scoped Matrix.Norms.Elementwise

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Physical.Holonomy.Goldman.Periods.Filling.Developing

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicBoundary WP.Geometry.HyperbolicModel
open WP.V5.Local.BasedCarrier WP.V5.Local.BorderedWP.TraceCoordinates
open WP.V5.Stage1.MarkedPantsFamilyProposal WP.V5.Task2.CriticalMoving
open WP.V5.Local.BorderedSource WP.V5.Spectral.ParabolicPairProof
open WP.Analysis.PlanarRegularity

local notation "SL₂" => SL(2, ℝ)
local notation "i₀" => UpperHalfPlane.I
local notation "𝔻₀" => Metric.ball (0 : ℂ) 1

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}


def circleFrame (u : ℂ) := Representation.rotation u.arg

theorem circle_frame {u : ℂ} (hu : ‖u‖ = 1) :
    (circleFrame u).val = !![u.re, u.im; -u.im, u.re] := by
  have hc : Real.cos u.arg = u.re := by simpa [hu] using Complex.norm_mul_cos_arg u
  have hs : Real.sin u.arg = u.im := by simpa [hu] using Complex.norm_mul_sin_arg u
  simp only [circleFrame, Representation.rotation, hc, hs]

theorem circle_phase {u : ℂ} (hu : ‖u‖ = 1) (w : ℍ) :
    cayley (circleFrame u • w) = u ^ 2 * cayley w := by
  rw [fixed_phase (A := circleFrame u) (rotation_smul_I u.arg)]
  rw [fixedRoot, circle_frame hu]
  rfl

theorem circle_entries {f : E → ℂ} (hf : ContDiffAt ℝ 1 f x)
    (hu : ∀ᶠ y in 𝓝 x, ‖f y‖ = 1) : Entries (circleFrame ∘ f) x := by
  have hr := Complex.reCLM.contDiff.contDiffAt.comp x hf
  have hi := Complex.imCLM.contDiff.contDiffAt.comp x hf
  intro i j
  have he : (fun y => (circleFrame ∘ f) y i j) =ᶠ[𝓝 x]
      (fun y => !![(f y).re, (f y).im; -(f y).im, (f y).re] i j) := by
    filter_upwards [hu] with y hy
    rw [Function.comp_apply, circle_frame hy]
  refine ContDiffAt.congr_of_eventuallyEq ?_ he
  fin_cases i <;> fin_cases j
  · exact hr
  · exact hi
  · exact hi.neg
  · exact hr

theorem circle_agree {A : SL₂} (ha : A • i₀ = i₀) {u : ℂ} (hu : ‖u‖ = 1)
    (h : u ^ 2 = fixedRoot A ^ 2) : proj (circleFrame u) = proj A := by
  obtain ⟨hd, hb⟩ := fixed_entries ha
  have he : A 1 0 = -(A 0 1) := by linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with rfl | rfl
  · apply congrArg proj
    apply Subtype.ext
    rw [circle_frame hu]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [fixedRoot, ← hd, he]
  refine Eq.trans ?_ (show proj (-A) = proj A from projective_class_neg_eq A)
  apply congrArg proj
  apply Subtype.ext
  rw [circle_frame hu, Matrix.SpecialLinearGroup.coe_neg]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [fixedRoot, ← hd, he]

theorem unit_root {f : E → ℂ} (hf : ContDiffAt ℝ 1 f x)
    (hu : ∀ᶠ y in 𝓝 x, ‖f y‖ = 1) :
    ∃ g : E → ℂ, ContDiffAt ℝ 1 g x ∧ ∀ᶠ y in 𝓝 x, ‖g y‖ = 1 ∧ g y ^ 2 = f y := by
  have hn : f x ≠ 0 := norm_ne_zero_iff.mp (hu.self_of_nhds.symm ▸ one_ne_zero)
  obtain ⟨l, hl⟩ := log_branch hn
  have hc : ContDiffAt ℝ 1 l (f x) :=
    (hl.self_of_nhds.1.restrict_scalars ℝ).of_le (by simp)
  refine ⟨fun y => Complex.exp (l (f y) / 2), ((hc.comp _ hf).div_const _).cexp, ?_⟩
  filter_upwards [hf.continuousAt.eventually hl, hu] with y hy hy'
  have he : Complex.exp (l (f y) / 2) ^ 2 = f y := by rw [sq, ← Complex.exp_add, add_halves, hy.2]
  refine ⟨?_, he⟩
  rw [← he, norm_pow] at hy'
  nlinarith [norm_nonneg (Complex.exp (l (f y) / 2))]

end Physical.Holonomy.Goldman.Periods.Filling.Developing
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
