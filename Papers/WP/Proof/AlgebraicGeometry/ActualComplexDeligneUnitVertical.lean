import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneCorrectionDisk
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreFlatLog

/-! The vertical Hessian of a metric plus a logarithmic unit does not depend on that unit. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter MeasureTheory Metric InnerProductSpace
open scoped Topology ContDiff Real

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

open WP.AlgebraicGeometry.MarkedCurves.Deligne
open WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

local notation "ground" => Spec (CommRingCat.of ℂ)

namespace FibreIntegral.Plane

variable {z a : ℂ} {m f g h w Ω r : ℂ → ℝ} {R P S : ℝ} {b : ℂ → ℂ}

def ReadsUnit (m f : ℂ → ℝ) (z : ℂ) : Prop :=
  ∃ b : ℂ → ℂ, AnalyticAt ℂ b z ∧ b z ≠ 0 ∧
    ∀ᶠ y in 𝓝 z, f y = m y + Real.log (Complex.normSq (b y))

theorem ReadsUnit.harmonic_sub (hu : ReadsUnit m f z) :
    HarmonicAt (f - m) z := by
  obtain ⟨b,hb,hn,he⟩ := hu
  refine Relative.log_unit hb hn ?_
  filter_upwards [he] with y hy
  rw [Pi.sub_apply,hy,add_sub_cancel_left]

theorem ReadsUnit.difference (hu : ReadsUnit m f z) (hv : ReadsUnit m g z) :
    HarmonicAt (f - g) z := by
  have he : f - g = (f - m) - (g - m) := by abel
  rw [he]
  exact hu.harmonic_sub.sub hv.harmonic_sub

theorem ReadsUnit.vertical (hu : ReadsUnit m f z) (hm : ContDiff ℝ ∞ m) (hf : ContDiff ℝ ∞ f) :
    dd m z = dd f z := by
  have he := harmonic (f := f - m) (hf.sub hm) hu.harmonic_sub
  rw [sub hf hm,sub_eq_zero] at he
  exact he.symm

theorem extend_regular (hm : ContDiff ℝ ∞ m)
    (hb : ∀ z ∈ closedBall a S, AnalyticAt ℂ b z ∧ b z ≠ 0) :
    ∃ g : ℂ → ℝ, ContDiff ℝ ∞ g ∧ ∀ z ∈ closedBall a S,
      dd m z = dd g z ∧ g z = m z + Real.log (Complex.normSq (b z)) := by
  let f := fun z => m z + Real.log (Complex.normSq (b z))
  have hs (z) (hz : z ∈ closedBall a S) : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ f y := by
    obtain ⟨ha,hn⟩ := hb z hz
    filter_upwards [ha.eventually_analyticAt,ha.continuousAt.eventually_ne hn] with y hy hn'
    have h₁ : ContDiffAt ℝ ∞ b y := (hy.restrictScalars (𝕜 := ℝ)).contDiffAt
    have h₂ : ContDiffAt ℝ ∞ (fun t => Complex.normSq (b t)) y := by
      simp only [Complex.normSq_eq_norm_sq]
      exact h₁.norm_sq ℂ
    exact hm.contDiffAt.add (h₂.log (Complex.normSq_pos.mpr hn').ne')
  obtain ⟨g,hg,_,he⟩ := Relative.local_extension (isCompact_closedBall a S) f hs
  refine ⟨g,hg,fun z hz => ⟨?_,(he z hz).self_of_nhds⟩⟩
  exact ReadsUnit.vertical ⟨b,(hb z hz).1,(hb z hz).2,he z hz⟩ hm hg

end FibreIntegral.Plane

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
