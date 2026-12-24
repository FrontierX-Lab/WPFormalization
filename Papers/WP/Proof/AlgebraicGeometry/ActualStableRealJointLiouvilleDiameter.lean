import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLiouvilleCauchy

/-! Orthogonal diameters of a holomorphic curve have opposite accelerations. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n

open Pieces.Moving Pieces.Moving.FibreIntegral SmoothCurves
open scoped Real
namespace Liouville



local notation "U₀" => complexAtlas hr
local notation "R₀" => comparisons hr
local notation "c₀" => complexify (WP.dimension g n)


variable {hr} {L : Fin n → ℝ} {N : Scalar hr L} {i : Index (families hr)}
    {x : RealModel (WP.dimension g n)}

local notation "J₀" => SmoothCurves.rotation (WP.dimension g n)


variable {d : ℕ} {F : ℂ → Model d}

def diameter (F : ℂ → Model d) (ξ : ℂ) (t : ℝ) :=
  (complexify d).symm (F ((t : ℂ) * ξ))

theorem diameter_zero (F : ℂ → Model d) (ξ : ℂ) :
    diameter F ξ 0 = (complexify d).symm (F 0) := by simp [diameter]

theorem diameter_smooth (h : ContDiffAt ℂ ∞ F 0) (ξ : ℂ) :
    ContDiffAt ℝ ∞ (diameter F ξ) 0 := by
  let r := fun t : ℝ => (t : ℂ) * ξ
  have hr : ContDiffAt ℝ ∞ r 0 := Complex.ofRealCLM.contDiff.contDiffAt.mul contDiffAt_const
  have hh : ContDiffAt ℝ ∞ F (r 0) := by
    simp only [r,Complex.ofReal_zero,zero_mul]
    exact h.restrict_scalars ℝ
  exact (complexify d).symm.contDiff.contDiffAt.comp 0 (hh.comp 0 hr)

theorem diameter_velocity {t : ℝ} {ξ : ℂ} (h : DifferentiableAt ℂ F ((t : ℂ) * ξ)) :
    deriv (diameter F ξ) t = (complexify d).symm (ξ • deriv F ((t : ℂ) * ξ)) := by
  have ht : HasDerivAt (fun s : ℝ => (s:ℂ) * ξ) ξ t := by
    simpa only [Complex.ofReal_one,one_mul] using (hasDerivAt_id' t).ofReal_comp.mul_const ξ
  have he := h.hasDerivAt.scomp t (h := fun s : ℝ => (s:ℂ) * ξ) ht
  exact ((complexify d).symm.hasFDerivAt.comp_hasDerivAt t he).deriv

theorem diameter_jet (h : ContDiffAt ℂ ∞ F 0) (ξ : ℂ) :
    deriv (diameter F ξ) 0 = (complexify d).symm (ξ • deriv F 0) ∧
    deriv (deriv (diameter F ξ)) 0 = (complexify d).symm ((ξ * ξ) • deriv (deriv F) 0) := by
  let r := fun t : ℝ => (t : ℂ) * ξ
  have hr : r 0 = 0 := by simp [r]
  have ht : HasDerivAt r ξ 0 := by
    simpa only [Complex.ofReal_one,one_mul] using
      (hasDerivAt_id' (0:ℝ)).ofReal_comp.mul_const ξ
  have hc : Tendsto r (𝓝 0) (𝓝 0) := by simpa only [hr] using ht.continuousAt.tendsto
  have he : deriv (diameter F ξ) =ᶠ[𝓝 0] fun t => (complexify d).symm (ξ • deriv F (r t)) := by
    filter_upwards [hc.eventually ((h.of_le (show 1 ≤ ∞ by simp)).eventually (by simp))]
      with s hs
    exact diameter_velocity (hs.differentiableAt one_ne_zero)
  have hd : DifferentiableAt ℂ (deriv F) (r 0) := by
    rw [hr]
    exact (h.derivWithin (show ∞ + 1 ≤ ∞ by simp)).differentiableAt (by simp)
  have hh := (hd.hasDerivAt.scomp 0 ht).const_smul ξ
  have hv := ((complexify d).symm.hasFDerivAt.comp_hasDerivAt 0 hh).deriv
  rw [hr,smul_smul] at hv
  exact ⟨by simpa only [hr] using he.self_of_nhds,he.deriv_eq.trans hv⟩

theorem opposite_jets (h : ContDiffAt ℂ ∞ F 0) :
    deriv (diameter F Complex.I) 0 = rotation d (deriv (diameter F 1) 0) ∧
    deriv (deriv (diameter F Complex.I)) 0 = -deriv (deriv (diameter F 1)) 0 := by
  obtain ⟨h₁,h₂⟩ := diameter_jet h 1
  obtain ⟨h₃,h₄⟩ := diameter_jet h Complex.I
  constructor
  · apply (complexify d).injective
    rw [h₃,h₁,complex_rotation,one_smul,ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply]
  rw [h₂,h₄,Complex.I_mul_I,one_mul,one_smul,neg_one_smul,map_neg]


end Liouville

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
