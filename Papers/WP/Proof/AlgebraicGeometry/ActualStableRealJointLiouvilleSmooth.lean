import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLiouvilleSections

/-! Repeated differentiation under the fibre integral makes the pairing weight smooth. -/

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

local notation "a₀" => ver E 1
local notation "b₀" => ver E Complex.I
local notation "Z" => (ver E 1, ver E Complex.I)
variable {C} (A : Curvature C)



variable [FiniteDimensional ℝ E]

theorem push_smooth {f : E × ℂ → ℝ} (h : Test f) : ContDiff ℝ ∞ (FibreIntegral.push f) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing f with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact (show Differentiable ℝ (FibreIntegral.push f) from differentiable h).continuous
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨differentiable h,by simp,contDiff_clm_apply_iff.mpr ?_⟩
    intro v
    have he : (fun x => fderiv ℝ (FibreIntegral.push f) x v) =
        FibreIntegral.push (dir (v, (0 : ℂ)) f) :=
      funext fun x => (push_horizontal x h v).symm
    rw [he]
    exact ih (h.partialD _)

theorem value_smooth (f : Relative.Field C) : ContDiff ℝ ∞ (C.value f A) := by
  simp only [Cover.value,show (∑ i, FibreIntegral.push (C.term f A i)) =
      (fun x => ∑ i, FibreIntegral.push (C.term f A i) x) from
        funext fun x => Finset.sum_apply _ _ _]
  exact ContDiff.sum fun i _ => push_smooth (C.term_test f A i)

theorem height_smooth (f g : Relative.Field C) (hJ : ∀ u, J (J u) = -u) :
    ContDiff ℝ ∞ (C.height f A g hJ) :=
  (value_smooth A f).add (value_smooth _ g)

open ComplexEtale

theorem symbol_smooth {d : ℕ} {p : Model d} {h : Model d → ℝ}
    (S : Relative.Symbol h p) : ContDiffAt ℝ ∞ h p := by
  let _ := S.finite
  have hc : ContDiffAt ℝ ∞ S.incoming p :=
    (S.analytic.restrictScalars (𝕜 := ℝ)).contDiffAt
  have hs : ContDiffAt ℝ ∞ (fun y => Complex.normSq (S.incoming y)) p := by
    simp only [Complex.normSq_eq_norm_sq]
    exact hc.norm_sq ℂ
  have hl := hs.log (Complex.normSq_pos.mpr S.nonzero).ne'
  have hh := height_smooth S.curvature S.first S.second complex_square
  apply (hh.contDiffAt.sub hl).congr_of_eventuallyEq
  filter_upwards [S.energy] with y hy
  exact (eq_sub_iff_add_eq.mpr hy.symm)

end Liouville

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
