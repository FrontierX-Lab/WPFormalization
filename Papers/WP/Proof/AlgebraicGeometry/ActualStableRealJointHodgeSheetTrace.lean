import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeSheets
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeInverse
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeTraceNine

/-! A Čech nine-cocycle on the genuine sheets of the framed partition. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.Hodge.Character.Atlas.FramedCover

open StableReal ComplexEtale

local notation "st" => Newton.stable
local notation "d" => WP.dimension 4 0
local notation "P" => Joint.domains st
local notation "Idx" => Index (families st)

variable (U : FramedCover) (i : Idx) (z : (P i).coordinates.domain)

variable (a b c : U.Sheets i z)

/-- The target-to-target arrow corresponding to two germs with a common source. -/
def step : Arrow (U.framedTarget i z a) (U.framedTarget i z b) :=
  (U.arrow i z a).inv.comp (U.arrow i z b)

theorem step_frame : ∀ᶠ t in 𝓝 z.val, (U.step i z a b).gauge.frame t =
    ((U.arrow i z a).gauge.frame t)⁻¹ * (U.arrow i z b).gauge.frame t := by
  filter_upwards [(U.arrow i z a).inv_frame,
    (U.arrow i z a).inv.comp_frame (U.arrow i z b)] with t ht he
  rw [step,he,ht]

theorem step_comp_frame : ∀ᶠ t in 𝓝 z.val,
    ((U.step i z a b).comp (U.step i z b c)).gauge.frame t = (U.step i z a c).gauge.frame t := by
  filter_upwards [(U.step i z a b).comp_frame (U.step i z b c),
    U.step_frame i z a b,U.step_frame i z b c,U.step_frame i z a c] with t he hab hbc hac
  rw [he,hab,hbc,hac,mul_assoc,mul_inv_cancel_left]

theorem step_comp_back :
    ((U.step i z a b).comp (U.step i z b c)).gauge.back = (U.step i z a c).gauge.back := by
  rw [Gauge.back,Gauge.back,(U.step_comp_frame i z a b c).self_of_nhds]

theorem step_comp_diff :
    ((U.step i z a b).comp (U.step i z b c)).gauge.diff = (U.step i z a c).gauge.diff := by
  ext j k
  have he : (fun t => (((U.step i z a b).comp (U.step i z b c)).gauge.frame t).val j k)
      =ᶠ[𝓝 z.val] (fun t => ((U.step i z a c).gauge.frame t).val j k) := by
    filter_upwards [U.step_comp_frame i z a b c] with t ht
    rw [ht]
  simp only [Gauge.diff,Matrix.of_apply,he.fderiv_eq]

variable (a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ : U.Sheets i z)

def cochain : Forms (Model d) :=
  traceNine (U.step i z a₀ a₁) (U.step i z a₁ a₂) (U.step i z a₂ a₃)
    (U.step i z a₃ a₄) (U.step i z a₄ a₅) (U.step i z a₅ a₆)
    (U.step i z a₆ a₇) (U.step i z a₇ a₈) (U.step i z a₈ a₉)

theorem cochain_cocycle (a₁₀ : U.Sheets i z) :
    U.cochain i z a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ -
    U.cochain i z a₀ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ +
    U.cochain i z a₀ a₁ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ -
    U.cochain i z a₀ a₁ a₂ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ +
    U.cochain i z a₀ a₁ a₂ a₃ a₅ a₆ a₇ a₈ a₉ a₁₀ -
    U.cochain i z a₀ a₁ a₂ a₃ a₄ a₆ a₇ a₈ a₉ a₁₀ +
    U.cochain i z a₀ a₁ a₂ a₃ a₄ a₅ a₇ a₈ a₉ a₁₀ -
    U.cochain i z a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₈ a₉ a₁₀ +
    U.cochain i z a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₉ a₁₀ -
    U.cochain i z a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₁₀ +
    U.cochain i z a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ = 0 := by
  have h := traceNine_cocycle
    (U.step i z a₀ a₁) (U.step i z a₁ a₂) (U.step i z a₂ a₃)
    (U.step i z a₃ a₄) (U.step i z a₄ a₅) (U.step i z a₅ a₆)
    (U.step i z a₆ a₇) (U.step i z a₇ a₈) (U.step i z a₈ a₉) (U.step i z a₉ a₁₀)
  simpa only [cochain,traceNine,cup,wedge,undo,step_comp_back,step_comp_diff] using h

end WP.AlgebraicGeometry.MarkedCurves.Hodge.Character.Atlas.FramedCover
