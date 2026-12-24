import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSliceSum

/-! Isolate the defect of commuting the cutoff with the two Hessians. -/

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
open Relative
variable {J : E → E} {p : E} {g h q r : E → ℝ}

def mix (J : E → E) (g h : E → ℝ) (a b c d : E) :=
  twoTwo (hessian J g) (hessian J h) a b c d

def defect (J : E → E) (q r g h : E → ℝ) (a b c d p : E) :=
  mix J (q * r) g a b c d p + mix J (q * r) h a b c d p -
    q p * (mix J r g a b c d p + mix J r h a b c d p)

omit [FiniteDimensional ℝ E] in
theorem squares (hg : ContDiffAt ℝ ∞ g p) (hr : ContDiffAt ℝ ∞ r p)
    (hh : h =ᶠ[𝓝 p] g + r) (s t u v : E) :
    mix J (q * r) g s t u v p + mix J (q * r) h s t u v p =
      q p * (mix J h h s t u v p - mix J g g s t u v p) +
        defect J q r g h s t u v p := by
  have he (b c : E) := (Relative.congr J hh b c).trans (hessian_add J hg hr b c)
  simp only [defect, mix, twoTwo, he]
  ring

omit [FiniteDimensional ℝ E] in
theorem defect_one (he : q =ᶠ[𝓝 p] 1) (s t u v : E) :
    defect J q r g h s t u v p = 0 := by
  have he' : q * r =ᶠ[𝓝 p] r := (he.mul EventuallyEq.rfl).trans (EventuallyEq.of_eq (one_mul _))
  simp only [defect, mix, twoTwo, Relative.congr J he', show q p = 1 from he.self_of_nhds,
    one_mul, sub_self]

omit [FiniteDimensional ℝ E] in
theorem mixed_zero (he : r =ᶠ[𝓝 p] 0) (s t u v : E) :
    mix J r g s t u v p = 0 := by
  have hz (b c : E) : hessian J r b c p = 0 := by
    rw [Relative.congr J he]
    have hd (a : E) : dir a (0 : E → ℝ) = 0 := by
      funext y
      simp [dir]
    simp [hessian, hd]
  simp [mix, twoTwo, hz]

end Slice
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop
