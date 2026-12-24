import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue

/-! Variation of a circle integral for continuously differentiable data. -/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology ContDiff
namespace WP.Analysis.PlanarRegularity.Annulus

local notation "U" => (Icc (0 : ℝ) 1)
local notation "S" => (ℝ × ℝ)
variable {a b r x : ℝ} {f g : S → ℝ}

def strip (a b : ℝ) := Icc a b ×ˢ U
def onStrip (a b : ℝ) (f : S → ℝ) := ∀ z ∈ strip a b, ContDiffAt ℝ 1 f z
def dr (f : S → ℝ) (z : S) := fderiv ℝ f z (1, 0)
def dt (f : S → ℝ) (z : S) := fderiv ℝ f z (0, 1)
def loop (f g : S → ℝ) (r : ℝ) := ∫ t in (0 : ℝ)..1, f (r, t) * dt g (r, t)

theorem integral_continuous {X : Type} [TopologicalSpace X] {K : Set X}
    {F : X → ℝ → ℝ} (h : ContinuousOn (Function.uncurry F) (K ×ˢ U)) :
    ContinuousOn (fun x => ∫ t in (0 : ℝ)..1, F x t) K := by
  let G := fun (x : K) (t : ℝ) => F x.val (projIcc 0 1 zero_le_one t)
  have hg : Continuous (Function.uncurry G) :=
    h.comp_continuous (f := fun p : K × ℝ => (p.1.val, (projIcc 0 1 zero_le_one p.2).val))
      (by fun_prop) (fun p => ⟨p.1.property, Subtype.property _⟩)
  rw [continuousOn_iff_continuous_domRestrict]
  have he : K.domRestrict (fun x => ∫ t in (0 : ℝ)..1, F x t) =
      fun x => ∫ t in (0 : ℝ)..1, G x t := by
    funext x
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    simp only [G, projIcc_of_mem _ ht]
  rw [he]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg 0 1

theorem onStrip.cont (h : onStrip a b f) : ContinuousOn f (strip a b) :=
  fun z hz => (h z hz).continuousAt.continuousWithinAt

theorem onStrip.radial (h : onStrip a b f) : ContinuousOn (dr f) (strip a b) :=
  fun z hz => (((h z hz).continuousAt_fderiv one_ne_zero).clm_apply
    continuousAt_const).continuousWithinAt

theorem onStrip.angular (h : onStrip a b f) : ContinuousOn (dt f) (strip a b) :=
  fun z hz => (((h z hz).continuousAt_fderiv one_ne_zero).clm_apply
    continuousAt_const).continuousWithinAt

theorem slice (h : ContinuousOn f (strip a b)) (hr : r ∈ Icc a b) :
    ContinuousOn (fun t => f (r, t)) (uIcc 0 1) := by
  rw [uIcc_of_le zero_le_one]
  exact h.comp (continuousOn_const.prodMk continuousOn_id) (fun _ ht => ⟨hr, ht⟩)

theorem onStrip.derivative (h : onStrip a b f) (hr : r ∈ Icc a b) (t : ℝ)
    (ht : t ∈ uIcc 0 1) : HasDerivAt (fun u => f (r, u)) (dt f (r, t)) t := by
  rw [uIcc_of_le zero_le_one] at ht
  exact ((h (r, t) ⟨hr, ht⟩).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const _ r).prodMk (hasDerivAt_id' _))

theorem loop_continuous (hf : onStrip a b f) (hg : onStrip a b g) :
    ContinuousOn (loop f g) (Icc a b) :=
  integral_continuous (F := fun r t => f (r, t) * dt g (r, t)) (hf.cont.mul hg.angular)

end WP.Analysis.PlanarRegularity.Annulus
