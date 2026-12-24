import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeSheetRegular

/-! Scalar traces determine all pullbacks wherever coincident germs agree. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology Filter CategoryTheory
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open ComplexEtale Forget Pieces Forget.Descent
open Collision (stable_succ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)

namespace Drop

attribute [local instance] finiteType
local notation "S₀" => arrows hr
local notation "Y₀" => realDiagram S₀
local notation "d₀" => WP.dimension g (n + 1)
local notation "J₀" => Index (families (stable_succ hr))
local notation "V" => RealModel d₀
local notation "c₁" => complexify d₀
local notation "c₂" => ContinuousLinearEquiv.symm c₁
local notation "W" => Model d₀
local notation "Q" => source hr
local notation "D₀" i:max => LocalChart.domain (FramedChart.coordinates (Q i))
open Physical Physical.SmoothCurves Physical.Boundary Weak

namespace Sheet

open ContinuousAlternatingMap
variable {d k : ℕ} {I J : Type} [Fintype I] [Fintype J]
local notation "E" => RealModel d

def sumPull (f : I → E → E) (A : E → Alt d k) (x : E) :=
  ∑ i, (A (f i x)).compContinuousLinearMap (fderiv ℝ (f i) x)

theorem sumPull_continuous {f : I → E → E} {A : E → Alt d k} {x : E}
    (hf : ∀ i, ContDiffAt ℝ 1 (f i) x)
    (hA : ∀ i, ContinuousAt A (f i x)) : ContinuousAt (sumPull f A) x := by
  refine tendsto_finsetSum (f := fun i y =>
    (A (f i y)).compContinuousLinearMap (fderiv ℝ (f i) y)) _ (fun i _ => ?_)
  have h := (hf i).continuousAt_fderiv (by simp)
  exact (continuous_compContinuousLinearMapCLM.continuousAt.comp h).clm_apply
    ((hA i).comp (hf i).continuousAt)

theorem sumPull_point {f : I → E → E} {g : J → E → E} {A : E → Alt d k}
    {x : E} {K : Set E}
    (hh : ∀ i j, Sum.elim f g i x = Sum.elim f g j x →
      Sum.elim f g i =ᶠ[𝓝 x] Sum.elim f g j)
    (hs : ∀ i, Sum.elim f g i x ∉ K → A (Sum.elim f g i x) = 0)
    (ht : ∀ v : E → ℝ, (∀ z, v z ≠ 0 → z ∈ K) →
      ∑ i, v (f i x) = ∑ j, v (g j x)) :
    sumPull f A x = sumPull g A x := by
  classical
  let p := Sum.elim f g
  let D (z : E) := if h : ∃ i, p i x = z then fderiv ℝ (p h.choose) x else 0
  have he (i) : D (p i x) = fderiv ℝ (p i) x := by
    unfold D
    split
    · rename_i h
      exact (hh _ _ h.choose_spec).fderiv_eq
    exact False.elim (by rename_i h; exact h ⟨i,rfl⟩)
  apply ContinuousAlternatingMap.ext
  intro u
  let v : E → ℝ := fun z => if z ∈ K then (A z).compContinuousLinearMap (D z) u else 0
  have hv (z) : v z ≠ 0 → z ∈ K := by
    intro hz
    by_contra h
    simp [v,h] at hz
  have h (i) : v (p i x) = (A (p i x)).compContinuousLinearMap (fderiv ℝ (p i) x) u := by
    by_cases hi : p i x ∈ K
    · simp only [v,ite_eq_left hi,he]
    simp [v,hi,show A (p i x) = 0 from hs i hi]
  rw [sumPull,sumPull,ContinuousAlternatingMap.sum_apply,ContinuousAlternatingMap.sum_apply]
  exact (Finset.sum_congr rfl (fun i _ => (h (Sum.inl i)).symm)).trans
    ((ht v hv).trans (Finset.sum_congr rfl (fun j _ => h (Sum.inr j))))

end Sheet

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
