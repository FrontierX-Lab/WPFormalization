import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWeakTest

/-! Stokes on the support of a single local approximating family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Metric Set ContinuousAlternatingMap
open scoped Topology ContDiff Convolution
open WP.Geometry.Cohomology WP.External
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak

open ComplexEtale Surface.Degree
variable {d k l : ℕ}
local notation "E" => RealModel d
local notation "W" => actualRealContinuousWedge

variable {x : RealModel d} {a b : RealModel d → Alt d k} {A B : RealModel d → Alt d (k + 1)}


variable {χ : RealModel d → ℝ} {U : Set (RealModel d)}

theorem local_zero (hχ : Test χ U)
    (h : ∀ y ∈ U, Differentials a A y) (v : Fin (k + 1) → E)
    (f : ℕ → E → Alt d k) (hs : ∀ j, ContDiff ℝ ∞ (f j))
    (ht : ∀ y ∈ U, Converges f a y ∧ Converges (fun j => extDeriv (f j)) A y) :
    (∫ y, tested χ a A y v) = 0 := by
  let F := fun j y => tested χ (f j) (extDeriv (f j)) y v
  let q := fun y => tested χ a A y v
  let K := tsupport χ
  have hk : IsCompact K := hχ.2.1
  have hq : Continuous q := (tested_continuous hχ h).eval continuous_const
  have hF (j) : Continuous (F j) :=
    (tested_continuous hχ (fun _ _ => Differentials.smooth (hs j))).eval continuous_const
  have hl (x) : Converges F q x := by
    by_cases hx : x ∈ K
    · obtain ⟨h₁, h₂⟩ := ht x (hχ.2.2 hx)
      exact ((ContinuousAlternatingMap.apply ℝ E ℝ v).continuous.tendsto _).comp
        (tested_limit hχ.1 h₁ h₂)
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [tendsto_snd.eventually (hk.isClosed.isOpen_compl.mem_nhds hx)]
      with p hp
    unfold F q
    rw [tested_off (show p.2 ∉ tsupport χ from hp), tested_off hx]
  have he (j) : (∫ y in K, F j y) = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · have hc := hχ.1.smul (hs j)
      refine Eq.trans ?_ (integral_compactExtDeriv_eq_zero volume
        (fun y => χ y • f j y) (hc.of_le (by simp)) hχ.2.1.smul_right v)
      apply integral_congr_ae
      filter_upwards with y
      rw [realModel_extDeriv_fun_smul χ (f j) y (hχ.1.differentiable (by simp) _)
        ((hs j).differentiable (by simp) _)]
      rfl
    intro y hy
    unfold F
    rw [tested_off hy]
    rfl
  have hh := compact_limit hk hF hq hl
  simp_rw [he] at hh
  have hz : (∫ y in K, q y) = 0 := tendsto_nhds_unique hh tendsto_const_nhds
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero] at hz
  · exact hz
  intro y hy
  unfold q
  rw [tested_off hy]
  rfl

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
