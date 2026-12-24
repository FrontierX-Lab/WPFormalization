import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointMomentCoefficient

/-! Extract the actual physical coefficient at distinct, independently shrinking pairs. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic

open WP.External Cutting WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials
open Physical Physical.Weak Drop.MeasuredCut Filter MeasureTheory Set Function
open scoped _root_.Topology

variable {g n m : ℕ}

open Graft PairList Sweep Physical.Surgery Leading Leading.Fixed
variable (hg : 3 ≤ g) (hn : 0 < n)
local notation "S₀" => root hg (n + m)

def jointMoment (A : Pairs (S₀) m) (k : Fin m → ℕ) (s : Fin m → ℝ) :=
  ∫ x, ∏ i, iteratedDeriv (k i + 1) (rise (s i))
    (pairMoment (A (i,false)).val (A (i,true)).val x) ∂(S₀).ν

include hn in
theorem physical_box_moment (P : PsiTheory) (p : Fin m ↪ Fin n) (A : Pairs (S₀) m)
    (k : Fin m → ℕ) {s : Fin m → ℝ} (hs : ∀ i, 0 < s i)
    (hl : ∀ i, Real.sqrt (6 * s i) ≤ 1 / 2)
    (hb : ∀ i, Real.sqrt (6 * s i) ≤ ShortExit.bound) :
    jointMoment hg A k s = boxMoment (boundaryVolumeModel P g n) p k s := by
  refine (joint_moment_integral hg hn p A k hs hl hb).2.2.trans ?_
  have hms : MeasurableSet (momentBox s) := MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  refine setIntegral_congr_fun hms fun z hz => ?_
  have hr : radii (momentLabels p z) := by
    rw [radii, momentLabels, List.forall_mem_ofFn_iff]
    exact fun i => Real.sqrt_pos.mpr (mul_pos (by norm_num) (hz i (mem_univ i)).1)
  exact congrArg (· * momentKernel k s z)
    (box_congr (Numerical.volume (g := g) P hn (by unfold Stable; omega)) _ hr 0 (fun _ => le_rfl))

variable {U : Type*} {l : Filter U} {s : U → Fin m → ℝ}

include hn in
theorem joint_moment_limit (P : PsiTheory) (p : Fin m ↪ Fin n) (A : Pairs (S₀) m)
    (k : Fin m → ℕ) (hs : ∀ i, Tendsto (fun u => s u i) l (𝓝[>] 0)) :
    Tendsto (fun u => jointMoment hg A k (s u)) l
      (𝓝 (if ∑ i, k i ≤ dimension g n then (-1 : ℝ) ^ (∑ i, k i) *
        momentCoefficient (axisDegrees p k)
          (mixedBracket P g (List.ofFn (axisDegrees p k))) else 0)) := by
  have he (i : Fin m) : ∀ᶠ u in l, 0 < s u i ∧
      Real.sqrt (6 * s u i) ≤ 1 / 2 ∧ Real.sqrt (6 * s u i) ≤ ShortExit.bound := by
    have hc : Continuous (fun x : ℝ => Real.sqrt (6 * x)) := by fun_prop
    have ht : Tendsto (fun u => Real.sqrt (6 * s u i)) l (𝓝 0) := by
      simpa only [comp_def, mul_zero, Real.sqrt_zero] using
        (hc.continuousAt (x := 0)).tendsto.comp ((hs i).mono_right nhdsWithin_le_nhds)
    filter_upwards [(hs i).eventually self_mem_nhdsWithin,
      ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      ht.eventually (gt_mem_nhds ShortExit.bound_pos)] with u h₀ h₁ h₂
    exact ⟨h₀,le_of_lt h₁,le_of_lt h₂⟩
  refine (numerical_box_limit P g p k hs).congr' ?_
  filter_upwards [eventually_all.mpr he] with u hu
  exact (physical_box_moment hg hn P p A k (fun i => (hu i).1)
    (fun i => (hu i).2.1) (fun i => (hu i).2.2)).symm

include hn in
theorem joint_physical_gap (P : PsiTheory) (p : Fin m ↪ Fin n) (A : Pairs (S₀) m)
    (k : Fin m → ℕ) (hs : ∀ i, Tendsto (fun u => s u i) l (𝓝[>] 0)) :
    Tendsto (fun u => boxMoment (boundaryValue g n) p k (s u) - jointMoment hg A k (s u)) l
      (𝓝 (if ∑ i, k i ≤ dimension g n then
        (-1 : ℝ) ^ (∑ i, k i) * ((2 * Real.pi ^ 2) ^ (dimension g n - ∑ i, k i) *
          mixedGap P g (List.ofFn (axisDegrees p k)) (dimension g n - ∑ i, k i)) else 0)) := by
  have h := (geometric_box_limit g p k hs).sub (joint_moment_limit hg hn P p A k hs)
  by_cases hd : ∑ i, k i ≤ dimension g n
  · have h' := moment_coefficient_gap P (g := g) (by unfold Stable; omega)
      (axisDegrees p k) (by rw [axis_degree_sum]; exact hd)
    rw [axis_degree_sum] at h'
    rw [ite_eq_left hd, ite_eq_left hd, ← mul_sub, h'] at h
    rw [ite_eq_left hd]
    exact h
  simp only [ite_eq_right hd, sub_self] at h ⊢
  exact h

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
