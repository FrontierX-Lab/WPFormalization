import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinBox

/-! Each successive endpoint derivative recovers one more active length. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

variable (P : PsiTheory)

open WP.External Cutting WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials
open Filter MeasureTheory Set
open scoped _root_.Topology

variable {g n : ℕ}
local notation "V" => WP.boundaryVolumeModel topologicalPsiTheory

theorem box_derivative {f : (Fin n → ℝ) → ℝ} (hf : Continuous f) (i : Fin n)
    (q : List (Fin n × ℝ)) (L : Fin n → ℝ) (r : ℝ) :
    HasDerivAt (fun t => boxIntegral f ((i,t)::q) L)
      (r * boxIntegral f q (Function.update L i r)) r := by
  let a := fun x => x * boxIntegral f q (Function.update L i x)
  have ha : Continuous a :=
    continuous_id.mul ((box_cont hf q).comp ((cont_update i).comp
      (continuous_const.prodMk continuous_id)))
  simp only [boxIntegral]
  exact intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable _ _)
    ha.stronglyMeasurable.stronglyMeasurableAtFilter ha.continuousAt

theorem box_recover {f u : (Fin n → ℝ) → ℝ} (hf : Continuous f) (hu : Continuous u)
    (q : List (Fin n)) (L M : Fin n → ℝ) (hL : ∀ i ∉ q, L i = M i)
    (h : ∀ a : List (Fin n × ℝ), a.map Prod.fst = q → radii a →
      (∀ z ∈ a, z.2 < ShortExit.bound) → (∀ z ∈ a, z.2 < 1 / 2) →
      boxIntegral f a L = boxIntegral u a L)
    (hm : ∀ i ∈ q, 0 < M i ∧ M i < ShortExit.bound ∧ M i < 1 / 2) : f M = u M := by
  induction q generalizing L with
  | nil =>
    have he : L = M := funext (fun i => hL i (by simp))
    subst L
    exact h [] rfl (by simp [radii]) (by simp) (by simp)
  | cons i q ih =>
    obtain ⟨hi,hb,hc⟩ := hm i (.head _)
    refine ih (Function.update L i (M i)) ?_ ?_ (fun j hj => hm j (.tail _ hj))
    · intro j hj
      by_cases h' : j = i
      · simp [h']
      rw [Function.update_of_ne h']
      exact hL j (by simp [h',hj])
    intro a ha hp h₁ h₂
    have he : (fun t => boxIntegral f ((i,t)::a) L) =ᶠ[𝓝 (M i)]
        (fun t => boxIntegral u ((i,t)::a) L) := by
      filter_upwards [Ioo_mem_nhds hi hb,Iio_mem_nhds hc] with t ht hk
      apply h _ (by simp [ha])
      · exact List.forall_mem_cons.mpr ⟨ht.1,hp⟩
      · exact List.forall_mem_cons.mpr ⟨ht.2,h₁⟩
      exact List.forall_mem_cons.mpr ⟨hk,h₂⟩
    exact mul_left_cancel₀ hi.ne' ((box_derivative hf i a L _).unique
      ((box_derivative hu i a L _).congr_of_eventuallyEq he))

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
