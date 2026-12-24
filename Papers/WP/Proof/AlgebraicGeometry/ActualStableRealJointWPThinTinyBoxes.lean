import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinBoxCriterion

/-! Arbitrarily small positive rectangles determine the full higher-genus boundary identity. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

open WP.External Cutting WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials
open Filter MeasureTheory Set
open scoped _root_.Topology

variable {g n : ℕ}
local notation "V" => WP.boundaryVolumeModel topologicalPsiTheory

theorem tiny_box_recover {δ : ℝ} {f u : (Fin n → ℝ) → ℝ} (hf : Continuous f) (hu : Continuous u)
    (q : List (Fin n)) (L M : Fin n → ℝ) (hL : ∀ i ∉ q, L i = M i)
    (h : ∀ a : List (Fin n × ℝ), a.map Prod.fst = q → radii a →
      (∀ z ∈ a, z.2 < δ) →
      boxIntegral f a L = boxIntegral u a L)
    (hm : ∀ i ∈ q, 0 < M i ∧ M i < δ) : f M = u M := by
  induction q generalizing L with
  | nil =>
    have he : L = M := funext (fun i => hL i (by simp))
    subst L
    exact h [] rfl (by simp [radii]) (by simp)
  | cons i q ih =>
    obtain ⟨hi,hb⟩ := hm i (.head _)
    refine ih (Function.update L i (M i)) ?_ ?_ (fun j hj => hm j (.tail _ hj))
    · intro j hj
      by_cases h' : j = i
      · simp [h']
      rw [Function.update_of_ne h']
      exact hL j (by simp [h',hj])
    intro a ha hp h₁
    have he : (fun t => boxIntegral f ((i,t)::a) L) =ᶠ[𝓝 (M i)]
        (fun t => boxIntegral u ((i,t)::a) L) := by
      filter_upwards [Ioo_mem_nhds hi hb] with t ht
      apply h _ (by simp [ha])
      · exact List.forall_mem_cons.mpr ⟨ht.1,hp⟩
      exact List.forall_mem_cons.mpr ⟨ht.2,h₁⟩
    exact mul_left_cancel₀ hi.ne' ((box_derivative hf i a L _).unique
      ((box_derivative hu i a L _).congr_of_eventuallyEq he))

def TinyBoxTests (δ : ℝ) : Prop :=
  ∀ (g n : ℕ), 3 ≤ g → 0 < n → ∀ q : List (Fin n × ℝ), 0 < q.length →
    2 * n + q.length ≤ 3 * g - 3 → (q.map Prod.fst).Nodup → radii q →
    (∀ z ∈ q, z.2 < δ) →
    boxIntegral (labelMass g n) q 0 = boxIntegral (boundaryValue g n) q 0

theorem tiny_box_small {δ : ℝ} (h : TinyBoxTests δ) (hg : 3 ≤ g) (hn : 0 < n)
    (L : Fin n → ℝ) (hL : ∀ j, 0 ≤ L j) (hp : 0 < (active L).card)
    (hs : 2 * n + (active L).card ≤ 3 * g - 3)
    (hb : ∀ i, L i < δ) :
    (V) g n L = boundaryValue g n L := by
  have hf : Continuous ((V) g n) := by unfold boundaryVolumeModel; fun_prop
  have hu : Continuous (boundaryValue g n) := by unfold boundaryValue; fun_prop
  refine tiny_box_recover (δ := δ) hf hu (active L).toList 0 L ?_ ?_ ?_
  · intro i hi
    simp only [active,Finset.mem_toList,Finset.mem_filter,Finset.mem_univ,true_and,not_lt] at hi
    exact le_antisymm (hL i) hi
  · intro q he hq h₁
    have hl : q.length = (active L).card := by simpa using congrArg List.length he
    rw [← box_actual hg hn q hq 0 (fun _ => le_rfl)]
    exact h g n hg hn q (by omega) (by omega) (by rw [he]; exact Finset.nodup_toList _)
      hq h₁
  intro i hi
  simp only [active,Finset.mem_toList,Finset.mem_filter,Finset.mem_univ,true_and] at hi
  exact ⟨hi,hb i⟩

theorem physical_of_tiny_boxes {δ : ℝ} (hδ : 0 < δ) (h : TinyBoxTests δ) :
    PhysicalTests := by
  intro g n hg hn L hL hp hs
  let F : ℝ → Fin n → ℝ := fun t j => t * L j
  have ha (x : ℝ) (j : Fin n) : AnalyticAt ℝ (fun t => F t j) x :=
    analyticAt_id.mul analyticAt_const
  have hb : AnalyticOnNhd ℝ (fun t => (V) g n (F t)) univ :=
    fun x _ => (ShortExit.analytic_values g F x (ha x)).2
  have hc : AnalyticOnNhd ℝ (fun t => boundaryValue g n (F t)) univ :=
    fun x _ => (ShortExit.analytic_values g F x (ha x)).1
  have hm : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, F t i < δ := by
    rw [Filter.eventually_all]
    intro i
    have hu : Continuous (fun t => F t i) := continuous_id.mul continuous_const
    exact hu.continuousAt.eventually (Iio_mem_nhds (by simpa [F] using hδ))
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), (V) g n (F t) = boundaryValue g n (F t) := by
    filter_upwards [hm.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hi
    have ht' : 0 < t := hi
    exact tiny_box_small h hg hn (F t) (fun i => mul_nonneg ht'.le (hL i))
      (by rw [show active (F t) = _ from active_scale ht' L]; exact hp)
      (by rw [show active (F t) = _ from active_scale ht' L]; exact hs)
      ht
  obtain ⟨r,hr,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  obtain ⟨z,h₀,hrz⟩ := exists_between (show (0 : ℝ) < r from hr)
  have hv := hb.eq_of_eventuallyEq hc (Filter.eventually_of_mem (Ioo_mem_nhds h₀ hrz)
    (fun _ ht => he ht))
  rw [Numerical.volume topologicalPsiTheory hn (show Stable g n by unfold Stable; omega) L hL]
  simpa [F] using congrFun hv 1

theorem higher_of_tiny_boxes {δ : ℝ} (hδ : 0 < δ) (h : TinyBoxTests δ) :
    Cutting.HigherBoundary :=
  higher_physical_iff.mpr (physical_of_tiny_boxes hδ h)

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
