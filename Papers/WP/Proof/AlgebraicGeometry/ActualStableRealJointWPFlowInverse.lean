import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowTransit

/-! The vertical inverse is smooth on a full neighborhood. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric Set
open scoped Manifold ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Surface.Variation

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
open WP.Geometry.Prestable
open Collision (stable_succ dimension_succ)

attribute [local instance] finiteType
local notation "K₀" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ} {hr : 2 < 2 * g + n}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {x : E} {z : ℂ} {f : E × ℂ → ℂ}

theorem smooth_local_inverse (hf' : ∀ᶠ p in 𝓝 (x, z), ContDiffAt ℝ ∞ f p)
    (h : ∀ᶠ w in 𝓝 z, f (x, w) = w) :
    ∃ e : OpenPartialHomeomorph (E × ℂ) (E × ℂ),
      (x, z) ∈ e.source ∧ (∀ q, e q = (q.1, f q)) ∧
        ∀ᶠ p in 𝓝 (x, z), ContDiffAt ℝ ∞ e.symm p := by
  have hf := hf'.self_of_nhds
  let L := fderiv ℝ f (x,z)
  have hL : HasStrictFDerivAt f L (x,z) := hf.hasStrictFDerivAt (by simp)
  have he : HasFDerivAt (fun w : ℂ => (x,w)) (ContinuousLinearMap.inr ℝ E ℂ) z :=
    (hasFDerivAt_const (𝕜 := ℝ) x z).prodMk (hasFDerivAt_id z)
  have h₁ := hL.hasFDerivAt.comp z he
  have h₂ := h₁.congr_of_eventuallyEq (show id =ᶠ[𝓝 z] (f ∘ fun w => (x,w)) from
    h.mono fun _ hw => hw.symm)
  have h₃ := h₂.unique (hasFDerivAt_id z)
  have hm (w : ℂ) : L (0,w) = w := DFunLike.congr_fun h₃ w
  let K := (ContinuousLinearMap.fst ℝ E ℂ).prod L
  have hi : Function.Injective K := by
    intro q t hqt
    have h₀ : q.1 = t.1 := (congrArg Prod.fst hqt : (K q).1 = (K t).1)
    have h' : q - t = (0, q.2 - t.2) := Prod.ext (sub_eq_zero.mpr h₀) rfl
    refine Prod.ext h₀ (sub_eq_zero.mp ?_)
    rw [← hm (q.2 - t.2), ← h', map_sub]
    exact sub_eq_zero.mpr (congrArg Prod.snd hqt : (K q).2 = (K t).2)
  let J := ContinuousLinearEquiv.ofBijective K
    (LinearMap.ker_eq_bot.mpr hi) (LinearMap.range_eq_top.mpr
      (LinearMap.injective_iff_surjective.mp hi))
  let F := fun q => (q.1, f q)
  have hF : HasStrictFDerivAt F (J : (E × ℂ) →L[ℝ] E × ℂ) (x,z) :=
    (ContinuousLinearMap.fst ℝ E ℂ).hasStrictFDerivAt.prodMk hL
  let e := hF.toOpenPartialHomeomorph F
  have he₀ : (x,z) ∈ e.source := hF.mem_toOpenPartialHomeomorph_source
  have he₁ : e (x,z) = (x,z) := Prod.ext rfl h.self_of_nhds
  have he₂ : (x,z) ∈ e.target := he₁ ▸ e.map_source he₀
  refine ⟨e,he₀,fun _ => rfl,?_⟩
  have hh : (fderiv ℝ e (x,z)).IsInvertible := ⟨J,hF.hasFDerivAt.fderiv.symm⟩
  have ht : Tendsto e.symm (𝓝 (x,z)) (𝓝 (x,z)) := by
    have hh₀ := (e.symm.continuousAt he₂).tendsto
    rwa [show e.symm (x,z) = (x,z) from (congrArg e.symm he₁.symm).trans
      (e.left_inv he₀)] at hh₀
  have hc : ContDiffAt ℝ ∞ e (x,z) := contDiffAt_fst.prodMk hf
  filter_upwards [e.open_target.eventually_mem he₂,
    ht.eventually ((hc.continuousAt_fderiv (by simp)).eventually hh.eventually_nhds),
    ht.eventually hf'] with p hp hh' hf₁
  have hc₁ : ContDiffAt ℝ ∞ e (e.symm p) := contDiffAt_fst.prodMk hf₁
  obtain ⟨u,hu⟩ := hh'
  apply e.contDiffAt_symm hp (f₀' := u)
  · rw [hu]; exact (hc₁.differentiableAt (by simp)).hasFDerivAt
  exact hc₁

end Surface.Variation
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
