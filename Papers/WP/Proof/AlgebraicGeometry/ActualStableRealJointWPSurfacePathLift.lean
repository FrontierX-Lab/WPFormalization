import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfacePathCore

/-! Local inversion with fixed base and identity central fibre. -/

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

theorem local_inverse (hf : ContDiffAt ℝ ∞ f (x, z))
    (h : ∀ᶠ w in 𝓝 z, f (x, w) = w) :
    ∃ e : OpenPartialHomeomorph (E × ℂ) (E × ℂ),
      (x, z) ∈ e.source ∧ ∀ q, e q = (q.1, f q) := by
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
  exact ⟨_, hF.mem_toOpenPartialHomeomorph_source, fun _ => rfl⟩

end Surface.Variation
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
