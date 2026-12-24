import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckFamily
import Papers.WP.Proof.AlgebraicGeometry.ActualIndependentNodeCoordinates
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMeridianTransport

/-! A transverse holomorphic divisor supported on the union of the coordinate axes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.Geometry.NodeAlgebra
open WP.AlgebraicGeometry.UniversalSmoothing WP.AlgebraicGeometry.UniversalSmoothing.NodeTensor
open WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Smoothing

open Forget.Fibre.Jet Polynomial PencilSlice
local notation "k" => Spec (CommRingCat.of ℂ)

open Filter Forget.Fibre StableMarkedFamilyOver
open scoped _root_.Topology


variable {d : ℕ} {f : Model d → ℂ}

theorem partial_ne {v : Model d} (hv : fderiv ℂ f 0 v ≠ 0) :
    ∃ j : Fin d, fderiv ℂ f 0 (Pi.single j 1) ≠ 0 := by
  by_contra! H
  apply hv
  have he : v = ∑ j : Fin d, v j • (Pi.single j 1 : Model d) := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  rw [he,map_sum]
  exact Finset.sum_eq_zero fun j _ => by rw [map_smul,H,smul_zero]

theorem exchange_coord (j : Fin d) (hf : AnalyticAt ℂ f 0) (h0 : f 0 = 0)
    (hn : fderiv ℂ f 0 (Pi.single j 1) ≠ 0) :
    ∃ g : Model d → Model d, g 0 = 0 ∧ AnalyticAt ℂ g 0 ∧
      ∀ᶠ z in 𝓝 0, f (g z) = z j ∧ ∀ i, i ≠ j → g z i = z i := by
  let b : Fin d → Model d →L[ℂ] ℂ :=
    Function.update (fun i => ContinuousLinearMap.proj i) j (fderiv ℂ f 0)
  let B := ContinuousLinearMap.pi b
  have hi : Function.Injective B := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have he (i : Fin d) (h : i ≠ j) : w i = 0 := by
      have h₁ : b i w = 0 := congrFun hw i
      rw [show b i = _ from Function.update_of_ne h _ _] at h₁
      exact h₁
    have hu : w = w j • (Pi.single j 1 : Model d) := by
      funext i
      by_cases h : i = j
      · simp [h]
      simp [he i h,Pi.single_eq_of_ne h]
    have hj : b j w = 0 := congrFun hw j
    rw [show b j = fderiv ℂ f 0 from Function.update_self ..,hu,map_smul] at hj
    rw [hu,(smul_eq_zero.mp hj).resolve_right hn,zero_smul]
  let l := (LinearEquiv.ofBijective B.toLinearMap ⟨hi,
    LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv
  let F₀ := fun z => Function.update z j (f z)
  have h₀ : F₀ 0 = 0 := by
    unfold F₀
    rw [h0]
    exact Function.update_eq_self j (0 : Model d)
  have ha : AnalyticAt ℂ F₀ 0 := by
    refine analyticAt_pi_iff.mpr fun i => ?_
    by_cases h : i = j
    · subst i
      simp only [Function.update_self]
      exact hf
    simp only [Function.update_of_ne h]
    exact (ContinuousLinearMap.proj i : Model d →L[ℂ] ℂ).analyticAt _
  have hd : HasFDerivAt F₀ l.toContinuousLinearMap 0 := by
    change HasFDerivAt _ (ContinuousLinearMap.pi b) _
    refine hasFDerivAt_pi.mpr fun i => ?_
    by_cases h : i = j
    · subst i
      simp only [b,Function.update_self]
      exact hf.differentiableAt.hasFDerivAt
    simp only [b,Function.update_of_ne h]
    exact (ContinuousLinearMap.proj i : Model d →L[ℂ] ℂ).hasFDerivAt
  have ht : HasStrictFDerivAt F₀ l.toContinuousLinearMap 0 := by
    rw [← hd.fderiv]
    exact ha.hasStrictFDerivAt
  let c := ht.toOpenPartialHomeomorph F₀
  have hc : 0 ∈ c.source := ht.mem_toOpenPartialHomeomorph_source
  have hc₀ : c 0 = 0 := h₀
  refine ⟨c.symm,by simpa only [hc₀] using c.left_inv hc,?_,?_⟩
  · rw [← hc₀]
    exact c.analyticAt_symm' (i := l) hc ha hd.fderiv
  have ho : 0 ∈ c.target := hc₀ ▸ c.map_source hc
  filter_upwards [c.open_target.eventually_mem ho] with z hz
  have h : Function.update (c.symm z) j (f (c.symm z)) = z := c.right_inv hz
  exact Function.update_eq_iff.mp h

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Smoothing
