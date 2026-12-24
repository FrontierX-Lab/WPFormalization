import Papers.WP.Proof.Spectral.V5UnboundedSpectrum
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Normed.Ring.Units

/-! Operator norm holomorphy of the true bounded inverse of an original
partially defined operator, keeping the exact underlying domain. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Filter Set
open scoped Topology

namespace WP.V5.Task2.CriticalMoving.PartialSpectral

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  (A : V →ₗ.[ℂ] V)

/-- The bounded two-sided inverse on the actual resolvent set. -/
def partialResolvent (z : ℂ) : V →L[ℂ] V := by
  classical
  exact if h : IsResolventAt A z then h.choose else 0

omit [CompleteSpace V] in
theorem partialResolvent_right (z : ℂ) (hz : IsResolventAt A z) (y : V) :
    ∃ hy : partialResolvent A z y ∈ A.domain,
      A ⟨partialResolvent A z y,hy⟩ - z • partialResolvent A z y = y := by
  rw [partialResolvent,dite_eq_left hz]
  exact hz.choose_spec.1 y

omit [CompleteSpace V] in
theorem partialResolvent_left (z : ℂ) (hz : IsResolventAt A z) (x : A.domain) :
    partialResolvent A z (A x - z • (x : V)) = (x : V) := by
  rw [partialResolvent,dite_eq_left hz]
  exact hz.choose_spec.2 x

omit [CompleteSpace V] in
private theorem partialResolvent_eq_of_right (z : ℂ) (hz : IsResolventAt A z) (S : V →L[ℂ] V)
    (hS : ∀ y : V, ∃ hy : S y ∈ A.domain, A ⟨S y,hy⟩ - z • S y = y) :
    partialResolvent A z = S := by
  ext y
  obtain ⟨hy,h⟩ := hS y
  have hL := partialResolvent_left A z hz ⟨S y,hy⟩
  change partialResolvent A z (A ⟨S y,hy⟩ - z • S y) = S y at hL
  rwa [h] at hL

/-- The bounded inverse of the exact shifted partial operator is analytic
in operator norm at each point of the genuine resolvent set. -/
theorem partialResolvent_analyticAt (z₀ : ℂ) (h₀ : IsResolventAt A z₀) :
    AnalyticAt ℂ (partialResolvent A) z₀ := by
  let R := partialResolvent A z₀
  let X (z : ℂ) : V →L[ℂ] V := (1 : V →L[ℂ] V)-((z-z₀) • R)
  let S (z : ℂ) : V →L[ℂ] V := R * Ring.inverse (X z)
  let L := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) R
  have hXA : AnalyticAt ℂ X z₀ := by
    have hSub : AnalyticAt ℂ (fun z : ℂ => z-z₀) z₀ := analyticAt_id.sub analyticAt_const
    have hLin : AnalyticAt ℂ (fun z : ℂ => (z-z₀) • R) z₀ :=
      (L.analyticAt (z₀-z₀)).comp (f := fun z : ℂ => z-z₀) hSub
    exact analyticAt_const.sub hLin
  have hX0 : X z₀ = 1 := by simp [X]
  have hInv := analyticAt_inverse (𝕜 := ℂ) (1 : (V →L[ℂ] V)ˣ)
  have hInv' : AnalyticAt ℂ (Ring.inverse : (V →L[ℂ] V) → (V →L[ℂ] V)) (X z₀) := by
    simpa only [hX0,Units.val_one] using hInv
  have hSA : AnalyticAt ℂ S z₀ := analyticAt_const.mul (hInv'.comp hXA)
  have hNear : ∀ᶠ z in 𝓝 z₀, IsUnit (X z) := by
    have hLin : Continuous (fun z : ℂ => (z-z₀) • R) :=
      (continuous_id.sub continuous_const).smul continuous_const
    have hn : ∀ᶠ z in 𝓝 z₀, ‖(z-z₀) • R‖ < 1 :=
      hLin.continuousAt.norm.eventually_lt continuousAt_const (by simp)
    exact hn.mono fun z hz => isUnit_one_sub_of_norm_lt_one hz
  have hEq : S =ᶠ[𝓝 z₀] partialResolvent A := by
    filter_upwards [hNear] with z hz
    have hXap (v : V) : X z v = v-(z-z₀) • R v := by
      simp only [X,sub_apply,one_apply_eq_self,
        smul_apply]
    have hSR (y : V) : ∃ hy : S z y ∈ A.domain, A ⟨S z y,hy⟩ - z • S z y = y := by
      let v := Ring.inverse (X z) y
      obtain ⟨hv,hvEq⟩ := partialResolvent_right A z₀ h₀ v
      refine ⟨hv,?_⟩
      change A ⟨R v,hv⟩ - z • R v = y
      have h₁ : A ⟨R v,hv⟩ - z • R v = X z v := by
        rw [hXap]
        calc
          _ = (A ⟨R v,hv⟩-z₀ • R v)-(z-z₀) • R v := by rw [sub_smul]; abel
          _ = _ := by rw [show A ⟨R v,hv⟩-z₀ • R v=v from hvEq]
      rw [h₁]
      change ((X z) * Ring.inverse (X z)) y = y
      rw [Ring.mul_inverse_cancel _ hz,one_apply_eq_self]
    have hSL (x : A.domain) : S z (A x-z • (x : V)) = (x : V) := by
      let v := A x-z₀ • (x : V)
      have hV : R v = (x : V) := partialResolvent_left A z₀ h₀ x
      have h₁ : A x-z • (x : V) = X z v := by
        rw [hXap,hV,sub_smul]
        dsimp [v]
        abel
      rw [h₁]
      change R ((Ring.inverse (X z) * X z) v) = (x : V)
      rw [Ring.inverse_mul_cancel _ hz,one_apply_eq_self,hV]
    exact (partialResolvent_eq_of_right A z ⟨S z,hSR,hSL⟩ (S z) hSR).symm
  exact hSA.congr hEq

#print axioms partialResolvent_analyticAt

end WP.V5.Task2.CriticalMoving.PartialSpectral
