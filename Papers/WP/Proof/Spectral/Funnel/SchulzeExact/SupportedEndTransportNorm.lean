import Papers.WP.Proof.Spectral.CriticalMatching.IsometricTransplant.ClosedGraphTransport

/-! Zero extension through the genuine measured end preserves the norm
of a supported raw defect. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter MeasureTheory Set
open WP.V5.Stage1.IsometricTransplant WP.V5.Stage1.LocalTrialTransport
open WP.V5.Stage1.MovingArea

namespace WP.V5.Spectral.SchulzeExact

/-- The difference of two literal transported representatives has the
same (L²) norm as their original difference in the end. -/
theorem supported_end_transport_sub_norm
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    [T2Space X] [T2Space Y]
    (μ : Measure X) (ν : Measure Y) (B : Set X) (C : Set Y) (hB : IsOpen B) (hC : IsOpen C)
    (E : B ≃ₜ C) (hMP : MeasurePreserving E (μ.comap Subtype.val) (ν.comap Subtype.val))
    (u v : X → ℂ) (hu : MemLp u 2 μ) (hv : MemLp v 2 μ)
    (h₀ : ∀ x ∉ B, u x - v x = 0)
    (hU : MemLp (transport E (fun x : B => u x.val)) 2 ν)
    (hV : MemLp (transport E (fun x : B => v x.val)) 2 ν) :
    ‖hU.toLp (transport E (fun x : B => u x.val)) -
      hV.toLp (transport E (fun x : B => v x.val))‖ = ‖hu.toLp u - hv.toLp v‖ := by
  let f := transport E (fun x : B => u x.val)
  let g := transport E (fun x : B => v x.val)
  have he : transport E (fun x : B => (u-v) x.val) = f-g := by
    funext y
    by_cases hy : y ∈ C
    · let z : C := ⟨y,hy⟩
      change transport E _ z.val = f z.val - g z.val
      simp only [f,g,transport_on,Pi.sub_apply]
    · simp [f,g,Pi.sub_apply,transport_off E _ hy]
  have hI := integral_zero_extended_transport hB hC E μ ν hMP (u-v) h₀
    (fun x : ℂ => ‖x‖^2) (by simp)
  rw [he] at hI
  have hEq : ‖hU.toLp f - hV.toLp g‖^2 = ‖hu.toLp u - hv.toLp v‖^2 := by
    rw [← MemLp.toLp_sub hU hV,← MemLp.toLp_sub hu hv,norm_toLp_sq_eq_integral,
      norm_toLp_sq_eq_integral]
    exact hI
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hEq

end WP.V5.Spectral.SchulzeExact
