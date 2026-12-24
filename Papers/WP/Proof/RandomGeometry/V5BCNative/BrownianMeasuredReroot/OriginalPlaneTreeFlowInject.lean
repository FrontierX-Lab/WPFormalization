import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeFlowEnergy

/-! Prescribe the sum of a vertex difference and a face difference on
each edge and normalize the potentials at one vertex and one face. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {V : Type} {n m : ℕ} (c : FiniteLabelledContour V n) (p : c.OppositeCornerPairing)

def system : ((Option V → ℝ) × (Face c p → ℝ)) →ₗ[ℝ] ((Fin n → ℝ) × ℝ × ℝ) where
  toFun u := (fun i => grad c u.1 (i, false) + curl c p u.2 (i, false),
    u.1 none, u.2 (face c p (firstDart c)))
  map_add' := by
    intro u v
    refine Prod.ext (funext fun i => ?_) rfl
    simp [grad, curl]
    ring
  map_smul' := by
    intro a v
    refine Prod.ext (funext fun i => ?_) rfl
    simp [grad, curl]
    ring

theorem closed_zero : closed c (fun _ => 0) :=
  ⟨by simp, by simp⟩

theorem decompose {f : Dart n → ℝ} (hf : closed c f)
    (x : Option V → ℝ) (y : Face c p → ℝ)
    (he : ∀ i, grad c x (i, false) + curl c p y (i, false) = f (i, false)) :
    (∀ d, grad c x d = 0) ∧ ∀ d, curl c p y d = f d := by
  have hc := curl_closed c p y
  have ha (d : Dart n) : grad c x d + curl c p y d = f d := by
    rcases d with ⟨i, _ | _⟩
    · exact he i
    · change grad c x (dartFlip (i, false)) + curl c p y (dartFlip (i, false)) =
        f (dartFlip (i, false))
      rw [grad_flip, hc.1, hf.1]
      linarith only [he i]
  have hg : grad c x = fun d => f d - curl c p y d :=
    funext fun d => eq_sub_of_add_eq (ha d)
  have h := hf.sub hc
  rw [← hg] at h
  exact ⟨h.grad_zero, fun d => by simpa only [h.grad_zero d, zero_add] using ha d⟩

theorem system_injective (hn : n = 2 * m) (hv : Nat.card V = m + 1) :
    Function.Injective (system c p) := by
  refine (LinearMap.ker_eq_bot.mp ?_)
  rw [LinearMap.ker_eq_bot']
  rintro ⟨x, y⟩ he
  obtain ⟨ha, hb⟩ := Prod.mk.inj he
  obtain ⟨hx, hy⟩ := Prod.mk.inj hb
  obtain ⟨hu, hw⟩ := decompose c p (closed_zero c) x y (congrFun ha)
  exact Prod.ext (funext fun d => (grad_constant hu d none).trans hx)
    (funext fun d => (curl_constant hn hv hw d _).trans hy)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
