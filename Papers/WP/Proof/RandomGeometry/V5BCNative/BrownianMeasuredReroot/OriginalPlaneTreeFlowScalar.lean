import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeFlowFace

/-! A flow with zero divergence is orthogonal to the difference of
any function on the vertices. A difference of face potentials is
automatically such a flow. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {V : Type} {n : ℕ} (c : FiniteLabelledContour V n) (p : c.OppositeCornerPairing)

def closed (f : Dart n → ℝ) : Prop :=
  (∀ d, f (dartFlip d) = -f d) ∧
    ∀ x : Option V → ℝ, ∑ d : Dart n, x (c.dartVertex d) * f d = 0

def grad (x : Option V → ℝ) (d : Dart n) : ℝ :=
  x (c.dartVertex d) - x (c.dartVertex (dartFlip d))

def curl (y : Face c p → ℝ) (d : Dart n) : ℝ :=
  y (face c p d) - y (face c p (dartFlip d))

theorem flip_flip (d : Dart n) : dartFlip (dartFlip d) = d :=
  (dartFlip : Equiv.Perm (Dart n)).left_inv d

theorem grad_flip (x : Option V → ℝ) (d : Dart n) :
    grad c x (dartFlip d) = -grad c x d := by rw [grad, grad, flip_flip, neg_sub]

theorem curl_closed (y : Face c p → ℝ) : closed c (curl c p y) := by
  refine ⟨fun d => by rw [curl, curl, flip_flip, neg_sub], ?_⟩
  intro x
  simp only [curl, mul_sub, Finset.sum_sub_distrib, sub_eq_zero]
  have h := Equiv.sum_comp (c.vertexRotation p)
    (fun d => x (c.dartVertex d) * y (face c p d))
  simpa only [c.vertexRotation_preserves_vertex, face_rotate] using h.symm

variable {c} {f g : Dart n → ℝ}

theorem closed.sub (hf : closed c f) (hg : closed c g) : closed c (fun d => f d - g d) := by
  refine ⟨fun d => by simp only [hf.1, hg.1]; ring, ?_⟩
  intro x
  simp only [mul_sub, Finset.sum_sub_distrib, hf.2 x, hg.2 x, sub_zero]

theorem closed.grad_pair (h : closed c f) (x : Option V → ℝ) :
    (∑ d, grad c x d * f d) = 0 := by
  have he := Equiv.sum_comp (dartFlip : Equiv.Perm (Dart n))
    (fun d => x (c.dartVertex d) * f d)
  simp only [h.1, mul_neg, Finset.sum_neg_distrib, h.2 x, neg_eq_zero] at he
  simp only [grad, sub_mul, Finset.sum_sub_distrib, h.2 x, he, sub_zero]

theorem closed.grad_zero {x : Option V → ℝ} (h : closed c (grad c x)) :
    ∀ d, grad c x d = 0 := by
  have he := h.grad_pair x
  simp only [← sq] at he
  have h₀ := (Finset.sum_eq_zero_iff_of_nonneg (fun d _ => sq_nonneg (grad c x d))).mp he
  exact fun d => sq_eq_zero_iff.mp (h₀ d (Finset.mem_univ _))

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
