import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeFlowScalar

/-! The only zero-difference functions on the connected primal and dual
graphs are constant. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {V : Type} {n m : ℕ} {c : FiniteLabelledContour V n} {p : c.OppositeCornerPairing}

private theorem equal_on_walk {x : Option V → ℝ} (h : ∀ d, grad c x d = 0)
    {a b : Option V} (w : c.contour.successorGraph.Walk a b) : x a = x b := by
  induction w with
  | nil => rfl
  | cons he _ ih =>
    obtain ⟨d, hd, hd'⟩ := (c.adjacent_iff_exists_dart _ _).mp he
    have ht := sub_eq_zero.mp (h d)
    rw [hd, hd'] at ht
    exact ht.trans ih

theorem grad_constant {x : Option V → ℝ} (h : ∀ d, grad c x d = 0) (a b : Option V) :
    x a = x b := by
  obtain ⟨w⟩ := c.repointed_successorGraph_connected a b
  exact equal_on_walk h w

theorem dart_constant (hn : n = 2 * m) (hv : Nat.card V = m + 1)
    (f : Dart n → ℝ) (hf : ∀ d, f (dartFlip d) = f d)
    (hr : ∀ d, f (c.vertexRotation p d) = f d) (d e : Dart n) : f d = f e := by
  have hsame (d e : Dart n) (h : c.dartVertex d = c.dartVertex e) : f d = f e := by
    obtain ⟨k, rfl⟩ := (c.vertexRotation_orbit_iff_dartVertex p m hn hv d e).mpr h
    clear h
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', hr, ih]
  have hw {a b : Option V} (w : c.contour.successorGraph.Walk a b) :
      ∀ d e, c.dartVertex d = a → c.dartVertex e = b → f d = f e := by
    induction w with
    | nil => exact fun d e hd he => hsame d e (hd.trans he.symm)
    | cons ha _ ih =>
      intro u v hu hv
      obtain ⟨z, hz, hz'⟩ := (c.adjacent_iff_exists_dart _ _).mp ha
      exact (hsame u z (hu.trans hz.symm)).trans ((hf z).symm.trans (ih _ v hz' hv))
  obtain ⟨w⟩ := c.repointed_successorGraph_connected (c.dartVertex d) (c.dartVertex e)
  exact hw w _ _ rfl rfl

theorem curl_constant (hn : n = 2 * m) (hv : Nat.card V = m + 1)
    {y : Face c p → ℝ} (h : ∀ d, curl c p y d = 0) (a b : Face c p) :
    y a = y b := by
  obtain ⟨d, rfl⟩ := Quotient.exists_rep a
  obtain ⟨e, rfl⟩ := Quotient.exists_rep b
  have he (i : Dart n) : y (face c p (dartFlip i)) = y (face c p i) :=
    (sub_eq_zero.mp (h i)).symm
  exact dart_constant (c := c) (p := p) hn hv (fun i => y (face c p i)) he
    (fun i => (congrArg y (face_rotate c p i)).trans (he i)) d e

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
