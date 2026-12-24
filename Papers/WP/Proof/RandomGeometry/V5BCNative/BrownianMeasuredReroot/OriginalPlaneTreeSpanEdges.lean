import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeTwoUniform

/-! Paths in the cut graph consist entirely of ordinary, unwrapped darts. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {V : Type} {n : ℕ} (c : FiniteLabelledContour V n)

def vertex (j : Fin n) : Option V := some (c.vertex j)

def plain (p : List (Dart n)) : Prop :=
  ∀ d ∈ p, ∃ i, c.target d.1 = some i ∧ d.1 < i

def Safe (p : List (Dart n)) : Prop :=
  ∀ d ∈ p, z c d.1 ≤ z c (start c) ∧ ∃ i, c.target d.1 = some i

def offset (i : Fin n) (x : Option V) : ℤ := |c.contour.pointedLabel x - z c i|

variable {c} {i j k : Fin n} {x y : Option V} {p : List (Dart n)}

theorem offset_vertex (c : FiniteLabelledContour V n) (i j : Fin n) :
    offset c i (vertex c j) = |z c j - z c i| := rfl

theorem offset_self (c : FiniteLabelledContour V n) (i : Fin n) :
    offset c i (vertex c i) = 0 := by rw [offset_vertex, sub_self, abs_zero]

theorem Route.offset_le (hr : Route c p x (vertex c i)) : offset c i x ≤ p.length := by
  have h := label_lipschitz c x (vertex c i)
  change _ ≤ z c i ∧ z c i ≤ _ at h
  have := hr.dist_le
  rw [offset, abs_le]
  omega

theorem step_offset (c : FiniteLabelledContour V n) (i : Fin n) (d : Dart n) :
    offset c i (c.dartVertex (dartFlip d)) ≤ 1 + offset c i (c.dartVertex d) := by
  have h := label_lipschitz c (c.dartVertex d) (c.dartVertex (dartFlip d))
  rw [dart_dist] at h
  rw [offset, offset, abs_le]
  have := le_abs_self (c.contour.pointedLabel (c.dartVertex d) - z c i)
  have := neg_le_abs (c.contour.pointedLabel (c.dartVertex d) - z c i)
  omega

theorem plain.nil (c : FiniteLabelledContour V n) : plain c [] := by simp [plain]

theorem plain.back (h : plain c p) : plain c (Flux.back p) := by
  intro d hd
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hd
  exact h u (List.mem_reverse.mp hu)

theorem plain.cons {d : Dart n} (h : plain c p) (ht : c.target d.1 = some k)
    (hk : d.1 < k) : plain c (d :: p) := by
  intro u hu
  rcases List.mem_cons.mp hu with rfl | he
  · exact ⟨k, ht, hk⟩
  exact h _ he

theorem plain.zero (h : plain c p) : score c p = 0 := by
  induction p with
  | nil => exact score_nil _
  | cons d p ih =>
    obtain ⟨k, ht, hk⟩ := h d List.mem_cons_self
    have hn : d.1 ∉ layers c (z c (start c)) := by
      intro he
      obtain ⟨⟨i, hi, he⟩, _⟩ := mem_layers.mp he
      rw [Option.some.inj (ht.symm.trans hi)] at hk
      exact hk.not_ge he.le
    rw [score_cons, ih (fun _ hu => h _ (List.mem_cons_of_mem _ hu)), add_zero]
    exact ite_eq_right hn

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
