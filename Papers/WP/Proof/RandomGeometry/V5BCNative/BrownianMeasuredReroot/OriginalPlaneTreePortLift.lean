import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreePortOrder

/-! Every ordinary oriented dart becomes a graph edge in the ambient contour. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {V U : Type} {n : ℕ} {c : FiniteLabelledContour V n}
    {C : CyclicLabelledContour U} {A : ℕ} {shift : ℤ} {i j k : Fin n}

theorem Window.succ (h : Window C A shift c) (ht : c.target i = some j) (hij : i < j) :
    C.IsSuccessorCorner (A + i.val) (A + j.val) := by
  have he := ((target_order ht).resolve_right fun hg => hij.not_ge hg.1.le).2
  refine ⟨by omega, ?_, ?_⟩
  · rw [h.label, h.label]
    have := target_level ht
    omega
  intro k hk hk'
  let u : Fin n := ⟨k - A, by omega⟩
  have hx : A + u.val = k := Nat.add_sub_of_le (by omega)
  have hl := he.2.2 u.val (by change i.val < k - A; omega)
    (by change k - A < j.val; omega)
  rw [z_eq, z_eq] at hl
  rw [← hx, h.label, h.label]
  omega

theorem Window.adj (h : Window C A shift c) (ht : c.target i = some j) (hij : i < j) :
    C.successorGraph.Adj (send C A c (vertex c i)) (send C A c (c.edgeTarget i)) := by
  have he : c.edgeTarget i = vertex c j := by simp [edgeTarget, ht, vertex]
  rw [he, h.send_vertex, h.send_vertex]
  exact Or.inl ⟨_, _, rfl, rfl, h.succ ht hij⟩

theorem Window.dart (h : Window C A shift c) {d : Dart n}
    (ht : c.target d.1 = some j) (hij : d.1 < j) :
    C.successorGraph.Adj (send C A c (c.dartVertex d))
      (send C A c (c.dartVertex (dartFlip d))) := by
  obtain ⟨i, b⟩ := d
  cases b
  · exact h.adj ht hij
  · exact (h.adj ht hij).symm

theorem Window.walk (h : Window C A shift c) {p : List (Dart n)} {x y : Option V}
    (hp : plain c p) (hr : Route c p x y) :
    ∃ w : C.successorGraph.Walk (send C A c x) (send C A c y), w.length = p.length := by
  induction p generalizing x with
  | nil => rw [Route] at hr; rw [hr]; exact ⟨.nil, rfl⟩
  | cons d p ih =>
    rw [Route] at hr
    obtain ⟨j, ht, hj⟩ := hp d List.mem_cons_self
    obtain ⟨w, hw⟩ := ih (fun e he => hp e (List.mem_cons_of_mem _ he)) hr.2
    rw [← hr.1]
    exact ⟨.cons (h.dart ht hj) w, by rw [SimpleGraph.Walk.length_cons, List.length_cons, hw]⟩

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
