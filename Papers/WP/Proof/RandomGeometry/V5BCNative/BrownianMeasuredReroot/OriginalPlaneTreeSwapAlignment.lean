import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSwapMatch

/-! A rotation and edge correspondence already provides an isometry of
the physical vertex sets. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
open FiniteLabelledContour

variable {U V : Type} {l n m : ℕ}
  {a : FiniteLabelledContour U l} {A : a.OppositeCornerPairing}
  {b : FiniteLabelledContour V n} {B : b.OppositeCornerPairing}

theorem exists_alignment (hl : l = 2 * m) (hu : Nat.card U = m + 1)
    (hn : n = 2 * m) (hv : Nat.card V = m + 1) (e : Dart l ≃ Dart n)
    (hr : Function.Semiconj e (a.vertexRotation A) (b.vertexRotation B))
    (hf : ∀ d, e (dartFlip d) = dartFlip (e d)) :
    ∃ φ, Alignment a A b B e φ := by
  let x : Dart l := (⟨0, a.size_pos⟩, false)
  let y := e x
  let g := successorRotationIso a A hl hu x b B hn hv y e hr hf rfl
  let L := successorRootedQuadVertexEquiv a A hl hu x
  let R := successorRootedQuadVertexEquiv b B hn hv y
  let f := L.symm.trans (g.vertexGraphIso.toEquiv.trans R)
  refine ⟨f, hr, hf, ?_, ?_⟩
  · intro d
    exact successorRotationIso_vertex a A hl hu x b B hn hv y e hr hf rfl d
  · intro i j
    change b.contour.successorGraph.dist (R (g.vertexMap (L.symm i)))
      (R (g.vertexMap (L.symm j))) = _
    rw [successorRotationGraph_dist, g.vertexMap_dist, ← successorRotationGraph_dist a A hl hu x]
    exact congrArg₂ a.contour.successorGraph.dist (L.apply_symm_apply _) (L.apply_symm_apply _)

theorem exists_initial_dart (a : FiniteLabelledContour U l) {r : Option U} (hr : r ≠ none) :
    ∃ d : RepointedDescendingDart a r, a.dartVertex d.val = none := by
  obtain ⟨w, hw⟩ := a.repointed_successorGraph_connected.exists_walk_length_eq_dist none r
  cases w with
  | nil => exact (hr rfl).elim
  | @cons u v w huv p =>
    obtain ⟨d, hd, hd'⟩ := (a.adjacent_iff_exists_dart _ _).mp huv
    refine ⟨⟨d, ?_⟩, hd⟩
    rw [repointedDescends, hd, hd']
    have hp := SimpleGraph.dist_le p
    have ht := a.repointed_distance_step r _ _ huv
    rw [SimpleGraph.Walk.length_cons] at hw
    omega

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
