import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSwapStart

/-! The original descending orientation is recovered from the distinguished
point and graph distances. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
open FiniteLabelledContour

variable {V U : Type} {l n : ℕ}

theorem pointed_dist (c : CyclicLabelledContour V) (v : Option V) :
    (c.successorGraph.dist v none : ℤ) = c.pointedLabel v - c.minimum + 1 := by
  cases v with
  | none => rw [SimpleGraph.dist_self, CyclicLabelledContour.pointedLabel]; omega
  | some v => exact c.successorGraph_dist_point v

theorem dart_descends (a : FiniteLabelledContour U l) (d : Dart l) :
    a.repointedDescends none d ↔ d.2 = false := by
  obtain ⟨i, b⟩ := d
  have he := a.contour.down_pointedLabel (a.down_edgeTarget i)
  have h₁ := pointed_dist a.contour (some (a.vertex i))
  have h₂ := pointed_dist a.contour (a.edgeTarget i)
  cases b with
  | false =>
    change a.contour.successorGraph.dist (a.edgeTarget i) none + 1 =
      a.contour.successorGraph.dist (some (a.vertex i)) none ↔ false = false
    simp only [eq_self, iff_true]
    omega
  | true =>
    change a.contour.successorGraph.dist (some (a.vertex i)) none + 1 =
      a.contour.successorGraph.dist (a.edgeTarget i) none ↔ true = false
    simp only [Bool.true_eq_false, iff_false]
    omega

def firstDart (a : FiniteLabelledContour U l) : Dart l := (⟨0, a.size_pos⟩, false)

theorem firstDart_vertex (a : FiniteLabelledContour U l) :
    a.dartVertex (firstDart a) = origin a := by
  let i := (⟨0, a.size_pos⟩ : Fin l)
  change some (a.vertex i) = some (a.contour.corner i.val)
  rw [a.contour_corner_fin]

def Solo (a : FiniteLabelledContour U l) : Prop :=
  ∀ i < a.contour.size, a.contour.corner 0 = a.contour.corner i → i = 0

theorem solo_first {a : FiniteLabelledContour U l} (h : Solo a) (d : Dart l)
    (hd : a.repointedDescends none d) (he : a.dartVertex d = origin a) :
    d = firstDart a := by
  obtain ⟨i, b⟩ := d
  have hb : b = false := (dart_descends _ _).mp hd
  subst b
  have hc : a.vertex i = a.contour.corner 0 := Option.some.inj he
  have hi := h i.val i.isLt (by rwa [a.contour_corner_fin, eq_comm])
  exact Prod.ext (Fin.ext hi) rfl

theorem Alignment.firstDart_eq {a : FiniteLabelledContour U l} {A : a.OppositeCornerPairing}
    {b : FiniteLabelledContour V n} {B : b.OppositeCornerPairing}
    {e : Dart l ≃ Dart n} {φ : Option U ≃ Option V} (h : Alignment a A b B e φ)
    (hs : Solo b) (h₁ : φ (origin a) = origin b) (h₂ : φ none = none) :
    e (firstDart a) = firstDart b := by
  apply solo_first hs
  · rw [repointedDescends, ← h.2.1, ← h.2.2.1, ← h.2.2.1, ← h₂, h.2.2.2, h.2.2.2]
    exact (dart_descends _ _).mpr rfl
  · rw [← h.2.2.1, firstDart_vertex, h₁]

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
