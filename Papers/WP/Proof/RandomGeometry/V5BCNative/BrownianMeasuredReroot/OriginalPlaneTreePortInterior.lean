import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreePortCompare

/-! Every edge with both corner indices inside the window is an ordinary child edge. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {V U : Type} {n : ℕ} {c : FiniteLabelledContour V n}
    {C : CyclicLabelledContour U} {A : ℕ} {shift : ℤ} {i j k : Fin n}
variable {u v : ℕ}

def index (c : FiniteLabelledContour V n) (A u : ℕ) := c.wrap (u - A)

theorem index_shift (c : FiniteLabelledContour V n) (hu : A ≤ u) (hu' : u < A + n) :
    A + (index c A u).val = u := by
  change A + (u - A) % n = u
  rw [Nat.mod_eq_of_lt (by omega), Nat.add_sub_of_le hu]

theorem Window.index_label (h : Window C A shift c) (hu : A ≤ u) (hu' : u < A + n) :
    C.label (C.corner u) = z c (index c A u) + shift := by
  have he := h.label (index c A u)
  rwa [index_shift c hu hu'] at he

theorem Window.index_eq (h : Window C A shift c)
    (hu : A ≤ u) (hu' : u < A + n) (hv : A ≤ v) (hv' : v < A + n)
    (he : C.corner u = C.corner v) :
    vertex c (index c A u) = vertex c (index c A v) := by
  have hh := h.2 _ (index c A u).isLt.le _ (index c A v).isLt.le
  rw [index_shift c hu hu', index_shift c hv hv', c.contour_corner_fin, c.contour_corner_fin]
    at hh
  exact congrArg some (hh.mp he)

theorem Window.index_target (h : Window C A shift c)
    (hu : A ≤ u) (hv : v < A + n) (he : C.IsSuccessorCorner u v) :
    c.target (index c A u) = some (index c A v) ∧ index c A u < index c A v := by
  let a := index c A u
  let b := index c A v
  have huv := he.1
  have ha : A + a.val = u := index_shift c hu (by omega)
  have hb : A + b.val = v := index_shift c (by omega) hv
  have hab : a < b := by omega
  have hl := he.2.1
  rw [← ha, ← hb, h.label, h.label] at hl
  have hf : c.contour.IsSuccessorTarget a.val (some b.val) := by
    refine ⟨hab, ?_, ?_⟩
    · rw [z_eq, z_eq]
      omega
    intro k hk hk'
    have hn := he.2.2 (A + k) (by omega) (by omega)
    rw [← ha, h.label, h.1 _ (by omega : k ≤ n)] at hn
    rw [z_eq]
    omega
  refine ⟨?_, hab⟩
  have ht := c.contour.successorTarget_unique (c.targetRank_spec a) hf
  change c.target a = some b
  rw [target, ht]
  exact congrArg some (Fin.ext (Nat.mod_eq_of_lt b.isLt))

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
