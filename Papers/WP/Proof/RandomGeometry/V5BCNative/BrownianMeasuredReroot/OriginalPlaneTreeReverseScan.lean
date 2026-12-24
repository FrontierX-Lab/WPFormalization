import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeWallAssembly
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeShieldAscent
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeLowParameters
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeWindowSpine

/-! Explore the contour in depth-first order. On reaching the next requested
label for the first time, skip that vertex's descendants and request the
next lower label. The unprocessed label is the state of the scan. -/

set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width

def scan : Forest → ℤ → ℤ → ℤ
  | .nil, _, s => s
  | .node i l r, x, s =>
      let y := offspring x i
      scan r x (if y = s then s - 1 else scan l y s)

def next (l : Forest) (y s : ℤ) := if y = s then s - 1 else scan l y s

theorem scan_node (i : Fin 3) (l r : Forest) (x s : ℤ) :
    scan (.node i l r) x s = scan r x (next l (offspring x i) s) := by
  rw [scan]; rfl

theorem scan_le (t : Forest) (x s : ℤ) : scan t x s ≤ s := by
  induction t generalizing x s with
  | nil => exact le_rfl
  | node i l r ih₁ ih₂ =>
    rw [scan_node]
    refine (ih₂ _ _).trans ?_
    unfold next
    split
    · omega
    · exact ih₁ _ _

theorem next_le (l : Forest) (y s : ℤ) : next l y s ≤ s := by
  unfold next
  split
  · omega
  · exact scan_le _ _ _

theorem scan_graft (l : Forest) (i : Fin 3) (t r : Forest) (x s : ℤ) :
    scan (graft l i t r) x s = scan r x (next t (offspring x i) (scan l x s)) := by
  induction l generalizing s with
  | nil => rw [graft, scan_node, scan]
  | node j u v _ ih => rw [graft, scan_node, ih, scan_node j]

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
