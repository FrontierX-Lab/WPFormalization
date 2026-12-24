import Papers.WP.Proof.Topology.Clutching.CircleDiskGauge

noncomputable section
namespace WP.CircleLift
open Set Topology
open scoped unitInterval

lemma normalizedLoop_id : normalizedLoop (ContinuousMap.id Circle) = turnLoop 1 := by
  apply Path.ext
  funext t
  change turnLoop 1 t / 1 = turnLoop 1 t
  exact div_one _

lemma winding_normalizedLoop_id : winding (normalizedLoop (ContinuousMap.id Circle)) = 1 := by
  rw [normalizedLoop_id, winding_turnLoop]

lemma normalizedLoop_const (z : Circle) :
    normalizedLoop (ContinuousMap.const Circle z) = Path.refl 1 := by
  apply Path.ext
  funext t
  change z / z = 1
  exact div_self' _

lemma winding_normalizedLoop_const (z : Circle) :
    winding (normalizedLoop (ContinuousMap.const Circle z)) = 0 := by
  rw [normalizedLoop_const, winding_refl]

/-- Multiplication by actual disk gauges does not change the covering-lift winding.
The second disk is read in its opposite boundary coordinate by actual conjugation. -/
lemma winding_boundaryGauge_changes (g : C(Circle, Circle))
    (f h : C(ClosedDisk, Circle)) :
    winding (normalizedLoop ((g * boundaryMap (h.comp diskConj)) * (boundaryMap f)⁻¹)) =
      winding (normalizedLoop g) := by
  rw [winding_normalizedLoop_mul, winding_normalizedLoop_mul,
    winding_normalizedLoop_inv, conjugate_boundary_winding_zero, boundary_winding_zero]
  simp

/-- In particular the genuine identity transition retains winding one under all
continuous nonvanishing scalar changes of disk frames. -/
lemma winding_identity_nonzero_disk_gauge_changes
    (f h : C(ClosedDisk, ℂ)) (hf : ∀ z, f z ≠ 0) (hh : ∀ z, h z ≠ 0) :
    winding (normalizedLoop ((ContinuousMap.id Circle * boundaryMap ((phaseMap h hh).comp diskConj)) *
      (boundaryMap (phaseMap f hf))⁻¹)) = 1 := by
  rw [winding_boundaryGauge_changes, winding_normalizedLoop_id]

end WP.CircleLift
