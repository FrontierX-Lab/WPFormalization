import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalSigns

/-! Radial self-intersections outside the direct shadow terminate at fixed points. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.Geometry.HyperbolicGaps.Normal

open Filter Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups _root_.Topology
open WP.V5.Stage1.FermiCollar
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicCollar

def returns (A : SL(2, ℝ)) (s : ℝ) : Prop :=
  ∃ t v : ℝ, 0 ≤ t ∧ t < v ∧ A • fermiPoint t s = fermiPoint v s

theorem returns_neg (A : SL(2, ℝ)) (s : ℝ) : returns (-A) s ↔ returns A s := by
  simp only [returns, WP.Geometry.HyperbolicModel.Axial.neg_smul]

theorem scaled_encounter (A : SL(2, ℝ)) (s : ℝ) :
    returns A s ↔ encounter (A 0 0 - -A 1 1) (A 1 0 * Real.exp s - -A 0 1 / Real.exp s)
      (A 0 0 + -A 1 1) (A 1 0 * Real.exp s + -A 0 1 / Real.exp s) := by
  simp [returns, crossing_iff, encounter, relation, tau, bias, spanDiag, spanRaw,
    neg_div, sub_eq_add_neg]

theorem scaled_det (A : SL(2, ℝ)) (s : ℝ) :
    -A 0 1 / Real.exp s * (A 1 0 * Real.exp s) = 1 + A 0 0 * -A 1 1 := by
  have h := A.property
  rw [Matrix.det_fin_two] at h
  field_simp
  linarith

theorem left_return {A : SL(2, ℝ)} (H : aligned A) (s : ℝ) (hs : A 1 0 * Real.exp s ≤ A 0 0) :
    returns A s → 0 < tau A := by
  intro h
  obtain ⟨ha, hb, hc, hd⟩ := H
  have hb' := neg_pos.mpr hb
  have h' := left_bound ha (by positivity : 0 < -A 0 1 / Real.exp s)
    (by positivity) (neg_pos.mpr hd) (scaled_det A s) hs ((scaled_encounter A s).mp h)
  simpa only [sub_neg_eq_add, tau] using h'.1

theorem left_iff {A : SL(2, ℝ)} (H : aligned A) (s : ℝ) (hs : A 1 0 * Real.exp s ≤ A 0 0)
    {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) (he : tau A = u + u⁻¹) :
    returns A s ↔ A 0 0 - A 1 0 * Real.exp s < u := by
  obtain ⟨ha, hb, hc, hd⟩ := H
  have hb' := neg_pos.mpr hb
  rw [scaled_encounter]
  exact encounter_left ha (by positivity) (by positivity) (neg_pos.mpr hd) (scaled_det A s)
    hs hu hu' (by simpa only [sub_neg_eq_add, tau] using he)

theorem mirrored (A : SL(2, ℝ)) (s : ℝ) :
    returns A s ↔ encounter (-A 1 1 - A 0 0) (-A 0 1 / Real.exp s - A 1 0 * Real.exp s)
      (-A 1 1 + A 0 0) (-A 0 1 / Real.exp s + A 1 0 * Real.exp s) := by
  rw [scaled_encounter, ← encounter_flip, neg_sub, neg_sub, add_comm (-A 1 1),
    add_comm (-A 0 1 / Real.exp s)]

theorem reverse_det (A : SL(2, ℝ)) (s : ℝ) :
    A 1 0 * Real.exp s * (-A 0 1 / Real.exp s) = 1 + -A 1 1 * A 0 0 := by
  rw [mul_comm, scaled_det, mul_comm (-A 1 1)]

theorem right_return {A : SL(2, ℝ)} (H : aligned A) (s : ℝ)
    (hs : -A 0 1 / Real.exp s ≤ -A 1 1) : returns A s → tau A < 0 := by
  intro h
  obtain ⟨ha, hb, hc, hd⟩ := H
  have hb' := neg_pos.mpr hb
  have h' := left_bound (neg_pos.mpr hd) (by positivity)
    (by positivity : 0 < -A 0 1 / Real.exp s) ha (reverse_det A s) hs ((mirrored A s).mp h)
  unfold tau
  linarith [h'.1]

theorem right_iff {A : SL(2, ℝ)} (H : aligned A) (s : ℝ)
    (hs : -A 0 1 / Real.exp s ≤ -A 1 1)
    {v : ℝ} (hv : 0 < v) (hv' : v ≤ 1) (he : -tau A = v + v⁻¹) :
    returns A s ↔ -A 1 1 - -A 0 1 / Real.exp s < v := by
  obtain ⟨ha, hb, hc, hd⟩ := H
  have hb' := neg_pos.mpr hb
  rw [mirrored]
  exact encounter_left (neg_pos.mpr hd) (by positivity) (by positivity) ha (reverse_det A s)
    hs hv hv' (by unfold tau at he; linarith)

end WP.Geometry.HyperbolicGaps.Normal
