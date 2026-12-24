import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanRingSlices

/-! Continuous divided differences up to the diagonal, using only one derivative. -/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology ContDiff
namespace WP.Analysis.PlanarRegularity.Annulus

local notation "U" => (Icc (0 : ℝ) 1)
local notation "S" => (ℝ × ℝ)
variable {a b r x : ℝ} {f g : S → ℝ}

def radialSegment (r : ℝ) (p : S) (s : ℝ) : S := (r + s * (p.1 - r), p.2)
def chord (f : S → ℝ) (r : ℝ) (p : S) :=
  ∫ s in (0 : ℝ)..1, dr f (radialSegment r p s)

theorem radial_mem (hr : r ∈ Icc a b) {z : S} (hz : z ∈ strip a b) {s : ℝ} (hs : s ∈ U) :
    radialSegment r z s ∈ strip a b := by
  refine ⟨⟨?_, ?_⟩, hz.2⟩
  · change a ≤ r + s * (z.1 - r)
    nlinarith [mul_nonneg hs.1 (sub_nonneg.mpr hz.1.1),
      mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr hr.1)]
  change r + s * (z.1 - r) ≤ b
  nlinarith [mul_nonneg hs.1 (sub_nonneg.mpr hz.1.2),
    mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr hr.2)]

theorem chord_continuous (hf : onStrip a b f) (hr : r ∈ Icc a b) :
    ContinuousOn (chord f r) (strip a b) := by
  apply integral_continuous (F := fun p s => dr f (radialSegment r p s))
  exact hf.radial.comp (f := fun p : S × ℝ => radialSegment r p.1 p.2)
    (by unfold radialSegment; fun_prop) (fun _ h => radial_mem hr h.1 h.2)

theorem chord_spec (hf : onStrip a b f) (hr : r ∈ Icc a b) {p : S} (hp : p ∈ strip a b) :
    chord f r p * (p.1 - r) = f p - f (r, p.2) := by
  have hi : ContinuousOn (fun s => dr f (radialSegment r p s)) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact hf.radial.comp (f := radialSegment r p)
      (by unfold radialSegment; fun_prop) (fun _ hs => radial_mem hr hp hs)
  have hd (s) (hs : s ∈ uIcc 0 1) :
      HasDerivAt (f ∘ radialSegment r p) (dr f (radialSegment r p s) * (p.1 - r)) s := by
    rw [uIcc_of_le zero_le_one] at hs
    have ha : HasDerivAt (radialSegment r p) ((p.1 - r) • ((1, 0) : S)) s := by
      simpa only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, one_mul] using!
        ((((hasDerivAt_id' s).mul_const (p.1 - r)).const_add r).prodMk (hasDerivAt_const s p.2))
    have hb := ((hf _ (radial_mem hr hp hs)).differentiableAt one_ne_zero).hasFDerivAt
    rw [dr, mul_comm, ← smul_eq_mul, ← map_smul]
    exact hb.comp_hasDerivAt s ha
  rw [chord, ← intervalIntegral.integral_mul_const,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (hi.mul continuousOn_const).intervalIntegrable]
  simp [radialSegment]

theorem chord_self (f : S → ℝ) (r t : ℝ) : chord f r (r, t) = dr f (r, t) := by
  simp [chord, radialSegment]

end WP.Analysis.PlanarRegularity.Annulus
