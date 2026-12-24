import Papers.WP.Proof.Geometry.ActualHorocycleCutArcs

noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric unitInterval _root_.Topology

namespace WP.Geometry.HyperbolicGaussBonnet

/-- Exact real cut range from a proved high-strip membership formula.
This reusable lemma has no orbit-area or closed-disk assumption. -/
theorem framed_cut_arc_range (A : Set ℍ) (P : SL(2, ℝ))
    (Y : ℝ) (hY : 0 < Y) (l r : ℝ) (hlr : l < r) (B : ℝ) (hhigh : B < Y)
    (hstrip : ∀ x : ℍ, B < (P⁻¹ • x).im →
      (x ∈ A ↔ l ≤ (P⁻¹ • x).re ∧ (P⁻¹ • x).re ≤ r)) :
    range (framedHorocycleArc P Y hY l r) = A ∩ {x : ℍ | (P⁻¹ • x).im = Y} := by
  rw [range_framedHorocycleArc P Y hY l r hlr]
  ext x
  constructor
  · rintro ⟨hx, hxl, hxr⟩
    exact ⟨(hstrip x (hx ▸ hhigh)).mpr ⟨hxl, hxr⟩, hx⟩
  · rintro ⟨hxA, hx⟩
    exact ⟨hx, (hstrip x (hx ▸ hhigh)).mp hxA⟩

/-- The genuine open arc is in the original region's actual interior.
The proof builds an open strip neighborhood; it does not treat the truncated body as convex. -/
theorem framed_cut_arc_interior (A : Set ℍ) (P : SL(2, ℝ))
    (Y : ℝ) (hY : 0 < Y) (l r : ℝ) (hlr : l < r) (B : ℝ) (hhigh : B < Y)
    (hstrip : ∀ x : ℍ, B < (P⁻¹ • x).im →
      (x ∈ A ↔ l ≤ (P⁻¹ • x).re ∧ (P⁻¹ • x).re ≤ r))
    (t : I) (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1) :
    framedHorocycleArc P Y hY l r t ∈ interior A := by
  let U : Set ℍ := {x | B < (P⁻¹ • x).im ∧ l < (P⁻¹ • x).re ∧ (P⁻¹ • x).re < r}
  have hcR : Continuous (fun x : ℍ => (P⁻¹ • x).re) :=
    UpperHalfPlane.continuous_re.comp (continuous_const_smul P⁻¹)
  have hcI : Continuous (fun x : ℍ => (P⁻¹ • x).im) :=
    UpperHalfPlane.continuous_im.comp (continuous_const_smul P⁻¹)
  have ho : IsOpen U := (isOpen_lt continuous_const hcI).inter
    ((isOpen_lt continuous_const hcR).inter (isOpen_lt hcR continuous_const))
  have hs : U ⊆ A := by
    rintro x ⟨hx, hxl, hxr⟩
    exact (hstrip x hx).mpr ⟨hxl.le, hxr.le⟩
  apply mem_interior_iff_mem_nhds.mpr
  apply Filter.mem_of_superset (ho.mem_nhds ?_) hs
  change B < (P⁻¹ • framedHorocycleArc P Y hY l r t).im ∧ _
  simp only [framedHorocycleArc, framedHorocyclePoint_re, framedHorocyclePoint_im]
  exact ⟨hhigh, by nlinarith, by nlinarith⟩

/-- A real closed embedded interval, including its two genuinely distinct endpoints. -/
theorem framed_cut_arc_isClosedEmbedding (P : SL(2, ℝ)) (Y : ℝ) (hY : 0 < Y)
    (l r : ℝ) (hlr : l < r) : IsClosedEmbedding (framedHorocycleArc P Y hY l r) :=
  (continuous_framedHorocycleArc P Y hY l r).isClosedEmbedding
    (framedHorocycleArc_injective P Y hY l r hlr)

end WP.Geometry.HyperbolicGaussBonnet
