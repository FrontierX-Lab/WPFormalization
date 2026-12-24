import Papers.WP.Proof.RandomGeometry.V5BCNative.FirstCut.HalfAngles
import Papers.WP.Proof.RandomGeometry.V5BCNative.SpineCut.AngularStopping

/-! Literal Code CutPair dictionary for the SAME actual θ0=0 spine.
Edge i is detected from steps i AND i+1, so reads prefix depth i+2. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.FirstCut
open Common WP.V5.Brownian.BC.Geometry VertexRoot

abbrev zeroSpineType : SpineType := ⟨0,⟨le_rfl,Real.pi_pos⟩⟩

theorem spineAngles_positive (w : Spine 0) (i : ℕ) :
    0 < (spineAngles (w.val i)).1 ∧ 0 < (spineAngles (w.val i)).2 ∧
      (spineAngles (w.val i)).1 + (spineAngles (w.val i)).2 < Real.pi := by
  have h := w.property i
  cases hb : (w.val i).1
  · simpa [spineAngles,hb] using ⟨h.1,h.2.1,h.2.2.2.1⟩
  · have hs : continuationType (w.val i)+finiteType (w.val i)<Real.pi := by linarith [h.2.2.2.1]
    simpa [spineAngles,hb] using ⟨h.2.1,h.1,hs⟩

theorem spine_outgoing_nonobtuse (w : Spine 0) (i : ℕ) :
    NonobtuseHalf (.inr w) (spineVertex w i) (continuationPort (w.val i)) ↔
      continuationType (w.val i) ≤ Real.pi/2 := by
  have hp := spineAngles_positive w i
  have hv := spineVertex_angles w i
  cases hb : (w.val i).1
  · simpa [continuationPort,spineAngles,hb] using
      nonobtuse_right_iff (.inr w) (spineVertex w i) _ hv hp.1 hp.2.1 hp.2.2
  · simpa [continuationPort,spineAngles,hb] using
      nonobtuse_left_iff (.inr w) (spineVertex w i) _ hv hp.1 hp.2.1 hp.2.2

theorem spine_incoming_nonobtuse (w : Spine 0) (i : ℕ) :
    NonobtuseHalf (.inr w) (spineVertex w i) 0 ↔
      Real.pi/2 ≤ finiteType (w.val i) + continuationType (w.val i) := by
  have hp := spineAngles_positive w i
  have h := nonobtuse_incoming_iff (.inr w) (spineVertex w i) _
    (spineVertex_angles w i) hp.1 hp.2.1 hp.2.2
  cases hb : (w.val i).1 <;> simpa [spineAngles,hb,add_comm] using h

/-- Both orientations and BOTH Euclidean halves of the original cut edge
are retained. Equality at π/2 is retained as in the existing CutPair. -/
theorem spineCutPair_iff (w : Spine 0) (i : ℕ) :
    CutPair (.inr w) (spineVertex w i) (continuationPort (w.val i))
      (spineVertex w (i+1)) 0 ↔
      WP.V5.Brownian.SpineCut.angularCut zeroSpineType w i := by
  change _ ↔ continuationType (w.val i)≤Real.pi/2 ∧
    Real.pi/2≤finiteType (w.val (i+1))+continuationType (w.val (i+1))
  constructor
  · intro h
    exact ⟨(spine_outgoing_nonobtuse w i).mp h.2.1,
      (spine_incoming_nonobtuse w (i+1)).mp h.2.2⟩
  · rintro ⟨hp,hc⟩
    exact ⟨Or.inl (adjacent_spineVertices w i),
      (spine_outgoing_nonobtuse w i).mpr hp,
      (spine_incoming_nonobtuse w (i+1)).mpr hc⟩

open _root_.Classical in
def firstLiteralSpineCut (w : Spine 0) : ℕ∞ :=
  ⨅ i : ℕ, if CutPair (.inr w) (spineVertex w i) (continuationPort (w.val i))
    (spineVertex w (i+1)) 0 then (i : ℕ∞) else ⊤

theorem firstLiteralSpineCut_eq (w : Spine 0) :
    firstLiteralSpineCut w = WP.V5.Brownian.SpineCut.firstAngularCut zeroSpineType w := by
  unfold firstLiteralSpineCut WP.V5.Brownian.SpineCut.firstAngularCut
  apply iInf_congr
  intro i
  rw [spineCutPair_iff]

theorem measurable_firstLiteralSpineCut : Measurable firstLiteralSpineCut := by
  intro A hA
  have he : firstLiteralSpineCut ⁻¹' A =
      (WP.V5.Brownian.SpineCut.firstAngularCut zeroSpineType) ⁻¹' A := by
    ext w
    change firstLiteralSpineCut w ∈ A ↔ WP.V5.Brownian.SpineCut.firstAngularCut zeroSpineType w ∈ A
    rw [firstLiteralSpineCut_eq]
  rw [he]
  exact WP.V5.Brownian.SpineCut.measurable_firstAngularCut zeroSpineType hA

/-- The angular stopping result now refers to actual original Code cuts.
No strong Markov assertion is made for this two-step detection rule. -/
theorem actual_source_ae_finite_literal_cut (S : ClassicalSpineSource zeroSpineType) :
    ∀ᵐ w ∂S.probability, firstLiteralSpineCut w < ⊤ := by
  simpa only [firstLiteralSpineCut_eq,zeroSpineType] using
    WP.V5.Brownian.SpineCut.actual_source_ae_finite_cut zeroSpineType S

theorem actual_literal_cut_geometric_tail : ∃ q : ℝ, 0≤q ∧ q<1 ∧
    ∀ S : ClassicalSpineSource zeroSpineType, ∀ n : ℕ,
      S.probability {w | (2*n:ℕ∞)≤firstLiteralSpineCut w} ≤ ENNReal.ofReal (q^n) := by
  obtain ⟨q,hq,hq1,h⟩ := WP.V5.Brownian.SpineCut.actual_cut_geometric_tail
  refine ⟨q,hq,hq1,?_⟩
  intro S n
  simpa only [firstLiteralSpineCut_eq,zeroSpineType] using h zeroSpineType S n

/-- Nonvacuous on the same genuine Source38; no source-existence input is added. -/
theorem actual_source_exists_with_finite_literal_cut :
    ∃ S : ClassicalSpineSource zeroSpineType,
      ∀ᵐ w ∂S.probability, firstLiteralSpineCut w < ⊤ := by
  obtain ⟨S⟩ := classical_spine_source_exists zeroSpineType
  exact ⟨S,actual_source_ae_finite_literal_cut S⟩

end WP.V5.Brownian.BC.FirstCut
