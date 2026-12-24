import Papers.WP.Proof.Spectral.Huang.Nonsimple.ActualEdgeBox
import Papers.WP.Proof.Spectral.Huang.Polynomial.HuangCarrierGeometry

noncomputable section
universe u v w
namespace WP.V5.Spectral.RetainedProof
open WP.External Set MeasureTheory

variable {P:WP.PsiTheory} {G:WeilPeterssonGeometry.{u,v} P} {H:HyperbolicCurveGeometry.{u,v,w} G}
  (A:HuangCarrierGeometry G H)

def edgeFibre (h a k:ℕ)(hs:WP.Stable h (a+k))(p:CarrierPattern k)(f:ℝ→ℝ)(T:ℝ)(y:p.Edge→ℝ) : ℝ :=
  huangCarrierFibre G A.bordered h a k hs (p.slotLengths y) f T

/-- The source fibre definition vanishes at every nonpositive actual edge,
including self-pairs, because each edge has a genuine boundary slot. -/
lemma edge_fibre_zero_nonpositive (h a k:ℕ)(hs:WP.Stable h (a+k))(p:CarrierPattern k)
    (f:ℝ→ℝ)(T:ℝ)(y:p.Edge→ℝ)(hy:¬∀e,0<y e) : edgeFibre A h a k hs p f T y=0 := by
  have hx : ¬∀i,0<p.slotLengths y i := by
    intro hi
    apply hy
    intro e
    obtain ⟨i,he⟩ := slotLengths_surjective_values p y e
    rw [←he]
    exact hi i
  unfold edgeFibre huangCarrierFibre
  rw [dite_eq_right hx]

/-- Measurability is the original same-context fibre measurability composed
with the literal edge-to-slot map, without an a.e. representative replacement. -/
lemma edge_fibre_measurable (h a k:ℕ)(hs:WP.Stable h (a+k))(p:CarrierPattern k)
    (f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B) : Measurable (edgeFibre A h a k hs p f T) :=
  (A.fibre_measurable h a k hs f T B hf).comp p.slotLengths_continuous.measurable

end WP.V5.Spectral.RetainedProof
