import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.ContourMinimumRotationJacobian
import Mathlib.MeasureTheory.Constructions.Pi

/-! Repeating the original two-minimum change on a finite ordered
contour grid transports the full product of Lebesgue minimum coordinates. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory

namespace WP.V5.Brownian.MeasuredReroot

/-- Carry a running minimum along the ordered gap minima and keep the
reflected coordinates for all gaps and the final running minimum. -/
def rotateContourMinimumGrid : (n : ℕ) → (ℝ × (Fin n → ℝ)) → ℝ × (Fin n → ℝ)
  | 0, p => p
  | n + 1, p =>
    let q := rotateContourMinimumPair (p.1, p.2 0)
    let next := rotateContourMinimumGrid n (q.1, fun i => p.2 i.succ)
    (next.1, Fin.cons q.2 next.2)

private def exchangeLastProdFactors {A B C : Type*} (p : A × B × C) : A × C × B :=
  (p.1, p.2.swap)

private theorem measurePreserving_exchangeLastProdFactors {A B C : Type*} [MeasureSpace A]
    [MeasureSpace B] [MeasureSpace C] [SigmaFinite (volume : Measure A)]
    [SigmaFinite (volume : Measure B)]
    [SigmaFinite (volume : Measure C)] :
    MeasurePreserving (exchangeLastProdFactors : A × B × C → A × C × B) :=
  (MeasurePreserving.id (volume : Measure A)).prod Measure.measurePreserving_swap

/-- Every finite iteration of the original minimum transport has unit
Lebesgue Jacobian, including the final running minimum. -/
theorem measurePreserving_rotateContourMinimumGrid (n : ℕ) :
    MeasurePreserving (rotateContourMinimumGrid n) := by
  induction n with
  | zero =>
    exact MeasurePreserving.id _
  | succ n hn =>
    let C := Fin n → ℝ
    let split := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have hSplit : MeasurePreserving split :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have hSplitPair := (MeasurePreserving.id (volume : Measure ℝ)).prod hSplit
    have hAssociate : MeasurePreserving (MeasurableEquiv.prodAssoc :
        ((ℝ × ℝ) × C) ≃ᵐ ℝ × ℝ × C) := volume_preserving_prodAssoc
    have hAssociate' : MeasurePreserving (MeasurableEquiv.prodAssoc :
        ((ℝ × C) × ℝ) ≃ᵐ ℝ × C × ℝ) := volume_preserving_prodAssoc
    have hPair : MeasurePreserving (Prod.map rotateContourMinimumPair (@id C)) :=
      measurePreserving_rotateContourMinimumPair.prod (MeasurePreserving.id _)
    have hEx : MeasurePreserving (exchangeLastProdFactors : ℝ × ℝ × C → ℝ × C × ℝ) :=
      measurePreserving_exchangeLastProdFactors
    have hEx' : MeasurePreserving (exchangeLastProdFactors : ℝ × C × ℝ → ℝ × ℝ × C) :=
      measurePreserving_exchangeLastProdFactors
    have hTail := hn.prod (MeasurePreserving.id (volume : Measure ℝ))
    have hAssemble := (MeasurePreserving.id (volume : Measure ℝ)).prod (hSplit.symm split)
    have hFirst := hPair.comp ((hAssociate.symm MeasurableEquiv.prodAssoc).comp hSplitPair)
    have hNext := hTail.comp ((hAssociate'.symm MeasurableEquiv.prodAssoc).comp
      (hEx.comp (hAssociate.comp hFirst)))
    have hAll := hAssemble.comp (hEx'.comp (hAssociate'.comp hNext))
    convert hAll using 1
    funext p
    let a := rotateContourMinimumPair (p.1, p.2 0)
    let q := rotateContourMinimumGrid n (a.1, fun i => p.2 i.succ)
    change (q.1, Fin.cons a.2 q.2) = (q.1, @Fin.insertNth n (fun _ : Fin (n + 1) => ℝ) 0 a.2 q.2)
    rw [Fin.insertNth_zero']

end WP.V5.Brownian.MeasuredReroot
