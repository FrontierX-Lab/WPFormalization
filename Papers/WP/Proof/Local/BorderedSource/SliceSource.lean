import Papers.WP.Proof.Local.BorderedSource.CoreCoordinates

/-! Normal SAME-G fixed-external-length source identification. This is a
specification, not an existence theorem for arbitrary weak G. The auxiliary
FN/orbifold measure is fixed before the source map is supplied. -/
noncomputable section
set_option autoImplicit false
universe u v w
open Set MeasureTheory
open scoped ENNReal
namespace WP.V5.Local.BorderedSource
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.External
open WP.External.HyperbolicPacking

variable {Ppsi : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ppsi}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B0 : SourceBundle A hc}
  {g n : ℕ} {hs : WP.Stable g n}

/-- Full actual mixed-end source and SAME original fixed-L measure. Each
boundary label stays the literal Fin n label. The zero map is the exact old
W0 map, not merely another measure-preserving map of the same total mass. -/
structure ClassicalBorderedTypeSource (S : ClassicalWPTypeSource B0 g n hs) where
  family : ClassicalAuxiliaryFamily S
  toOriginal : ∀ (L : Fin n→ℝ), (∀ i, 0 ≤ L i) →
    BorderedWP.Moduli S.referencePeripheral L ≃ᵐ G.Moduli g n L
  measure_preserving : ∀ L hL,
    MeasurePreserving (toOriginal L hL) (family.measure L hL) (G.wpMeasure g n L)
  zero_toOriginal :
    (toOriginal (fun _=>0) (by intro _i; rfl) :
      BorderedWP.Moduli S.referencePeripheral (fun _=>0) → G.Moduli g n (fun _=>0)) =
        zeroToOriginal S family

lemma ClassicalBorderedTypeSource.measure_map {S : ClassicalWPTypeSource B0 g n hs}
    (D : ClassicalBorderedTypeSource S) (L : Fin n→ℝ) (hL : ∀ i, 0 ≤ L i) :
    (D.family.measure L hL).map (D.toOriginal L hL)=G.wpMeasure g n L :=
  (D.measure_preserving L hL).map_eq

/-- Ordinary whole-fibre integration transport; no selected carrier class,
symmetry factor, orbit count or new-paper estimate occurs here. -/
lemma ClassicalBorderedTypeSource.source_lintegral {S : ClassicalWPTypeSource B0 g n hs}
    (D : ClassicalBorderedTypeSource S) (L : Fin n→ℝ) (hL : ∀ i, 0 ≤ L i)
    (f : G.Moduli g n L→ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ X, f (D.toOriginal L hL X) ∂D.family.measure L hL)=∫⁻ X, f X ∂G.wpMeasure g n L :=
  (D.measure_preserving L hL).lintegral_comp hf

lemma ClassicalBorderedTypeSource.zero_map {S : ClassicalWPTypeSource B0 g n hs}
    (D : ClassicalBorderedTypeSource S)
    (X : BorderedWP.Moduli S.referencePeripheral (fun _=>0)) :
    D.toOriginal (fun _=>0) (by intro _i; rfl) X=S.moduli (D.family.zero.moduli X) := by
  rw [D.zero_toOriginal]
  rfl

end WP.V5.Local.BorderedSource
