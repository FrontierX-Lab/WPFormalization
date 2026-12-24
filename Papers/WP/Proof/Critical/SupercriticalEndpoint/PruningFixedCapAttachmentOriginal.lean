import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningFixedCapAttachmentMean
import Papers.WP.Proof.Local.WeilPetersson.ReferenceActualTopology

/-! The original fixed-positive cap expectation with its reference lift
and reference topology supplied by the same WP type data. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.PruningAttachment

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Stage1.CoherentLift
open WP.V5.Spectral WP.V5.Spectral.PlanarCutoffs

universe u v w
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc} {W : ClassicalWPSource B}
  {M : HuangBorderedModuliFamily.{u,v,w} G}

/-- The physical fixed-cuff (Cδ) bound applies on the original WP slice
for every prescribed (L∈(0,δ]). The reference genus and finite area
are consequences of its own original WP type. -/
theorem original_fixed_positive_cap_attachment_majorant_mean_le
    (N : ClassicalBorderedWPSource W M)
    (U : ∀ (a l : ℕ) (hs : Stable 0 (a+l+1)),
      ClassicalFixedPositivePlanarOrbitIntegration (a:=a) (l:=l) (N.slices.typeSource 0 (a+l+1) hs))
    (hCap : ClosedPlanarBoundaryCapping) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (k : ℕ), 2 ≤ k → ∀ (hs : Stable 0 (k+1))
      (L : ℝ) (hL : 0 < L) (d : ℝ), L ≤ d → d ≤ 1 →
      let μ := G.wpMeasure 0 (k+1) (carrierBoundaryLengths k (fun _ : Fin 1 => L))
      Measurable (nativeFixedCapAttachmentMajorant M k hs L hL d) ∧
        (∫⁻ X, nativeFixedCapAttachmentMajorant M k hs L hL d X ∂(μ univ)⁻¹ • μ) ≤
          ENNReal.ofReal (C*d) := by
  obtain ⟨C,hC,hBound⟩ := actual_fixed_positive_cap_attachment_majorant_mean_le N U hCap
  refine ⟨C,hC,?_⟩
  intro k hk hs L hL d hLd hd
  let S := W.typeData 0 (k+1) hs
  let R := S.reference
  let l₀ := classicalLift (Deck R.val) R.val.property.2
  let _ : DiscreteTopology l₀.group := classicalLift_discrete (Deck R.val) R.val.property.2
  let _ : IsCancelSMul l₀.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
  let hf := S.reference_lift_area_ne_top l₀
  exact hBound k hk hs l₀ hf (S.reference_lift_genus l₀ hf) L hL d hLd hd

end WP.V5.Stage1.PruningAttachment
