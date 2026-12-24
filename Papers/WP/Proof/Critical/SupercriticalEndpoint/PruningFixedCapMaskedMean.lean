import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningFixedCapAttachmentMean
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningFixedCapTrimmedAttachment

/-! The uniform fixed-cuff bound also controls the same physical cap's
masked root weights whenever the mask retains at least half its area. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped UpperHalfPlane ENNReal

namespace WP.V5.Stage1.PruningAttachment

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource
open WP.V5.Spectral WP.V5.Spectral.PlanarCutoffs
open WP.Geometry.HyperbolicModel.CompleteFiniteType

universe u v w
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B₀ : SourceBundle A hc} {W : ClassicalWPSource B₀}
  {M : HuangBorderedModuliFamily.{u,v,w} G}

/-- The same fixed-length expectation bound applies to the actual masked
weights on that cap. It uses exactly the same ambient area measure on
both mass terms and a pointwise half-area lower bound on the mask. -/
theorem actual_fixed_positive_cap_masked_attachment_mean_le
    (N : ClassicalBorderedWPSource W M)
    (U : ∀ (a l : ℕ) (hs : Stable 0 (a+l+1)),
      ClassicalFixedPositivePlanarOrbitIntegration (a:=a) (l:=l) (N.slices.typeSource 0 (a+l+1) hs))
    (hCap : ClosedPlanarBoundaryCapping) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (k : ℕ) (_hk : 2 ≤ k) (hs : Stable 0 (k+1))
      (l₀ : SL2Lift (Deck (W.typeData 0 (k+1) hs).reference.val))
      [DiscreteTopology l₀.group] [IsCancelSMul l₀.group ℍ]
      (hf : WP.Geometry.HyperbolicModel.OrbitSurface.area l₀.group univ ≠ ⊤)
      (_hg : geometricGenus l₀.group hf = 0)
      (L : ℝ) (hL : 0 < L) (d : ℝ) (_hLd : L ≤ d) (_hd : d ≤ 1)
      (b : ℝ) (_hdb : d < b),
      let x : Fin 1 → ℝ := fun _ => L
      let μ := G.wpMeasure 0 (k+1) (carrierBoundaryLengths k x)
      let Y (X : G.Moduli 0 (k+1) (carrierBoundaryLengths k x)) :=
        M.realize 0 k 1 hs x (fun _ => hL) X
      ∀ (K : ∀ X, Set (Y X).model.surface.Point),
        (∀ X, Real.pi * ((k : ℝ) - 1) ≤ ((Y X).model.surface.area (K X)).toReal) →
        (∫⁻ X, nativeFixedCapMaskedAttachmentWeight M k hs L hL d b X (K X) ∂(μ univ)⁻¹ • μ) ≤
          ENNReal.ofReal (C*d) := by
  obtain ⟨C,hC,hBound⟩ := actual_fixed_positive_cap_attachment_majorant_mean_le N U hCap
  refine ⟨C,hC,?_⟩
  intro k hk hs l₀ hDisc hFree hf hg L hL d hLd hd b hdb
  dsimp only
  intro K hK
  exact (lintegral_mono (fun X =>
    native_fixed_cap_masked_attachment_le_majorant M k hs L hL d b X hk hdb (K X) (hK X))).trans
      (hBound k hk hs l₀ hf hg L hL d hLd hd).2

end WP.V5.Stage1.PruningAttachment
