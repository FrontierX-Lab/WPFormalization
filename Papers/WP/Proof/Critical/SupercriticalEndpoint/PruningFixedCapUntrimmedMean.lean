import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningFixedCapAttachmentOriginal
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningFixedCapReferenceTopology
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningFixedCapTrimmedAttachment

/-! The original untrimmed planar-cap attachment weight is Borel and
has the uniform fixed-positive WP bound. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set MeasureTheory
open scoped ENNReal Classical

namespace WP.V5.Stage1.PruningAttachment

open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource
open WP.V5.Spectral WP.V5.Spectral.PlanarCutoffs WP.V5.Stage1.FermiCollar

universe u v w
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B₀ : SourceBundle A hc} {W : ClassicalWPSource B₀}
  {M : HuangBorderedModuliFamily.{u,v,w} G}

private def nativeFixedCapUntrimmedAttachmentSlice
    (M : HuangBorderedModuliFamily.{u,v,w} G)
    (k : ℕ) (hs : Stable 0 (k+1)) (L : ℝ) (hL : 0 < L) (d b : ℝ) (l : ℕ)
    (X : G.Moduli 0 (k+1) (carrierBoundaryLengths k (fun _ : Fin 1 => L))) : ℝ≥0∞ :=
  let Y := M.realize 0 k 1 hs (fun _ => L) (fun _ => hL) X
  let root := curveParam Y.model (Y.boundary.curve (Y.boundaryIndex 0)) 0
  let μ := Y.model.surface.area
  ∑ γ ∈ Y.model.curves.short d,
    let U := (Y.model.curves.trace γ)ᶜ \ connectedComponentIn (Y.model.curves.trace γ)ᶜ root
    let t := Y.model.curves.length γ
    if SimpleTrace Y.model γ ∧ Y.model.curves.trace γ ⊆ intrinsicInterior Y.model ∧
      (μ U).toReal = 2 * Real.pi * ((l : ℝ) - 1)
    then ENNReal.ofReal (((μ U).toReal / (μ univ).toReal)^2 *
      (conductance t (physicalTrimmingRadius t b))⁻¹)
    else 0

private theorem native_fixed_positive_cap_untrimmed_slice_measurable
    (N : ClassicalBorderedWPSource W M)
    (U : ∀ (a l : ℕ) (hs : Stable 0 (a+l+1)),
      ClassicalFixedPositivePlanarOrbitIntegration (a:=a) (l:=l) (N.slices.typeSource 0 (a+l+1) hs))
    (hCap : ClosedPlanarBoundaryCapping)
    (a l k : ℕ) (ha : 1 ≤ a) (hl : 2 ≤ l) (hSum : a+l = k)
    (hs : Stable 0 (k+1)) (L : ℝ) (hL : 0 < L) (d b : ℝ) (hdb : d ≤ b) :
    Measurable (nativeFixedCapUntrimmedAttachmentSlice M k hs L hL d b l) := by
  subst k
  let coeff : ℝ := (2 * Real.pi * ((l : ℝ) - 1) / (2 * Real.pi * (((a+l : ℕ) : ℝ) - 1)))^2
  let F (t : ℝ) := ENNReal.ofReal (coeff * (2 * Real.arctan (Real.sqrt (b^2-t^2)/t) / t))
  have hF : Measurable F := by
    unfold F
    fun_prop
  have hWP := original_fixed_positive_cap_away_cutoff_wp N a l hs (U a l hs) hCap ha hl L hL d F hF
  convert hWP.1 using 1
  funext X
  let Y := M.realize 0 (a+l) 1 hs (fun _ => L) (fun _ => hL) X
  let root := curveParam Y.model (Y.boundary.curve (Y.boundaryIndex 0)) 0
  let μ := Y.model.surface.area
  unfold nativeFixedCapUntrimmedAttachmentSlice
  apply Finset.sum_congr rfl
  intro γ hγ
  let Away := (Y.model.curves.trace γ)ᶜ \ connectedComponentIn (Y.model.curves.trace γ)ᶜ root
  let t := Y.model.curves.length γ
  change (if SimpleTrace Y.model γ ∧ Y.model.curves.trace γ ⊆ intrinsicInterior Y.model ∧
    (μ Away).toReal = 2 * Real.pi * ((l : ℝ) - 1)
    then ENNReal.ofReal (((μ Away).toReal / (μ univ).toReal)^2 *
      (conductance t (physicalTrimmingRadius t b))⁻¹) else 0) =
    (if SimpleTrace Y.model γ ∧ Y.model.curves.trace γ ⊆ intrinsicInterior Y.model ∧
    (μ Away).toReal = 2 * Real.pi * ((l : ℝ) - 1)
    then F t else 0)
  split_ifs with hSelect
  · have ht : 0 < t := (Y.model.curves.representative γ).period_pos
    have htb : t ≤ b := ((Y.model.curves.mem_short d γ).mp hγ).trans hdb
    have ha := native_fixed_cap_total_area_toReal M (a+l) hs L hL X
    change (μ univ).toReal = 2 * Real.pi * (((a+l : ℕ) : ℝ) - 1) at ha
    rw [hSelect.2.2,ha,conductance,inv_div,fullResistance_at_physical_trimming t b ht htb]
  · rfl

/-- The exact whole untrimmed root-deviation weight on the original
positive-cuff WP cap is measurable and has mean at most (Cδ).
All mass terms and conductances belong to the same physical cap. -/
theorem original_fixed_positive_cap_untrimmed_attachment_mean_le
    (N : ClassicalBorderedWPSource W M)
    (U : ∀ (a l : ℕ) (hs : Stable 0 (a+l+1)),
      ClassicalFixedPositivePlanarOrbitIntegration (a:=a) (l:=l) (N.slices.typeSource 0 (a+l+1) hs))
    (hCap : ClosedPlanarBoundaryCapping) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (k : ℕ), 2 ≤ k → ∀ (hs : Stable 0 (k+1))
      (L : ℝ) (hL : 0 < L) (d : ℝ), L ≤ d → d ≤ 1 → ∀ b : ℝ, d < b →
      let μ := G.wpMeasure 0 (k+1) (carrierBoundaryLengths k (fun _ : Fin 1 => L))
      let F X := nativeFixedCapMaskedAttachmentWeight M k hs L hL d b X univ
      Measurable F ∧ (∫⁻ X, F X ∂(μ univ)⁻¹ • μ) ≤ ENNReal.ofReal (C * d) := by
  obtain ⟨C,hC,hBound⟩ := original_fixed_positive_cap_attachment_majorant_mean_le N U hCap
  refine ⟨C,hC,?_⟩
  intro k hk hs L hL d hLd hd b hdb
  dsimp only
  let I := Finset.Icc 1 (k-2)
  let F a := nativeFixedCapUntrimmedAttachmentSlice M k hs L hL d b (k-a)
  have hM (a : ℕ) (ha : a ∈ I) : Measurable (F a) := by
    obtain ⟨ha₁,ha₂⟩ := Finset.mem_Icc.mp ha
    exact native_fixed_positive_cap_untrimmed_slice_measurable N U hCap a (k-a) k
      ha₁ (by omega) (by omega) hs L hL d b hdb.le
  have hF : (fun X => nativeFixedCapMaskedAttachmentWeight M k hs L hL d b X univ) =
      (fun X => ∑ a ∈ I, F a X) := by
    funext X
    simp only [nativeFixedCapMaskedAttachmentWeight,nativeFixedCapUntrimmedAttachmentSlice,
      F,I,univ_inter]
    rfl
  refine ⟨?_,?_⟩
  · rw [hF]
    exact Finset.measurable_sum _ (fun a ha => hM a ha)
  · apply (lintegral_mono (fun X => native_fixed_cap_masked_attachment_le_majorant
      M k hs L hL d b X hk hdb univ ?_)).trans (hBound k hk hs L hL d hLd hd).2
    rw [native_fixed_cap_total_area_toReal]
    have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k from by omega)
    nlinarith [Real.pi_pos]

end WP.V5.Stage1.PruningAttachment
