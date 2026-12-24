import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningFixedCapWPExpectation
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningFixedCapAttachmentWeight

/-! The actual genus-zero fixed-cuff majorant in Appendix Q.7. The
short-curve test uses the original area and the actual inherited cuff. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
open Set MeasureTheory
open scoped UpperHalfPlane ENNReal Classical

namespace WP.V5.Stage1.PruningAttachment

open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource
open WP.V5.Spectral WP.V5.Spectral.PlanarCutoffs
open WP.Geometry.HyperbolicModel.CompleteFiniteType

universe u v w
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B₀ : SourceBundle A hc} {W : ClassicalWPSource B₀}
  {M : HuangBorderedModuliFamily.{u,v,w} G}

private theorem native_fixed_cap_attachment_slice_wp
    (N : ClassicalBorderedWPSource W M)
    (U : ∀ (a l : ℕ) (hs : Stable 0 (a+l+1)),
      ClassicalFixedPositivePlanarOrbitIntegration (a:=a) (l:=l) (N.slices.typeSource 0 (a+l+1) hs))
    (a l k : ℕ) (ha : 1 ≤ a) (hl : 2 ≤ l) (hAdd : a+l = k)
    (hs : Stable 0 (k+1))
    (l₀ : SL2Lift (Deck (W.typeData 0 (k+1) hs).reference.val))
    [DiscreteTopology l₀.group] [IsCancelSMul l₀.group ℍ]
    (hCap : ClosedPlanarBoundaryCapping)
    (hf : WP.Geometry.HyperbolicModel.OrbitSurface.area l₀.group univ ≠ ⊤)
    (hg : geometricGenus l₀.group hf = 0)
    (L : ℝ) (hL : 0 < L) (d : ℝ) :
    let μ := G.wpMeasure 0 (k+1) (carrierBoundaryLengths k (fun _ : Fin 1 => L))
    Measurable (nativeFixedCapAreaAttachmentSlice M k hs L hL d l) ∧
      (∫⁻ X, nativeFixedCapAreaAttachmentSlice M k hs L hL d l X ∂(μ univ)⁻¹ • μ) =
        ∫⁻ t in Ioc 0 d, ENNReal.ofReal
          (nativeFixedCapAttachmentLengthWeight k l t * planarCapWPAllocationRatio G a l L t * t) := by
  subst k
  dsimp only
  have hF : Measurable (fun t => ENNReal.ofReal (nativeFixedCapAttachmentLengthWeight (a+l) l t)) := by
    unfold nativeFixedCapAttachmentLengthWeight
    fun_prop
  have hKernel := actual_fixed_positive_cap_away_cutoff_wp N a l hs (U a l hs)
    l₀ hCap hf hg ha hl L hL d _ hF
  refine ⟨hKernel.1,hKernel.2.trans ?_⟩
  apply setLIntegral_congr_fun measurableSet_Ioc
  intro t ht
  have hW : 0 ≤ nativeFixedCapAttachmentLengthWeight (a+l) l t :=
    mul_nonneg (sq_nonneg _) (div_nonneg Real.pi_pos.le ht.1.le)
  change ENNReal.ofReal (nativeFixedCapAttachmentLengthWeight (a+l) l t) *
      ENNReal.ofReal (planarCapWPAllocationRatio G a l L t * t) =
    ENNReal.ofReal (nativeFixedCapAttachmentLengthWeight (a+l) l t *
      planarCapWPAllocationRatio G a l L t * t)
  rw [←ENNReal.ofReal_mul hW,mul_assoc]

/-- For every prescribed positive inherited length up to the short
cutoff, the original physical attachment majorant has uniform mean
at most C times that cutoff. The reference input is the ordinary
fixed-length single-curve unfolding, used with the proved native cut. -/
theorem actual_fixed_positive_cap_attachment_majorant_mean_le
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
      (L : ℝ) (hL : 0 < L) (d : ℝ) (_hLd : L ≤ d) (_hd : d ≤ 1),
      let μ := G.wpMeasure 0 (k+1) (carrierBoundaryLengths k (fun _ : Fin 1 => L))
      Measurable (nativeFixedCapAttachmentMajorant M k hs L hL d) ∧
        (∫⁻ X, nativeFixedCapAttachmentMajorant M k hs L hL d X ∂(μ univ)⁻¹ • μ) ≤
          ENNReal.ofReal (C*d) := by
  obtain ⟨C,hC,hBound⟩ := planar_cap_attachment_volume_integral_le P G
  refine ⟨C,hC,?_⟩
  intro k hk hs l₀ hDisc hFree hf hg L hL d hLd hd
  dsimp only
  let I := Finset.Icc 1 (k-2)
  let μ := G.wpMeasure 0 (k+1) (carrierBoundaryLengths k (fun _ : Fin 1 => L))
  let F a := nativeFixedCapAreaAttachmentSlice M k hs L hL d (k-a)
  have hM (a : ℕ) (ha : a ∈ I) :
      Measurable (F a) ∧
        (∫⁻ X, F a X ∂(μ univ)⁻¹ • μ) =
          ∫⁻ t in Ioc 0 d, ENNReal.ofReal
            (nativeFixedCapAttachmentLengthWeight k (k-a) t *
              planarCapWPAllocationRatio G a (k-a) L t * t) := by
    obtain ⟨ha₁,ha₂⟩ := Finset.mem_Icc.mp ha
    exact native_fixed_cap_attachment_slice_wp N U a (k-a) k ha₁ (by omega) (by omega)
      hs l₀ hCap hf hg L hL d
  refine ⟨Finset.measurable_sum _ (fun a ha => (hM a ha).1),?_⟩
  change (∫⁻ X, (∑ a ∈ I, F a X) ∂(μ univ)⁻¹ • μ) ≤ _
  rw [lintegral_finsetSum _ (fun a ha => (hM a ha).1)]
  exact (Finset.sum_congr rfl (fun a ha => (hM a ha).2)).trans_le
    (hBound k hk L d ⟨hL.le,hLd⟩ hd)

end WP.V5.Stage1.PruningAttachment
