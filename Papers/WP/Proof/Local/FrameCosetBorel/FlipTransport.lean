import Papers.WP.Proof.Local.FrameCosetBorel.IntegralBorel
import Papers.WP.Proof.Local.FrameAreaTransport.Upright
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! The original IRS frame transport is the flip of the same measured
left-coset space. It uses the product of the actual IRS with the original
normalized Haar measure and the exact Dirichlet frame domain. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory Topology TopologicalSpace
open scoped ENNReal UpperHalfPlane MatrixGroups

namespace WP.V5.Local.FrameCoset
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral

private def frameFlip (p : SurfaceGroup × PSL2) : SurfaceGroup × PSL2 :=
  (reframedSurface p.1 p.2, p.2⁻¹)

private theorem measurable_frameFlip : Measurable frameFlip :=
  SurfaceRooting.measurable_reframedSurface.prodMk measurable_snd.inv

private theorem frameFlip_involutive : Function.Involutive frameFlip := by
  intro p
  refine Prod.ext ?_ (inv_inv _)
  change reframedSurface (reframedSurface p.1 p.2) p.2⁻¹ = p.1
  rw [← FrameArea.reframedSurface_mul, mul_inv_cancel]
  apply Subtype.ext
  apply congrArg SubgroupState.mk
  ext b
  change (1 : PSL2) * b * (1 : PSL2)⁻¹ ∈ p.1.val.group ↔ b ∈ p.1.val.group
  simp

private theorem modelFrameHaar_invInvariant : Measure.IsInvInvariant modelFrameHaar := by
  let μ := modelFrameHaar
  let : Measure.IsHaarMeasure μ := FrameHaar.fixedFrameHaarGeometry.haar
  let : Measure.IsMulRightInvariant μ := FrameRight.psl_haar_isMulRightInvariant μ
  constructor
  change μ.inv = μ
  let c : ℝ≥0∞ := Measure.haarScalarFactor μ.inv μ
  have hc : μ.inv = c • μ := Measure.isMulLeftInvariant_eq_smul_of_regular μ.inv μ
  have h : Measure.map Inv.inv (Measure.map Inv.inv μ) = c ^ 2 • μ := by
    rw [← Measure.inv_def μ, hc, Measure.map_smul _ measurable_inv.aemeasurable, ← Measure.inv_def μ, hc,
      smul_smul, pow_two]
  have he : μ = c ^ 2 • μ := by
    rw [Measure.map_map measurable_inv measurable_inv] at h
    simpa only [inv_involutive, Function.Involutive.comp_self, Measure.map_id] using h
  let K : PositiveCompacts PSL2 := Classical.arbitrary _
  have hMass : c ^ 2 * μ K = 1 ^ 2 * μ K := by
    conv_rhs => rw [he]
    simp
  have hPow : c ^ 2 = 1 ^ 2 :=
    (ENNReal.mul_left_inj (Measure.measure_pos_of_nonempty_interior _ K.interior_nonempty).ne'
      K.isCompact.measure_lt_top.ne).1 hMass
  have hOne : c = 1 := (ENNReal.pow_right_strictMono two_ne_zero).injective hPow
  rw [hc,hOne,one_smul]

private theorem frameFlip_measurePreserving (η : Measure SurfaceGroup) [IsProbabilityMeasure η]
    (hInv : ∀ g : PSL2, η.map (fun Γ => reframedSurface Γ g) = η) :
    MeasurePreserving frameFlip (η.prod modelFrameHaar) (η.prod modelFrameHaar) := by
  let : Measure.IsHaarMeasure modelFrameHaar := FrameHaar.fixedFrameHaarGeometry.haar
  let : Measure.IsInvInvariant modelFrameHaar := modelFrameHaar_invInvariant
  let μ := modelFrameHaar
  refine ⟨measurable_frameFlip, Measure.ext_of_lintegral _ fun F hF => ?_⟩
  rw [lintegral_map hF measurable_frameFlip]
  rw [lintegral_prod_symm' (fun p => F (frameFlip p)) (hF.comp measurable_frameFlip),
    lintegral_prod_symm' F hF]
  let J (g : PSL2) := ∫⁻ Γ, F (Γ,g) ∂η
  have hJ : Measurable J := hF.lintegral_prod_left'
  change (∫⁻ g, ∫⁻ Γ, F (reframedSurface Γ g,g⁻¹) ∂η ∂μ) = ∫⁻ g, J g ∂μ
  calc
    _ = ∫⁻ g, J g⁻¹ ∂μ := by
      apply lintegral_congr
      intro g
      have hm : Measurable (fun Γ => reframedSurface Γ g) :=
        SurfaceRooting.measurable_reframedSurface.comp (measurable_id.prodMk measurable_const)
      exact (MeasurePreserving.mk hm (hInv g)).lintegral_comp (hF.comp (measurable_id.prodMk measurable_const))
    _ = _ := (Measure.measurePreserving_inv μ).lintegral_comp hJ

private def frameDomainGraph : Set (SurfaceGroup × PSL2) :=
  {p | p.2 ∈ frameFundamentalSet p.1}

private theorem flipped_frameDomain_isFundamental (Γ : SurfaceGroup) (μ : Measure PSL2) :
    IsFundamentalDomain (Deck Γ) (Prod.mk Γ ⁻¹' (frameFlip ⁻¹' frameDomainGraph)) μ := by
  have hB : MeasurableSet (Prod.mk Γ ⁻¹' (frameFlip ⁻¹' frameDomainGraph)) :=
    (measurableSet_frameFD_relation.preimage measurable_frameFlip).preimage
      (measurable_const.prodMk measurable_id)
  refine IsFundamentalDomain.mk' hB.nullMeasurableSet ?_
  intro g
  let Δ := reframedSurface Γ g
  have hDeck (a : Deck Γ) :
      a • g ∈ Prod.mk Γ ⁻¹' (frameFlip ⁻¹' frameDomainGraph) ↔
        ((a : PSL2)*g)⁻¹ ∈ frameFundamentalSet Δ := by
    change ((a : PSL2)*g)⁻¹ ∈ frameFundamentalSet (reframedSurface Γ ((a : PSL2)*g)) ↔ _
    rw [reframedSurface_deck_mul]
  obtain ⟨k,hk,huniq⟩ := existsUnique_frame_representative Δ g⁻¹
  have hk' : k*g ∈ Δ.val.group := by simpa only [inv_inv] using hk.2
  have hkΓ := (mem_reframedSurface Γ g (k*g)).mp hk'
  have hgk : g*k ∈ Γ.val.group := by
    have h : g*(k*g)*g⁻¹ = g*k := by group
    rwa [h] at hkΓ
  let a : Deck Γ := ⟨(g*k)⁻¹, Γ.val.group.inv_mem hgk⟩
  have ha : ((a : PSL2)*g)⁻¹ = k := by dsimp [a]; group
  refine ⟨a,(hDeck a).mpr (ha.symm ▸ hk.1),?_⟩
  intro b hb
  let x := ((b : PSL2)*g)⁻¹
  have hx : x*g ∈ Δ.val.group := by
    apply (mem_reframedSurface Γ g (x*g)).mpr
    have h : g*(x*g)*g⁻¹ = (b : PSL2)⁻¹ := by dsimp [x]; group
    rw [h]
    exact Γ.val.group.inv_mem b.property
  have hxe : x = k := huniq x ⟨(hDeck b).mp hb, by simpa only [inv_inv] using hx⟩
  apply Subtype.ext
  exact mul_right_cancel (inv_injective (hxe.trans ha.symm))

private theorem setLIntegral_frame_fibres (η : Measure SurfaceGroup) [IsProbabilityMeasure η]
    (B : Set (SurfaceGroup × PSL2)) (hB : MeasurableSet B)
    (F : SurfaceGroup × PSL2 → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ p in B, F p ∂η.prod modelFrameHaar) =
      ∫⁻ Γ, ∫⁻ g in Prod.mk Γ ⁻¹' B, F (Γ,g) ∂modelFrameHaar ∂η := by
  let : Measure.IsHaarMeasure modelFrameHaar := FrameHaar.fixedFrameHaarGeometry.haar
  rw [← lintegral_indicator hB, lintegral_prod _ (hF.indicator hB).aemeasurable]
  apply lintegral_congr
  intro Γ
  have hSlice : MeasurableSet (Prod.mk Γ ⁻¹' B) := hB.preimage (measurable_const.prodMk measurable_id)
  rw [← lintegral_indicator hSlice]
  apply lintegral_congr
  intro g
  rfl

/-- The original IRS frame transport on literal Dirichlet frames, with all
nonnegative Borel tests and the same Haar normalization. -/
theorem actual_irs_frame_transport_proved : ActualIRSFrameTransportTarget := by
  intro η hη hInv F hF hDeck
  let : IsProbabilityMeasure η := hη
  let : Measure.IsHaarMeasure modelFrameHaar := FrameHaar.fixedFrameHaarGeometry.haar
  let B := frameDomainGraph
  let B' := frameFlip ⁻¹' B
  have hB : MeasurableSet B := measurableSet_frameFD_relation
  have hB' : MeasurableSet B' := hB.preimage measurable_frameFlip
  have hBB : frameFlip ⁻¹' B' = B := by
    ext x
    change frameFlip (frameFlip x) ∈ B ↔ x ∈ B
    rw [frameFlip_involutive]
  calc
    _ = ∫⁻ p in B, F p ∂η.prod modelFrameHaar := (setLIntegral_frame_fibres η B hB F hF).symm
    _ = ∫⁻ p in B', F p ∂η.prod modelFrameHaar := by
      rw [setLIntegral_frame_fibres η B hB F hF, setLIntegral_frame_fibres η B' hB' F hF]
      apply lintegral_congr
      intro Γ
      let : SMulInvariantMeasure (Deck Γ) PSL2 modelFrameHaar :=
        ⟨fun a _ hs => SMulInvariantMeasure.measure_preimage_smul (a : PSL2) hs⟩
      exact (FrameFundamental.frameFundamentalSet_isFundamentalDomain Γ modelFrameHaar).setLIntegral_eq
        (flipped_frameDomain_isFundamental Γ modelFrameHaar) (fun g => F (Γ,g)) (hDeck Γ)
    _ = ∫⁻ p in B, F (frameFlip p) ∂η.prod modelFrameHaar := by
      simpa only [hBB] using ((frameFlip_measurePreserving η hInv).setLIntegral_comp_preimage hB' hF).symm
    _ = _ := setLIntegral_frame_fibres η B hB (F ∘ frameFlip) (hF.comp measurable_frameFlip)

end WP.V5.Local.FrameCoset
