import Papers.WP.Proof.Spectral.Funnel.Energy.ModelModeProjection
import Papers.WP.Proof.Spectral.Funnel.Energy.FunnelExteriorCover
import Papers.WP.Proof.Spectral.Funnel.Energy.FunnelDerivativeDecay

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
universe u v w

namespace WP.V5.Spectral.FunnelModes

open Set MeasureTheory
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.External WP.External.HyperbolicPacking
open WP.V5.Spectral.FunnelPingPongProof WP.V5.Spectral.FunnelEnergyProof
open WP.V5.Spectral.FunnelSmallSpectrumProof WP.V5.Spectral.NativeCoreFrontierProof
open WP.V5.Stage1.FermiCollar WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge Axial Axial.Classification ConvexDomain
open scoped UpperHalfPlane MatrixGroups

variable {Ppsi : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ppsi}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B0 : SourceBundle A hc} {W0 : ClassicalWPSource B0}

/-- The ground state of the literal two-cusp model on its physical cuff has
finite transformed energy, mode-wise exponential decay, and the normalized
mass and summed derivative tail bounds of Appendix K.3. The primitive orientation is chosen outward.
The closed radial tail uses the physical quotient area. -/
theorem actual_model_ground_funnel_geometry (D : ClassicalBorderedSlices W0)
    (M : HuangBorderedModuliFamily.{u,v,w} G) (N : NativeBorderedFamilySource D M)
    (F : ActualFunnelFamily) (hs : WP.Stable 0 3) (s : Waist) :
    let Γ := actualFunnelGroup s
    let := F.discrete s
    let := F.free s
    let β := actualFunnelEnergy F s
    ∃ (u : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsEigenSection Γ β u)
      (c : Classes.Primitive Γ) (γ : Γ)
      (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|),
      ‖hu.1.2.toLp u‖ = 1 ∧
      hu.1.2.toLp u ∈ PartialSpectral.eigenspace (ActualOperator.laplacian Γ (F.graph s)) β ∧
      (∀ p, (u p).im = 0 ∧ 0 < (u p).re) ∧
      translationLength (γ : SL(2, ℝ)) = s.val ∧
      OrbitSurface.projection Γ '' range (conjugateAxis (conjugator γ hγ)) = Classes.trace Γ c ∧
      Classes.trace Γ c = frontier (imageDomain Γ
        (CoreCover.coreDomain (sourceParabolicAtWaist s.val s.property).val.group)) ∧
      InjOn (OrbitSurface.projection Γ)
        ((axialFermiChart (γ : SL(2, ℝ)) hγ).symm '' (Ioi (0 : ℝ) ×ˢ Ico (0 : ℝ) 1)) ∧
      ((imageDomain Γ (CoreCover.coreDomain (sourceParabolicAtWaist s.val s.property).val.group))ᶜ ⊆
        OrbitSurface.projection Γ ''
          ((axialFermiChart (γ : SL(2, ℝ)) hγ).symm '' (Ioi (0 : ℝ) ×ˢ Ico (0 : ℝ) 1))) ∧
      ∃ o : ℍ, o ∈ interior (CoreCover.coreDomain (sourceParabolicAtWaist s.val s.property).val.group) ∧
        ((conjugator γ hγ)⁻¹ • o).re < 0 := by
  dsimp only
  let Γ := actualFunnelGroup s
  let := F.discrete s
  let := F.free s
  let Λ := sourceParabolicAtWaist s.val s.property
  let C := CoreCover.coreDomain Λ.val.group
  let l := literalWaistLift s
  let : IsCancelSMul Λ.val.group ℍ :=
    parabolicSurfaceGroup_free _ (source_waist_parameter_gt_two s.val s.property)
  let hInv := WP.V5.Spectral.NativeCorePI1Proof.lift_core_invariant Λ l
  have hGeom := WP.V5.Stage1.StrongFGCore.Classical.finitelyGenerated_core_geometry Λ.val.group l
    (sourceParabolicAtWaist_fg s.val s.property) (sourceParabolicAtWaist_noncyclic s.val s.property)
  obtain ⟨o, ho⟩ := hGeom.1
  obtain ⟨u, hu, c, hnorm, hEig, hPos, hLen, hTrace, hδ, _⟩ :=
    actual_model_ground_mode_K13 D M N F hs s
  let b := Classes.representative Γ c
  let δ := (deckEquiv Γ).symm b.deck
  have hDeck : b.deck = deckEquiv Γ δ := ((deckEquiv Γ).apply_symm_apply b.deck).symm
  have hDeltaLen : translationLength (δ : SL(2, ℝ)) = s.val :=
    (representedAxis_period_eq Γ b δ hDeck).symm.trans hLen
  have hProj : OrbitSurface.projection Γ '' range (conjugateAxis (conjugator δ hδ)) =
      Classes.trace Γ c :=
    (representedAxis_projected_trace_eq Γ b δ hδ hDeck).symm
  have hAxis : range (conjugateAxis (conjugator δ hδ)) ⊆ frontier C := by
    rw [← preimage_frontier Γ C hInv]
    intro z hz
    exact (hProj.trans hTrace) ▸ mem_image_of_mem _ hz
  obtain ⟨γ, hγ, hDirection, hSame, hSide⟩ := exists_outward_cuff_orientation Γ C o ho δ hδ hAxis
  have hGammaLen : translationLength (γ : SL(2, ℝ)) = s.val := by
    rcases hDirection with he | he
    · rwa [he]
    · rw [he, Subgroup.coe_inv, translationLength_inv]
      exact hDeltaLen
  have hPrimδ : ∀ a : Γ, ∀ m : ℕ, 2 ≤ m → a ^ m ≠ δ := by
    intro a m hm ha
    apply b.primitive (deckEquiv Γ a) m hm
    rw [← map_pow, ha, ← hDeck]
  have hPrimγ : ∀ a : Γ, ∀ m : ℕ, 2 ≤ m → a ^ m ≠ γ := by
    rcases hDirection with he | he
    · exact he.symm ▸ hPrimδ
    · exact he.symm ▸ WP.Geometry.HyperbolicCusps.primitive_inverse δ hPrimδ
  have hInj := exterior_fermi_periodCell_injective Γ C (CoreCover.coreDomain_closed _)
    (CoreCover.coreDomain_convex _) hGeom.2.1 hInv o ho γ hγ hPrimγ (hSame.symm ▸ hAxis) hSide
  have hBoundary : OrbitSurface.projection Γ '' range (conjugateAxis (conjugator γ hγ)) =
      OrbitSurface.projection Γ '' frontier C := by
    rw [hSame, hProj, hTrace, ← preimage_frontier Γ C hInv]
    exact (Set.image_preimage_eq _ (OrbitSurface.projection_surjective Γ)).symm
  have hCover := exterior_fermi_periodCell_covers_core_complement Γ C
    (CoreCover.coreDomain_closed _) (CoreCover.coreDomain_convex _) hGeom.2.1 hInv o ho γ hγ
      (hSame.symm ▸ hAxis) hSide hBoundary
  refine ⟨u,hu,c,γ,hγ,hnorm,hEig,hPos,hGammaLen,?_,hTrace,hInj,hCover,o,ho,hSide⟩
  rwa [hSame]

/-- Energy and mass decay in the actual complete outward cell of the same
native normalized two-cusp ground state. -/
theorem actual_model_ground_funnel_tail_with_complete_cell (D : ClassicalBorderedSlices W0)
    (M : HuangBorderedModuliFamily.{u,v,w} G) (N : NativeBorderedFamilySource D M)
    (F : ActualFunnelFamily) (hs : WP.Stable 0 3) (s : Waist) :
    let Γ := actualFunnelGroup s
    let := F.discrete s
    let := F.free s
    let β := actualFunnelEnergy F s
    let k := Real.sqrt (1 / 4 - β)
    ∃ (u : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsEigenSection Γ β u)
      (c : Classes.Primitive Γ) (γ : Γ)
      (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|),
      ‖hu.1.2.toLp u‖ = 1 ∧
      hu.1.2.toLp u ∈ PartialSpectral.eigenspace (ActualOperator.laplacian Γ (F.graph s)) β ∧
      (∀ p, (u p).im = 0 ∧ 0 < (u p).re) ∧
      translationLength (γ : SL(2, ℝ)) = s.val ∧
      OrbitSurface.projection Γ '' range (conjugateAxis (conjugator γ hγ)) = Classes.trace Γ c ∧
      Classes.trace Γ c = frontier (imageDomain Γ
        (CoreCover.coreDomain (sourceParabolicAtWaist s.val s.property).val.group)) ∧
      InjOn (OrbitSurface.projection Γ)
        ((axialFermiChart (γ : SL(2, ℝ)) hγ).symm '' (Ioi (0 : ℝ) ×ˢ Ico (0 : ℝ) 1)) ∧
      ((imageDomain Γ (CoreCover.coreDomain (sourceParabolicAtWaist s.val s.property).val.group))ᶜ ⊆
        OrbitSurface.projection Γ ''
          ((axialFermiChart (γ : SL(2, ℝ)) hγ).symm '' (Ioi (0 : ℝ) ×ˢ Ico (0 : ℝ) 1))) ∧
      (∀ m : ℤ,
        let v := complexConjugatedFermiPullback Γ u (conjugator γ hγ) s.val
        let b := fun r => Real.sqrt (s.val * Real.cosh r) • actualRadialCoefficient v m r
        IntegrableOn (fun r => ‖b r‖ ^ 2) (Ioi 0) ∧
        IntegrableOn (fun r => ‖deriv b r‖ ^ 2) (Ioi 0) ∧
        ∀ r ≥ 0, ∀ t ≥ 0, ‖b (r + t)‖ ≤ Real.exp (-k * t) * ‖b r‖) ∧
      (∀ R ≥ 0,
        let e := (axialFermiChart (γ : SL(2, ℝ)) hγ).symm
        (∫ z in (OrbitSurface.projection Γ '' (e '' (Ici R ×ˢ Ico (0 : ℝ) 1))),
            ‖u z‖ ^ 2 ∂OrbitSurface.area Γ) ≤ Real.exp (-2 * k * R)) ∧
      ∀ R l : ℝ, 0 < l → l ≤ R →
        let v := complexConjugatedFermiPullback Γ u (conjugator γ hγ) s.val
        let b (m : ℤ) := fun r => Real.sqrt (s.val * Real.cosh r) • actualRadialCoefficient v m r
        Summable (fun m : ℤ => ∫ r in Ici R, ‖deriv (b m) r‖ ^ 2) ∧
        (∑' m : ℤ, ∫ r in Ici R, ‖deriv (b m) r‖ ^ 2) ≤
          l⁻¹ ^ 2 * Real.exp (-2 * k * (R - l)) := by
  dsimp only
  let Γ := actualFunnelGroup s
  let := F.discrete s
  let := F.free s
  let β := actualFunnelEnergy F s
  let k := Real.sqrt (1 / 4 - β)
  obtain ⟨u,hu,c,γ,hγ,hnorm,hEig,hPos,hGammaLen,hProj,hTrace,hInj,hCover,_⟩ :=
    actual_model_ground_funnel_geometry D M N F hs s
  have hk : 0 < k := Real.sqrt_pos.2 (sub_pos.mpr (actual_funnel_energy_bounds F s).2)
  have hkβ : 1 / 4 - k ^ 2 = β := by
    dsimp only [k]
    rw [Real.sq_sqrt (sub_nonneg.mpr (actual_funnel_energy_bounds F s).2.le)]
    ring
  have hu' : ActualPDE.IsEigenSection Γ (1 / 4 - k ^ 2) u := hkβ.symm ▸ hu
  have hMass : (∫ z, ‖u z‖ ^ 2 ∂OrbitSurface.area Γ) = 1 := by
    have hw : lpNorm u 2 (OrbitSurface.area Γ) = 1 := by
      simpa only [Lp.norm_toLp, toReal_eLpNorm] using hnorm
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
      hu.1.2.aestronglyMeasurable] at hw
    norm_num only [ENNReal.toReal_ofNat, Real.rpow_two] at hw
    rw [← Real.sqrt_eq_rpow] at hw
    have hSq := Real.sq_sqrt (integral_nonneg (μ := OrbitSurface.area Γ)
      fun z => sq_nonneg ‖u z‖)
    rw [hw, one_pow] at hSq
    exact hSq.symm
  refine ⟨u, hu, c, γ, hγ, hnorm, hEig, hPos, hGammaLen, hProj, hTrace, hInj, hCover, ?_, ?_, ?_⟩
  · intro m
    have h := actual_eigenfunction_mode_halfLine_of_injective_cell Γ u k hk hu' γ hγ m 0 hInj
    simpa only [hGammaLen] using h
  · intro R hR
    have h := actual_funnel_halfLine_mass_decay_of_injective_cell Γ u k hk hu' γ hγ 0 R hR hInj
    dsimp only at h
    rw [zero_add] at h
    rw [hMass, mul_one] at h
    rw [Measure.restrict_congr_set (actual_fermi_closed_tail_ae_eq Γ γ hγ R)]
    exact h
  · intro R l hl hR
    have h := actual_funnel_halfLine_derivative_decay_of_injective_cell Γ u k hk hu' γ hγ R l hl hR hInj
    simpa only [hGammaLen, hMass, mul_one] using h

theorem actual_model_ground_funnel_tail_with_injective_cell (D : ClassicalBorderedSlices W0)
    (M : HuangBorderedModuliFamily.{u,v,w} G) (N : NativeBorderedFamilySource D M)
    (F : ActualFunnelFamily) (hs : WP.Stable 0 3) (s : Waist) :
    let Γ := actualFunnelGroup s
    let := F.discrete s
    let := F.free s
    let β := actualFunnelEnergy F s
    let k := Real.sqrt (1 / 4 - β)
    ∃ (u : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsEigenSection Γ β u)
      (c : Classes.Primitive Γ) (γ : Γ)
      (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|),
      ‖hu.1.2.toLp u‖ = 1 ∧
      hu.1.2.toLp u ∈ PartialSpectral.eigenspace (ActualOperator.laplacian Γ (F.graph s)) β ∧
      (∀ p, (u p).im = 0 ∧ 0 < (u p).re) ∧
      translationLength (γ : SL(2, ℝ)) = s.val ∧
      OrbitSurface.projection Γ '' range (conjugateAxis (conjugator γ hγ)) = Classes.trace Γ c ∧
      Classes.trace Γ c = frontier (imageDomain Γ
        (CoreCover.coreDomain (sourceParabolicAtWaist s.val s.property).val.group)) ∧
      InjOn (OrbitSurface.projection Γ)
        ((axialFermiChart (γ : SL(2, ℝ)) hγ).symm '' (Ioi (0 : ℝ) ×ˢ Ico (0 : ℝ) 1)) ∧
      (∀ m : ℤ,
        let v := complexConjugatedFermiPullback Γ u (conjugator γ hγ) s.val
        let b := fun r => Real.sqrt (s.val * Real.cosh r) • actualRadialCoefficient v m r
        IntegrableOn (fun r => ‖b r‖ ^ 2) (Ioi 0) ∧
        IntegrableOn (fun r => ‖deriv b r‖ ^ 2) (Ioi 0) ∧
        ∀ r ≥ 0, ∀ t ≥ 0, ‖b (r + t)‖ ≤ Real.exp (-k * t) * ‖b r‖) ∧
      (∀ R ≥ 0,
        let e := (axialFermiChart (γ : SL(2, ℝ)) hγ).symm
        (∫ z in (OrbitSurface.projection Γ '' (e '' (Ici R ×ˢ Ico (0 : ℝ) 1))),
            ‖u z‖ ^ 2 ∂OrbitSurface.area Γ) ≤ Real.exp (-2 * k * R)) ∧
      ∀ R l : ℝ, 0 < l → l ≤ R →
        let v := complexConjugatedFermiPullback Γ u (conjugator γ hγ) s.val
        let b (m : ℤ) := fun r => Real.sqrt (s.val * Real.cosh r) • actualRadialCoefficient v m r
        Summable (fun m : ℤ => ∫ r in Ici R, ‖deriv (b m) r‖ ^ 2) ∧
        (∑' m : ℤ, ∫ r in Ici R, ‖deriv (b m) r‖ ^ 2) ≤
          l⁻¹ ^ 2 * Real.exp (-2 * k * (R - l)) := by
  dsimp only
  obtain ⟨u,hu,c,γ,hγ,hnorm,hEig,hPos,hLen,hProj,hTrace,hInj,_,hMode,hMass,hDeriv⟩ :=
    actual_model_ground_funnel_tail_with_complete_cell D M N F hs s
  exact ⟨u,hu,c,γ,hγ,hnorm,hEig,hPos,hLen,hProj,hTrace,hInj,hMode,hMass,hDeriv⟩

theorem actual_model_ground_funnel_tail (D : ClassicalBorderedSlices W0)
    (M : HuangBorderedModuliFamily.{u,v,w} G) (N : NativeBorderedFamilySource D M)
    (F : ActualFunnelFamily) (hs : WP.Stable 0 3) (s : Waist) :
    let Γ := actualFunnelGroup s
    let := F.discrete s
    let := F.free s
    let β := actualFunnelEnergy F s
    let k := Real.sqrt (1 / 4 - β)
    ∃ (u : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsEigenSection Γ β u)
      (c : Classes.Primitive Γ) (γ : Γ)
      (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|),
      ‖hu.1.2.toLp u‖ = 1 ∧
      hu.1.2.toLp u ∈ PartialSpectral.eigenspace (ActualOperator.laplacian Γ (F.graph s)) β ∧
      (∀ p, (u p).im = 0 ∧ 0 < (u p).re) ∧
      translationLength (γ : SL(2, ℝ)) = s.val ∧
      OrbitSurface.projection Γ '' range (conjugateAxis (conjugator γ hγ)) = Classes.trace Γ c ∧
      Classes.trace Γ c = frontier (imageDomain Γ
        (CoreCover.coreDomain (sourceParabolicAtWaist s.val s.property).val.group)) ∧
      (∀ m : ℤ,
        let v := complexConjugatedFermiPullback Γ u (conjugator γ hγ) s.val
        let b := fun r => Real.sqrt (s.val * Real.cosh r) • actualRadialCoefficient v m r
        IntegrableOn (fun r => ‖b r‖ ^ 2) (Ioi 0) ∧
        IntegrableOn (fun r => ‖deriv b r‖ ^ 2) (Ioi 0) ∧
        ∀ r ≥ 0, ∀ t ≥ 0, ‖b (r + t)‖ ≤ Real.exp (-k * t) * ‖b r‖) ∧
      (∀ R ≥ 0,
        let e := (axialFermiChart (γ : SL(2, ℝ)) hγ).symm
        (∫ z in (OrbitSurface.projection Γ '' (e '' (Ici R ×ˢ Ico (0 : ℝ) 1))),
            ‖u z‖ ^ 2 ∂OrbitSurface.area Γ) ≤ Real.exp (-2 * k * R)) ∧
      ∀ R l : ℝ, 0 < l → l ≤ R →
        let v := complexConjugatedFermiPullback Γ u (conjugator γ hγ) s.val
        let b (m : ℤ) := fun r => Real.sqrt (s.val * Real.cosh r) • actualRadialCoefficient v m r
        Summable (fun m : ℤ => ∫ r in Ici R, ‖deriv (b m) r‖ ^ 2) ∧
        (∑' m : ℤ, ∫ r in Ici R, ‖deriv (b m) r‖ ^ 2) ≤
          l⁻¹ ^ 2 * Real.exp (-2 * k * (R - l)) := by
  dsimp only
  obtain ⟨u,hu,c,γ,hγ,hnorm,hEig,hPos,hLen,hProj,hTrace,_,hMode,hMass,hDeriv⟩ :=
    actual_model_ground_funnel_tail_with_injective_cell D M N F hs s
  exact ⟨u,hu,c,γ,hγ,hnorm,hEig,hPos,hLen,hProj,hTrace,hMode,hMass,hDeriv⟩

end WP.V5.Spectral.FunnelModes
