import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.NativeFunnelGraphTrial
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.ResidualObservationGraph
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.ResidualTrialScales
import Papers.WP.Proof.Spectral.Funnel.Energy.K20K22NormalizedObservation
import Papers.WP.Proof.Spectral.Hecke.Group.DepthFourCuspCore

/-! The unit-observation residual trial of K.4 on the same original complete
cut and literal ambient quotient, with the actual longer cutoff radius. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
universe u v w

namespace WP.V5.Stage1.LiteralCutTransplant

open Set MeasureTheory Function
open WP.Geometry.HyperbolicModel ConvexDomain PrimitiveAxisBridge Axial Axial.Classification Axial.CyclicCoordinates
open WP.Geometry.HyperbolicModel.FiniteCut
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.BorderedWP
open WP.External WP.External.HyperbolicPacking WP.V5.Spectral WP.V5.Spectral.MarkedTopologyProof
open WP.V5.Spectral.NativeActualCoreProof WP.V5.Spectral.NativeCorePI1Proof
open WP.V5.Spectral.FunnelModes WP.V5.Spectral.FunnelEnergyProof WP.V5.Spectral.FunnelPingPongProof
open WP.V5.Spectral.HeckeIndexTwoProof
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FunnelSmoothFamily WP.V5.Stage1.CuspFourier
open WP.V5.Stage1.CuspObservation WP.V5.Stage1.CutNeighborhood WP.V5.Stage1.MovingObservation
open WP.V5.Stage1.IsometricTransplant WP.V5.Stage1.LocalTrialTransport
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open scoped UpperHalfPlane MatrixGroups ENNReal InnerProductSpace

private theorem complete_cut_observation_band_image
    (Γ Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (F : Finset (Classes.Primitive Δ)) (z : ℍ)
    (Φ : OrbitSurface Γ ≃ₜ OrbitSurface (pieceGroup Δ F z))
    (A₀ P : SL(2,ℝ))
    (hΦ : ∀ p : ℍ, Φ (OrbitSurface.projection Γ p)=OrbitSurface.projection (pieceGroup Δ F z) (A₀ • p))
    (U : Set (OrbitSurface (pieceGroup Δ F z))) (hU : IsOpen U) (hinj : InjOn (ambientMap Δ F z) U)
    (a b : ℝ) (hA : physicalCuspAnnulus Γ P a b⊆Φ ⁻¹' U) :
    transportedSet (completeModelCutHomeomorph Γ Δ F z Φ U hU hinj) (physicalCuspAnnulus Γ P a b)=
      physicalCuspAnnulus Δ (A₀*P) a b := by
  let e := completeModelCutHomeomorph Γ Δ F z Φ U hU hinj
  have hp (p : ℍ) (hpU : OrbitSurface.projection Γ (P • p)∈Φ ⁻¹' U) :
      (e ⟨OrbitSurface.projection Γ (P • p),hpU⟩).val =
        OrbitSurface.projection Δ ((A₀*P) • p) := by
    rw [completeModelCutHomeomorph_coe,hΦ,ambientMap_project,mul_smul]
  apply Subset.antisymm
  · rintro _ ⟨_,⟨q,hq,rfl⟩,rfl⟩
    change q.val∈physicalCuspAnnulus Γ P a b at hq
    obtain ⟨_,⟨p,hpB,rfl⟩,hqEq⟩ := hq
    refine ⟨_,⟨p,hpB,rfl⟩,?_⟩
    have he : q=⟨OrbitSurface.projection Γ (P • p),hqEq.symm ▸ q.property⟩ := Subtype.ext hqEq.symm
    rw [he,hp]
  · rintro _ ⟨_,⟨p,hpB,rfl⟩,rfl⟩
    have hq : OrbitSurface.projection Γ (P • p)∈physicalCuspAnnulus Γ P a b :=
      ⟨_,⟨p,hpB,rfl⟩,rfl⟩
    exact ⟨e ⟨_,hA hq⟩,⟨⟨_,hA hq⟩,hq,rfl⟩,hp p (hA hq)⟩

variable {Pψ : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} Pψ}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc} {W : ClassicalWPSource B}

/-- On the actual good K.4 cut neighborhood, the protected cusp band and
closed differential pair come from the very same positive normalized model
state. Dividing by its observation gives exactly one on the literal band. -/
theorem actual_native_K4_trial_of_complete_cut_marking
    (D : ClassicalBorderedSlices W)
    (M : HuangBorderedModuliFamily.{u,v,w} G) (N : NativeBorderedFamilySource D M)
    (FF : ActualFunnelFamily) (hs : WP.Stable 0 3)
    (hCY : PositiveHyperbolicEigenfunctionHarnack)
    (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    ∃ j c₀ K : ℝ, 0 < j ∧ 0 < c₀ ∧ 0 < K ∧
    ∀ (c : ℝ) (s : Waist), 0 < c → c < c₀ →
      let Γ := actualFunnelGroup s
      let := FF.discrete s
      let := FF.free s
      let β := actualFunnelEnergy FF s
      let k := Real.sqrt (1/4-β)
      let w := 2*Real.cosh (s.val/4)
      a ≤ k^2/c^2 → k^2/c^2 ≤ b →
      ∀ (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
        (F : Finset (Classes.Primitive Δ)) (z : ℍ) (g : ℕ),
        let R := edgeResidualRadius g c
        let U := coreNeighborhood Δ F z (R+2)
        let V := ambientMap Δ F z '' U
        let C := CoreCover.coreDomain (sourceParabolicAtWaist s.val s.property).val.group
        InjOn (ambientMap Δ F z) U →
        ∀ (Φ : OrbitSurface Γ ≃ₜ OrbitSurface (pieceGroup Δ F z)),
          Isometry Φ → MeasurePreserving Φ (OrbitSurface.area Γ) (OrbitSurface.area (pieceGroup Δ F z)) →
          Φ '' imageDomain Γ C=coreImage Δ F z →
          ∀ A₀ : SL(2,ℝ), (∀ p : ℍ, Φ (OrbitSurface.projection Γ p)=
            OrbitSurface.projection (pieceGroup Δ F z) (A₀ • p)) →
          let A' := physicalCuspAnnulus Δ (A₀*firstCuspFrame w) 4 (4*Real.exp 1)
          ∃ (p q : ActualOperator.H Δ)
            (hA : MeasurableSet A') (hfin : ActualPDE.surfaceArea Δ A'≠⊤),
            A'⊆V ∧ 0 < ActualPDE.surfaceArea Δ A' ∧
            (p,q)∈ActualOperator.closedDifferentialGraph Δ ∧
            (∀ᵐ x ∂OrbitSurface.area Δ, x∉V → p x=0) ∧
            inner ℂ (normalizedObservationL2 Δ A' hA hfin) p=1 ∧
            ‖q-β • p‖/c^2 ≤ K*c^(-j)*Real.exp (-Real.sqrt a*c*R) := by
  obtain ⟨J,hJ,hsWin⟩ := actual_model_cusp_observation_deficit_window_L2_K22 D M N FF hs hCY
  obtain ⟨c₀,K,hc₀,hK,hWin⟩ := hsWin a b ha hab
  let Ccut := 4*Real.sqrt 40*uniformFunnelCutoffConstant
  have hCutPos : 0 < Ccut := by
    unfold Ccut
    have h := uniformFunnelCutoffConstant_pos
    positivity
  refine ⟨J+2,c₀,Ccut/K,by linarith,hc₀,div_pos hCutPos hK,?_⟩
  intro c s hc' hsmall
  dsimp only
  intro hLower hUpper Δ _ _ F z g hinj Φ hIso hΦMP hCore A₀ hΦ
  let Γ := actualFunnelGroup s
  let := FF.discrete s
  let := FF.free s
  let Λ := sourceParabolicAtWaist s.val s.property
  let C := CoreCover.coreDomain Λ.val.group
  let β := actualFunnelEnergy FF s
  let k := Real.sqrt (1/4-β)
  let w := 2*Real.cosh (s.val/4)
  let P := firstCuspFrame w
  let A := physicalCuspAnnulus Γ P 4 (4*Real.exp 1)
  let A' := physicalCuspAnnulus Δ (A₀*P) 4 (4*Real.exp 1)
  let R := edgeResidualRadius g c
  let U := coreNeighborhood Δ F z (R+2)
  let V := ambientMap Δ F z '' U
  obtain ⟨u,hu,hA,hfin,hNorm,hEig,_,_,hObs⟩ := hWin c s hc' hsmall hLower hUpper
  obtain ⟨_,_,_,γ,hγ,_,_,_,hLen,hProj,hTrace,hPeriod,hCover,o,ho,hSide⟩ :=
    actual_model_ground_funnel_geometry D M N FF hs s
  have hClosed := CoreCover.coreDomain_closed Λ.val.group
  have hConv := CoreCover.coreDomain_convex Λ.val.group
  have hInv := lift_core_invariant Λ (literalWaistLift s)
  have hAxis : range (conjugateAxis (conjugator γ hγ))⊆frontier C := by
    rw [←preimage_frontier Γ C hInv]
    intro p hp
    exact (hProj.trans hTrace) ▸ mem_image_of_mem _ hp
  have hR : 1 ≤ R := by
    change 1≤3+Real.sqrt (Real.log (1/c)*Real.log g/c)
    linarith [Real.sqrt_nonneg (Real.log (1/c)*Real.log g/c)]
  have hCut := normalized_ground_funnel_cut_of_eigenspace Γ (FF.graph s) u β
    (actual_funnel_energy_bounds FF s).2 hu hEig hNorm γ hγ hPeriod
  obtain ⟨χ,hχ,hχRange,hχNear,hχFar,_,_,hw,d,hPair,hRes,_,_⟩ := hCut R 1 zero_lt_one hR
  let f (p : ActualPDE.Surface Γ) := actualFunnelRadialCutoff Γ γ hγ χ p • u p
  let L := R+3/2
  have hL : R+1 < L := by dsimp only [L]; linarith
  have hLPos : 0 ≤ L := by dsimp only [L]; linarith
  have hLR : L < R+2 := by dsimp only [L]; linarith
  have hU : IsOpen U := coreNeighborhood_open Δ F z (R+2)
  have hV : IsOpen V := cutCoverHomeomorph_target_open Δ F z U hU
  have hU' : IsOpen (Φ ⁻¹' U) := hU.preimage Φ.continuous
  have hBuffer := complete_cut_physical_buffer Γ Δ C ⟨o,interior_subset ho⟩ hInv
    γ hγ (hAxis.trans hClosed.frontier_subset) F z Φ hIso hCore L (R+2) hLPos hLR
  let e := completeModelCutHomeomorph Γ Δ F z Φ U hU hinj
  have hMP := completeModelCutHomeomorph_measurePreserving Γ Δ F z Φ hΦMP U hU hinj
  obtain ⟨hf,hd,S,_,hSV,hZero,_,hGraph,_,hDelta⟩ :=
    actual_funnel_radial_cutoff_graph_transplant Γ Δ (FF.graph s) C hClosed hConv hInv o ho
      γ hγ hAxis hSide hCover hPeriod (R+1) L (by linarith) hL χ hχFar hU' hV e
      (completeModelCutHomeomorph_local_mobius Γ Δ F z Φ A₀ hΦ U hU hinj) hMP hBuffer u hw d hPair
  let x : Fin 1→ℝ := fun _=>s.val
  have hx : ∀ i,0<x i := fun _=>s.property
  let T := W.typeData 0 3 hs
  let X := PantsDiracProof.pantsPoint (D.typeSource 0 3 hs) (carrierBoundaryLengths 2 x)
    (carrier_lengths_nonnegative 2 x hx)
  obtain ⟨rho,_⟩ := nativeSourcePoint_surjective D 0 2 1 hs x hx X
  have hAC : A⊆imageDomain Γ C :=
    actual_first_depth_four_annulus_subset_core T.reference T.referencePeripheral T.pants x hx rho
  have hAU : A⊆Φ ⁻¹' U := fun p hp=>hBuffer (Or.inl (hAC hp))
  have hFix : EqOn f u A := by
    intro p hp
    unfold f
    rw [actual_outer_cutoff_one_on_core Γ C hConv hInv o ho γ hγ hAxis hSide χ p (hAC hp),one_smul]
  have hSet : transportedSet e A=A' :=
    complete_cut_observation_band_image Γ Δ F z Φ A₀ P hΦ U hU hinj 4 (4*Real.exp 1) hAU
  let FΔ := transport e (fun x : Φ ⁻¹' U=>f x.val)
  let QΔ := transport e (fun x : Φ ⁻¹' U=>d x.val)
  let p : ActualOperator.H Δ := hf.toLp FΔ
  let q : ActualOperator.H Δ := hd.toLp QΔ
  have hOT := actual_closed_trial_observation_transport Γ Δ hU' hV e hMP A hA hAU hfin u f hu.1.2 hFix hf
  rw [hSet] at hOT
  obtain ⟨hA',hfin',hArea,hAV,hPairObs⟩ := hOT
  let h := normalizedObservationL2 Δ A' hA' hfin'
  let m := K*c^J
  have hm : 0 < m := mul_pos hK (Real.rpow_pos_of_pos hc' _)
  have hLow : m ≤ (inner ℂ h p).re := by
    rw [hPairObs]
    exact hObs.trans_eq (inner_re_symm (𝕜:=ℂ) (hu.1.2.toLp u) _)
  have hPosA : 0 < ActualPDE.surfaceArea Δ A' := by
    by_contra! hle
    have he : ActualPDE.surfaceArea Δ A'=0 := le_antisymm hle bot_le
    have hZ := actual_observation_inner_eq_integral Δ A' hA' hfin' FΔ hf
    simp only [he,ENNReal.toReal_zero,Real.sqrt_zero,Complex.ofReal_zero,inv_zero,mul_zero] at hZ
    have h' : (inner ℂ h p).re=0 := congrArg Complex.re hZ
    linarith
  let ε := Ccut*Real.exp (-k*R)
  have hErr : ‖q-β • p‖≤ε := by
    rw [hDelta β]
    simpa only [inv_one,one_pow,mul_one] using hRes
  obtain ⟨p',q',hG',hNormObs,hRes',aComplex,hp',hq'⟩ :=
    actual_unit_observation_graph_pair Δ h p q hGraph β m ε hm hLow hErr
  refine ⟨p',q',hA',hfin',hAV,hPosA,hG',?_,hNormObs,?_⟩
  · filter_upwards [Lp.coeFn_smul aComplex p,hf.coeFn_toLp] with y hy hyF hyV
    change p y=FΔ y at hyF
    have h0 : p y=0 := hyF.trans (hZero y (fun hS=>hyV (hSV hS)))
    change (aComplex • p) y=aComplex • p y at hy
    rw [hp',hy,h0,smul_zero]
  · have hK' : Real.sqrt a*c≤k := by
      apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
      rw [mul_pow,Real.sq_sqrt ha.le]
      exact (le_div_iff₀ (sq_pos_of_pos hc')).mp hLower
    have hExp : Real.exp (-k*R)≤Real.exp (-Real.sqrt a*c*R) :=
      Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right hK' (show 0≤R by linarith)])
    calc
      _ ≤ (ε/m)/c^2 := div_le_div_of_nonneg_right hRes' (sq_nonneg c)
      _ ≤ (Ccut*Real.exp (-Real.sqrt a*c*R)/m)/c^2 := by
        exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hExp hCutPos.le) hm.le) (sq_nonneg c)
      _ = _ := by
        dsimp only [m]
        rw [Real.rpow_neg hc'.le,Real.rpow_add hc',Real.rpow_two]
        have hP := (Real.rpow_pos_of_pos hc' J).ne'
        field_simp [hc'.ne',hK.ne',hP] <;> rfl

end WP.V5.Stage1.LiteralCutTransplant
