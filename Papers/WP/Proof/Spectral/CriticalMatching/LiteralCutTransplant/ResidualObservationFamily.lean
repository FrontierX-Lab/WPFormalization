import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.ResidualObservationTrial
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.ResidualAnnulusOrthogonality
import Papers.WP.Proof.Spectral.CriticalMatching.Complement.ActualObservationInjection
import Papers.WP.Proof.Spectral.CriticalMatching.IsometricTransplant.DisjointObservations

/-! K.4 on a whole finite marked good family, with the actual native
closed graph, physical annuli, and the exact spectral complement gap. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
universe u v w

namespace WP.V5.Stage1.LiteralCutTransplant

open Set MeasureTheory
open WP.Geometry.HyperbolicModel ConvexDomain PrimitiveAxisBridge FiniteCut
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.External WP.External.HyperbolicPacking WP.V5.Spectral
open WP.V5.Spectral.FunnelModes WP.V5.Spectral.FunnelEnergyProof WP.V5.Spectral.FunnelPingPongProof
open WP.V5.Stage1.FunnelSmoothFamily WP.V5.Stage1.CuspFourier WP.V5.Stage1.CuspObservation
open WP.V5.Stage1.CutNeighborhood WP.V5.Stage1.CriticalMatching WP.V5.Stage1.CriticalComplement WP.V5.Stage1.IsometricTransplant
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.PartialSpectral
open scoped UpperHalfPlane MatrixGroups ENNReal InnerProductSpace

variable {Pψ : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} Pψ}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc} {W : ClassicalWPSource B}

/-- When the source isolation and count-matching events hold for the
same marked models at the K.4 radius, the entire actual positive spectral
window is residual. The normalized cutoff family and orthogonality are
constructed on the actual complete cut model and ambient labelled cusps. -/
theorem actual_native_K4_cuspidal_zero_on_good_family
    (D : ClassicalBorderedSlices W)
    (M : HuangBorderedModuliFamily.{u,v,w} G) (N : NativeBorderedFamilySource D M)
    (FF : ActualFunnelFamily) (hs : WP.Stable 0 3)
    (hCY : PositiveHyperbolicEigenfunctionHarnack)
    (a η b : ℝ) (ha : 0 < a) (hη : 0 < η) (hab : a+η < b) :
    ∃ j c₀ K : ℝ, 0 < j ∧ 0 < c₀ ∧ 0 < K ∧
    ∀ (c : ℝ), 0 < c → c < c₀ → b*c^2≤1/8 →
      ∀ (Γ₀ : SurfaceGroup) (n : ℕ) (C : LabelledCuspGeometry Γ₀ n),
      let Δ := C.lift.group
      ∀ [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] [IsFiniteMeasure (ActualPDE.surfaceArea Δ)]
        (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Δ))
        (hnc : ¬IsCompact (univ : Set (ActualPDE.Surface Δ)))
        (g k : ℕ) (s : Fin k→Waist)
        (F : Fin k→Finset (Classes.Primitive Δ)) (z : Fin k→ℍ),
        let R := edgeResidualRadius g c
        let t := 1/4-a*c^2
        (∀ i,z i∈cutOpen Δ (F i)) →
        (∀ i,a+η≤(1/4-actualFunnelEnergy FF (s i))/c^2 ∧
          (1/4-actualFunnelEnergy FF (s i))/c^2≤b) →
        Function.Injective (jointNeighborhoodProjection Δ F z (fun _=>R+2)) →
        (∀ i, let Γ := actualFunnelGroup (s i)
          let := FF.discrete (s i)
          let := FF.free (s i)
          ∃ Φ : OrbitSurface Γ≃ₜ OrbitSurface (pieceGroup Δ (F i) (z i)),
            Isometry Φ ∧ MeasurePreserving Φ (OrbitSurface.area Γ) (OrbitSurface.area (pieceGroup Δ (F i) (z i))) ∧
            Φ '' imageDomain Γ (CoreCover.coreDomain (sourceParabolicAtWaist (s i).val (s i).property).val.group)=
              coreImage Δ (F i) (z i) ∧
            ∃ (ED : Γ≃*pieceGroup Δ (F i) (z i)) (A₀ : SL(2,ℝ)),
              (∀ γ : Γ,(ED γ:SL(2,ℝ))=A₀*γ*A₀⁻¹ ∨ (ED γ:SL(2,ℝ))= -(A₀*γ*A₀⁻¹)) ∧
              ∀ p : ℍ,Φ (OrbitSurface.projection Γ p)=OrbitSurface.projection (pieceGroup Δ (F i) (z i)) (A₀ • p)) →
        Module.finrank ℂ (actualWindowSpace Δ hG t)=k →
        Real.sqrt k*(K*c^(-j)*Real.exp (-Real.sqrt (a+η)*c*R)/η) < 1 →
        Cusps.cuspidalLowMeasure C.atlas hG {e | e.val≤t}=0 := by
  obtain ⟨j,c₀,K,hj,hc₀,hK,hTrial⟩ :=
    actual_native_K4_trial_of_complete_cut_marking D M N FF hs hCY (a+η) b (add_pos ha hη) hab
  refine ⟨j,c₀,K,hj,hc₀,hK,?_⟩
  intro c hc' hcSmall hcBand Γ₀ n C Δ _ _ _ hG hnc g k s F z R t hz hDef hInj hMark hdim hSmall
  classical
  let β (i : Fin k) := actualFunnelEnergy FF (s i)
  let V (i : Fin k) := ambientMap Δ (F i) (z i) '' coreNeighborhood Δ (F i) (z i) (R+2)
  let κ : ℝ := K*c^(-j)*Real.exp (-Real.sqrt (a+η)*c*R)
  let ζ := κ*c^2
  let r := η*c^2
  have ht : t < 1/4 := by dsimp only [t]; linarith [mul_pos ha (sq_pos_of_pos hc')]
  have hr : 0 < r := mul_pos hη (sq_pos_of_pos hc')
  have hζ : 0≤ζ := by unfold ζ κ; positivity
  have hGaps (i : Fin k) : β i∈Icc r (t-r) := by
    have hβq := (actual_funnel_energy_bounds FF (s i)).2
    have hLow := (div_le_iff₀ (sq_pos_of_pos hc')).mp (hDef i).2
    have hHigh := (le_div_iff₀ (sq_pos_of_pos hc')).mp (hDef i).1
    have hηb : η < b := by linarith
    have hrb : r≤b*c^2 := mul_le_mul_of_nonneg_right hηb.le (sq_nonneg c)
    change β i∈Icc r (t-r)
    constructor
    · dsimp only [β] at *
      linarith
    · dsimp only [β,t,r] at *
      linarith
  have hGeom := (joint_projection_injective_iff Δ F z _).mp hInj
  choose Φ hIso hMP hCore ED A₀ hSign hΦ using hMark
  let A' (i : Fin k) := physicalCuspAnnulus Δ (A₀ i*firstCuspFrame (2*Real.cosh ((s i).val/4)))
    4 (4*Real.exp 1)
  have hTrials (i : Fin k) :
      ∃ (p q : ActualOperator.H Δ) (hA : MeasurableSet (A' i))
        (hFin : ActualPDE.surfaceArea Δ (A' i)≠⊤),
        A' i⊆V i ∧ 0 < ActualPDE.surfaceArea Δ (A' i) ∧
        (p,q)∈ActualOperator.closedDifferentialGraph Δ ∧
        (∀ᵐ x ∂OrbitSurface.area Δ,x∉V i→p x=0) ∧
        inner ℂ (normalizedObservationL2 Δ (A' i) hA hFin) p=1 ∧ ‖q-β i • p‖/c^2≤κ := by
    let := FF.discrete (s i)
    let := FF.free (s i)
    have hK : Real.sqrt (1/4-β i)^2=1/4-β i :=
      Real.sq_sqrt (sub_nonneg.mpr (actual_funnel_energy_bounds FF (s i)).2.le)
    have hh := hTrial c (s i) hc' hcSmall
    dsimp only at hh
    rw [hK] at hh
    exact hh (hDef i).1 (hDef i).2 Δ (F i) (z i) g (hGeom.1 i)
      (Φ i) (hIso i) (hMP i) (hCore i) (A₀ i) (hΦ i)
  choose p q hA hFin hAV hPos hPair hSupp hObs hErr using hTrials
  let h (i : Fin k) := normalizedObservationL2 Δ (A' i) (hA i) (hFin i)
  have hOrth : Orthonormal ℂ h := disjoint_normalized_observations_orthonormal Δ A' hA hFin hPos
    (fun i l hil=>(hGeom.2 hil).mono (hAV i) (hAV l))
  have hCusp (i : Fin k) : h i∈(Cusps.cuspidalSubspace C.atlas)ᗮ :=
    native_cut_depth_four_annulus_cuspidal_orthogonal Γ₀ C (s i) (F i) (z i) (hz i)
      (ED i) (A₀ i) (hSign i) (hA i) (hFin i)
  have hKr (i l : Fin k) : inner ℂ (h i) (p l)=if i=l then 1 else 0 := by
    by_cases he : i=l
    · subst l
      simp [h, hObs i]
    · have hZ : ∀ᵐ x ∂(ActualPDE.surfaceArea Δ).restrict (A' i),p l x=0 := by
        filter_upwards [ae_restrict_of_ae (hSupp l),ae_restrict_mem (hA i)] with x hx hxi
        exact hx (fun hxl=>Set.disjoint_left.mp (hGeom.2 he) (hAV i hxi) hxl)
      change inner ℂ (normalizedObservationL2 Δ (A' i) (hA i) (hFin i)) (p l)=_
      rw [normalizedObservationL2,L2.inner_indicatorConstLp_eq_inner_setIntegral,
        integral_eq_zero_of_ae hZ,inner_zero_right,ite_eq_right he]
  have hGraph (i : Fin k) : (p i,q i)∈(ActualOperator.laplacian Δ hG).graph := by
    rw [ActualOperator.laplacian_graph]
    exact hPair i
  choose f hf hLap using fun i=>(LinearPMap.mem_graph_iff _).mp (hGraph i)
  have hRes (i : Fin k) : ‖ActualOperator.laplacian Δ hG (f i)-
      (β i:ℂ) • (f i:ActualPDE.L2Space Δ)‖≤ζ := by
    rw [hLap i,hf i]
    exact (div_le_iff₀ (sq_pos_of_pos hc')).mp (hErr i)
  have hObs' (i l : Fin k) : inner ℂ (h i) (f l:ActualPDE.L2Space Δ)=if i=l then 1 else 0 := by
    rw [hf l]
    exact hKr i l
  have hScale : ζ/r=κ/η := by
    dsimp only [ζ,r]
    field_simp [hc'.ne',hη.ne']
  have hSmall' : Real.sqrt k*(ζ/r)<1 := by
    rw [hScale]
    exact hSmall
  let : FiniteDimensional ℂ (actualWindowSpace Δ hG t) := actualWindowSpace_finite Δ hG t
  exact actual_cuspidal_window_zero_of_residuals Δ hG t hnc ht r ζ hr hζ β hGaps f hRes
    C.atlas h hOrth hCusp hObs' hdim hSmall'

end WP.V5.Stage1.LiteralCutTransplant
