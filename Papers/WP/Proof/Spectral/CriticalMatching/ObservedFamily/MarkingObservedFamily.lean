import Papers.WP.Proof.Spectral.CriticalMatching.ObservedFamily.ObservedFamilyGoal

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
namespace WP.V5.Stage1.ObservedFamily
open Set MeasureTheory Metric
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.CuspObservation WP.V5.Stage1.FunnelSmoothFamily
open WP.V5.Stage1.MovingArea WP.V5.Stage1.MovingObservation WP.V5.Stage1.SupportBudget
open WP.V5.Stage1.MarkedQuotientTransport WP.V5.Stage1.LocalTrialTransport
open WP.V5.Stage1.MarkedPantsFamilyProposal WP.V5.Spectral.FunnelPingPongProof WP.V5.Local
open WP.V5.Task2.CriticalMoving.Next
open scoped UpperHalfPlane MatrixGroups

/-- The SAME actual physical marking is used for residual continuity, annulus
observation, normalization and the geometric budget. Only ONE fixed initial
observed raw trial is supplied; no family estimate or support bound is a
premise. All neighborhood conclusions are constructed in the proof. -/
theorem normal_physical_marking_observed_family
    {I J : Set ℝ} (hIo : IsOpen I) (hJ : IsCompact J) (hJI : J ⊆ I) (hJpos : J ⊆ Ioi 0)
    (s₀ : J) (ζ : ℝ)
    [∀ s : J,DiscreteTopology (sourceHom (2*Real.cosh (s.val/4))).range]
    [∀ s : J,IsCancelSMul (sourceHom (2*Real.cosh (s.val/4))).range ℍ]
    (e E : ℝ) (he : 0<e) (heE : e<E) (hE : E<1/4) (hsmall : 2*Real.sinh E<1)
    (K U : Set ℍ) (hK : IsCompact K) (hKU : K ⊆ U) (hUo : IsOpen U)
    (hK₀K : framedCompactBand (firstCuspFrame (2*Real.cosh (s₀.val/4)))
      (cuspCutHeight 1 E) (cuspCutHeight 1 e) ⊆ K)
    (φ ψ : ℝ → ℍ → ℍ)
    (hU : ∀ g z,z∈U → sourceHom (2*Real.cosh (s₀.val/4)) g • z∈U)
    (hbase : ∀ z∈U,φ s₀.val z=z)
    (hφsm : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℂ => planeExpression (φ p.1) p.2)
      (I ×ˢ (((↑) : ℍ → ℂ) '' U)))
    (hΩ : IsOpen {p : ℝ × ℂ | p.1∈I ∧ ∃ z∈U,(φ p.1 z:ℂ)=p.2})
    (hψsm : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℂ => planeExpression (ψ p.1) p.2)
      {p : ℝ × ℂ | p.1∈I ∧ ∃ z∈U,(φ p.1 z:ℂ)=p.2})
    (ho : ∀ s : J,_root_.Topology.IsOpenEmbedding (fun z : U => φ s.val z.val))
    (hψ : ∀ s : J,∀ z∈φ s.val '' U,ψ s.val z∈U ∧ φ s.val (ψ s.val z)=z)
    (heqv : ∀ s : J,∀ g z,z∈U →
      φ s.val (sourceHom (2*Real.cosh (s₀.val/4)) g • z)=
        sourceHom (2*Real.cosh (s.val/4)) g • φ s.val z)
    (hcore : ∀ s : J,φ s.val '' framedCompactBand (firstCuspFrame (2*Real.cosh (s₀.val/4)))
      (cuspCutHeight 1 E) (cuspCutHeight 1 e) ⊆
        interior (CoreCover.coreDomain (sourcePSLHom (2*Real.cosh (s.val/4))).range))
    (hband : ∀ s : J,∀ x∈Icc (0:ℝ) 1,∀ y∈Icc (cuspCutHeight 1 E) (cuspCutHeight 1 e),
      φ s.val (firstCuspFrame (2*Real.cosh (s₀.val/4)) • horizontalCoordinates.symm (x,y))=
        firstCuspFrame (2*Real.cosh (s.val/4)) • horizontalCoordinates.symm (x,y))
    (A₀ : Set (ActualPDE.Surface (sourceHom (2*Real.cosh (s₀.val/4))).range))
    (hA₀eq : A₀=actualCuspBand (sourceHom (2*Real.cosh (s₀.val/4))).range
      (rangeAElement (2*Real.cosh (s₀.val/4))) (firstCuspFrame (2*Real.cosh (s₀.val/4))) 1
      (Or.inl (rangeAElement_form _ (by have := Real.one_le_cosh (s₀.val/4);linarith)))
      (cuspCutHeight 1 E) (cuspCutHeight 1 e))
    (hA₀ : MeasurableSet A₀) (hfin₀ : ActualPDE.surfaceArea (sourceHom (2*Real.cosh (s₀.val/4))).range A₀≠⊤)
    (u₀ v₀ : ActualPDE.Surface (sourceHom (2*Real.cosh (s₀.val/4))).range → ℂ)
    (hu₀ : ActualPDE.IsSmoothSquareIntegrable (sourceHom (2*Real.cosh (s₀.val/4))).range u₀)
    (hv₀ : MemLp v₀ 2 (ActualPDE.surfaceArea (sourceHom (2*Real.cosh (s₀.val/4))).range))
    (hc₀ : HasCompactSupport u₀)
    (hs₀ : tsupport u₀ ⊆ OrbitSurface.projection (sourceHom (2*Real.cosh (s₀.val/4))).range '' K)
    (hd₀ : ∀ z,ActualPDE.positiveHyperbolicExpression (sourceHom (2*Real.cosh (s₀.val/4))).range u₀ z=
      v₀ (OrbitSurface.projection (sourceHom (2*Real.cosh (s₀.val/4))).range z))
    (hObs₀ : inner ℂ (normalizedObservationL2 _ A₀ hA₀ hfin₀) (hu₀.2.toLp u₀)=1)
    (hRes₀ : ‖hv₀.toLp v₀-(modelEnergy s₀.val:ℂ) • hu₀.2.toLp u₀‖<ζ) :
    ActualObservedFamily (J := J) s₀ ζ := by
  classical
  let w := fun s : ℝ => 2*Real.cosh (s/4)
  let ρ := fun s : ℝ => sourceHom (w s)
  let Γ := fun s : J => (ρ s.val).range
  let P := fun s : J => firstCuspFrame (w s.val)
  let γ := fun s : J => rangeAElement (w s.val)
  have hw (s : J) : 2<w s.val := source_waist_parameter_gt_two s.val (hJpos s.property)
  have hposw (s : ℝ) : 0<w s := by have := Real.one_le_cosh (s/4);dsimp only [w];linarith
  have hf (s : J) : inFrame (P s) (γ s)=unipotent 1 ∨ inFrame (P s) (γ s)=-unipotent 1 :=
    Or.inl (rangeAElement_form (w s.val) (hposw s.val))
  let A := fun s : J => actualCuspBand (Γ s) (γ s) (P s) 1 (hf s) (cuspCutHeight 1 E) (cuspCutHeight 1 e)
  have hExpr (s : ℝ) (z : ℍ) : planeExpression (φ s) (z:ℂ)=(φ s z:ℂ) := by
    delta planeExpression
    rw [dite_eq_left (show 0<(z:ℂ).im from z.im_pos)]
  obtain ⟨u,v,hu,hv,hstate,_hmass,hResRaw⟩ := smooth_marking_actual_global_residual_continuity
    (ρ s₀.val) hIo hJ hJI ρ U hUo φ ψ hU hφsm hΩ hψsm ho hψ heqv
    u₀ hu₀.1 hc₀ (hs₀.trans (image_mono hKU)) modelEnergy literal_modelEnergy_continuous.continuousOn
  have hcu := fun s => (hstate s).1
  have hd := fun s => (hstate s).2.2.2.1
  choose q hq heq using fun s => (hstate s).2.2.2.2.2
  obtain ⟨hfu,hAm,hfin,hAprops,hObsTransport⟩ := marked_actual_band_observation_continuous hJ
    (ρ s₀.val).range Γ (γ s₀) (rangeAElement_primitive _ (hw s₀)) (P s₀) (hf s₀)
    γ (fun s => rangeAElement_primitive _ (hw s)) P hf e E he heE hE U hUo φ
    (fun p => planeExpression (φ p.1) p.2) hExpr
    (hIo.prod (UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _ hUo)) hφsm
    (by rintro p ⟨_,z,_,hz⟩;rw [←hz,hExpr];exact (φ p.1 z).im_pos)
    (fun s hs z hz => ⟨hJI hs,z,hz,rfl⟩) ho (hK₀K.trans hKU) hband q hq u₀
    (smooth_raw_continuous _ _ hu₀.1) hc₀ (hs₀.trans (image_mono hKU))
  have hObs : Continuous (fun s : J => inner ℂ (normalizedObservationL2 (Γ s) (A s) (hAm s) (hfin s))
      ((hu s).2.toLp (u s))) := by
    apply hObsTransport.congr
    intro s
    rw [toLp_eq_of_raw_eq _ (u s) _ (hu s).2 (hfu s) (heq s)]
  have huBase : u s₀=u₀ := (heq s₀).trans
    (actual_transport_base_identity (ρ s₀.val).range U _ (q s₀)
      (fun z => by rw [hq,hbase z.val z.property]) u₀ (hs₀.trans (image_mono hKU)))
  have hvBase : v s₀=v₀ := by
    apply actual_companion_unique (ρ s₀.val).range u₀
    · intro z
      rw [←huBase]
      exact hd s₀ z
    · exact hd₀
  have hABase : A s₀=A₀ := hA₀eq.symm
  have hObsBase : inner ℂ (normalizedObservationL2 (Γ s₀) (A s₀) (hAm s₀) (hfin s₀))
      ((hu s₀).2.toLp (u s₀))=1 := by
    rw [observation_eq_of_set_eq _ _ _ (hAm s₀) hA₀ (hfin s₀) hfin₀ hABase,
      toLp_eq_of_raw_eq _ _ _ (hu s₀).2 hu₀.2 huBase]
    exact hObs₀
  have hRes : Continuous (fun s : J => ‖(hv s).toLp (v s)-(modelEnergy s.val:ℂ) • (hu s).2.toLp (u s)‖) := by
    convert hResRaw using 1
    funext s
    rfl
  have hResBase : ‖(hv s₀).toLp (v s₀)-(modelEnergy s₀.val:ℂ) • (hu s₀).2.toLp (u s₀)‖<ζ := by
    rw [toLp_eq_of_raw_eq _ _ _ (hv s₀) hv₀ hvBase,
      toLp_eq_of_raw_eq _ _ _ (hu s₀).2 hu₀.2 huBase]
    exact hRes₀
  obtain ⟨f,g,hF,hG,hfg,V,hVo,hV₀,hVprop⟩ := renormalized_actual_trials_near_base Γ A hAm hfin
    u v hu hv hcu hd modelEnergy hObs hRes s₀ ζ hObsBase hResBase
  obtain ⟨δ,hδ,hδV⟩ := Metric.mem_nhds_iff.mp (hVo.mem_nhds hV₀)
  let K₀ := framedCompactBand (P s₀) (cuspCutHeight 1 E) (cuspCutHeight 1 e)
  let z₀ := P s₀ • horizontalCoordinates.symm ((0:ℝ),cuspCutHeight 1 E)
  have hz₀ : z₀∈K₀ := ⟨(0,cuspCutHeight 1 E),⟨by simp,
    ⟨le_rfl,(cuspCutHeight_strictAnti 1 (by norm_num) he heE).le⟩⟩,rfl⟩
  have hz₀K : z₀∈K := hK₀K hz₀
  have hJoint : ContinuousOn (fun p : ℝ × ℍ => φ p.1 p.2) (J ×ˢ (K ∪ {z₀})) :=
    joint_half_plane_map_continuous φ _ hExpr hφsm.continuousOn (by
      rintro p ⟨hs,hz⟩
      refine ⟨hJI hs,p.2,hKU ?_,rfl⟩
      rcases hz with hz | hz
      · exact hz
      · simpa only [mem_singleton_iff] using hz ▸ hz₀K)
  obtain ⟨a,ha,hmin⟩ := hJ.exists_isMinOn ⟨s₀.val,s₀.property⟩
    (show Continuous (fun s : ℝ => w s) by dsimp only [w];fun_prop).continuousOn
  obtain ⟨T,hT,hBudget⟩ := compact_moving_projected_support_budget hJ (w a)
    (source_waist_parameter_gt_two a (hJpos ha)) w (fun s hs => hmin hs) K hK z₀ φ hJoint
    (fun s => interior_subset (hcore s ⟨z₀,hz₀,rfl⟩))
  have hBandEq (s : J) : φ s.val '' K₀=framedCompactBand (P s) (cuspCutHeight 1 E) (cuspCutHeight 1 e) :=
    framed_band_image_eq (P s₀) (P s) _ _ (φ s.val) (hband s)
  have hAeq (s : J) : A s=OrbitSurface.projection (Γ s) '' (φ s.val '' K₀) := by
    dsimp only [A]
    rw [actualCuspBand_eq_projected_period (Γ s) (γ s) (P s) (hf s),hBandEq]
  have hAcore (s : J) : A s ⊆ OrbitSurface.projection (Γ s) '' CoreCover.coreDomain (sourcePSLHom (w s.val)).range := by
    rw [hAeq s]
    exact image_mono ((hcore s).trans interior_subset)
  have hAsupport (s : J) : A s ⊆ OrbitSurface.projection (Γ s) '' (φ s.val '' K) := by
    rw [hAeq s]
    exact image_mono (image_mono hK₀K)
  have husupport (s : J) : tsupport (u s) ⊆ OrbitSurface.projection (Γ s) '' (φ s.val '' K) := by
    rw [heq s]
    exact marked_transport_support (ρ s₀.val) (ρ s.val) U K hKU (φ s.val) (q s) (hq s) u₀ hc₀ hs₀
  refine ⟨e,E,he,heE,hE,hsmall,f,g,hF,hG,hAm,hfin,?_,δ,T,hδ,hT,?_,?_⟩
  · intro s
    exact ⟨(hfg s).1,(hfg s).2.2.2.2.1,(hfg s).2.2.2.2.2,hAcore s,(hAprops s).1,(hAprops s).2⟩
  · intro s hs
    apply hVprop s
    apply hδV
    simpa only [mem_ball,Subtype.dist_eq,Real.dist_eq] using hs
  · intro s p hp
    apply hBudget s p
    rcases hp with hp | hp
    · exact husupport s ((hfg s).2.1 hp)
    · exact hAsupport s hp

end WP.V5.Stage1.ObservedFamily
