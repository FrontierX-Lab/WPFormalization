import Papers.WP.Proof.Spectral.CriticalMatching.MovingArea.JointRawTransport
import Papers.WP.Proof.Spectral.CriticalMatching.MarkedQuotientTransport.LiteralCompactMarking
import Papers.WP.Proof.Spectral.CriticalMatching.MarkedQuotientTransport.CompactLiftCover
import Papers.WP.Proof.Spectral.CriticalMatching.FunnelSmoothFamily.ActualEnergyContinuity

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
namespace WP.V5.Stage1.MovingArea
open Set MeasureTheory Metric
open WP.Geometry.HyperbolicModel
open WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.MarkedPantsFamilyProposal
open WP.V5.Stage1.MarkedQuotientTransport
open WP.V5.Stage1.LocalTrialTransport
open scoped UpperHalfPlane MatrixGroups

/-- Exact conclusion of actual raw transport and global residual continuity.
This is a transparent proposition, not an assumed interface or a source field. -/
def ActualResidualFamily {W : Type*} [Group W] (ρ₀ : W →* SL(2,ℝ))
    [DiscreteTopology ρ₀.range] {J : Set ℝ} (ρ : ℝ → W →* SL(2,ℝ))
    [∀ s : J, DiscreteTopology (ρ s.val).range] [∀ s : J, IsCancelSMul (ρ s.val).range ℍ]
    (U : Set ℍ) (φ : ℝ → ℍ → ℍ) (u₀ : ActualPDE.Surface ρ₀.range → ℂ) (β : ℝ → ℝ) : Prop :=
    ∃ (u v : ∀ s : J, ActualPDE.Surface (ρ s.val).range → ℂ)
      (hu : ∀ s, ActualPDE.IsSmoothSquareIntegrable (ρ s.val).range (u s))
      (hv : ∀ s, MemLp (v s) 2 (ActualPDE.surfaceArea (ρ s.val).range)),
      (∀ s, HasCompactSupport (u s) ∧ Continuous (v s) ∧ HasCompactSupport (v s) ∧
        (∀ z, ActualPDE.positiveHyperbolicExpression (ρ s.val).range (u s) z=
          v s (OrbitSurface.projection (ρ s.val).range z)) ∧
        ((hu s).2.toLp (u s),(hv s).toLp (v s))∈ActualOperator.closedDifferentialGraph (ρ s.val).range ∧
        ∃ e : (OrbitSurface.projection ρ₀.range '' U) ≃ₜ
          (OrbitSurface.projection (ρ s.val).range '' (φ s.val '' U)),
          (∀ x : U,(e (imageProjection (OrbitSurface.projection ρ₀.range) U x)).val=
            OrbitSurface.projection (ρ s.val).range (φ s.val x.val)) ∧
          u s=transport e (fun x => u₀ x.val)) ∧
      Continuous (fun s : J => ∫ x, ‖v s x-(β s.val:ℂ)*u s x‖^2
        ∂ActualPDE.surfaceArea (ρ s.val).range) ∧
      Continuous (fun s : J => ‖((hv s).sub ((hu s).2.const_smul (β s.val:ℂ))).toLp
        (fun x => v s x-(β s.val:ℂ)*u s x)‖)

/-- A normal smooth free-word marking genuinely supplies compact raw states on
the actual varying quotients and a continuous GLOBAL actual L² residual. The
raw states, Laplacian companions, quotient markings, support control, Borel
partition, Jacobian, and joint residual formula are all constructed below.
No residual bound, trial-state supplier, or measure-transport field is assumed. -/
theorem smooth_marking_actual_global_residual_continuity
    {W : Type*} [Group W] (ρ₀ : W →* SL(2,ℝ))
    [DiscreteTopology ρ₀.range] [IsCancelSMul ρ₀.range ℍ]
    {I J : Set ℝ} (hIo : IsOpen I) (hJ : IsCompact J) (hJI : J ⊆ I)
    (ρ : ℝ → W →* SL(2,ℝ))
    [∀ s : J, DiscreteTopology (ρ s.val).range]
    [∀ s : J, IsCancelSMul (ρ s.val).range ℍ]
    (U : Set ℍ) (hUo : IsOpen U) (φ ψ : ℝ → ℍ → ℍ)
    (hU : ∀ g z, z∈U → ρ₀ g • z∈U)
    (hφsm : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℂ => planeExpression (φ p.1) p.2) (I ×ˢ (((↑) : ℍ → ℂ) '' U)))
    (hΩ : IsOpen {p : ℝ × ℂ | p.1∈I ∧ ∃ z∈U,(φ p.1 z:ℂ)=p.2})
    (hψsm : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℂ => planeExpression (ψ p.1) p.2)
      {p : ℝ × ℂ | p.1∈I ∧ ∃ z∈U,(φ p.1 z:ℂ)=p.2})
    (ho : ∀ s : J, _root_.Topology.IsOpenEmbedding (fun z : U => φ s.val z.val))
    (hψ : ∀ s : J, ∀ z∈φ s.val '' U, ψ s.val z∈U ∧ φ s.val (ψ s.val z)=z)
    (heqv : ∀ s : J, ∀ g z, z∈U → φ s.val (ρ₀ g • z)=ρ s.val g • φ s.val z)
    (u₀ : ActualPDE.Surface ρ₀.range → ℂ)
    (hu₀ : ContDiffOn ℝ (⊤ : ℕ∞) (ActualPDE.zeroExtendedLift ρ₀.range u₀)
      ActualPDE.upperHalfPlaneSet) (hc₀ : HasCompactSupport u₀)
    (hs₀ : tsupport u₀ ⊆ OrbitSurface.projection ρ₀.range '' U)
    (β : ℝ → ℝ) (hβ : ContinuousOn β I) :
    ActualResidualFamily (J := J) ρ₀ ρ U φ u₀ β := by
  classical
  have hex (s : J) := (marked_quotient_homeomorph ρ₀ (ρ s.val) U hUo (φ s.val)
    (ho s) hU (heqv s)).2.2
  choose e he using hex
  let u : ∀ s : J, ActualPDE.Surface (ρ s.val).range → ℂ :=
    fun s => transport (e s) (fun x => u₀ x.val)
  have hucompact (s : J) : HasCompactSupport (u s) :=
    transport_compact (e s) _ (restrict_compact u₀ hc₀ hs₀)
  have hφpos (s : ℝ) (z : ℍ) : planeExpression (φ s) (z:ℂ)=(φ s z:ℂ) := by
    delta planeExpression
    rw [dite_eq_left (show 0<(z:ℂ).im from z.im_pos)]
  have hψslice (s : J) : ContDiffOn ℝ (⊤ : ℕ∞) (planeExpression (ψ s.val))
      (((↑) : ℍ → ℂ) '' (φ s.val '' U)) := by
    apply hψsm.comp (contDiff_const.prodMk contDiff_id).contDiffOn
    rintro w ⟨_,⟨z,hz,rfl⟩,rfl⟩
    exact ⟨hJI s.property,z,hz,rfl⟩
  have hu (s : J) : ActualPDE.IsSmoothSquareIntegrable (ρ s.val).range (u s) := by
    have hVo := (marked_quotient_homeomorph ρ₀ (ρ s.val) U hUo (φ s.val)
      (ho s) hU (heqv s)).2.1
    apply actual_transport_smooth_square_integrable ρ₀.range (ρ s.val).range hVo (e s)
      u₀ hu₀ hc₀ hs₀ (planeExpression (ψ s.val))
    · rw [lifted_quotient_image (φ s.val '' U)
        (marked_image_invariant ρ₀ (ρ s.val) U (φ s.val) hU (heqv s))]
      exact hψslice s
    · exact marked_inverse_cover ρ₀ (ρ s.val) U (φ s.val) (ψ s.val)
        hU (heqv s) (hψ s) (e s) (he s)
  have hvex (s : J) := exists_actual_compact_laplacian (ρ s.val).range (u s) (hu s).1 (hucompact s)
  choose v hvc hvs hv hd using hvex
  let Ω : Set (ℝ × ℂ) := {p | p.1∈I ∧ ∃ z∈U,(φ p.1 z:ℂ)=p.2}
  let F : ℝ × ℂ → ℂ := fun p =>
    ActualPDE.zeroExtendedLift ρ₀.range u₀ (planeExpression (ψ p.1) p.2)
  have hFs : ContDiffOn ℝ (⊤ : ℕ∞) F Ω := by
    apply joint_raw_pullback_smooth ρ₀.range u₀ hu₀ _ hψsm
    rintro p ⟨_,z,_,he⟩
    rw [←he]
    delta planeExpression
    rw [dite_eq_left (show 0<(φ p.1 z:ℂ).im from (φ p.1 z).im_pos)]
    exact (ψ p.1 (φ p.1 z)).im_pos
  have hl (s : J) (w : ℂ) (hw : (s.val,w)∈Ω) :
      ActualPDE.zeroExtendedLift (ρ s.val).range (u s) w=F (s.val,w) := by
    apply marked_transport_lift ρ₀ (ρ s.val) U (φ s.val) (ψ s.val)
      hU (heqv s) (hψ s) (e s) (he s) u₀
    obtain ⟨_,z,hz,hez⟩ := hw
    exact ⟨φ s.val z,⟨z,hz,rfl⟩,hez⟩
  obtain ⟨m,z,r,hchart,hcover⟩ := actual_compact_injective_charts ρ₀.range U hUo
    (tsupport u₀) hc₀ hs₀
  let A := fun i => liftedPiece ρ₀.range (tsupport u₀) z r i
  have hAK (i : Fin m) : A i ⊆ closedBall (z i) (r i) :=
    liftedPiece_subset_closedBall ρ₀.range _ z r i
  have hAU (i : Fin m) : A i ⊆ U := (hAK i).trans (hchart i).2.1
  have hAm (i : Fin m) : MeasurableSet (A i) :=
    measurable_liftedPiece ρ₀.range _ (isClosed_tsupport _).measurableSet z r i
  have hpart := projected_liftedPieces_partition ρ₀.range (tsupport u₀) z r hcover
  have hAallU : (⋃ i,A i) ⊆ U := iUnion_subset hAU
  have hsource : tsupport u₀ ⊆ OrbitSurface.projection ρ₀.range '' (⋃ i,A i) := by
    rw [image_iUnion]
    exact hpart.2.symm.subset
  have hi (s : J) : InjOn (φ s.val) U := by
    intro x hx y hy hh
    exact congrArg Subtype.val ((ho s).injective (show
      (fun z : U => φ s.val z.val) ⟨x,hx⟩=(fun z : U => φ s.val z.val) ⟨y,hy⟩ from hh))
  have hqt (s : J) (i : Fin m) : InjOn (OrbitSurface.projection (ρ s.val).range) (φ s.val '' A i) :=
    marked_chart_injective ρ₀ (ρ s.val) U (A i) (hAU i) (φ s.val) (hi s)
      hU (heqv s) ((hchart i).2.2.mono (hAK i))
  have hmoving (i : Fin m) : Continuous (fun s : J =>
      ∫ x in OrbitSurface.projection (ρ s.val).range '' (φ s.val '' A i),
        ‖v s x-(β s.val:ℂ)*u s x‖^2 ∂ActualPDE.surfaceArea (ρ s.val).range) := by
    apply moving_chart_residual_mass_continuous hJ (fun s => (ρ s.val).range) u v
      (fun s => (smooth_raw_continuous _ _ (hu s).1).measurable) (fun s => (hvc s).measurable) hd
      (isCompact_closedBall (z i) (r i)) (hAm i) (hAK i) φ
      (fun p => planeExpression (φ p.1) p.2) F hφpos
      (hIo.prod (UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _ hUo)) hΩ hφsm hFs
    · rintro p ⟨_,w,_,hew⟩
      rw [←hew,hφpos]
      exact (φ p.1 w).im_pos
    · intro s hs w hw
      exact ⟨hJI hs,w,(hchart i).2.1 hw,rfl⟩
    · intro s hs w hw
      exact ⟨hJI hs,w,(hchart i).2.1 hw,rfl⟩
    · exact hl
    · intro s
      exact (hi s).mono (hAU i)
    · exact fun s => hqt s i
    · exact hβ.comp continuousOn_fst (fun _ hp => hp.1)
  have hglobal : Continuous (fun s : J => ∫ x, ‖v s x-(β s.val:ℂ)*u s x‖^2
      ∂ActualPDE.surfaceArea (ρ s.val).range) := by
    convert continuous_finsetSum Finset.univ (fun i _ => hmoving i) using 1
    funext s
    apply actual_residual_mass_finite_sum (ρ s.val).range (u s) (v s) (hu s).2 (hv s) (hd s)
      (β s.val) (fun i => OrbitSurface.projection (ρ s.val).range '' (φ s.val '' A i))
    · intro i
      have hrestrict : Continuous (fun w : A i => (⟨w.val,hAU i w.property⟩ : U)) :=
        continuous_subtype_val.subtype_mk _
      have hφA : ContinuousOn (φ s.val) (A i) :=
        continuousOn_iff_continuous_domRestrict.mpr ((ho s).continuous.comp hrestrict)
      have hφAm : MeasurableSet (φ s.val '' A i) := (hAm i).image_of_continuousOn_injOn
        hφA ((hi s).mono (hAU i))
      exact hφAm.image_of_continuousOn_injOn (OrbitSurface.continuous_projection _).continuousOn (hqt s i)
    · exact marked_chart_partition_disjoint ρ₀ (ρ s.val) U (φ s.val) (hi s) hU (heqv s) A hAU hpart.1
    · have hs := marked_transport_support ρ₀ (ρ s.val) U (⋃ i,A i) hAallU (φ s.val)
        (e s) (he s) u₀ hc₀ hsource
      simpa only [image_iUnion] using hs
  refine ⟨u,v,hu,hv,?_,hglobal,actual_residual_norm_continuous _ u v (fun s => (hu s).2) hv β hglobal⟩
  intro s
  exact ⟨hucompact s,hvc s,hvs s,hd s,
    actual_compact_descended_pair_in_closed_graph _ (u s) (v s) (hu s) (hv s) (hucompact s) (hd s),
    e s,he s,rfl⟩

open WP.V5.Stage1.FunnelSmoothFamily WP.V5.Spectral.FunnelPingPongProof
open WP.V5.Task2.CriticalMoving.Next WP.V5.Local
open WP.Geometry.HyperbolicCusps

/-- Literal physical A/B-model application of the normal marking supplier and
all OWN integration results above. This yields actual compact transported
states with continuous global residual on a positive compact parameter
neighborhood, preserving the prescribed genuine period-one cusp band. It does
not yet assert an observed normalization or a uniform support budget. -/
theorem physical_local_actual_residual_continuity
    (s₀ : ℝ) (hs₀ : 0<s₀)
    [DiscreteTopology (sourceHom (2*Real.cosh (s₀/4))).range]
    [IsCancelSMul (sourceHom (2*Real.cosh (s₀/4))).range ℍ]
    (u₀ : ActualPDE.Surface (sourceHom (2*Real.cosh (s₀/4))).range → ℂ)
    (hu₀ : ContDiffOn ℝ (⊤ : ℕ∞)
      (ActualPDE.zeroExtendedLift (sourceHom (2*Real.cosh (s₀/4))).range u₀)
      ActualPDE.upperHalfPlaneSet) (hc₀ : HasCompactSupport u₀)
    (K₀ : Set ℍ) (hK₀ : IsCompact K₀)
    (hcore : K₀ ⊆ interior (CoreCover.coreDomain
      (sourcePSLHom (2*Real.cosh (s₀/4))).range))
    (a b : ℝ) (ha : cuspCutHeight 1 (1/4)<a) (hab : a<b) :
    ∃ (r : ℝ) (K U : Set ℍ) (φ : ℝ → ℍ → ℍ),
      0<r ∧ Icc (s₀-r) (s₀+r) ⊆ Ioi 0 ∧ IsCompact K ∧ IsOpen U ∧ K ⊆ U ∧
      tsupport u₀ ⊆ OrbitSurface.projection (sourceHom (2*Real.cosh (s₀/4))).range '' K ∧
      (∀ z∈U, φ s₀ z=z) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℂ => planeExpression (φ p.1) p.2)
        (Icc (s₀-r) (s₀+r) ×ˢ (((↑) : ℍ → ℂ) '' K)) ∧
      (∀ s∈Icc (s₀-r) (s₀+r),
        φ s '' K₀ ⊆ interior (CoreCover.coreDomain (sourcePSLHom (2*Real.cosh (s/4))).range) ∧
        ∀ x∈Icc (0:ℝ) 1, ∀ h∈Icc a b,
          φ s (firstCuspFrame (2*Real.cosh (s₀/4)) • horizontalCoordinates.symm (x,h))=
            firstCuspFrame (2*Real.cosh (s/4)) • horizontalCoordinates.symm (x,h)) ∧
      let J := Icc (s₀-r) (s₀+r)
      let ρ := fun s : ℝ => sourceHom (2*Real.cosh (s/4))
      ∃ (hdisc : ∀ s : J, DiscreteTopology (ρ s.val).range)
        (hfree : ∀ s : J, IsCancelSMul (ρ s.val).range ℍ),
        letI := hdisc
        letI := hfree
        ActualResidualFamily (J := J) (ρ s₀) ρ U φ u₀ modelEnergy := by
  obtain ⟨K,hK,hKs⟩ := actual_raw_support_lift _ u₀ hc₀
  obtain ⟨R,U,φ,ψ,hR,hRI,hUo,hKU,hU,hbase,hφsm,hΩ,hψsm,hnear⟩ :=
    physical_compact_marking s₀ hs₀ K K₀ hK hK₀ hcore a b ha hab
  let r := R/2
  have hr : 0<r := half_pos hR
  let J := Icc (s₀-r) (s₀+r)
  let I := Ioo (s₀-R) (s₀+R)
  have hJI : J ⊆ I := by intro s hs; constructor <;> dsimp [J,I,r] at * <;> linarith [hs.1,hs.2]
  have hJpos : J ⊆ Ioi 0 := hJI.trans hRI
  have hKsub : K ⊆ U := fun z hz => hKU (Or.inl (Or.inl hz))
  let ρ := fun s : ℝ => sourceHom (2*Real.cosh (s/4))
  have hdisc : ∀ s : J, DiscreteTopology (ρ s.val).range := by
    intro s
    dsimp only [ρ]
    rw [←twoParabolicSLGroup_eq_range]
    exact (literal_pair_normal_family_data.2.2.2.2 (2*Real.cosh (s.val/4))
      (source_waist_parameter_gt_two s.val (hJpos s.property))).2.2.2.2.1
  have hfree : ∀ s : J, IsCancelSMul (ρ s.val).range ℍ := by
    intro s
    dsimp only [ρ]
    rw [←twoParabolicSLGroup_eq_range]
    exact (literal_pair_normal_family_data.2.2.2.2 (2*Real.cosh (s.val/4))
      (source_waist_parameter_gt_two s.val (hJpos s.property))).2.2.2.2.2
  let _ := hdisc
  let _ := hfree
  refine ⟨r,K,U,φ,hr,hJpos,hK,hUo,hKsub,hKs,hbase,?_,?_,hdisc,hfree,?_⟩
  · apply hφsm.mono
    exact prod_mono hJI (image_mono hKsub)
  · intro s hsJ
    exact (hnear s (hJI hsJ)).2.2.2.2
  · exact smooth_marking_actual_global_residual_continuity
      (ρ s₀) isOpen_Ioo isCompact_Icc hJI ρ U hUo φ ψ hU hφsm hΩ hψsm
      (fun s => (hnear s.val (hJI s.property)).1)
      (fun s => (hnear s.val (hJI s.property)).2.2.1)
      (fun s => (hnear s.val (hJI s.property)).2.2.2.1)
      u₀ hu₀ hc₀ (hKs.trans (image_mono hKsub)) modelEnergy literal_modelEnergy_continuous.continuousOn

end WP.V5.Stage1.MovingArea
