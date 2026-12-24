import Papers.WP.Proof.Spectral.CriticalMatching.ObservedFamily.MarkingObservedFamily

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
namespace WP.V5.Stage1.ObservedFamily
open Set MeasureTheory
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.MovingObservation WP.V5.Stage1.CuspObservation WP.V5.Stage1.MovingArea
open WP.V5.Stage1.FunnelSmoothFamily WP.V5.Spectral.FunnelPingPongProof
open WP.V5.Stage1.MarkedPantsFamilyProposal WP.V5.Stage1.MarkedQuotientTransport
open WP.V5.Local WP.V5.Task2.CriticalMoving.Next
open scoped UpperHalfPlane MatrixGroups
universe u v wH
open WP.External WP.External.HyperbolicPacking WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.FN
variable {Ppsi : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ppsi}
  {H : HyperbolicCurveGeometry.{u,v,wH} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B₀ : SourceBundle A hc} {W₀ : ClassicalWPSource B₀}

/-- A genuine physical neighborhood of every positive waist supplies the SAME
actual observed trials, actual residual, annuli in the Nielsen core, and one
support budget. Only ordinary source/model data are inputs; no family trial,
residual estimate, observation or support bound is assumed. -/
theorem physical_local_observed_family
    (D : ClassicalBorderedSlices W₀) (F : ActualFunnelFamily) (hs : WP.Stable 0 3)
    (ζ : ℝ) (hζ : 0<ζ) (s₀ : Waist) :
    ∃ (r : ℝ) (hr : 0<r) (hpos : Icc (s₀.val-r) (s₀.val+r) ⊆ Ioi 0),
      let J := Icc (s₀.val-r) (s₀.val+r)
      let _ := fun s : J => sourceSLGroup_discrete (2*Real.cosh (s.val/4))
        (source_waist_parameter_gt_two s.val (hpos s.property))
      let _ := fun s : J => sourceSLGroup_free (2*Real.cosh (s.val/4))
        (source_waist_parameter_gt_two s.val (hpos s.property))
      ActualObservedFamily (J := J) ⟨s₀.val,by constructor <;> linarith⟩ ζ := by
  classical
  let w := 2*Real.cosh (s₀.val/4)
  have hw : 2<w := source_waist_parameter_gt_two s₀.val s₀.property
  let _ := sourceSLGroup_discrete w hw
  let _ := sourceSLGroup_free w hw
  obtain ⟨e,E,he,heE,hE,hsmall,hK₀,hcore,hinit⟩ :=
    source_range_first_cusp_initial_trial D F hs ζ hζ s₀
  obtain ⟨hA₀,hfin₀,_harea,_hnorm,u₀,v₀,hu₀,hv₀,hcu₀,hd₀,hobs₀,_hobsrev,hres₀⟩ := hinit
  obtain ⟨K,hK,hSupport⟩ := actual_raw_support_lift (sourceHom w).range u₀ hcu₀
  let K₀ := framedCompactBand (firstCuspFrame w) (cuspCutHeight 1 E) (cuspCutHeight 1 e)
  obtain ⟨R,U,φ,ψ,hR,hRI,hUo,hCover,hU,hBase,hφsm,hΩ,hψsm,hNear⟩ :=
    physical_compact_marking s₀.val s₀.property (K ∪ K₀) K₀ (hK.union hK₀) hK₀ hcore
      (cuspCutHeight 1 E) (cuspCutHeight 1 e)
      (cuspCutHeight_strictAnti 1 (by norm_num) (he.trans heE) hE)
      (cuspCutHeight_strictAnti 1 (by norm_num) he heE)
  let r := R/2
  have hr : 0<r := by dsimp only [r];linarith
  let J := Icc (s₀.val-r) (s₀.val+r)
  let I := Ioo (s₀.val-R) (s₀.val+R)
  have hJI : J ⊆ I := by rintro x ⟨hx,hx'⟩;constructor <;> dsimp [r] at * <;> linarith
  have hpos : J ⊆ Ioi 0 := hJI.trans hRI
  let _ := fun s : J => sourceSLGroup_discrete (2*Real.cosh (s.val/4))
    (source_waist_parameter_gt_two s.val (hpos s.property))
  let _ := fun s : J => sourceSLGroup_free (2*Real.cosh (s.val/4))
    (source_waist_parameter_gt_two s.val (hpos s.property))
  refine ⟨r,hr,hpos,?_⟩
  apply normal_physical_marking_observed_family isOpen_Ioo isCompact_Icc hJI hpos
    ⟨s₀.val,by constructor <;> linarith⟩ ζ e E he heE hE hsmall
    (K ∪ K₀) U (hK.union hK₀) (fun _ hz => hCover (Or.inl (Or.inl hz))) hUo
    (fun _ hz => Or.inr hz) φ ψ hU hBase hφsm hΩ hψsm
    (fun s => (hNear s.val (hJI s.property)).1)
    (fun s => (hNear s.val (hJI s.property)).2.2.1)
    (fun s => (hNear s.val (hJI s.property)).2.2.2.1)
    (fun s => (hNear s.val (hJI s.property)).2.2.2.2.1)
    (fun s => (hNear s.val (hJI s.property)).2.2.2.2.2)
    _ rfl hA₀ hfin₀ u₀ v₀ hu₀ hv₀ hcu₀ (hSupport.trans (image_mono subset_union_left)) hd₀ hobs₀ hres₀

end WP.V5.Stage1.ObservedFamily
