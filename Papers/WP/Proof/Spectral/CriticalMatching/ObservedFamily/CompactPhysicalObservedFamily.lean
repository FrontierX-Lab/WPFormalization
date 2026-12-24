import Papers.WP.Proof.Spectral.CriticalMatching.ObservedFamily.CompactBudgetAssembly
import Papers.WP.Proof.Spectral.CriticalMatching.ObservedFamily.PointwiseObservedTrial

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
namespace WP.V5.Stage1.ObservedFamily
open Set MeasureTheory
open WP.V5.Task2.CriticalMoving WP.V5.Stage1.FunnelSmoothFamily
open WP.V5.Spectral.FunnelPingPongProof WP.V5.Local
universe u v wH
open WP.External WP.External.HyperbolicPacking WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.FN WP.V5.Task2.CriticalMoving.Next
variable {Ppsi : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ppsi}
  {H : HyperbolicCurveGeometry.{u,v,wH} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B₀ : SourceBundle A hc} {W₀ : ClassicalWPSource B₀}

/-- Source Lemma15.8(a), in the exact proved range presentation of its
literal physical A/B funnel group. The source order is preserved: the compact
interval and accuracy are fixed FIRST, then ONE support budget is chosen
before ALL parameters. Annuli may be selected from finitely many local
bands. The actual smooth raw state, its actual closed-Laplacian companion,
original normalized observation and residual are all supplied, with no
unit-norm constraint and no desired family conclusion among the premises.
This does not assert random transplantation or part(b). -/
theorem source_compact_physical_observed_trials
    (D : ClassicalBorderedSlices W₀) (F : ActualFunnelFamily) (hs : WP.Stable 0 3)
    (d S : ℝ) (hd : 0<d) (ζ : ℝ) (hζ : 0<ζ) :
    ∃ T : ℝ,0<T ∧ ∀ s : Waist,s.val∈Icc d S → ActualObservedTrial s ζ T := by
  classical
  let R : ℝ → ℝ → Prop := fun x T => ∀ hx : 0<x,ActualObservedTrial ⟨x,hx⟩ ζ T
  have hmono : ∀ x T U,T≤U → R x T → R x U := by
    intro x T U hTU h hx
    exact actual_observed_trial_mono ⟨x,hx⟩ ζ T U hTU (h hx)
  have hlocal : ∀ x∈Icc d S,∃ r T : ℝ,0<r ∧ 0<T ∧
      ∀ y∈Icc d S,|y-x|<r → R y T := by
    intro x hx
    let s₀ : Waist := ⟨x,hd.trans_le hx.1⟩
    obtain ⟨r,hr,hpos,hfamily⟩ := physical_local_observed_family D F hs ζ hζ s₀
    let J := Icc (x-r) (x+r)
    let _ := fun s : J => sourceSLGroup_discrete (2*Real.cosh (s.val/4))
      (source_waist_parameter_gt_two s.val (hpos s.property))
    let _ := fun s : J => sourceSLGroup_free (2*Real.cosh (s.val/4))
      (source_waist_parameter_gt_two s.val (hpos s.property))
    obtain ⟨δ,T,hδ,hT,hnear⟩ := actual_observed_family_pointwise hpos
      ⟨x,by constructor <;> linarith⟩ ζ hfamily
    refine ⟨min r δ,T,lt_min hr hδ,hT,?_⟩
    intro y _hy hdist hpositive
    have hyr : |y-x|<r := hdist.trans_le (min_le_left _ _)
    have hyJ : y∈J := by
      obtain ⟨hl,hu⟩ := abs_lt.mp hyr
      constructor <;> linarith
    exact hnear ⟨y,hyJ⟩ (hdist.trans_le (min_le_right _ _))
  obtain ⟨T,hT,hAll⟩ := compact_uniform_local_budget isCompact_Icc R hmono hlocal
  exact ⟨T,hT,fun s hs => hAll s.val hs s.property⟩

end WP.V5.Stage1.ObservedFamily
