import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.RelativeReferenceCuffLift
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.MarkedRelabelling
import Papers.WP.Proof.Local.ConformalWitness.CompactTopology.NativeCover

/-! Matching the two actual marked quotient traces determines one
lift of the common cuff and the same primitive deck conjugator. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BorderedSource WP.V5.Local.ConformalWitness.CompactTopology
open WP.Topology.PlanarJordanBridge (circleParam)

private theorem original_projected_period_circle {R : SurfaceGroup} (g : ℝ → OrbitSurface R)
    (hC : Continuous g) (hP : Periodic g 1) (hI : InjOn g (Ico 0 1)) :
    ∃ e : Metric.sphere (0:ℂ) 1 ≃ₜ range g, ∀ t : ℝ, (e (circleParam t)).val = g t := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  let _ : T2Space (OrbitSurface R) := native_t2Space R
  let q := AddCircle.liftIco (1:ℝ) 0 g
  have hQ : Continuous q := AddCircle.liftIco_zero_continuous
    (by simpa only [zero_add] using (hP 0).symm) hC.continuousOn
  have hRead (t : ℝ) : q (t : AddCircle (1:ℝ)) = g t := by
    obtain ⟨u,hu,he⟩ := AddCircle.eq_coe_Ico (t : AddCircle (1:ℝ))
    have hd : ((t-u : ℝ) : AddCircle (1:ℝ)) = 0 := by rw [AddCircle.coe_sub,he,sub_self]
    obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hd
    have hK : (k : ℝ) = t-u := by simpa only [zsmul_eq_mul,mul_one] using hk
    have ht : t - k • (1 : ℝ) = u := by
      rw [zsmul_eq_mul,mul_one,hK]
      ring
    have hPeriodic : g (t - k • (1:ℝ)) = g t := hP.sub_zsmul_eq k
    rw [←he]
    change AddCircle.liftIco (1:ℝ) 0 g (u : AddCircle (1:ℝ)) = g t
    rw [AddCircle.liftIco_zero_coe_apply hu,←ht,hPeriodic]
  have hQI : Injective q := by
    intro x y hxy
    obtain ⟨s,hs,hx⟩ := AddCircle.eq_coe_Ico x
    obtain ⟨t,ht,hy⟩ := AddCircle.eq_coe_Ico y
    rw [←hx,←hy,hRead,hRead] at hxy
    rw [←hx,←hy,hI hs ht hxy]
  have hR : range q = range g := by
    ext p
    constructor
    · rintro ⟨x,rfl⟩
      obtain ⟨t,ht,rfl⟩ := QuotientAddGroup.mk_surjective x
      exact ⟨t,(hRead t).symm⟩
    · rintro ⟨t,rfl⟩
      exact ⟨(t : AddCircle (1:ℝ)),hRead t⟩
  let J := AddCircle.homeomorphCircle (T := (1:ℝ)) one_ne_zero
  let E := (hQ.isClosedEmbedding hQI).isEmbedding.toHomeomorph
  refine ⟨J.symm.trans (E.trans (Homeomorph.setCongr hR)),fun t => ?_⟩
  have ht : circleParam t = J (t : AddCircle (1:ℝ)) := by simp only [circleParam,J,AddCircle.homeomorphCircle_apply]
  rw [ht]
  change q (J.symm (J (t : AddCircle (1:ℝ)))) = g t
  rw [J.symm_apply_apply,hRead]

/-- From the actual embedded downstairs traces, recover the precise
deck translation of the selected physical lift and its signed period. -/
theorem original_marked_cuff_wall_transport_of_trace
    (R : SurfaceGroup) (l : SL2Lift (Deck R))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (a b : PSLAxis R)
    (ha : InjOn (projection R ∘ a.axis) (Ico 0 a.period))
    (hb : InjOn (projection R ∘ b.axis) (Ico 0 b.period))
    (F : ℍ ≃ₜ ℍ) (e : MulAut (Deck R))
    (hE : ∀ (d : Deck R) (z : ℍ), F ((d : PSL2) • z) = (e d : PSL2) • F z)
    (hTrace : (projection R ∘ F) '' axisWall a = curveTrace b) :
    ∃ (d : Deck R) (s : ℤ), (s = 1 ∨ s = -1) ∧
      e a.deck = d*b.deck^s*d⁻¹ ∧
      F '' axisWall a = (fun z : ℍ => (d : PSL2) • z) '' axisWall b := by
  let f (t : ℝ) := projection R (F (a.axis (t*a.period)))
  let g (t : ℝ) := projection R (b.axis (t*b.period))
  have hF : Continuous f := (continuous_projection R).comp
    (F.continuous.comp (a.isometry.continuous.comp (continuous_id.mul continuous_const)))
  have hG : Continuous g := (continuous_projection R).comp
    (b.isometry.continuous.comp (continuous_id.mul continuous_const))
  have hFP : Periodic f 1 := by
    intro t
    change projection R (F (a.axis ((t+1)*a.period))) = projection R (F (a.axis (t*a.period)))
    rw [add_mul,one_mul,←a.translates,hE]
    exact projection_smul R (e a.deck) _
  have hGP : Periodic g 1 := by
    intro t
    change projection R (b.axis ((t+1)*b.period)) = projection R (b.axis (t*b.period))
    rw [add_mul,one_mul,←b.translates]
    exact projection_smul R b.deck _
  have hInterval (p : ℝ) (hp : 0 < p) {t : ℝ} (ht : t ∈ Ico 0 1) :
      t*p ∈ Ico 0 p := ⟨mul_nonneg ht.1 hp.le,by
        simpa only [one_mul] using mul_lt_mul_of_pos_right ht.2 hp⟩
  have hFI : InjOn f (Ico 0 1) := by
    intro x hx y hy h
    obtain ⟨d,hd⟩ := (projection_eq_iff R _ _).mp h
    obtain ⟨d,rfl⟩ := e.surjective d
    have he : ((d : PSL2) • a.axis (x*a.period)) = a.axis (y*a.period) := F.injective
      ((hE d _).trans hd)
    apply mul_right_cancel₀ a.period_pos.ne'
    exact ha (hInterval _ a.period_pos hx) (hInterval _ a.period_pos hy)
      ((projection_smul R d _).symm.trans (congrArg (projection R) he))
  have hGI : InjOn g (Ico 0 1) := by
    intro x hx y hy h
    exact mul_right_cancel₀ b.period_pos.ne'
      (hb (hInterval _ b.period_pos hx) (hInterval _ b.period_pos hy) h)
  have hRange (c : PSLAxis R) : range (fun t : ℝ => c.axis (t*c.period)) = axisWall c := by
    rw [show (fun t : ℝ => c.axis (t*c.period)) = c.axis ∘ (fun t : ℝ => t*c.period) from rfl,
      (show Surjective (fun t : ℝ => t*c.period) from fun t => ⟨t/c.period,div_mul_cancel₀ _ c.period_pos.ne'⟩).range_comp]
    rfl
  have hRanges : range f = range g := by
    change range ((projection R ∘ F) ∘ (fun t : ℝ => a.axis (t*a.period))) =
      range (projection R ∘ (fun t : ℝ => b.axis (t*b.period)))
    rw [range_comp,range_comp,hRange,hRange]
    exact hTrace
  obtain ⟨C,hC⟩ := original_projected_period_circle f hF hFP hFI
  obtain ⟨B,hB⟩ := original_projected_period_circle g hG hGP hGI
  let J := C.trans ((Homeomorph.setCongr hRanges).trans B.symm)
  apply original_reference_cuff_wall_transport R l a b F e hE J
  intro t u h
  have he := congrArg B h
  change B (B.symm ((Homeomorph.setCongr hRanges) (C (circleParam t.val)))) =
    B (circleParam u) at he
  rw [B.apply_symm_apply] at he
  have he' := congrArg Subtype.val he
  exact (hC t.val).symm.trans (he'.trans (hB u))

#print axioms original_marked_cuff_wall_transport_of_trace

end WP.V5.BoundaryRelabelProposal
