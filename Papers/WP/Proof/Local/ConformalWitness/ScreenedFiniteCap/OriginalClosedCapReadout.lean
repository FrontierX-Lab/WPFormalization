import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.ClosedFrickeBall
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalNativeInsideScreenEquality
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalNativeNearScreenEquality

/-! Exact physical closed-root cap counts for an original compact screen. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

open Set MeasureTheory WP.V5.MeasuredGeometry
open scoped Classical UpperHalfPlane MatrixGroups ENNReal NNReal
universe u v w

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BorderedSource
open WP.V5.Local.FN WP.V5.Local.WPSource WP.V5.Local.Statements

/-- The original closed screen count on the same actual quotient is a
uniformly bounded Borel readout of one fixed measured ball. The two
literal cap counts distinguish the interior and the boundary. -/
theorem original_closed_fricke_screen_actual_cap_readout
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H} {hc : CompleteAmbient A}
    {B : SourceBundle A hc} {j : ℕ} {hsRef : WP.Stable 0 (j+3)}
    (ref : ClassicalWPTypeSource B 0 (j+3) hsRef)
    (Z : Set (Fin (j+3))) (σ : Set (TotalModuli ref.referencePeripheral Z))
    [T2Space (TotalModuli ref.referencePeripheral Z)]
    (C : QuotientClassicalGeometry) (hσ : IsCompact σ)
    (d L t : ℝ) (hd : 0 < d) (hdL : d < L) (ht : 0 ≤ t) :
    ∃ (r : ℝ≥0) (M : ℕ) (F : CompactGHP → ℕ),
      0 < r ∧ Measurable F ∧ (∀ x, F x ≤ M) ∧
      ∀ Γ : SurfaceGroup,
        (F (quotientBall C Γ r) : ℝ≥0∞) =
          nativeOpenCapRootCount
            (fun p => groupInIntrinsicFrickeScreen ref.referencePeripheral Z σ (waistSideGroup p) ∧
              ¬waistSideDeepCusp p t) j d L Γ +
          nativeNearbyAcceptedCapCount ref Z σ d L 0 Γ := by
  have hL : 0 < L := hd.trans hdL
  obtain ⟨D,hD,hBound⟩ := compact_actual_fricke_screen_retained_bound ref Z σ hσ
    (j+2) d L t hd ht
  obtain ⟨m,b,hb⟩ := exists_actual_fricke_reference_generators ref
  let w := Real.arsinh (1/Real.sinh (L/2))
  let ε := min (1/4) (min (Real.log 2) w)
  have hw : 0 < w := Real.arsinh_pos_iff.mpr (one_div_pos.mpr (Real.sinh_pos_iff.mpr (half_pos hL)))
  have hε : 0 < ε := lt_min (by norm_num) (lt_min (Real.log_pos (by norm_num)) hw)
  have hLog : ε ≤ Real.log 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hWidth : ε ≤ w := (min_le_right _ _).trans (min_le_right _ _)
  let r : ℝ≥0 := ⟨D+L+2,by positivity⟩
  obtain ⟨M,F,hF,hM,hBall,_⟩ := closed_fricke_count_has_Borel_ball_observable
    ref.referencePeripheral Z σ C b hb hσ.isClosed.measurableSet
    (j+2) d L t D ε hD hL ht (min_le_left _ _) hLog hWidth hBound r rfl
  refine ⟨r,M,F,by change (0:ℝ) < D+L+2; linarith,hF,hM,?_⟩
  intro Γ
  let l := WP.V5.Stage1.CoherentLift.classicalLift Γ.val.group Γ.property.2
  rw [hBall, Nat.cast_add,
    native_accepted_cap_root_count_eq_intrinsic_screen ref Z σ Γ l d L t D ht hBound,
    native_nearby_accepted_cap_count_eq_intrinsic_screen ref Z σ Γ l d L t 0 ε ht hε hLog]

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
