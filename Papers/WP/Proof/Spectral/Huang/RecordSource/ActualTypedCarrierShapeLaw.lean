import Papers.WP.Proof.Spectral.Huang.RecordSource.ActualTypedCarrierShape
import Papers.WP.Proof.Local.ActualOrbitalVolumeProduct.Product
import Papers.WP.Proof.Local.ActualOrbitalChildProduct.Product
import Papers.WP.Proof.Local.StarOrbitalCutLaw.Law

/-! Genuine full-WP disintegration of one fixed original carrier type.
The selected roots have a positive physical slot, so the closed-root
large-area exclusion is not needed. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w
namespace WP.V5.Spectral.TypedCarrier

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators
open WP.External WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.Joint
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.Local.Representation WP.V5.GenuineChildCut WP.V5.Stage1.CoherentLift
open WP.V5.Stage1.TrueCutRecording WP.V5.StarOrbitalCut WP.V5.StarOrbitalValues
open WP.V5.CutOrbitalIntegration WP.V5.OrbitalChildProduct WP.V5.OrbitalVolume
open WP.V5.WindowRecords WP.V5.RootFibre WP.V5.Local.CutSlot WP.V5.CutOrbital
open WP.Geometry.HyperbolicCusps WP.Critical.CutGraphData

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} (A : AmbientRealization H) (hcA : CompleteAmbient A)
  {SB : SourceBundle A hcA} (W₀ : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W₀)
  (M : HuangBorderedModuliFamily.{u, v, w} G) (N : NativeBorderedFamilySource Slices M)
  {g n r : ℕ} (D : MulticurveCutData n r) (W : ℝ)
  (beta : ∀ X : G.Moduli g n (fun _ => 0), Fin n ≃
    ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)
  (st : ∀ c, WP.Stable (D.genus c) (D.boundaryCount c))

set_option maxHeartbeats 0 in
-- The physical shape law uses the dependent child family and its joint WP measure.
open scoped _root_.Classical in
include N in
/-- For each original finite physical shape and one type, the actual
unoriented root count and full volume product use the same WP chart
and exactly one physical edge Jacobian. -/
theorem actual_typed_shape_wp_lintegral (hg : WP.Stable g n)
    (hLabels : SourceLabelsAgree A hcA beta W₀ hg)
    (h20 : (g, n) ≠ (2, 0))
    (hConnected : D.ConnectedWithin Finset.univ)
    (hEuler : (∑ c, D.genus c) + r + 1 = g + D.components)
    (h a k : ℕ) (hk : 1 ≤ k) (f : ℝ → ℝ) (T B : ℝ)
    (hf : HuangTest f T B) (hf₀ : ∀ x, 0 ≤ f x) :
    Measurable (actualTypedStarShape A hcA beta D W h a k f T) ∧
    (∫⁻ X, actualTypedStarShape A hcA beta D W h a k f T X
      ∂G.wpMeasure g n (fun _ => 0)) =
      (D.orientationStabilizerIndex : ℝ≥0∞)⁻¹ *
        ∫⁻ x : PositiveLengths r in {x | ∀ e, x.val e ≤ W},
          (∑ c ∈ Finset.univ.filter (fun c =>
            (∀ e : Fin r, ∃ b : Fin 2, D.edgeVertex (e, b) = c) ∧ carrierTypeMatch D c h a k),
            ENNReal.ofReal (D.volumeProduct G x.val * rootAverage M D st c x f T)) *
              ∏ e, ENNReal.ofReal (x.val e) ∂positiveLengthMeasure := by
  by_cases h11 : (g, n) = (1,1)
  · have hSum := sum_complexity D st hEuler
    have hgn : WP.complexity g n = 1 := by
      have h := Prod.mk.inj h11
      simp [h.1, h.2, WP.complexity]
    have hCard : D.components ≤ 1 := by
      calc
        D.components = ∑ _ : Fin D.components, (1 : ℕ) := by simp
        _ ≤ ∑ c : Fin D.components, WP.complexity (D.genus c) (D.boundaryCount c) := by
          apply Finset.sum_le_sum
          intro c _
          have h := st c
          unfold WP.Stable WP.complexity at *
          omega
        _ = 1 := hSum.trans hgn
    have hEmpty : (Finset.univ.filter (fun c =>
          (∀ e : Fin r, ∃ b : Fin 2, D.edgeVertex (e, b) = c) ∧
            carrierTypeMatch D c h a k)) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro c _ hc
      exact (Nat.not_lt_of_ge hCard) hc.2.1
    have hZero : actualTypedStarShape A hcA beta D W h a k f T = fun _ => 0 := by
      funext X
      unfold actualTypedStarShape
      dsimp only
      refine (tsum_congr (g := fun _ => (0 : ℝ≥0∞)) ?_).trans (by simp only [tsum_zero])
      intro s
      split_ifs with hIso
      · obtain ⟨I⟩ := hIso
        apply Finset.sum_eq_zero
        intro c hc
        have hm := (Finset.mem_filter.mp hc).2.2
        exact ((Nat.not_lt_of_ge hCard) ((carrierTypeMatch_iso I c h a k).mp hm).1).elim
      · rfl
    rw [hZero, hEmpty]
    simp
  · obtain ⟨F, hF, _⟩ := exists_actual_invariant_star_orbital W₀ Slices M N D st
    obtain ⟨K, hK, hLaw⟩ :=
      ReindexedCut.actual_genuine_child_integration A hcA W₀ Slices D W beta st
      hg hLabels h11 h20 hConnected hEuler
    let selected (c : Fin D.components) := carrierTypeMatch D c h a k
    let scalar (t : CutModuli (W0 := W₀) (D := D) Slices st) :=
      ENNReal.ofReal (starCutOrbitalSumSelected W₀ Slices D st selected F f T t)
    have hF₀ (c) := (hF c).1
    have hFₘ (c) := (hF c).2.1 f T B hf
    have hF_point (c) (hp : ∃ i, i ∉ zeroSlots D c) := ((hF c).2.2 hp).1
    have hF_value (c) (hp : ∃ i, i ∉ zeroSlots D c) := ((hF c).2.2 hp).2
    have hMeas : Measurable scalar :=
      (starCutOrbitalSum_selected_measurable W₀ Slices D st selected F f T hFₘ).ennreal_ofReal
    have hInv : InvariantObservable W₀ Slices D st scalar := by
      intro t u rel
      exact congrArg ENNReal.ofReal (starCutOrbitalSum_selected_relabel W₀ Slices D st M F
        hF₀ hF_point hF_value selected (fun I c => carrierTypeMatch_iso I c h a k) f T t u rel)
    have hActual : trueShapeSum A hcA beta D W W₀ Slices st K scalar =
        actualTypedStarShape A hcA beta D W h a k f T := by
      funext X
      unfold trueShapeSum actualTypedStarShape
      dsimp only
      apply tsum_congr
      intro s
      split_ifs with hi
      · let p : ActualPoint A hcA beta D W := ⟨X,s,hi⟩
        obtain ⟨I, hID⟩ := hK p
        change scalar ⟨actualLengths A hcA beta D W p, K p⟩ = _
        unfold scalar starCutOrbitalSumSelected
        have hnn (c : Fin D.components) (q : PieceTotal W₀ D st c) : 0 ≤ F c f T q :=
          component_nonnegative_of_actual_values W₀ Slices M D st F
            hF₀ hF_point hF_value f T hf₀ c q
        rw [ENNReal.ofReal_sum_of_nonneg (fun c _ => hnn c _)]
        symm
        apply Finset.sum_equiv I.vertexEquiv
        · intro c
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, selected]
          have hs := allIncident_transport I c
          have hb : (∀ e : Fin r, ∃ b : Fin 2, D.edgeVertex (e, b) = I.vertexEquiv c) →
              ∀ e : Fin r, ∃ b : Fin 2,
                (actualDescriptor A hcA beta D W p).edgeVertex (e, b) = c := by
            intro hp
            simpa only [MulticurveCutData.Isomorphism.symm, Equiv.symm_apply_apply] using
              allIncident_transport I.symm (I.vertexEquiv c) hp
          exact and_congr ⟨hs, hb⟩ (carrierTypeMatch_iso I c h a k)
        · intro c hc
          have ht := ((Finset.mem_filter.mp hc).2).2
          have hTag : selected (I.vertexEquiv c) := (carrierTypeMatch_iso I c h a k).mp ht
          have hDegree : degree D (I.vertexEquiv c) = k := hTag.2.2.2
          have hPos : 0 < Fintype.card {q : Fin r × Fin 2 // D.edgeVertex q = I.vertexEquiv c} := by
            change 0 < degree D (I.vertexEquiv c)
            omega
          obtain ⟨q⟩ := Fintype.card_pos_iff.mp hPos
          have hp := (positive_slot_iff_halfside D (I.vertexEquiv c)).mpr ⟨q.val, q.property⟩
          exact congrArg ENNReal.ofReal
            (component_value_is_actual_orbital A hcA W₀ Slices M N D W beta st F hF_point hF_value
              p I c (K p (I.vertexEquiv c)) (hID c) hp f T).symm
      · rfl
    have hMain := hLaw scalar hMeas hInv
    rw [hActual] at hMain
    refine ⟨hMain.1, hMain.2.2.trans ?_⟩
    congr 1
    apply lintegral_congr_ae
    exact Filter.Eventually.of_forall (fun x => by
      dsimp only
      congr 1
      let selectedF (c : Fin D.components) (f : ℝ → ℝ) (T : ℝ) (q : PieceTotal W₀ D st c) :=
        if selected c then F c f T q else 0
      have hm (c) : Measurable (selectedF c f T) := by
        by_cases hc : selected c
        · simp only [selectedF, ite_eq_left hc]; exact hFₘ c
        · simp only [selectedF, ite_eq_right hc]; exact measurable_const
      have hn (c) (q) : 0 ≤ selectedF c f T q := by
        dsimp only [selectedF]
        split
        · exact component_nonnegative_of_actual_values W₀ Slices M D st F
            hF₀ hF_point hF_value f T hf₀ c q
        · exact le_rfl
      have hSum (Y : PieceTuple (G := G) D x.val) :
          starCutOrbitalSumSelected W₀ Slices D st selected F f T ⟨x,Y⟩ =
            starCutOrbitalSum W₀ Slices D st selectedF f T ⟨x,Y⟩ := by
        unfold starCutOrbitalSumSelected starCutOrbitalSum selectedF
        rw [← Finset.sum_filter]
        simp only [Finset.filter_filter, and_comm]
      simp_rw [scalar, hSum]
      rw [full_star_product_lintegral W₀ Slices D st selectedF f T hm hn x]
      have hSet : (Finset.univ.filter (fun c =>
          (∀ e : Fin r, ∃ b : Fin 2, D.edgeVertex (e, b) = c) ∧ carrierTypeMatch D c h a k)) =
        (Finset.univ.filter (fun c => ∀ e : Fin r, ∃ b : Fin 2,
          D.edgeVertex (e, b) = c)).filter selected := by
        simp only [Finset.filter_filter, selected, and_comm]
      conv_rhs => rw [hSet, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro c _
      by_cases ht : selected c
      · have ht' : carrierTypeMatch D c h a k := ht
        simp only [selectedF, ite_eq_left ht, ite_eq_left ht']
        exact root_mass_product W₀ Slices M N D st F hF_value hF₀ c x f T B hf
          (fun d q => component_nonnegative_of_actual_values W₀ Slices M D st F
            hF₀ hF_point hF_value f T hf₀ d q)
      · simp [selectedF, ht, selected] )

end WP.V5.Spectral.TypedCarrier
