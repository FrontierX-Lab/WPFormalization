import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningFixedCapCutMean
import Papers.WP.Proof.External.GenuineMarkedLengthCut

/-! Compare the Q.7 attachment mean with the actual unweighted original
one-waist candidate count on the same genus, labels, and length cutoff. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Classical BigOperators

namespace WP.V5.Stage1.PruningAttachment

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Local.Joint
open WP.V5.Local.BorderedSource WP.V5.Local.BorderedWP WP.V5.Local.FN
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.V5.GenuineChildCut
open WP.V5.Local.CutSlot WP.V5.ActualCutFibres
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.BoundedCarrierCount
open WP.V5.Spectral WP.V5.Spectral.PlanarCutoffs
open WP.Geometry.HyperbolicCusps

universe u v w

local notation "CoreGroup" => {Γ : SurfaceGroup // (interior (CoreCover.coreDomain Γ.val.group)).Nonempty}

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc} {W : ClassicalWPSource SB}
  {M : HuangBorderedModuliFamily.{u,v,w} G}

private theorem genuine_one_waist_product_mass_eq_shape_count
    (S : ClassicalBorderedSlices W) {g n : ℕ}
    (D : MulticurveCutData n 1) (st : ∀ c, Stable (D.genus c) (D.boundaryCount c))
    (d : ℝ) (β : ∀ X : G.Moduli g n (fun _ => 0),
      Fin n ≃ ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)
    (hg : Stable g n) (hβ : SourceLabelsAgree A hc β W hg)
    (h11 : (g,n) ≠ (1,1)) (h20 : (g,n) ≠ (2,0))
    (hConn : D.ConnectedWithin Finset.univ)
    (hEuler : (∑ c, D.genus c) + 1 + 1 = g + D.components) :
    ((D.orientationStabilizerIndex : ℝ≥0∞)⁻¹ *
      ∫⁻ x : PositiveLengths 1 in {x | ∀ e, x.val e ≤ d},
        (∏ j, G.wpMeasure (D.genus j) (D.boundaryCount j) (D.boundaryLengths x.val j) univ) *
          ∏ e, ENNReal.ofReal (x.val e) ∂positiveLengthMeasure) =
      ∫⁻ X, trueShapeLengthSum A hc β D d (fun _ => 1) X ∂G.wpMeasure g n (fun _ => 0) := by
  obtain ⟨_,hL⟩ := TrueCutClassical.genuine_marked_length_cut A hc W S β hg
    hβ h11 h20 1 D st hConn hEuler d (fun _ => 1) measurable_const
  rw [hL]
  apply congrArg ((D.orientationStabilizerIndex : ℝ≥0∞)⁻¹ * ·)
  simp only [one_mul]
  rw [←positive_length_box_lintegral_eq 1 d
    (fun y => ENNReal.ofReal (D.volumeProduct G y) * ∏ e, ENNReal.ofReal (y e))]
  apply lintegral_congr
  intro x
  apply congrArg (· * ∏ e, ENNReal.ofReal (x.val e))
  unfold MulticurveCutData.volumeProduct wpVolume
  rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
  exact Finset.prod_congr rfl (fun i _ =>
    (ENNReal.ofReal_toReal (G.finite_volume _ _ _ (st i) (cutLengthFace D x i).nonnegative)).symm)

theorem original_fixed_cap_attachment_count_mean_le_uniform
    (N : ClassicalBorderedWPSource W M)
    (I : ∀ (a k : ℕ) (st : Stable 0 (a+k+1)),
      ClassicalFixedPositivePlanarOrbitIntegration (a := a) (l := k) (N.slices.typeSource 0 (a+k+1) st))
    (hCap : ClosedPlanarBoundaryCapping) :
    ∃ C : ℝ, 0 < C ∧ ∀ {g n : ℕ}
      (D : MulticurveCutData n 1) (st : ∀ c, Stable (D.genus c) (D.boundaryCount c))
      (c : Fin D.components) (hPlanar : D.genus c = 0)
      (hUnique : ∀ j, D.genus j = D.genus c → j = c)
      (lab : Fin 1 ≃ CarrierSide D c) (hk : 2 ≤ cuspCount D c)
      (hs : Stable 0 (cuspCount D c + 1)) (d : ℝ), d ≤ 1 →
      ∀ (β : ∀ X : G.Moduli g n (fun _ => 0),
        Fin n ≃ ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)
        (hg : Stable g n) (hβ : SourceLabelsAgree A hc β W hg),
        (g,n) ≠ (1,1) → (g,n) ≠ (2,0) →
        D.ConnectedWithin Finset.univ → (∑ j, D.genus j) + 1 + 1 = g + D.components →
    ∃ (f : CoreGroup → ℝ≥0∞)
      (hfConj : ∀ Γ Δ q, Γ.val.val.group.map (MulAut.conj q).toMonoidHom = Δ.val.val.group → f Γ = f Δ)
      (F : ∀ p : ActualPoint A hc β D d, PieceTuple (G := G) D (actualLengths A hc β D d p).val),
      let k := cuspCount D c
      let Ψ := cutIntrinsicNumericTest W N.slices D st f hfConj c
      PointwiseReindexedFamily A hc β D d W N.slices st F ∧
      (∀ (L : ℝ) (hL : 0 < L)
        (ρ : MarkedRepresentation (W.typeData 0 (k+1) hs).referencePeripheral
          (carrierBoundaryLengths k (fun _ : Fin 1 => L))),
        f (representedCoreGroup _ _ ρ) =
          nativeFixedCapAttachmentMajorant M k hs L hL d
            (nativeSourcePoint N.slices 0 k 1 hs (fun _ => L) (fun _ => hL) ρ)) ∧
      Measurable (trueShapeSum A hc β D d W N.slices st F Ψ) ∧
      (∫⁻ X, trueShapeSum A hc β D d W N.slices st F Ψ X ∂wpProbability G g n) ≤
        ENNReal.ofReal (C*d) *
          ∫⁻ X, trueShapeLengthSum A hc β D d (fun _ => 1) X ∂wpProbability G g n := by
  obtain ⟨C,hC,hBound⟩ := original_fixed_cap_attachment_cut_mean_le_uniform N I hCap
  refine ⟨C,hC,?_⟩
  intro g n D st c hPlanar hUnique lab hk hs d hd β hg hβ h11 h20 hConn hEuler
  obtain ⟨f,hfConj,F,hF,hRead,hMeas,hMean⟩ :=
    hBound D st c hPlanar hUnique lab hk hs d hd β hg hβ h11 h20 hConn hEuler
  refine ⟨f,hfConj,F,hF,hRead,hMeas,?_⟩
  rw [genuine_one_waist_product_mass_eq_shape_count N.slices D st d β hg hβ h11 h20 hConn hEuler]
    at hMean
  simp only [wpProbability,lintegral_smul_measure,smul_eq_mul]
  rw [mul_left_comm (ENNReal.ofReal (C*d))]
  exact mul_le_mul' le_rfl hMean

end WP.V5.Stage1.PruningAttachment
