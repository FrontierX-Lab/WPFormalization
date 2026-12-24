import Papers.WP.Proof.Local.ActualSourceCuspLabels
import Papers.WP.Proof.Local.GenuineCutFamily.ClassicalConsumer
import Papers.WP.Proof.Local.BoundedCarrierCounting.PositiveLengths

/-! The original marked length law is now a consequence of the registered
full child-cut disintegration. The observable forgets only the child moduli,
whose literal product WP mass is integrated exactly. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open scoped UpperHalfPlane MatrixGroups ENNReal Classical BigOperators
namespace WP.V5.Stage1.TrueCutClassical
open Set MeasureTheory WP.External WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.Joint
open WP.Geometry.HyperbolicCusps WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Stage1.TrueCutRecording WP.V5.GenuineChildCut WP.V5.Stage1.BoundedCarrierCount
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}

/-- Genuine ordered unoriented multicurve length integration, with the
same frozen statement as the original Mirzakhani input. It is derived
from the more general approved marked child-cut disintegration. -/
theorem genuine_marked_length_cut
    (A : AmbientRealization H) (hcA : CompleteAmbient A)
    {S : SourceBundle A hcA} (W0 : ClassicalWPSource S) (Slices : ClassicalBorderedSlices W0)
    {g n : ℕ}
    (β : ∀X : G.Moduli g n (fun _=>0),Fin n≃ParabolicCuspClass
      (WP.V5.Stage1.CoherentLift.chosenSourceLift (A.model g n X).surface).group)
    (hg : WP.Stable g n) : GenuineLengthCutIntegrationTarget A hcA β W0 Slices hg := by
  classical
  intro hLabels h11 h20 r D st hConnected hEuler W F hF
  obtain ⟨K,_,hLaw⟩ := WP.V5.ReindexedCut.actual_genuine_child_integration
    A hcA W0 Slices D W β st hg hLabels h11 h20 hConnected hEuler
  let Ψ : CutModuli (W0:=W0) (D:=D) Slices st → ℝ≥0∞ := fun t => F t.1.val
  have hMeas : Measurable Ψ := by
    exact hF.comp (measurable_fst.comp (comap_measurable (cutModuliToTotal W0 Slices D st)))
  have hInv : InvariantObservable W0 Slices D st Ψ := fun _ _ h => congrArg F h.1
  obtain ⟨hCount,_,hInt⟩ := hLaw Ψ hMeas hInv
  have hEq : trueShapeSum A hcA β D W W0 Slices st K Ψ = trueShapeLengthSum A hcA β D W F := by
    funext X
    unfold trueShapeSum trueShapeLengthSum
    apply tsum_congr
    intro σ
    split_ifs <;> rfl
  rw [hEq] at hCount hInt
  refine ⟨hCount,hInt.trans ?_⟩
  congr 1
  have hProduct (x : PositiveLengths r) : pieceWP (G:=G) D x.val univ =
      ENNReal.ofReal (D.volumeProduct G x.val) := by
    let μ i := G.wpMeasure (D.genus i) (D.boundaryCount i) (D.boundaryLengths x.val i)
    let _ : ∀ i, IsFiniteMeasure (μ i) := fun i =>
      ⟨lt_top_iff_ne_top.mpr (G.finite_volume _ _ _ (st i) (cutLengthFace D x i).nonnegative)⟩
    change (Measure.pi μ) univ = _
    rw [Measure.pi_univ]
    unfold MulticurveCutData.volumeProduct wpVolume
    rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
    exact Finset.prod_congr rfl (fun i _ => (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm)
  have hInner (x : PositiveLengths r) :
      (∫⁻ Y : PieceTuple (G:=G) D x.val, Ψ ⟨x,Y⟩ ∂pieceWP (G:=G) D x.val) =
        F x.val * ENNReal.ofReal (D.volumeProduct G x.val) := by
    change (∫⁻ _ : PieceTuple (G:=G) D x.val, F x.val ∂pieceWP (G:=G) D x.val) = _
    rw [lintegral_const,hProduct]
  simp_rw [hInner]
  exact positive_length_box_lintegral_eq r W
    (fun x => F x * ENNReal.ofReal (D.volumeProduct G x) * ∏ e, ENNReal.ofReal (x e))

/-- Genuine marked length integration on the coherent lift certified by
the original WP source. Its physical windows, cusp labels, orientation
factor, child volumes and edge Jacobians agree with the original law. -/
theorem genuine_marked_length_cut_on_wp_lift
    (A : AmbientRealization H) (hcA : CompleteAmbient A)
    {S : SourceBundle A hcA} (W0 : ClassicalWPSource S) (Slices : ClassicalBorderedSlices W0)
    {g n : ℕ}
    (β : ∀ X : G.Moduli g n (fun _ => 0), Fin n ≃ ParabolicCuspClass
      (WP.V5.Stage1.CoherentLift.chosenAmbientWPLift W0 g n X).group)
    (hg : WP.Stable g n)
    (hLabels : WP.V5.SourceCuspLabels.SourceLabelsAgreeAtLift A hcA W0
      (WP.V5.Stage1.CoherentLift.chosenAmbientWPLift W0 g n) β hg)
    (h11 : (g, n) ≠ (1, 1)) (h20 : (g, n) ≠ (2, 0))
    (r : ℕ) (D : MulticurveCutData n r)
    (hStable : ∀ c, WP.Stable (D.genus c) (D.boundaryCount c))
    (hConnected : D.ConnectedWithin Finset.univ)
    (hEuler : (∑ c, D.genus c) + r + 1 = g + D.components)
    (W : ℝ) (F : (Fin r → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    let lift := WP.V5.Stage1.CoherentLift.chosenAmbientWPLift W0 g n
    let f (X : G.Moduli g n (fun _ => 0)) :=
      ∑' σ : {σ : Window (A.model g n X) r W //
          Nonempty ((descriptor (A.model g n X) (hcA g n X) (lift X) (β X) σ).Isomorphism D)},
        F (actualLengthsAtLift A hcA lift β D W ⟨X, σ⟩).val
    Measurable f ∧
      (∫⁻ X, f X ∂G.wpMeasure g n (fun _ => 0)) =
        (D.orientationStabilizerIndex : ℝ≥0∞)⁻¹ *
          ∫⁻ x in {x : Fin r → ℝ | ∀ e, 0 < x e ∧ x e ≤ W},
            F x * ENNReal.ofReal (D.volumeProduct G x) * ∏ e, ENNReal.ofReal (x e) := by
  intro lift f
  have hReadout : f = trueShapeLengthSum A hcA β D W F := by
    funext X
    let C : Set (Window (A.model g n X) r W) :=
      {σ | Nonempty ((descriptor (A.model g n X) (hcA g n X) (lift X) (β X) σ).Isomorphism D)}
    let weight (σ : Window (A.model g n X) r W) := F (fun e => (A.model g n X).curves.length (σ.val e))
    change (∑' σ : C, weight σ.val) = _
    rw [tsum_subtype C weight]
    rfl
  rw [hReadout]
  exact genuine_marked_length_cut A hcA W0 Slices β hg
    hLabels h11 h20 r D hStable hConnected hEuler W F hF

end WP.V5.Stage1.TrueCutClassical
