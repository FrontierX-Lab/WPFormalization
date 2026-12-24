import Papers.WP.Proof.Local.GenuineCutModuli.NonemptyAllSignatures
import Papers.WP.Proof.External.GenuineMarkedLengthCut

/-! Marked length integrals for nonempty cuts of all stable signatures. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w

open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators
namespace WP.V5.Stage1.TrueCutClassical

open Set MeasureTheory WP.External WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.Joint
open WP.Geometry.HyperbolicCusps WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Stage1.TrueCutRecording WP.V5.GenuineChildCut WP.V5.Stage1.BoundedCarrierCount

set_option maxHeartbeats 3300000 in
-- The observable and the product measure are both indexed by actual cut lengths.
/-- Integrate the child moduli over a fixed nonempty ordered cut, retaining the
physical Jacobian and the full orientation-stabilizer coefficient. -/
theorem marked_length_cut_nonempty_all_signatures
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G}
    (A : AmbientRealization H) (hcA : CompleteAmbient A)
    {S : SourceBundle A hcA} (W0 : ClassicalWPSource S) (Slices : ClassicalBorderedSlices W0)
    {g n : ℕ}
    (β : ∀ X : G.Moduli g n (fun _ => 0), Fin n ≃ ParabolicCuspClass
      (WP.V5.Stage1.CoherentLift.chosenSourceLift (A.model g n X).surface).group)
    (hg : WP.Stable g n) (hLabels : SourceLabelsAgree A hcA β W0 hg)
    {r : ℕ} (i₀ : Fin r) (D : MulticurveCutData n r)
    (st : ∀ c, WP.Stable (D.genus c) (D.boundaryCount c))
    (hConnected : D.ConnectedWithin Finset.univ)
    (hEuler : (∑ c, D.genus c) + r + 1 = g + D.components)
    (W : ℝ) (F : (Fin r → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    Measurable (trueShapeLengthSum A hcA β D W F) ∧
    (∫⁻ X, trueShapeLengthSum A hcA β D W F X ∂G.wpMeasure g n (fun _ => 0)) =
      (D.orientationStabilizerIndex : ℝ≥0∞)⁻¹ *
        ∫⁻ x in {x : Fin r → ℝ | ∀ e, 0 < x e ∧ x e ≤ W},
          F x * ENNReal.ofReal (D.volumeProduct G x) * ∏ e, ENNReal.ofReal (x e) := by
  classical
  obtain ⟨K, hK⟩ := WP.V5.ReindexedCut.exists_actual_pointwise_family
    A hcA W0 Slices D W β st hg
  have hLaw := actual_nonempty_cut_disintegration_all_signatures A hcA W0 Slices D st hg
    i₀ β W hLabels hConnected hEuler K hK
  let Ψ : CutModuli (W0:=W0) (D:=D) Slices st → ℝ≥0∞ := fun t => F t.1.val
  have hMeas : Measurable Ψ := by
    exact hF.comp (measurable_fst.comp (comap_measurable (cutModuliToTotal W0 Slices D st)))
  have hInv : InvariantObservable W0 Slices D st Ψ := fun _ _ h => congrArg F h.1
  obtain ⟨hCount, _, hInt⟩ := hLaw Ψ hMeas hInv
  have hEq : trueShapeSum A hcA β D W W0 Slices st K Ψ =
      trueShapeLengthSum A hcA β D W F := by
    funext X
    unfold trueShapeSum trueShapeLengthSum
    apply tsum_congr
    intro σ
    split_ifs <;> rfl
  rw [hEq] at hCount hInt
  refine ⟨hCount, hInt.trans ?_⟩
  congr 1
  have hProduct (x : PositiveLengths r) : pieceWP (G := G) D x.val univ =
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
      (∫⁻ Y : PieceTuple (G := G) D x.val, Ψ ⟨x, Y⟩ ∂pieceWP (G := G) D x.val) =
        F x.val * ENNReal.ofReal (D.volumeProduct G x.val) := by
    change (∫⁻ _ : PieceTuple (G := G) D x.val, F x.val ∂pieceWP (G := G) D x.val) = _
    rw [lintegral_const, hProduct]
  simp_rw [hInner]
  exact positive_length_box_lintegral_eq r W
    (fun x => F x * ENNReal.ofReal (D.volumeProduct G x) * ∏ e, ENNReal.ofReal (x e))

end WP.V5.Stage1.TrueCutClassical
