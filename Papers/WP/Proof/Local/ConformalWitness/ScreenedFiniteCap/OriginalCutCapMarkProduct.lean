import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalIntrinsicCapTest

/-! The exact marked child measure in the original physical one-waist cut. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped MatrixGroups ENNReal BigOperators
universe u v w

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.FN WP.V5.Local.Joint WP.V5.Local.CutSlot WP.V5.GenuineChildCut
open WP.V5.Local.BorderedWP WP.V5.ActualSupportRegularity
open WP.V5.ActualCutFibres WP.V5.BoundaryRelabelProposal.Actual
open WP.V5.Local.ConformalWitness.FiniteCuspCap

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W : ClassicalWPSource SB) (S : ClassicalBorderedSlices W)

local notation "CoreGroup" =>
  {Γ : SurfaceGroup // (interior (CoreCover.coreDomain Γ.val.group)).Nonempty}

set_option maxHeartbeats 1500000 in
-- The source test and marked kernel use the same reindexed boundary vector.
open scoped Classical in
private theorem cap_test_mark_mass_reindexed
    (k : ℕ) (hStable : WP.Stable 0 (k + 1))
    (capKernel : JointBorderedTypeSource (S.typeSource 0 (k + 1) hStable) (oneWaistFace k))
    (test : CoreGroup → ℝ≥0∞)
    (hInvariant : ∀ Γ Δ q, Γ.val.val.group.map (MulAut.conj q).toMonoidHom = Δ.val.val.group →
      test Γ = test Δ)
    (hTest : Measurable test)
    {g₀ n₀ : ℕ} (st₀ : WP.Stable g₀ n₀) (hg₀ : g₀ = 0) (hn₀ : n₀ = k + 1)
    (L : LengthFace (k + 1) (oneWaistFace k))
    (U : Fin n₀ → ℝ) (hU : ∀ i, 0 ≤ U i)
    (e : Fin (k + 1) ≃ Fin n₀) (he : U ∘ e = L.val) :
    let ref := (W.typeData 0 (k + 1) hStable).referencePeripheral
    (∫⁻ Y : G.Moduli g₀ n₀ U,
      sameGScalar (W.typeData g₀ n₀ st₀) (S.typeSource g₀ n₀ st₀) test hInvariant U hU Y
      ∂G.wpMeasure g₀ n₀ U) =
      ∫⁻ X, totalModuliScalar ref test hInvariant (oneWaistFace k) X ∂capKernel.kernel L := by
  subst g₀
  subst n₀
  exact actual_cap_cut_test_lintegral_eq_mark_mass W S hStable test hInvariant capKernel
    hTest L U hU e he

set_option maxHeartbeats 1500000 in
-- The cut-off child product transports the actual marked WP measure.
open scoped Classical in
/-- The physical one-waist product uses the exact intrinsic complement
mass on the same labelled cap fibre. Every exterior WP mass is kept. -/
theorem actual_one_edge_cutOffFricke_child_product_eq_mark_mass
    {n : ℕ} (D : MulticurveCutData n 1)
    (st : ∀ c, WP.Stable (D.genus c) (D.boundaryCount c))
    (x : PositiveLengths 1) (c : Fin D.components) (hc₀ : D.genus c = 0)
    (lab : Fin 1 ≃ CarrierSide D c)
    (hStable : WP.Stable 0 (cuspCount D c + 1))
    (capKernel : JointBorderedTypeSource (S.typeSource 0 (cuspCount D c + 1) hStable)
      (oneWaistFace (cuspCount D c)))
    (σ : Set (TotalModuli (W.typeData 0 (cuspCount D c + 1) hStable).referencePeripheral
      (oneWaistFace (cuspCount D c))))
    {m : ℕ} (b : Fin m → Deck (W.typeData 0 (cuspCount D c + 1) hStable).reference.val)
    (hb : Subgroup.closure (range b) = ⊤) (hσ : MeasurableSet σ) :
    let k := cuspCount D c
    let ref := (W.typeData 0 (k + 1) hStable).referencePeripheral
    (∫⁻ Y : PieceTuple (G:=G) D x.val, cutOffIntrinsicFrickeScreen ref σ W S D st c ⟨x, Y⟩
      ∂pieceWP (G:=G) D x.val) =
      (∏ i ∈ Finset.univ.erase c,
        G.wpMeasure (D.genus i) (D.boundaryCount i) (D.boundaryLengths x.val i) univ) *
        ∫⁻ X, totalModuliScalar ref (offIntrinsicFrickeScreen ref σ)
          (offIntrinsicFrickeScreen_conjugate ref σ) (oneWaistFace k) X
            ∂capKernel.kernel (oneWaistLengthFace k x) := by
  dsimp only
  let k := cuspCount D c
  let ref := (W.typeData 0 (k + 1) hStable).referencePeripheral
  let U := D.boundaryLengths x.val c
  let e := cuspFirstOrdering D c lab
  have hCount : D.boundaryCount c = k + 1 := by
    simpa only [Fintype.card_fin] using (Fintype.card_congr e).symm
  have he : U ∘ e = (oneWaistLengthFace k x).val := by
    have hx : (fun i => x.val (edgeOf D c lab i)) = x.val :=
      funext fun i => congrArg x.val (Subsingleton.elim _ i)
    rw [show U ∘ e = _ from boundary_lengths_cusp_first D c lab x.val, hx]
    rfl
  rw [cutOffIntrinsicFrickeScreen_lintegral_pieceWP ref σ W S D st b hb hσ c x]
  exact congrArg (_ * ·)
    (cap_test_mark_mass_reindexed W S k hStable capKernel (offIntrinsicFrickeScreen ref σ)
      (offIntrinsicFrickeScreen_conjugate ref σ) (measurable_offIntrinsicFrickeScreen ref σ b hb hσ)
      (st c) hc₀ hCount (oneWaistLengthFace k x) U (cutLengthFace D x c).nonnegative e he)

set_option maxHeartbeats 1500000 in
-- The cut-on child product reindexes the finite family of actual cut pieces.
open scoped Classical in
/-- Exact original accepted mark mass in the physical one-waist child
product, with the same isometry-saturated Fricke mask as the root count. -/
theorem actual_one_edge_cutOnFricke_child_product_eq_mark_mass
    {n : ℕ} (D : MulticurveCutData n 1)
    (st : ∀ c, WP.Stable (D.genus c) (D.boundaryCount c))
    (x : PositiveLengths 1) (c : Fin D.components) (hc₀ : D.genus c = 0)
    (lab : Fin 1 ≃ CarrierSide D c)
    (hStable : WP.Stable 0 (cuspCount D c + 1))
    (capKernel : JointBorderedTypeSource (S.typeSource 0 (cuspCount D c + 1) hStable)
      (oneWaistFace (cuspCount D c)))
    (σ : Set (TotalModuli (W.typeData 0 (cuspCount D c + 1) hStable).referencePeripheral
      (oneWaistFace (cuspCount D c))))
    {m : ℕ} (b : Fin m → Deck (W.typeData 0 (cuspCount D c + 1) hStable).reference.val)
    (hb : Subgroup.closure (range b) = ⊤) (hσ : MeasurableSet σ) :
    let k := cuspCount D c
    let ref := (W.typeData 0 (k + 1) hStable).referencePeripheral
    (∫⁻ Y : PieceTuple (G:=G) D x.val,
      if cutOffIntrinsicFrickeScreen ref σ W S D st c ⟨x, Y⟩ = 0 then (1 : ℝ≥0∞) else 0
        ∂pieceWP (G:=G) D x.val) =
      (∏ i ∈ Finset.univ.erase c,
        G.wpMeasure (D.genus i) (D.boundaryCount i) (D.boundaryLengths x.val i) univ) *
        ∫⁻ X, if totalModuliScalar ref (offIntrinsicFrickeScreen ref σ)
          (offIntrinsicFrickeScreen_conjugate ref σ) (oneWaistFace k) X = 0 then (1 : ℝ≥0∞) else 0
            ∂capKernel.kernel (oneWaistLengthFace k x) := by
  dsimp only
  let k := cuspCount D c
  let ref := (W.typeData 0 (k + 1) hStable).referencePeripheral
  let reff := pieceReference W D st c
  let B := W.typeData (D.genus c) (D.boundaryCount c) (st c)
  let P₁ := S.typeSource (D.genus c) (D.boundaryCount c) (st c)
  let src := cutLengthFace D x c
  let U := D.boundaryLengths x.val c
  let e := cuspFirstOrdering D c lab
  let off := offIntrinsicFrickeScreen ref σ
  let hOff := offIntrinsicFrickeScreen_conjugate ref σ
  let φ (Γ : CoreGroup) : ℝ≥0∞ := if off Γ = 0 then 1 else 0
  have hφ (Γ Δ : CoreGroup) (q : PSL2)
      (hq : Γ.val.val.group.map (MulAut.conj q).toMonoidHom = Δ.val.val.group) : φ Γ = φ Δ := by
    exact congrArg (fun u : ℝ≥0∞ => if u = 0 then 1 else 0) (hOff Γ Δ q hq)
  have hMeasφ : Measurable φ :=
    Measurable.ite (measurableSet_eq_fun (measurable_offIntrinsicFrickeScreen ref σ b hb hσ)
      measurable_const) measurable_const measurable_const
  let ψ := sameGScalar B P₁ φ hφ U src.nonnegative
  have hψ : Measurable ψ := by
    have hTotal := totalScalar_measurable_of_quotient_borel reff φ hφ hMeasφ (zeroSlots D c)
      (totalQuotientBorel_of_classical _ _)
    have hMeas := (hTotal.comp (measurable_moduliSlice reff src)).comp
      (P₁.toOriginal U src.nonnegative).symm.measurable
    change Measurable (fun y => moduliScalar reff φ hφ src.val
      ((P₁.toOriginal U src.nonnegative).symm y))
    simpa only [Function.comp_def, totalModuliScalar_moduliSlice] using hMeas
  have hSlice (Y : PieceTuple (G:=G) D x.val) :
      (if cutOffIntrinsicFrickeScreen ref σ W S D st c ⟨x, Y⟩ = 0 then (1 : ℝ≥0∞) else 0) =
        ψ (Y c) := by
    let y := (P₁.toOriginal U src.nonnegative).symm (Y c)
    change (if totalModuliScalar reff off hOff (zeroSlots D c) (moduliSlice reff src y) = 0
      then (1 : ℝ≥0∞) else 0) = moduliScalar reff φ hφ U y
    rw [totalModuliScalar_moduliSlice]
    induction y using Quot.inductionOn with
    | h ρ => rfl
  let μ (i : Fin D.components) := G.wpMeasure
    (D.genus i) (D.boundaryCount i) (D.boundaryLengths x.val i)
  let (i : Fin D.components) : IsFiniteMeasure (μ i) :=
    ⟨(G.finite_volume _ _ _ (st i) (cutLengthFace D x i).nonnegative).lt_top⟩
  have hCount : D.boundaryCount c = k + 1 := by
    simpa only [Fintype.card_fin] using (Fintype.card_congr e).symm
  have he : U ∘ e = (oneWaistLengthFace k x).val := by
    have hx : (fun i => x.val (edgeOf D c lab i)) = x.val :=
      funext fun i => congrArg x.val (Subsingleton.elim _ i)
    rw [show U ∘ e = _ from boundary_lengths_cusp_first D c lab x.val, hx]
    rfl
  have hOn (X : TotalModuli ref (oneWaistFace k)) :
      totalModuliScalar ref φ hφ (oneWaistFace k) X =
        (if totalModuliScalar ref off hOff (oneWaistFace k) X = 0 then (1 : ℝ≥0∞) else 0) := by
    induction X using Quot.inductionOn with
    | h ρ => rfl
  rw [lintegral_congr hSlice]
  change (∫⁻ Y : PieceTuple (G:=G) D x.val, ψ (Y c) ∂Measure.pi μ) = _
  rw [← lintegral_map hψ (measurable_pi_apply c), Measure.pi_map_eval,
    lintegral_smul_measure, smul_eq_mul]
  refine congrArg (_ * ·) ?_
  exact (cap_test_mark_mass_reindexed W S k hStable capKernel φ hφ hMeasφ (st c)
    hc₀ hCount (oneWaistLengthFace k x) U src.nonnegative e he).trans (lintegral_congr hOn)

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
