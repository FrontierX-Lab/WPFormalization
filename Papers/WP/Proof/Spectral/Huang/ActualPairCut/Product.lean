import Papers.WP.Proof.Spectral.Huang.ActualPairCut.Law
import Papers.WP.Proof.Local.TwoRootWPProduct.FinitePi

/-! Exact actual two-child product integration. Both root WP integrals
are kept, and every other original child contributes its unnormalized
mass once. No positive-volume division or source expectation is assumed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.AHPairCut
open WP.External WP.External.HyperbolicPacking WP.V5.Spectral WP.V5.OrbitalPartition
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.GenuineChildCut WP.V5.CutOrbital
open WP.V5.Stage1

/-- ALL actual eligible ordered pairs factor on the same ORIGINAL finite
product WP measure. Distinct roots are supplied by the actual finite
eligibility predicate; loops, root-root seams and zero WP masses remain. -/
theorem full_pair_product_lintegral
    {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
    {hc:CompleteAmbient A} {SB:SourceBundle A hc} (W0:ClassicalWPSource SB)
    (Slices:ClassicalBorderedSlices W0) {n r:ℕ} (D:MulticurveCutData n r)
    (st:∀c,WP.Stable (D.genus c) (D.boundaryCount c))
    (F:∀c:Fin D.components,(ℝ→ℝ)→ℝ→PieceTotal W0 D st c→ℝ)
    (Mcap:ℕ) (f q:ℝ→ℝ) (T S:ℝ)
    (hf:∀c,Measurable (F c f T)) (hq:∀c,Measurable (F c q S))
    (hfn:∀c z,0≤F c f T z) (hqn:∀c z,0≤F c q S z)
    (x:PositiveLengths r):
    (∫⁻Y:PieceTuple (G:=G) D x.val,
      ENNReal.ofReal (pairCutOrbitalSum W0 Slices D st F Mcap f q T S ⟨x,Y⟩)
        ∂pieceWP (G:=G) D x.val)=
    ∑roots:Fin 2→Fin D.components,if PairCutCover.Eligible D Mcap roots then
      (∏d∈(Finset.univ.erase (roots 0)).erase (roots 1),
        G.wpMeasure (D.genus d) (D.boundaryCount d) (D.boundaryLengths x.val d) univ)*
      (∫⁻Z:G.Moduli (D.genus (roots 0)) (D.boundaryCount (roots 0))
          (D.boundaryLengths x.val (roots 0)),
        ENNReal.ofReal (F (roots 0) f T
          (moduliSlice (pieceReference W0 D st (roots 0)) (cutLengthFace D x (roots 0))
            (((Slices.typeSource _ _ (st (roots 0))).toOriginal _
              (cutLengthFace D x (roots 0)).nonnegative).symm Z)))
          ∂G.wpMeasure (D.genus (roots 0)) (D.boundaryCount (roots 0))
            (D.boundaryLengths x.val (roots 0)))*
      (∫⁻Z:G.Moduli (D.genus (roots 1)) (D.boundaryCount (roots 1))
          (D.boundaryLengths x.val (roots 1)),
        ENNReal.ofReal (F (roots 1) q S
          (moduliSlice (pieceReference W0 D st (roots 1)) (cutLengthFace D x (roots 1))
            (((Slices.typeSource _ _ (st (roots 1))).toOriginal _
              (cutLengthFace D x (roots 1)).nonnegative).symm Z)))
          ∂G.wpMeasure (D.genus (roots 1)) (D.boundaryCount (roots 1))
            (D.boundaryLengths x.val (roots 1))) else 0:=by
  let mu (c:Fin D.components):Measure
      (G.Moduli (D.genus c) (D.boundaryCount c) (D.boundaryLengths x.val c)):=
    G.wpMeasure (D.genus c) (D.boundaryCount c) (D.boundaryLengths x.val c)
  let (c:Fin D.components):IsFiniteMeasure (mu c):=⟨by
    exact lt_top_iff_ne_top.mpr
      (G.finite_volume _ _ _ (st c) (cutLengthFace D x c).nonnegative)⟩
  let value (c:Fin D.components) (f0:ℝ→ℝ) (T0:ℝ)
      (Z:G.Moduli (D.genus c) (D.boundaryCount c) (D.boundaryLengths x.val c)):=
    F c f0 T0 (moduliSlice (pieceReference W0 D st c) (cutLengthFace D x c)
      (((Slices.typeSource _ _ (st c)).toOriginal _ (cutLengthFace D x c).nonnegative).symm Z))
  have hmf (c:Fin D.components):Measurable (fun Z=>ENNReal.ofReal (value c f T Z)):=
    ((hf c).comp ((measurable_moduliSlice _ _).comp
      ((Slices.typeSource _ _ (st c)).toOriginal _ (cutLengthFace D x c).nonnegative).symm.measurable)).ennreal_ofReal
  have hmq (c:Fin D.components):Measurable (fun Z=>ENNReal.ofReal (value c q S Z)):=
    ((hq c).comp ((measurable_moduliSlice _ _).comp
      ((Slices.typeSource _ _ (st c)).toOriginal _ (cutLengthFace D x c).nonnegative).symm.measurable)).ennreal_ofReal
  let term (roots:Fin 2→Fin D.components) (Y:PieceTuple (G:=G) D x.val):ℝ≥0∞:=
    if PairCutCover.Eligible D Mcap roots then
      ENNReal.ofReal (value (roots 0) f T (Y (roots 0)))*
        ENNReal.ofReal (value (roots 1) q S (Y (roots 1))) else 0
  have hm (roots:Fin 2→Fin D.components):Measurable (term roots):=by
    dsimp only [term]
    split_ifs
    · exact ((hmf (roots 0)).comp (measurable_pi_apply (roots 0))).mul
        ((hmq (roots 1)).comp (measurable_pi_apply (roots 1)))
    · exact measurable_const
  have he (Y:PieceTuple (G:=G) D x.val):
      ENNReal.ofReal (pairCutOrbitalSum W0 Slices D st F Mcap f q T S ⟨x,Y⟩)=
        ∑roots:Fin 2→Fin D.components,term roots Y:=by
    unfold pairCutOrbitalSum
    rw [ENNReal.ofReal_sum_of_nonneg]
    · apply Finset.sum_congr rfl
      intro roots _hroots
      by_cases hroot:PairCutCover.Eligible D Mcap roots
      · simp only [term,hroot,ite_true]
        exact ENNReal.ofReal_mul (hfn (roots 0) _)
      · simp only [term,hroot,ite_false,ENNReal.ofReal_zero]
    · intro roots _hroots
      split_ifs
      · exact mul_nonneg (hfn (roots 0) _) (hqn (roots 1) _)
      · exact le_refl 0
  change (∫⁻Y:PieceTuple (G:=G) D x.val,
    ENNReal.ofReal (pairCutOrbitalSum W0 Slices D st F Mcap f q T S ⟨x,Y⟩)
      ∂Measure.pi mu)=
    ∑roots:Fin 2→Fin D.components,if PairCutCover.Eligible D Mcap roots then
      (∏d∈(Finset.univ.erase (roots 0)).erase (roots 1),mu d univ)*
      (∫⁻Z,ENNReal.ofReal (value (roots 0) f T Z) ∂mu (roots 0))*
      (∫⁻Z,ENNReal.ofReal (value (roots 1) q S Z) ∂mu (roots 1)) else 0
  rw [lintegral_congr_ae (Filter.Eventually.of_forall he),
    lintegral_finsetSum (μ:=Measure.pi mu) Finset.univ (f:=term) (fun roots _=>hm roots)]
  apply Finset.sum_congr rfl
  intro roots _hroots
  by_cases hroot:PairCutCover.Eligible D Mcap roots
  · simp only [term,hroot,ite_true]
    have h01:roots 0≠roots 1:=fun hh=>Fin.zero_ne_one (hroot.1 hh)
    exact PairWPProduct.lintegral_fin_pi_two mu (roots 0) (roots 1) h01
      _ _ (hmf (roots 0)) (hmq (roots 1))
  · simp only [term,hroot,ite_false,lintegral_zero]

end WP.V5.AHPairCut
