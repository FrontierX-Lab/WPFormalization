import Papers.WP.Proof.Local.TwoRootWPProduct.Coordinate

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Stage1.PairWPProduct
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.CutSupport WP.V5.GenuineChildCut WP.V5.ActualSupportFunctor WP.V5.ActualSupportRegularity
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H} {hcA : CompleteAmbient A}
  {SB : SourceBundle A hcA} (W0 : ClassicalWPSource SB) (S0 : ClassicalBorderedSlices W0)
  {n r : ℕ} (D : MulticurveCutData n r) (st : ∀c,WP.Stable (D.genus c) (D.boundaryCount c))


/-- The actual one-coordinate NN root WP functional, with the ORIGINAL
complete boundary order. No cusp-first or slot permutation is assumed. -/
def componentWPIntegral (R : ℝ) (j : ℕ) (f : (Fin j→PSL2)→ℝ≥0∞) (hf : Measurable f)
    (x : PositiveLengths r) (c : Fin D.components) : ℝ≥0∞:=
  ∫⁻Y,componentSliceFibre W0 S0 D st R j f hf x c Y
    ∂G.wpMeasure (D.genus c) (D.boundaryCount c) (D.boundaryLengths x.val c)

/-- Genuine TWO distinct-coordinate extraction from the literal full
pieceWP product. Every OTHER component mass occurs ONCE; no probability,
independence or factorization result is supplied as an assumption. -/
theorem actual_two_component_WP_product (R S : ℝ) (j k : ℕ)
    (f : (Fin j→PSL2)→ℝ≥0∞) (hf : Measurable f)
    (q : (Fin k→PSL2)→ℝ≥0∞) (hq : Measurable q)
    (x : PositiveLengths r) (c d : Fin D.components) (hcd : c≠d) :
    (∫⁻Y : PieceTuple (G:=G) D x.val,
      componentFibre W0 S0 D st R j f hf c ⟨x,Y⟩*
        componentFibre W0 S0 D st S k q hq d ⟨x,Y⟩ ∂pieceWP (G:=G) D x.val)=
      (∏v∈(Finset.univ.erase c).erase d,
        G.wpMeasure (D.genus v) (D.boundaryCount v) (D.boundaryLengths x.val v) univ)*
        componentWPIntegral W0 S0 D st R j f hf x c*
        componentWPIntegral W0 S0 D st S k q hq x d:=by
  let mu:=fun v : Fin D.components=>
    G.wpMeasure (D.genus v) (D.boundaryCount v) (D.boundaryLengths x.val v)
  let (v : Fin D.components) : IsFiniteMeasure (mu v):=
    ⟨lt_top_iff_ne_top.mpr (G.finite_volume _ _ _ (st v) (cutLengthFace D x v).nonnegative)⟩
  exact lintegral_fin_pi_two mu c d hcd
    (componentSliceFibre W0 S0 D st R j f hf x c)
    (componentSliceFibre W0 S0 D st S k q hq x d)
    (measurable_componentSliceFibre W0 S0 D st R j f hf x c)
    (measurable_componentSliceFibre W0 S0 D st S k q hq x d)

/-- Full actual eligible root-pair WP integrand, exactly factorized into
two independent root functionals and every remaining actual child WP mass.
Loops/shared seams still use their SAME original physical length variable. -/
theorem actual_pairObservable_WP_product (M : ℕ) (R S : ℝ) (j k : ℕ)
    (f : (Fin j→PSL2)→ℝ≥0∞) (hf : Measurable f)
    (q : (Fin k→PSL2)→ℝ≥0∞) (hq : Measurable q) (x : PositiveLengths r) :
    (∫⁻Y : PieceTuple (G:=G) D x.val,
      OrderedPairCut.pairObservable W0 S0 D st M R S j k f hf q hq ⟨x,Y⟩ ∂pieceWP (G:=G) D x.val)=
    ∑roots : Fin 2→Fin D.components,if PairCutCover.Eligible D M roots then
      (∏v∈(Finset.univ.erase (roots 0)).erase (roots 1),
        G.wpMeasure (D.genus v) (D.boundaryCount v) (D.boundaryLengths x.val v) univ)*
        componentWPIntegral W0 S0 D st R j f hf x (roots 0)*
        componentWPIntegral W0 S0 D st S k q hq x (roots 1) else 0:=by
  have hm (c : Fin D.components) (R0 : ℝ) (j0 : ℕ) (f0 : (Fin j0→PSL2)→ℝ≥0∞)
      (hf0 : Measurable f0) : Measurable (fun Y : PieceTuple (G:=G) D x.val=>
        componentFibre W0 S0 D st R0 j0 f0 hf0 c ⟨x,Y⟩):=
    (measurable_componentSliceFibre W0 S0 D st R0 j0 f0 hf0 x c).comp (measurable_pi_apply c)
  unfold OrderedPairCut.pairObservable
  rw [lintegral_finsetSum]
  · apply Finset.sum_congr rfl
    intro roots _hroots
    by_cases he : PairCutCover.Eligible D M roots
    · simp only [ite_eq_left he]
      exact actual_two_component_WP_product W0 S0 D st R S j k f hf q hq x
        (roots 0) (roots 1) (fun hh=>by
          have h01 : (0 : Fin 2)=1:=he.1 hh
          exact (by decide : (0 : Fin 2)≠1) h01)
    · simp only [ite_eq_right he,lintegral_zero]
  · intro roots _hroots
    by_cases he : PairCutCover.Eligible D M roots
    · simp only [ite_eq_left he]
      exact (hm (roots 0) R j f hf).mul (hm (roots 1) S k q hq)
    · simp only [ite_eq_right he]
      exact measurable_const

end WP.V5.Stage1.PairWPProduct
