import Papers.WP.Proof.Local.TwoRootSignedProduct.Product

/-! Exact ALL eligible ordered-root signed sum on a genuine full descriptor.
No star reconstruction, all-incident single-root condition or factor 1/2. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Stage1.PairSigned
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.RawFibre
open WP.V5.CutSupport WP.V5.GenuineChildCut WP.V5.Local.TupleIntegral
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H} {hcA : CompleteAmbient A}
  {SB : SourceBundle A hcA} (W0 : ClassicalWPSource SB) (S0 : ClassicalBorderedSlices W0)
  {n r : ℕ} (D : MulticurveCutData n r) (st : ∀c,WP.Stable (D.genus c) (D.boundaryCount c))

/-- ALL actual ordered distinct eligible roots, retaining original loops,
shared seams and both individual root caps. -/
def signedPairSum (M : ℕ) (R S : ℝ) (j k : ℕ)
    (f : WindowTuple R j→ℝ) (q : WindowTuple S k→ℝ)
    (x : PositiveLengths r) (Y : PieceTuple (G:=G) D x.val) : ℝ:=
  ∑roots : Fin 2→Fin D.components,if PairCutCover.Eligible D M roots then
    signedCoordinate W0 S0 D st R j f x (roots 0) (Y (roots 0))*
      signedCoordinate W0 S0 D st S k q x (roots 1) (Y (roots 1)) else 0

/-- The literal finite actual signed pair sum is integrable; its WP
integral has two original root functionals and each other child volume once. -/
theorem actual_signedPairSum_WP_product (M : ℕ) (R S : ℝ) (hR : 0≤R) (hS : 0≤S)
    (j k : ℕ) (f : BorelWindowTest R j) (q : BorelWindowTest S k) (x : PositiveLengths r) :
    Integrable (signedPairSum W0 S0 D st M R S j k f.val q.val x) (pieceWP (G:=G) D x.val) ∧
    (∫Y,signedPairSum W0 S0 D st M R S j k f.val q.val x Y ∂pieceWP (G:=G) D x.val)=
      ∑roots : Fin 2→Fin D.components,if PairCutCover.Eligible D M roots then
        (∏v∈(Finset.univ.erase (roots 0)).erase (roots 1),
          (G.wpMeasure (D.genus v) (D.boundaryCount v) (D.boundaryLengths x.val v) univ).toReal)*
          signedRootIntegral W0 S0 D st R j f.val x (roots 0)*
          signedRootIntegral W0 S0 D st S k q.val x (roots 1) else 0:=by
  have hi (roots : Fin 2→Fin D.components) : Integrable
      (fun Y : PieceTuple (G:=G) D x.val=>if PairCutCover.Eligible D M roots then
        signedCoordinate W0 S0 D st R j f.val x (roots 0) (Y (roots 0))*
          signedCoordinate W0 S0 D st S k q.val x (roots 1) (Y (roots 1)) else 0)
      (pieceWP (G:=G) D x.val):=by
    by_cases he : PairCutCover.Eligible D M roots
    · simp only [ite_eq_left he]
      exact (actual_two_signed_component_WP_product W0 S0 D st R S hR hS j k f q x
        (roots 0) (roots 1) (fun hh=>(by decide : (0 : Fin 2)≠1) (he.1 hh))).1
    · simp only [ite_eq_right he]
      exact integrable_zero _ _ _
  refine ⟨integrable_finsetSum _ (fun roots _=>hi roots),?_⟩
  unfold signedPairSum
  rw [integral_finsetSum _ (fun roots _=>hi roots)]
  apply Finset.sum_congr rfl
  intro roots _hroots
  by_cases he : PairCutCover.Eligible D M roots
  · simp only [ite_eq_left he]
    exact (actual_two_signed_component_WP_product W0 S0 D st R S hR hS j k f q x
      (roots 0) (roots 1) (fun hh=>(by decide : (0 : Fin 2)≠1) (he.1 hh))).2
  · simp only [ite_eq_right he,integral_zero]

end WP.V5.Stage1.PairSigned
