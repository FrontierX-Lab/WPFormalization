import Papers.WP.Proof.Local.AnnularSecondMoment.MixedCutDisintegration
import Papers.WP.Proof.Local.TwoRootPositiveKernel.Coordinate
import Papers.WP.Proof.Local.TwoRootFunctionalBounds.Uniform

/-! The genuine mixed rooted fibre is controlled by the actual cut volume
times the number of eligible roots and marked edges of that same cut. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators

namespace WP.V5.Stage1.MixedCarrierWaist
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.BorderedWP
open WP.V5.CutSupport WP.V5.GenuineChildCut WP.V5.RawFibre WP.V5.SignedWP
open WP.V5.Stage1.PairWPProduct WP.V5.Stage1.PairSigned WP.V5.Stage1.PairPositive
open WP.V5.Stage1.PairFunctional

/-- Actual eligible root and marked-edge count for one fixed descriptor. -/
def mixedCutMultiplicity {n r : ℕ} (D : MulticurveCutData n r) (M : ℕ) : ℕ :=
  (Finset.univ.filter (fun p : Fin D.components × Fin r =>
    MixedNonleadingEligible D M p.1 p.2)).card

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H} {hcA : CompleteAmbient A}
  {SB : SourceBundle A hcA} (W0 : ClassicalWPSource SB) (S0 : ClassicalBorderedSlices W0)

/-- W.3 on the genuine mixed child integral. The bound precedes the
cut type and the two independent tests. The same physical volume
product and actual marked-edge multiplicity are both retained. -/
theorem mixed_child_integral_le_cut_volume
    (M : ℕ) (R W : ℝ) (hR : 0 ≤ R) (hW : 0 ≤ W) (j : ℕ) (hj : 0 < j) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n r : ℕ} (D : MulticurveCutData n r)
      (st : ∀ c, WP.Stable (D.genus c) (D.boundaryCount c))
      (x : PositiveLengths r), (∀ e,x.val e ≤ W) →
      ∀ (f : BorelWindowTest R j) (q : ℝ → ℝ≥0∞) (K J : ℝ),
      0 ≤ K → 0 ≤ J → (∀ t, |f.val t| ≤ K) → (∀ t, q t ≤ ENNReal.ofReal J) →
      (∫⁻Y : PieceTuple (G:=G) D x.val,
        mixedCutObservable W0 S0 D st M R j
          (fun a => ENNReal.ofReal (extendWindowTest f.val a))
          (measurable_extendWindowTest f.val f.property.1).ennreal_ofReal q ⟨x,Y⟩
          ∂pieceWP (G:=G) D x.val) ≤
        ENNReal.ofReal (C*K*J) * (mixedCutMultiplicity D M : ℝ≥0∞) *
          ENNReal.ofReal (D.volumeProduct G x.val) := by
  obtain ⟨C,hC,hBound⟩ := uniform_capped_signed_coordinate_bound.{u,v,w} R hR j (M+2) W hW
  refine ⟨C,hC,?_⟩
  intro n r D st x hx f q K J hK hJ hf hq
  let test := fun a => ENNReal.ofReal (extendWindowTest f.val a)
  have htest : Measurable test := (measurable_extendWindowTest f.val f.property.1).ennreal_ofReal
  have hposF := positiveTest_bound f K hK hf
  have hRoot (c : Fin D.components) (hcap : 2*D.genus c+D.boundaryCount c ≤ M+2)
      (Y : PieceTuple (G:=G) D x.val) :
      componentFibre W0 S0 D st R j test htest c ⟨x,Y⟩ ≤ ENNReal.ofReal (C*K) := by
    let L := D.boundaryLengths x.val c
    have hL (i : Fin (D.boundaryCount c)) : L i ≤ W := by
      dsimp only [L,MulticurveCutData.boundaryLengths]
      cases (Fintype.equivFin (D.Boundary c)).symm i with
      | inl s => exact hW
      | inr e => exact hx e.val.1
    have hActual := hBound P G H A hcA SB (D.genus c) (D.boundaryCount c) (st c)
      (W0.typeData ..) (S0.typeSource ..) hcap L (cutLengthFace D x c).nonnegative
      hL (positiveTest f) K hK hposF (Y c)
    change componentSliceFibre W0 S0 D st R j test htest x c (Y c) ≤ _
    rw [actual_component_positive_eq_signed W0 S0 D st c x R hR j hj f]
    exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans hActual)
  have hPoint (Y : PieceTuple (G:=G) D x.val) :
      mixedCutObservable W0 S0 D st M R j test htest q ⟨x,Y⟩ ≤
        ENNReal.ofReal (C*K*J) * (mixedCutMultiplicity D M : ℝ≥0∞) := by
    unfold mixedCutObservable
    calc
      _ ≤ ∑ p : Fin D.components × Fin r, if MixedNonleadingEligible D M p.1 p.2
          then ENNReal.ofReal (C*K*J) else 0 := by
        apply Finset.sum_le_sum
        intro p _
        split_ifs with hp
        · rw [ENNReal.ofReal_mul (by positivity)]
          exact mul_le_mul' (hRoot p.1 hp.1 Y) (hq _)
        · exact le_rfl
      _ = _ := by
        rw [← Finset.sum_filter]
        simp [mixedCutMultiplicity,Finset.sum_const,nsmul_eq_mul,mul_comm]
  have hVol : pieceWP (G:=G) D x.val univ = ENNReal.ofReal (D.volumeProduct G x.val) := by
    let μ (c : Fin D.components) :=
      G.wpMeasure (D.genus c) (D.boundaryCount c) (D.boundaryLengths x.val c)
    let (c : Fin D.components) : IsFiniteMeasure (μ c) :=
      ⟨lt_top_iff_ne_top.mpr (G.finite_volume _ _ _ (st c) (cutLengthFace D x c).nonnegative)⟩
    change Measure.pi μ univ = ENNReal.ofReal (∏ c, ((μ c) univ).toReal)
    rw [Measure.pi_univ,ENNReal.ofReal_prod_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
    apply Finset.prod_congr rfl
    intro c _
    exact (ENNReal.ofReal_toReal (measure_ne_top (μ c) _)).symm
  calc
    _ ≤ ∫⁻_ : PieceTuple (G:=G) D x.val,
      ENNReal.ofReal (C*K*J) * (mixedCutMultiplicity D M : ℝ≥0∞) ∂pieceWP (G:=G) D x.val :=
      lintegral_mono hPoint
    _ = _ := by rw [lintegral_const,hVol]

end WP.V5.Stage1.MixedCarrierWaist
