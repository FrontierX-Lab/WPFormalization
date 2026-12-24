import Papers.WP.Proof.Local.OverlapNormalized.Homogeneous

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups Classical ENNReal Pointwise
namespace WP.V5.Stage1.OverlapNormalized
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Local.FixedTuple WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.GenuineChildCut WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording
open WP.V5.Stage1.OverlapSpatial
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  (T : MulticurveTopology.{u,v,w,z} G H) (hcA : CompleteAmbient A)
  {SB : SourceBundle A hcA} (W0 : ClassicalWPSource SB) (S0 : ClassicalBorderedSlices W0)
include T S0

omit T S0 in
/-- The actual source area, not a topological replacement definition,
controls genus through the already proved physical Gauss--Bonnet dictionary. -/
theorem actual_area_ge_genus (g n : ℕ) (hstable : WP.Stable g n) (hg : 2≤g)
    (X : G.Moduli g n (fun _=>0)) :
    (g : ℝ≥0∞)≤area (SB.group g n hstable X) univ:=by
  rw [SB.actualArea]
  rw [←ENNReal.ofReal_natCast g]
  apply ENNReal.ofReal_le_ofReal
  have hgR : (2 : ℝ)≤g:=by exact_mod_cast hg
  have hnR : (0 : ℝ)≤n:=by positivity
  have ht : (g : ℝ)≤2*(g : ℝ)-2+(n : ℝ):=by linarith
  have hpt : 0≤(2*Real.pi-1)*(2*(g : ℝ)-2+(n : ℝ)):=
    mul_nonneg (by linarith [Real.pi_gt_three]) (by linarith)
  nlinarith

/-- Actual surface-area-squared normalization converts the TRUE original
overlap envelope to O(1/g). No disjoint-carrier covariance or boundary
cusp-density regime is claimed by this consumer. -/
theorem original_normalized_overlap_measurable_envelope_positive_compact
    (FH : FixedFrameHaarGeometry) (R : ℝ) (hR : 0≤R) (j : ℕ) (hj : 1≤j)
    (ell U : ℝ) (hell : 0<ell) (hLU : ell≤U) :
    ∃(C : ℝ) (N0 : ℕ),0<C ∧ 3≤N0 ∧ ∀(g n : ℕ) (hstable : WP.Stable g n),
      N0≤g → (n : ℝ)/(g : ℝ)∈Icc ell U → ∀Ctest : ℝ,0≤Ctest →
      ∃Z : G.Moduli g n (fun _=>0)→ℝ≥0∞,Measurable Z ∧
        (∀SP : ∀X : G.Moduli g n (fun _=>0),SupportingPieceClassics (A.model g n X) (hcA g n X),
          ∀F : (Fin j→PSL2)→(Fin j→PSL2)→ℝ≥0∞,
          Measurable (Function.uncurry F) → (∀a b,F a b≤ENNReal.ofReal Ctest) →
          ∀X : G.Moduli g n (fun _=>0),
            ((area (SB.group g n hstable X) univ)^2)⁻¹*
              sourceOverlapIntegral (A.model g n X) (hcA g n X) (SB.regularity g n hstable X)
                (SP X) R j F≤Z X) ∧
        (∫⁻X,Z X ∂wpProbability G g n)≤ENNReal.ofReal (C*Ctest/(g : ℝ)):=by
  obtain ⟨C,N0,hC,hN0,hBound⟩:=original_overlap_homogeneous_envelope_positive_compact
    A T hcA W0 S0 FH R hR j hj ell U hell hLU
  refine ⟨C,N0,hC,hN0,?_⟩
  intro g n hstable hg hd Ctest hCtest
  obtain ⟨E,hE,hDom,hMean⟩:=hBound g n hstable hg hd Ctest hCtest
  have hg2 : 2≤g:=by omega
  have hgpos : (0 : ℝ)<g:=by exact_mod_cast (show 0<g by omega)
  let q : ℝ≥0∞:=((g : ℝ≥0∞)^2)⁻¹
  refine ⟨fun X=>q*E X,hE.const_mul q,?_,?_⟩
  · intro SP F hF hFb X
    have ha :=actual_area_ge_genus (A:=A) (hcA:=hcA) (SB:=SB) g n hstable hg2 X
    have hi : ((area (SB.group g n hstable X) univ)^2)⁻¹≤q:=
      ENNReal.inv_le_inv.mpr (pow_le_pow_left' ha 2)
    exact mul_le_mul' hi (hDom SP F hF hFb X)
  · rw [lintegral_const_mul _ hE]
    calc
      _≤q*ENNReal.ofReal (C*(g : ℝ)*Ctest):=mul_le_mul' le_rfl hMean
      _=ENNReal.ofReal (C*Ctest/(g : ℝ)):=by
        have hq : q=ENNReal.ofReal (((g : ℝ)^2)⁻¹):=by
          dsimp only [q]
          rw [ENNReal.ofReal_inv_of_pos (pow_pos hgpos 2),ENNReal.ofReal_pow hgpos.le,
            ENNReal.ofReal_natCast]
        rw [hq,←ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp

end WP.V5.Stage1.OverlapNormalized
