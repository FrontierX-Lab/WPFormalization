import Papers.WP.Proof.Local.NonannularPairPartition.Normalization
import Papers.WP.Proof.Local.OverlapNormalized.WindowTests

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
open Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
universe u v w z
namespace WP.V5.Stage1.NonannularPairPartition
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry WP.V5.Local WP.V5.Local.Joint
open WP.V5.Local.Representation WP.V5.Local.TupleIntegral WP.V5.Local.SupportConjugation
open WP.V5.CutSupport WP.V5.Stage1.TrueCutRecording
open WP.V5.Stage1.CoherentLift WP.V5.RawFibre WP.V5.OuterSigned
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource

open WP.V5.Stage1.GlobalPairWP WP.V5.Stage1.OverlapSpatial WP.V5.Stage1.OverlapNormalized

/-- The literal positive NON second moment is bounded by its actual
normalized disjoint pair and the already proved O(1/g) physical overlap.
The constant precedes every bounded nonnegative original test. -/
theorem actual_positive_nonannular_second_moment_upper
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hc : CompleteAmbient A)
    (SB : SourceBundle A hc) (W0 : ClassicalWPSource SB) (S0 : ClassicalBorderedSlices W0)
    (T : MulticurveTopology.{u,v,w,z} G H) (FH : FixedFrameHaarGeometry)
    (R : ℝ) (hR : 0≤R) (j : ℕ) (hj : 0<j)
    (ell U : ℝ) (hell : 0<ell) (hLU : ell≤U) :
    ∃(C : ℝ)(N0 : ℕ),0<C ∧ 3≤N0 ∧
      ∀(g n : ℕ)(hs : WP.Stable g n),N0≤g→(n : ℝ)/(g : ℝ)∈Icc ell U→
      ∀(f : BorelWindowTest R j), (∀a,0≤f.val a)→
      ∀Ctest : ℝ,0≤Ctest→(∀a,|f.val a|≤Ctest)→
      let Aphys:=2*Real.pi*(2*(g : ℝ)-2+(n : ℝ))
      (∫⁻X : G.Moduli g n (fun _=>0),ENNReal.ofReal
        ((sourceSigned (A.model g n X) (hc g n X) (SB.regularity g n hs X)
          R j (extendWindowTest f.val)/Aphys)^2) ∂wpProbability G g n)≤
        ENNReal.ofReal (((n : ℝ)/Aphys)^2)*
          (ENNReal.ofReal ((cuspVolume G g n*(n : ℝ)^2)⁻¹)*
            (∫⁻X,originalDisjointPairSum (SB:=SB) A hc hs R R j j
              (fun a=>ENNReal.ofReal (extendWindowTest f.val a))
              (fun a=>ENNReal.ofReal (extendWindowTest f.val a)) X
              ∂G.wpMeasure g n (fun _=>0)))+ENNReal.ofReal (C*Ctest^2/(g : ℝ)):=by
  obtain ⟨C,N0,hC,hN,hE⟩:=original_window_overlap_second_moment_envelope_positive_compact
    A T hc W0 S0 FH R hR j hj ell U hell hLU
  refine ⟨C,N0,hC,hN,?_⟩
  intro g n hs hg hd f hfpos Ctest hCtest hb Aphys
  have hg3 : 3≤g:=hN.trans hg
  have hn : 0<n:=by
    by_contra hh
    have hz:n=0:=by omega
    have :=hd.1
    simp only [hz,Nat.cast_zero,zero_div] at this
    linarith
  have hArea : 0<Aphys:=by
    have he : (2 : ℝ)<2*(g : ℝ)+(n : ℝ):=by exact_mod_cast hs
    exact mul_pos (mul_pos (by norm_num) Real.pi_pos) (by linarith)
  have h11 : (g,n)≠(1,1):=by intro he;have:=congrArg Prod.fst he;dsimp at this;omega
  have h20 : (g,n)≠(2,0):=by intro he;have:=congrArg Prod.fst he;dsimp at this;omega
  let D:=originalDisjointPairSum (SB:=SB) A hc hs R R j j
    (fun a=>ENNReal.ofReal (extendWindowTest f.val a))
    (fun a=>ENNReal.ofReal (extendWindowTest f.val a))
  have hD : Measurable D:=
    (original_disjoint_pair_wp_formula_source_labels A T hc hs W0 S0 h11 h20
      R R hR hR j j _ (measurable_extendWindowTest f.val f.property.1).ennreal_ofReal
      _ (measurable_extendWindowTest f.val f.property.1).ennreal_ofReal).1
  let SP:=fun X : G.Moduli g n (fun _=>0)=>FinitePrimitive.originalSupportingPieces
    (A.model g n X) (hc g n X) (chosenSourceLift (A.model g n X).surface)
  obtain ⟨Z,hZ,hDom,hZint⟩:=hE g n hs hg hd Ctest hCtest
  have hbound (X : G.Moduli g n (fun _=>0)) :
      ENNReal.ofReal ((sourceSigned (A.model g n X) (hc g n X) (SB.regularity g n hs X)
          R j (extendWindowTest f.val)/Aphys)^2)≤ENNReal.ofReal ((Aphys^2)⁻¹)*D X+Z X:=by
    have hp (a) : 0≤extendWindowTest f.val a:=by
      unfold extendWindowTest
      split_ifs with ha
      · exact hfpos ⟨a,ha⟩
      · rfl
    have hS:=actual_nonnegative_sourceSigned_nonneg (A.model g n X) (hc g n X)
      (SB.regularity g n hs X) R j (extendWindowTest f.val) hp
    rw [nonnegative_square_div_nn _ _ hS,
      original_positive_source_square_partition (SB:=SB) A hc hs X R hR j hj f hfpos,mul_add]
    apply add_le_add le_rfl
    have he:=hDom SP f.val f.property.1
      (fun a=>by simpa only [Real.norm_eq_abs] using hb a) X
    have hA : area (SB.group g n hs X) univ=ENNReal.ofReal Aphys:=SB.actualArea g n hs X
    rw [hA,←ENNReal.ofReal_pow hArea.le,←ENNReal.ofReal_inv_of_pos (pow_pos hArea 2)] at he
    convert he using 2
    apply congrArg (sourceOverlapIntegral (A.model g n X) (hc g n X) (SB.regularity g n hs X) (SP X) R j)
    funext a b
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hp a) (hp b)),ENNReal.ofReal_mul (hp a)]
  calc
    _≤∫⁻X,ENNReal.ofReal ((Aphys^2)⁻¹)*D X+Z X ∂wpProbability G g n:=
      lintegral_mono hbound
    _=ENNReal.ofReal ((Aphys^2)⁻¹)*(∫⁻X,D X ∂wpProbability G g n)+
        ∫⁻X,Z X ∂wpProbability G g n:=by
      rw [lintegral_add_left (hD.const_mul _),lintegral_const_mul _ hD]
    _≤ENNReal.ofReal ((Aphys^2)⁻¹)*(∫⁻X,D X ∂wpProbability G g n)+
        ENNReal.ofReal (C*Ctest^2/(g : ℝ)):=add_le_add le_rfl hZint
    _=_:=by rw [actual_wp_disjoint_second_moment_normalization G g n hs hn Aphys hArea D]

end WP.V5.Stage1.NonannularPairPartition
