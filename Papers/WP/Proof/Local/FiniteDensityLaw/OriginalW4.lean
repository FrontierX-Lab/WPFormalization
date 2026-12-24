import Papers.WP.Proof.Local.FiniteDensityLaw.W9
import Papers.WP.Proof.Local.FiniteDensityLaw.OriginalWaistDensity
import Papers.WP.Proof.Local.FiniteDensityLaw.OriginalNonleadingSource
import Papers.WP.Proof.Local.ActualAnnularSimpleMean.OriginalWaistRates
import Papers.WP.Proof.Local.TwoRootOriginalNonleading.SignedRate
import Papers.WP.Proof.Local.AnnularSecondMoment.OriginalPairPartition
import Papers.WP.Proof.Local.AnnularSecondMoment.MixedLeadingMean

/-! Proposition W.4 on the original WP source, with the actual signed
rooted fibres and every one- and two-carrier graph family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0

universe u v w z
open Set Filter MeasureTheory
open scoped Topology Classical ENNReal BigOperators

namespace WP.V5.Local.FiniteDensityLaw
open WP.External WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry WP.RandomGeometry
open WP.External.ShortFillingGeometry WP.External.ShortIntrinsicRegionGeometry
open WP.External.ShortIntrinsicBoundaryGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.TupleIntegral WP.V5.Local.ParabolicMean
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.BorderedWP
open WP.V5.RawFibre WP.V5.GenuineChildCut WP.V5.RootRegularity WP.V5.NativeRootBudget
open WP.V5.OriginalLeadingPattern WP.V5.Local.AnnularVariance WP.V5.AnnularMean
open WP.V5.Stage1.PairKernelLimit WP.V5.Stage1.MixedCarrierWaist
open WP.V5.Stage1.CyclicModels WP.V5.Stage1.PositivePlanar.Weighted
open WP.V5.Stage1.CoherentLift
open WP.V5.Local.SupportConjugation WP.V5.CarrierCut WP.V5.CarrierRootedCut
open WP.V5.OuterSigned

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hc : CompleteAmbient A)
  (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
  {SB : SourceBundle A hc} (W0 : ClassicalWPSource SB) (S0 : ClassicalBorderedSlices W0)

private def absoluteWindowTest {R : ℝ} {j : ℕ} (f : BorelWindowTest R j) :
    BorelWindowTest R j :=
  ⟨fun x => |f.val x|,f.property.1.abs,by
    obtain ⟨K,hK,hf⟩ := f.property.2
    exact ⟨K,hK,fun a => by simpa only [Real.norm_eq_abs,abs_abs] using hf a⟩⟩

private theorem extend_absoluteWindowTest {R : ℝ} {j : ℕ} (f : BorelWindowTest R j) :
    extendWindowTest (absoluteWindowTest f).val = fun a => |extendWindowTest f.val a| := by
  funext a
  unfold extendWindowTest absoluteWindowTest
  split_ifs <;> simp

include MI S0 in
/-- Revised Proposition W.4(i)–(ii) on the original WP moduli. The same
represented signed family occurs in the finite W.7 contribution, the two
leading densities and the uniform nonleading estimates. The constants for
the graph rates precede both bounded Borel tests and their norm bounds. -/
theorem original_wp_density_and_nonleading_w4
    (gs ns : ℕ → ℕ) (hs : ∀ m, WP.Stable (gs m) (ns m)) (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0 < lam) (hd : Tendsto (fun m => (ns m : ℝ)/(gs m : ℝ)) atTop (𝓝 lam))
    (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) :
    ∃ (F : FibreFamily G)
      (SP : ∀ m (X : G.Moduli (gs m) (ns m) (fun _ => 0)),
        SupportingPieceClassics (A.model (gs m) (ns m) X) (hc (gs m) (ns m) X))
      (boundary : ∀ m (X : G.Moduli (gs m) (ns m) (fun _ => 0)),
        CarrierImage (A.model (gs m) (ns m) X) (hc (gs m) (ns m) X) (SP m X) →
          Finset (A.model (gs m) (ns m) X).curves.Primitive),
      (∀ m (X : G.Moduli (gs m) (ns m) (fun _ => 0))
        (Y : CarrierImage (A.model (gs m) (ns m) X) (hc (gs m) (ns m) X) (SP m X)),
        let B := A.model (gs m) (ns m) X
        ∃ Q : IntrinsicPiece B, IntrinsicRegionData B Q ∧ IntrinsicBoundaryData B Q ∧
          Q.point '' intrinsicInterior Q.model = Y.val ∧ boundary m X Y = boundaryCatalogue B Q) ∧
      (∀ (a b : ℕ) (st : WP.Stable a b) (L : Fin b → ℝ) (hL : ∀ i, 0 ≤ L i)
        (f : BorelWindowTest R j) (rho : MarkedRepresentation (W0.typeData a b st).referencePeripheral L),
        F a b st L hL R hR j hj f ((S0.typeSource a b st).toOriginal L hL (toModuli rho)) =
          WP.V5.ActualSignedFibre.signedFibre
            (WP.V5.ActualCutFibres.representedCoreGroup (W0.typeData a b st).referencePeripheral L rho)
            R j (extendWindowTest f.val)) ∧
      (∃ M : ℕ, ∀ (a b : ℕ) (st : WP.Stable a b) (L : Fin b → ℝ) (hL : ∀ i, 0 ≤ L i)
        (f : BorelWindowTest R j) (K : ℝ), 0 ≤ K → (∀ a, |f.val a| ≤ K) →
        Integrable (F a b st L hL R hR j hj f) (G.wpMeasure a b L) ∧
        ∀ X, |F a b st L hL R hR j hj f X| ≤
          (M : ℝ)^j*K*(2*Real.pi*(2*(a : ℝ)+(b : ℝ)-2)+(∑ i, L i)*Real.sinh (R/2))) ∧
      (∀ (a k : ℕ) (hk : 0 < k) (st : WP.Stable 0 (a+k)) (R' : ℝ), 0 ≤ R' →
        TendstoUniformlyOn (fun m => finiteLeadingPlanarDensity G a k hk (gs m) (ns m))
          (limitLeadingPlanarDensity P G a k lam) atTop {L | ∀ i, L i ∈ Icc 0 R'} ∧
        ∀ m (f : BorelWindowTest R j),
          leadingPatternIntegral F (discretePattern k hk) (gs m) (ns m) 0 a st R hR j hj f /
            ((k.factorial : ℝ)*physicalArea (gs m) (ns m)) =
            ∫ L : PositiveLengths k,
              (sourceWPIntegral F 0 a k st L.val L.property R hR j hj f /
                (2*Real.pi^2)^WP.dimension 0 (a+k)) *
                finiteLeadingPlanarDensity G a k hk (gs m) (ns m) L.val ∂positiveLengthMeasure) ∧
      (∀ m, 1 ≤ gs m → ∀ f : BorelWindowTest R j,
        leadingW7Contribution F (gs m) (ns m) R hR j hj f / physicalArea (gs m) (ns m) =
          ∑ k : Fin (rootCap R j+3), ∑ a : Fin (rootCap R j+3),
            if a.val+k.val ≤ rootCap R j+2 then
              if hk : 0 < k.val then
                if st : WP.Stable 0 (a.val+k.val) then
                  ∫ L : PositiveLengths k.val,
                    (sourceWPIntegral F 0 a.val k.val st L.val L.property R hR j hj f /
                      (2*Real.pi^2)^WP.dimension 0 (a.val+k.val)) *
                      finiteLeadingPlanarDensity G a.val k.val hk (gs m) (ns m) L.val ∂positiveLengthMeasure
                else 0
              else 0
            else 0) ∧
      (TendstoUniformlyOn (fun m => finiteLeadingWaistDensity P (gs m) (ns m))
        (limitLeadingWaistDensity P G lam) atTop (Icc 0 R) ∧
        (∀ m, 2 ≤ gs m → ∀ f : ℝ → ℝ, Measurable f → (∀ t ∈ Icc 0 R, |f t| ≤ 1) →
          (∫ X, planarSum H X R f ∂wpProbability G (gs m) (ns m)) /
            physicalArea (gs m) (ns m) =
          ∫ t in Icc 0 R, f t * finiteLeadingWaistDensity P (gs m) (ns m) t) ∧
        (∀ m, 3 ≤ gs m → ∀ f : ℝ → ℝ, Measurable f → (∀ t ∈ Icc 0 R, |f t| ≤ 1) →
          (∫ X, originalPlanarWaistSum A hc W0 (hs m) R f X /
            ((A.model (gs m) (ns m) X).surface.area univ).toReal ∂wpProbability G (gs m) (ns m)) =
          ∫ t in Icc 0 R, f t * finiteLeadingWaistDensity P (gs m) (ns m) t) ∧
        ∃ C : ℝ, 0 < C ∧ ∀ d : ℝ, 0 < d → d ≤ R →
          sSup (range (fun m => ∫ t in Icc 0 d, finiteLeadingWaistDensity P (gs m) (ns m) t)) +
            (∫ t in Icc 0 d, limitLeadingWaistDensity P G lam t) ≤ C*d^2) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ m in atTop,
        ∀ (f q : BorelWindowTest R j) (K J : ℝ),
          0 ≤ K → 0 ≤ J → (∀ x, |f.val x| ≤ K) → (∀ x, |q.val x| ≤ J) →
          let g := gs m
          let n := ns m
          let μ := wpProbability G g n
          let XType := G.Moduli g n (fun _ => 0)
          let w := annularWeight R j f.val
          let oneLoop := actualWaistClassSum A hc W0 (hs m) (fun D => D.components = 1) R w
          let splitGenus := actualWaistClassSum A hc W0 (hs m)
            (fun D => D.components = 2 ∧ ∀ c, 1 ≤ D.genus c) R w
          let NN := originalNonleadingDisjointSignedSum W0 (hs m) R R j j f q
          let U := fun x : Fin 2 → ℝ => ENNReal.ofReal
            ((Iic R).indicator (fun L => |annularWeight R j f.val L|) (x 0) *
             (Iic R).indicator (fun L => |annularWeight R j q.val L|) (x 1))
          let AA := originalNonleadingWaistPairSum A hc W0 (hs m) R U
          let fN := fun a => ENNReal.ofReal |extendWindowTest f.val a|
          let qN := fun L => ENNReal.ofReal |annularWeight R j q.val L|
          let Mlead := ∫⁻ X : XType,
            physicalMixedLeadingExteriorSumAtBoundary (A.model g n X) (hc g n X)
              (SB.regularity g n (hs m) X) (chosenWPLift W0 g n (hs m) X)
              (sourceCuspEquivAtWPLift W0 g n (hs m) X) (SP m X) (boundary m X) R R j fN qN ∂μ
          let Mfull := ∫⁻ X : XType, sourceNN (A.model g n X) (hc g n X)
            (SB.regularity g n (hs m) X) R j fN * actualSimpleSum (A.model g n X) R qN ∂μ
          (∫ X : XType, sourceSigned (A.model g n X) (hc g n X) (SB.regularity g n (hs m) X)
              R j (extendWindowTest f.val) ∂μ) =
            leadingW7Contribution F g n R hR j hj f + nonleadingW7Contribution F g n R hR j hj f ∧
          |nonleadingW7Contribution F g n R hR j hj f| ≤ C*K ∧
          (∀ X : XType, actualSimpleSum (A.model g n X) R w =
            originalPlanarWaistSum A hc W0 (hs m) R w X + oneLoop X + splitGenus X) ∧
          Integrable oneLoop μ ∧ Integrable splitGenus μ ∧
          (∫ X, |oneLoop X| ∂μ) ≤ C*K ∧
          (∫ X, |splitGenus X| ∂μ) ≤ C*K/(g : ℝ) ∧
          Integrable NN μ ∧ (∫ X, |NN X| ∂μ) ≤ C*(g : ℝ)*K*J ∧
          Measurable AA ∧ (∫⁻ X, AA X ∂μ) ≤ ENNReal.ofReal (C*K*J*(g : ℝ)) ∧
          Mlead ≤ Mfull ∧ Mfull ≤ Mlead + ENNReal.ofReal (C*K*J*(g : ℝ)) := by
  obtain ⟨F,hRep,hOne⟩ := original_single_carrier_nonleading_w4 W0 S0
  obtain ⟨F',hF',_⟩ := exists_unique_actual_fibre_family W0 S0
  have hFF' := family_ext W0 S0 F F' hRep
    (fun a b st L hL r hr l hl f rho => (hF'.1 a b st L hL r hr l hl f rho).2.2)
  subst F'
  obtain ⟨M,hM⟩ := hF'.2.2 R hR
  obtain ⟨hWaistLaw,hWaist,hTail⟩ := actual_leading_waist_density_w10 P G gs ns hs hg lam hlam hd R hR
  let SP (m : ℕ) (X : G.Moduli (gs m) (ns m) (fun _ => 0)) :=
    WP.V5.Stage1.FinitePrimitive.originalSupportingPieces (A.model (gs m) (ns m) X)
      (hc (gs m) (ns m) X) (chosenWPLift W0 (gs m) (ns m) (hs m) X)
  let boundary (m : ℕ) (X : G.Moduli (gs m) (ns m) (fun _ => 0))
      (Y : CarrierImage (A.model (gs m) (ns m) X) (hc (gs m) (ns m) X) (SP m X)) :=
    boundaryCatalogue _ (normalizedPiece _ _ (chosenWPLift W0 (gs m) (ns m) (hs m) X) (SP m X) Y)
  refine ⟨F,SP,boundary,?_,fun a b st L hL f rho => hRep a b st L hL R hR j hj f rho,⟨M,?_⟩,
    ?_,?_,⟨hWaist,hWaistLaw H T MI,?_,hTail⟩,?_⟩
  · intro m X Y
    let B := A.model (gs m) (ns m) X
    let h := hc (gs m) (ns m) X
    let l := chosenWPLift W0 (gs m) (ns m) (hs m) X
    exact ⟨normalizedPiece B h l (SP m X) Y, normalizedRegion B h l (SP m X) Y,
      normalizedBoundary B h l (SP m X) Y, normalized_image B h l (SP m X) Y, rfl⟩
  · intro a b st L hL f K hK hf
    exact ⟨(hF'.2.1 a b st L hL R hR j hj f).2, hM a b st L hL j hj f K hK hf⟩
  · intro a k hk st R' hR'
    exact ⟨actual_leading_planar_density_w9 P G a k hk st gs ns hs hg lam hlam hd R' hR',
      fun m f => leading_planar_w7_contribution_eq_w9_density F a k (gs m) (ns m)
        hk st R hR j hj f⟩
  · intro m hm f
    exact leading_w7_contribution_eq_w9_sum F (gs m) (ns m) hm R hR j hj f
  · intro m hm f hf hb
    exact original_planar_waist_physical_density_w10 A hc T MI W0 S0 (hs m) hm R f hf 1 hb
  obtain ⟨C₁,hC₁,hC1Rate⟩ := hOne T R hR j hj gs ns hs hg lam hlam hd
  obtain ⟨C₀,Cs,hC₀,hCs,N,hAnn⟩ := original_nonleading_annular_rates A hc T MI W0 S0 R hR
  obtain ⟨Cn,hCn,hNN⟩ := original_two_root_nonleading_signed_wp_rate W0 S0 T
    R R hR hR j j hj hj gs ns hs hg lam hlam hd
  obtain ⟨Ca,hCa,hAA⟩ := original_nonleading_annular_pair_rooted_fibre_bound A hc T MI W0 S0
    gs ns hs hg lam hlam hd R R hR
  obtain ⟨Cm,hCm,hMixed⟩ := original_physical_mixed_leading_mean_squeeze A T hc W0 S0
    R R hR j j hj hj gs ns hs hg lam hlam hd
  let C := C₁+C₀+Cs+Cn+Ca+Cm
  have hCs' : Cs ≤ C := by dsimp [C]; linarith [hC₁.le,hCa.le]
  have hC₁' : C₁ ≤ C := by dsimp [C]; linarith [hCa.le]
  have hC₀' : C₀ ≤ C := by dsimp [C]; linarith [hC₁.le,hCa.le]
  have hCn' : Cn ≤ C := by dsimp [C]; linarith [hC₁.le,hCa.le]
  have hCa' : Ca ≤ C := by dsimp [C]; linarith [hC₁.le]
  have hCm' : Cm ≤ C := by dsimp [C]; linarith [hC₁.le,hCa.le]
  refine ⟨C,hC₁.trans_le hC₁',?_⟩
  filter_upwards [hC1Rate,hg.eventually_ge_atTop N,hNN,hAA,hMixed] with m h1 hm hnn haa hmix
  intro f q K J hK hJ hf hq
  dsimp only
  obtain ⟨he,hf₁⟩ := h1 f K hK hf
  obtain ⟨i0,is,b0,bs⟩ := hAnn (gs m) (ns m) hm (hs m) j hj f K hK hf
  obtain ⟨in_,bn⟩ := hnn f q K J hK hJ hf hq
  obtain ⟨ia,ba⟩ := haa j j hj hj f q K J hK hJ hf hq
  have hAbs (x : WindowTuple R j) : |(absoluteWindowTest f).val x| ≤ K := by
    simpa only [absoluteWindowTest,abs_abs] using hf x
  have hmixed := hmix (absoluteWindowTest f) q K J hK hJ hAbs hq
  simp only [extend_absoluteWindowTest] at hmixed
  have hRe (D : ℝ) (hD : D ≤ C) : ENNReal.ofReal (D*K*J*(gs m : ℝ)) ≤
      ENNReal.ofReal (C*K*J*(gs m : ℝ)) := ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hD hK) hJ) (Nat.cast_nonneg _))
  refine ⟨he,hf₁.trans (mul_le_mul_of_nonneg_right hC₁' hK),
    original_waist_planar_nonleading_partition A hc W0 (hs m) R _,i0,is,
    b0.trans (mul_le_mul_of_nonneg_right hC₀' hK),
    bs.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCs' hK) (Nat.cast_nonneg _)),
    in_,bn.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCn' (Nat.cast_nonneg _)) hK) hJ),
    ?_,?_,hmixed.1,hmixed.2.trans (add_le_add le_rfl (hRe Cm hCm'))⟩
  · simpa only [max_self] using ia
  · exact (by simpa only [max_self] using ba : _ ≤ ENNReal.ofReal (Ca*K*J*(gs m : ℝ))).trans (hRe Ca hCa')

end WP.V5.Local.FiniteDensityLaw
