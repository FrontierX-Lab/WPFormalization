import Papers.WP.Proof.Local.ActualSourceCuspLabels
import Papers.WP.Proof.RandomGeometry.V5Dense.NativeRetainedPairMean
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningFixedCapStarCensus
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningSingleCapOuterLaw

/-! The geometrically recorded one-waist stars have the exact scalar
physical-length marginal, counted once for each original cusp label block. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6000000

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Classical BigOperators

namespace WP.V5.Stage1.PruningAttachment

open WP WP.External WP.External.HyperbolicPacking WP.RandomGeometry
open WP.V5.Local WP.V5.Local.WPSource WP.V5.Local.Joint
open WP.V5.Local.BorderedSource WP.V5.GenuineChildCut
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording
open WP.V5.Stage1.PositivePlanar WP.V5.Stage1.PositivePlanar.Weighted
open WP.Geometry.HyperbolicCusps WP.V5.SourceCuspLabels WP.V5.Stage1.NestedPlanarOrbits

universe u v w z

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  (hc : CompleteAmbient A) {SB : SourceBundle A hc} (W : ClassicalWPSource SB)
  (S : ClassicalBorderedSlices W) {g n : ℕ}
  (β : ∀ X : G.Moduli g n (fun _ => 0),
    Fin n ≃ ParabolicCuspClass (chosenAmbientWPLift W g n X).group)
  (hs : Stable g n) (hβ : SourceLabelsAgreeAtLift A hc W (chosenAmbientWPLift W g n) β hs)

include W S hs hβ

theorem original_fixed_cap_shape_count_lintegral (hg : 3 ≤ g) (a : ActualCapStar n)
    (d : ℝ) (φ : ℝ → ℝ≥0∞) (hφ : Measurable φ) :
    let D := actualCapStarData g a
    Measurable (trueShapeLengthSumAtLift A hc (chosenAmbientWPLift W g n) β D d (fun x => φ (x 0))) ∧
      (∫⁻ X, trueShapeLengthSumAtLift A hc (chosenAmbientWPLift W g n) β D d (fun x => φ (x 0)) X ∂wpProbability G g n) =
        (G.wpMeasure g n (fun _ => 0) univ)⁻¹ *
          ∫⁻ L in Icc 0 d, φ L * ENNReal.ofReal
            (oneBoundaryEnd P g (n-a.1.val) L * oneBoundaryEnd P 0 a.1.val L * L) := by
  intro D
  let k := a.1.val
  have hk : 2 ≤ k := (Finset.mem_Icc.mp a.1.property).1
  have h11 : (g,n) ≠ (1,1) := fun e => by have h := congrArg Prod.fst e; omega
  have h20 : (g,n) ≠ (2,0) := fun e => by have h := congrArg Prod.fst e; omega
  obtain ⟨hMeas,hCut⟩ := TrueCutClassical.genuine_marked_length_cut A hc W S β hs hβ h11 h20 1 D
    (actualCapStarStable g (by omega) a) (generalPlanarStarCut_connected g n 1 (fun _ => k) a.2)
    (generalPlanarStarCut_euler g n 1 (fun _ => k) a.2) d (fun x => φ (x 0))
    (hφ.comp (measurable_pi_apply 0))
  refine ⟨hMeas,?_⟩
  have hIndex : D.orientationStabilizerIndex = 1 :=
    generalPlanarStarCut_orientation_index g n 1 (fun _ => k) a.2 (by omega)
  change (∫⁻ X, trueShapeLengthSumAtLift A hc (chosenAmbientWPLift W g n) β D d
    (fun x => φ (x 0)) X ∂G.wpMeasure g n (fun _ => 0)) = _ at hCut
  rw [wpProbability,lintegral_smul_measure,hCut,hIndex,Nat.cast_one,inv_one,one_mul,smul_eq_mul]
  congr 1
  let B := {x : Fin 1 → ℝ | ∀ e, 0 < x e ∧ x e ≤ d}
  have hB : B = (fun x : Fin 1 → ℝ => x 0) ⁻¹' Ioc 0 d := by
    ext x
    change (∀ e, 0 < x e ∧ x e ≤ d) ↔ 0 < x 0 ∧ x 0 ≤ d
    exact ⟨fun h => h 0, fun h e => by rwa [Fin.eq_zero e]⟩
  have hMeasB : MeasurableSet B := hB ▸ measurableSet_Ioc.preimage (measurable_pi_apply 0)
  let f (L : ℝ) := φ L * ENNReal.ofReal
    (oneBoundaryEnd P g (n-k) L * oneBoundaryEnd P 0 k L * L)
  have hVolume (x : Fin 1 → ℝ) (hx : x ∈ B) :
      D.volumeProduct G x = oneBoundaryEnd P g (n-k) (x 0) * oneBoundaryEnd P 0 k (x 0) := by
    rw [generalPlanarStar_volumeProduct P G g n 1 (fun _ => k) a.2 (by omega) (fun _ => hk)
      x (fun i => (hx i).1.le)]
    have hx' : x = (fun _ => x 0) := funext fun i => congrArg x (Fin.eq_zero i)
    rw [hx']
    dsimp only [generalPlanarStarRootLengths,generalPlanarStarLeafLengths,oneBoundaryEnd]
    rw [show (∑ _i : Fin 1,k) = k from Fin.sum_univ_one _,Fin.prod_univ_one]
  have hIntegrand :
      (∫⁻ x : Fin 1 → ℝ in B, φ (x 0) * ENNReal.ofReal (D.volumeProduct G x) *
        ∏ e, ENNReal.ofReal (x e)) = ∫⁻ x : Fin 1 → ℝ in B, f (x 0) := by
    apply setLIntegral_congr_fun hMeasB
    intro x hx
    change φ (x 0) * ENNReal.ofReal (D.volumeProduct G x) * (∏ i, ENNReal.ofReal (x i)) = f (x 0)
    rw [hVolume x hx,Fin.prod_univ_one,mul_assoc,←ENNReal.ofReal_mul' (hx 0).1.le]
  let e := MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)
  have hm := (volume_preserving_piUnique (fun _ : Fin 1 => ℝ)).symm
  have ht := hm.setLIntegral_comp_preimage_emb e.symm.measurableEmbedding
    (fun x : Fin 1 → ℝ => f (x 0)) B
  have hSet : e.symm ⁻¹' B = Ioc 0 d := by
    rw [hB]
    rfl
  rw [hSet] at ht
  refine hIntegrand.trans (ht.symm.trans ?_)
  change (∫⁻ L in Ioc 0 d, f L) = ∫⁻ L in Icc 0 d, f L
  rw [restrict_Ioc_eq_restrict_Icc]

theorem original_fixed_cap_census_count_lintegral
    (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
    (hg : 3 ≤ g) (d : ℝ) (φ : ℕ → ℝ → ℝ≥0∞) (hφ : ∀ k, Measurable (φ k)) :
    (∫⁻ X, (∑ a : ActualCapStar n, trueShapeLengthSumAtLift A hc (chosenAmbientWPLift W g n) β (actualCapStarData g a) d
        (fun x => φ a.1.val (x 0)) X) ∂wpProbability G g n) =
      ∑ k : ↥(Finset.Icc 2 n),
        ∫⁻ X, typeSum H X k.val d (φ k.val) ∂wpProbability G g n := by
  classical
  let L (a : ActualCapStar n) := trueShapeLengthSumAtLift A hc (chosenAmbientWPLift W g n) β (actualCapStarData g a) d
    (fun x => φ a.1.val (x 0))
  have hEach (a : ActualCapStar n) := original_fixed_cap_shape_count_lintegral A hc W S β hs hβ
    hg a d (φ a.1.val) (hφ _)
  change (∫⁻ X, (∑ a, L a X) ∂wpProbability G g n) = _
  rw [lintegral_finsetSum Finset.univ (f := L) (fun a _ => (hEach a).1)]
  change (∑ a : ActualCapStar n, ∫⁻ X, L a X ∂wpProbability G g n) = _
  unfold ActualCapStar
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro k _
  let B := (G.wpMeasure g n (fun _ => 0) univ)⁻¹ *
    ∫⁻ L in Icc 0 d, φ k.val L * ENNReal.ofReal
      (oneBoundaryEnd P g (n-k.val) L * oneBoundaryEnd P 0 k.val L * L)
  calc
    _ = ∑ _ : PlanarLabelBlocks n 1 (fun _ => k.val), B :=
      Finset.sum_congr rfl (fun a _ => (hEach ⟨k,a⟩).2)
    _ = _ := by
      obtain ⟨hk,hkn⟩ := Finset.mem_Icc.mp k.property
      have hLabels : Fintype.card (PlanarLabelBlocks n 1 (fun _ => k.val)) = n.choose k.val := by
        have h := planarLabelBlocks_card n 1 (fun _ => k.val)
        rw [Fin.prod_univ_one,Fin.sum_univ_one,Nat.descFactorial_eq_factorial_mul_choose,
          mul_comm k.val.factorial (n.choose k.val)] at h
        exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos _) h
      have hOrbits : Fintype.card (GeneralPlanarStarOrbit T g n 1 (fun _ => k.val)) = n.choose k.val := by
        have h := generalPlanarStarOrbit_card T g n 1 (fun _ => k.val) (by omega) (fun _ => hk)
        rw [Fin.prod_univ_one,Fin.sum_univ_one,Nat.descFactorial_eq_factorial_mul_choose,
          mul_comm k.val.factorial (n.choose k.val)] at h
        exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos _) h
      rw [typeSum_lintegral H T MI (by omega) k.val hk hkn d _ (hφ _),hOrbits,
        Finset.sum_const,Finset.card_univ,hLabels,nsmul_eq_mul]
      dsimp only [B]
      ac_rfl

end WP.V5.Stage1.PruningAttachment
