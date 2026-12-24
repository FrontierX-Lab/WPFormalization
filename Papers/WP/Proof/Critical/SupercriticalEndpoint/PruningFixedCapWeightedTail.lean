import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningFixedCapRetainedMajorant
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningHighRetainedLeaf

/-! The original one-waist conductance test contributes a cubic score window.
The uniform planar coefficient bound and the third area moment sum all types. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter MeasureTheory
open scoped ENNReal Classical BigOperators Topology

namespace WP.V5.Stage1.PruningAttachment

open WP WP.External WP.RandomGeometry WP.V5.DenseGeometry WP.V5.DenseM2
open WP.V5.DensePositiveMoments WP.V5.DenseCapCount WP.V5.DenseScales
open WP.V5.Stage1.NestedPlanarOrbits
open WP.V5.Stage1.PositivePlanar WP.V5.Stage1.PositivePlanar.Weighted

universe u v w z

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)

private theorem oneBoundaryEnd_le_exponential (P : PsiTheory) (g m : ℕ)
    (hs : Stable g (m+1)) (L : ℝ) (hL : 0 ≤ L) :
    oneBoundaryEnd P g m L ≤ Real.exp (L / 2) * volumeModel P g (m+1) := by
  unfold oneBoundaryEnd
  have h := boundaryVolumeModel_stable_upper P g (m+1) hs (by omega)
    (Fin.append (fun _ : Fin m => 0) (fun _ : Fin 1 => L)) (by
      intro i
      refine Fin.addCases (fun _ => ?_) (fun _ => ?_) i
      · rw [Fin.append_left]
      · rwa [Fin.append_right])
  simpa [Fin.sum_univ_add] using h

include T MI

private theorem retained_outer_type_mean_le {g n k : ℕ}
    (hg : 3 ≤ g) (hk : 2 ≤ k) (hkn : k ≤ n)
    (d τ : ℝ) (hd : d ≤ 1) (hτ : 0 ≤ τ) :
    (∫⁻ X, typeSum H X k d (retainedOuterAttachmentWeight τ k) ∂wpProbability G g n) ≤
      ENNReal.ofReal (Real.exp 1 * (2 / Real.pi) *
        (2 * primitivePlanarFirstBase P g n k 1) * (physicalP * τ * ((k : ℝ) - 1)) ^ 3) := by
  let L := physicalP * τ * ((k : ℝ) - 1)
  let U := volumeModel P g (n-k+1) * volumeModel P 0 (k+1)
  let V := volumeModel P g n
  let B := Real.exp 1 * (2 / Real.pi) * ((n.choose k : ℝ) / V * U)
  have hV : 0 < V := diagonal_volume_pos_nonempty P g n (by omega) (by unfold Stable; omega)
  have hU : 0 ≤ U := mul_nonneg (volumeModel_nonneg_nonempty P g _ (by omega))
    (volumeModel_nonneg_nonempty P 0 _ (by omega))
  have hK : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hL : 0 ≤ L := mul_nonneg (mul_nonneg (by unfold physicalP; positivity) hτ) (by linarith)
  have hB : 0 ≤ B := by
    dsimp only [B]
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (div_nonneg (by norm_num) Real.pi_pos.le))
      (mul_nonneg (div_nonneg (Nat.cast_nonneg _) hV.le) hU)
  have hOrbit : Fintype.card (GeneralPlanarStarOrbit T g n 1 (fun _ => k)) = n.choose k := by
    have h := generalPlanarStarOrbit_card T g n 1 (fun _ => k) (by omega) (fun _ => hk)
    rw [Fin.prod_univ_one,Fin.sum_univ_one,Nat.descFactorial_eq_factorial_mul_choose,
      mul_comm k.factorial (n.choose k)] at h
    exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos k) h
  have hMass : G.wpMeasure g n (fun _ => 0) univ = ENNReal.ofReal V := by
    change _ = ENNReal.ofReal (volumeModel P g n)
    rw [←Geometry.cuspVolume_eq_volumeModel P G g n (by unfold Stable; omega),cuspVolume,wpVolume]
    exact (ENNReal.ofReal_toReal (G.finite_volume g n _ (by unfold Stable; omega) (by simp))).symm
  have hFactor :
      (G.wpMeasure g n (fun _ => 0) univ)⁻¹ * (n.choose k : ℝ≥0∞) =
        ENNReal.ofReal ((n.choose k : ℝ) / V) := by
    rw [hMass,ENNReal.ofReal_div_of_pos hV,ENNReal.ofReal_natCast,div_eq_mul_inv,mul_comm]
  rw [typeSum_lintegral H T MI (by omega) k hk hkn d _ (measurable_retainedOuterAttachmentWeight τ k),
    hOrbit,hFactor,←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,←lintegral_indicator measurableSet_Icc]
  let f (x : ℝ) := ENNReal.ofReal ((n.choose k : ℝ) / V) *
    (retainedOuterAttachmentWeight τ k x *
      ENNReal.ofReal (oneBoundaryEnd P g (n-k) x * oneBoundaryEnd P 0 k x * x))
  change (∫⁻ x, (Icc 0 d).indicator f x) ≤ _
  have hf : (Icc 0 d).indicator f ≤ (Icc 0 L).indicator (fun _ => ENNReal.ofReal (B * L ^ 2)) := by
    intro x
    by_cases hx : x ∈ Icc 0 d
    · rw [indicator_of_mem hx]
      by_cases hLx : x ≤ L
      · rw [indicator_of_mem (show x ∈ Icc 0 L from ⟨hx.1,hLx⟩)]
        have hLeft := oneBoundaryEnd_nonneg P G g (n-k) (by unfold Stable; omega) x hx.1
        have hRight := oneBoundaryEnd_nonneg P G 0 k (by unfold Stable; omega) x hx.1
        have hProd :
            oneBoundaryEnd P g (n-k) x * oneBoundaryEnd P 0 k x ≤ Real.exp 1 * U := by
          calc
            _ ≤ (Real.exp (x/2) * volumeModel P g (n-k+1)) *
                (Real.exp (x/2) * volumeModel P 0 (k+1)) :=
              mul_le_mul (oneBoundaryEnd_le_exponential P g _ (by unfold Stable; omega) x hx.1)
                (oneBoundaryEnd_le_exponential P 0 k (by unfold Stable; omega) x hx.1) hRight
                (mul_nonneg (Real.exp_pos _).le (volumeModel_nonneg_nonempty P g _ (by omega)))
            _ = Real.exp x * U := by
              calc
                _ = (Real.exp (x/2) * Real.exp (x/2)) * U := by dsimp only [U]; ring
                _ = _ := by rw [←Real.exp_add, show x/2+x/2 = x by ring]
            _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hx.2.trans hd)) hU
        dsimp only [f]
        rw [retainedOuterAttachmentWeight,ite_eq_left (show x ≤ physicalP * τ * ((k : ℝ) - 1) from hLx),
          ←ENNReal.ofReal_mul (mul_nonneg (div_nonneg hx.1 Real.pi_pos.le) (by norm_num)),
          ←ENNReal.ofReal_mul (div_nonneg (Nat.cast_nonneg _) hV.le)]
        apply ENNReal.ofReal_le_ofReal
        calc
          _ = ((2 / Real.pi) * ((n.choose k : ℝ) / V)) *
              ((oneBoundaryEnd P g (n-k) x * oneBoundaryEnd P 0 k x) * x ^ 2) := by ring
          _ ≤ ((2 / Real.pi) * ((n.choose k : ℝ) / V)) * ((Real.exp 1 * U) * L ^ 2) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hProd (pow_le_pow_left₀ hx.1 hLx 2) (sq_nonneg _) (by positivity))
              (by positivity)
          _ = _ := by dsimp only [B]; ring
      · have hNo : ¬ x ≤ physicalP * τ * ((k : ℝ) - 1) := hLx
        simp only [f,retainedOuterAttachmentWeight,ite_eq_right hNo,zero_mul,mul_zero,zero_le]
    · rw [indicator_of_notMem hx]
      exact zero_le
  apply (lintegral_mono hf).trans_eq
  rw [lintegral_indicator measurableSet_Icc,lintegral_const,Measure.restrict_apply_univ,Real.volume_Icc,
    sub_zero,←ENNReal.ofReal_mul (mul_nonneg hB (sq_nonneg _))]
  congr 1
  dsimp only [B,U,V,L,primitivePlanarFirstBase]
  ring

/-- Uniform all-type expectation of the original retained outer length test. -/
theorem retained_outer_type_census_mean_le_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ → ℕ, DenseGrowth n → ∀ᶠ g in atTop,
      ∀ d τ : ℝ, d ≤ 1 → 0 ≤ τ →
        (∑ k : ↥(Finset.Icc 2 (n g)),
          ∫⁻ X, typeSum H X k.val d (retainedOuterAttachmentWeight τ k.val) ∂wpProbability G g (n g)) ≤
            ENNReal.ofReal (C * (n g : ℝ) * τ^3 * (denseEpsilon g (n g)) ^ (-(3/2) : ℝ)) := by
  obtain ⟨A,hA,hBase⟩ := primitive_planar_first_base_bound P
  obtain ⟨C₃,hC₃,hThird⟩ := actual_moment_critical_bound P 3 (by norm_num)
  have hP : 0 < physicalP := by unfold physicalP; positivity
  have hxC := Analysis.critical_x_pos
  let K := Real.exp 1 * (2 / Real.pi) * 6 * (xCritical / (4 * physicalP)) * physicalP^3
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨K*C₃,mul_pos hK hC₃,?_⟩
  intro n hn
  have ht := DenseShifts.dense_saddle_tendsto_left n hn
  have hninf := DenseShifts.dense_cusps_tendsto n hn
  filter_upwards [eventually_ge_atTop 3,hninf.eventually_ge_atTop 2,
    primitive_planar_size_eventually n hninf A,ht.eventually self_mem_nhdsWithin,
    ht.eventually ((eventually_gt_nhds hxC).filter_mono nhdsWithin_le_nhds),ht.eventually hThird] with
    g hg hng hsize hxlt hxpos hM
  intro d τ hd hτ
  let x := primitiveSaddleX g (n g)
  let q := primitivePlanarEffectiveScale g (n g)
  have hx : x ∈ Ico (0 : ℝ) xCritical := ⟨hxpos.le,hxlt⟩
  have hq : 0 < q := (hBase g (n g) (by omega) hng hsize).1
  have hqBound : q ≤ (n g : ℝ) * (xCritical / (4 * physicalP)) := by
    have h := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hx.2.le (by positivity : 0 ≤ 4 * physicalP))
      (Nat.cast_nonneg (α := ℝ) (n g))
    simpa only [q,primitivePlanarEffectiveScale,physicalP,mul_div_assoc] using h
  let w (k : ℕ) := ((k : ℝ)-1)^3 * generalPlanarTypeWeight P k x
  have hw (k : ℕ) (hk : 2 ≤ k) : 0 ≤ w k := by
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    exact mul_nonneg (pow_nonneg (by linarith) _) (general_planar_type_weight_nonneg P k x hx.1)
  have hType (k : ↥(Finset.Icc 2 (n g))) :
      (∫⁻ X, typeSum H X k.val d (retainedOuterAttachmentWeight τ k.val) ∂wpProbability G g (n g)) ≤
        ENNReal.ofReal (K * (n g : ℝ) * τ^3 * w k.val) := by
    obtain ⟨hk,hkn⟩ := Finset.mem_Icc.mp k.property
    apply (retained_outer_type_mean_le T MI hg hk hkn d τ hd hτ).trans
    apply ENNReal.ofReal_le_ofReal
    have hfirst := (hBase g (n g) (by omega) hng hsize).2 k.val hk hkn (Real.sqrt q)
    change primitivePlanarFirstBase P g (n g) k.val (Real.sqrt q / Real.sqrt q) ≤ _ at hfirst
    rw [div_self (Real.sqrt_pos.mpr hq).ne',Real.sq_sqrt hq.le] at hfirst
    have hbase : 2 * primitivePlanarFirstBase P g (n g) k.val 1 ≤
        6 * q * generalPlanarTypeWeight P k.val x := by
      rw [generalPlanarTypeWeight,ite_eq_left hk]
      nlinarith only [hfirst]
    have hpref := hbase.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqBound (by norm_num))
      (general_planar_type_weight_nonneg P k.val x hx.1))
    have hk' : (2 : ℝ) ≤ k.val := by exact_mod_cast hk
    calc
      _ ≤ Real.exp 1 * (2 / Real.pi) *
          (6 * ((n g : ℝ) * (xCritical / (4 * physicalP))) * generalPlanarTypeWeight P k.val x) *
            (physicalP * τ * ((k.val : ℝ) - 1)) ^ 3 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpref (by positivity))
          (pow_nonneg (mul_nonneg (mul_nonneg hP.le hτ) (by linarith)) _)
      _ = _ := by dsimp only [K,w]; ring
  have hSum :
      (∑ k : ↥(Finset.Icc 2 (n g)), w k.val) ≤ retainedTypeMoment P x (n g) 3 := by
    unfold retainedTypeMoment
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => ((j : ℝ) + 1)^3 * generalPlanarTypeWeight P (j+2) x)]
    apply Finset.sum_le_sum_of_injOn (fun k : ↥(Finset.Icc 2 (n g)) => k.val-2)
    · intro i _ j _ hij
      apply Subtype.ext
      have hi := (Finset.mem_Icc.mp i.property).1
      have hj := (Finset.mem_Icc.mp j.property).1
      dsimp only at hij
      omega
    · intro j hj
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_range.mpr (by have hi := Finset.mem_Icc.mp i.property; omega)
    · intro i _
      have hi := (Finset.mem_Icc.mp i.property).1
      have he : i.val-2+2 = i.val := Nat.sub_add_cancel hi
      apply le_of_eq
      rw [he,Nat.cast_sub hi]
      dsimp only [w]
      ring
    · intro j _ _
      exact mul_nonneg (by positivity) (general_planar_type_weight_nonneg P _ x hx.1)
  have hMoment : retainedTypeMoment P x (n g) 3 ≤ C₃ * (denseEpsilon g (n g)) ^ (-(3/2) : ℝ) := by
    apply (retained_type_moment_le_areaMoment P x hx _ 3 (by norm_num)).trans
    convert hM using 1
    norm_num [x,denseEpsilon]
  have hScale : 0 ≤ K * (n g : ℝ) * τ^3 := mul_nonneg (mul_nonneg hK.le (Nat.cast_nonneg _)) (pow_nonneg hτ _)
  calc
    _ ≤ ∑ k : ↥(Finset.Icc 2 (n g)), ENNReal.ofReal (K * (n g : ℝ) * τ^3 * w k.val) :=
      Finset.sum_le_sum (fun k _ => hType k)
    _ = ENNReal.ofReal (K * (n g : ℝ) * τ^3 * ∑ k : ↥(Finset.Icc 2 (n g)), w k.val) := by
      rw [Finset.mul_sum]
      exact (ENNReal.ofReal_sum_of_nonneg (s := Finset.univ)
        (fun (k : ↥(Finset.Icc 2 (n g))) _ => mul_nonneg hScale
          (hw k.val (Finset.mem_Icc.mp k.property).1))).symm
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      exact (mul_le_mul_of_nonneg_left (hSum.trans hMoment) hScale).trans_eq (by ring)

end WP.V5.Stage1.PruningAttachment
