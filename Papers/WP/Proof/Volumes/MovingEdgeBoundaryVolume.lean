import Papers.WP.Proof.Volumes.BoundaryBoxBridge
import Papers.WP.Proof.Volumes.GrowingBoundaryMoments
import Papers.WP.Proof.Marked.GrowingProfile
import Papers.WP.Proof.Geometry.Bridge
import Papers.WP.Proof.Critical.CutBoundaryEnvelope

/-! The exact WP boundary-volume estimate on the growing windows of (K.8). -/
noncomputable section
set_option autoImplicit false

universe u v

namespace WP

open BoundaryConvolution Set
open scoped BigOperators

private theorem boundaryVolumeModel_zero_prefix_div_eq_tsum (P : PsiTheory) (g q r : ℕ)
    (L : Fin r → ℝ) :
    boundaryVolumeModel P g (q+r) (Fin.append (fun _ : Fin q => 0) L) / volumeModel P g (q+r) =
      ∑' d : Fin r → ℕ, profile P g (List.replicate q 0 ++ List.ofFn d) 0 *
        boundaryDegreeWeight r L d := by
  classical
  let B := dimension g (q+r)
  rw [boundaryVolumeModel_zero_prefix_box P g q r B le_rfl,Finset.sum_div]
  trans ∑ d ∈ externalDegreeBox r B,
    profile P g (List.replicate q 0 ++ List.ofFn d) 0 * boundaryDegreeWeight r L d
  · apply Finset.sum_congr rfl
    intro d _
    have h := mixedBracket_div_volumeModel_eq_profile P g (List.replicate q 0 ++ List.ofFn d)
    simp only [List.length_append,List.length_replicate,List.length_ofFn] at h
    rw [mul_comm,mul_div_assoc,h,mul_comm]
  · symm
    apply tsum_eq_sum
    intro d hd
    have hd' : ¬ ∀ i, d i ≤ B := fun h => hd ((mem_externalDegreeBox r B d).mpr h)
    push Not at hd'
    obtain ⟨i,hi⟩ := hd'
    have hex : dimension g (q+r) < ∑ j, d j :=
      hi.trans_le (Finset.single_le_sum (fun j _ => Nat.zero_le (d j)) (Finset.mem_univ i))
    have hsum : dimension g (List.replicate q 0 ++ List.ofFn d).length <
        (List.replicate q 0 ++ List.ofFn d).sum := by
      simpa only [List.length_append,List.length_replicate,List.length_ofFn,
        List.sum_append,List.sum_replicate,nsmul_zero,zero_add,List.sum_ofFn] using hex
    unfold profile
    rw [normalized_excess P g _ 0 hsum,zero_div,zero_mul]

/-- The exact boundary-to-cusp ratio with an arbitrary prefix of zero lengths. -/
theorem boundaryVolumeModel_zero_prefix_div_eq_profile_tsum (P : PsiTheory) (g q r : ℕ)
    (L : Fin r → ℝ) :
    boundaryVolumeModel P g (q + r) (Fin.append (fun _ : Fin q => 0) L) / volumeModel P g (q + r) =
      ∑' d : Fin r → ℕ, profile P g (List.replicate q 0 ++ List.ofFn d) 0 *
        boundaryDegreeWeight r L d :=
  boundaryVolumeModel_zero_prefix_div_eq_tsum P g q r L

/-- The relative WP volume loss with r actual waist lengths and q cusp
zeros. The constant and genus threshold precede every marking and length
vector. The quadratic length bound is valid on the whole nonnegative box. -/
theorem moving_edge_boundary_volume_all_lengths (P : PsiTheory)
    (G : External.WeilPeterssonGeometry.{u,v} P) :
    ∃ C : ℝ, 0 < C ∧ ∃ g₀ : ℕ, ∀ (g q r : ℕ), g₀ ≤ g → 1 ≤ r →
      ((q+r : ℕ) : ℝ) ≤ Real.sqrt g → ∀ L : Fin r → ℝ, (∀ i, 0 ≤ L i) →
      let V := External.wpVolume G g (q+r) (Fin.append (fun _ : Fin q => 0) L)
      let V₀ := External.cuspVolume G g (q+r)
      let Z := ∏ i, boundaryFactor 0 (L i)
      0 ≤ 1-V/(V₀*Z) ∧
        1-V/(V₀*Z) ≤ C * ((((q+r : ℕ) : ℝ)+1)/g) * ((r:ℝ)/8 * ∑ i, (L i)^2) := by
  obtain ⟨C,hC,g₀,hcoeff⟩ := profile_growing_markings_genus_bound P 1 zero_lt_one
  refine ⟨C,hC,max 2 g₀,?_⟩
  intro g q r hg hr hmarks L hL
  dsimp only
  let p := q+r
  let Z := ∏ i, boundaryFactor 0 (L i)
  let F (d : Fin r → ℕ) := profile P g (List.replicate q 0 ++ List.ofFn d) 0
  let w := boundaryDegreeWeight r L
  let K := C*((p:ℝ)+1)/(g:ℝ)
  have hg₂ : 2 ≤ g := (le_max_left _ _).trans hg
  have hp : 1 ≤ p := by dsimp [p]; omega
  have hs : Stable g p := by unfold Stable; omega
  have hG : 0 < (g:ℝ) := by exact_mod_cast (show 0 < g by omega)
  have hcomp : g ≤ complexity g p := by unfold complexity; omega
  have hpm : (p:ℝ) ≤ 1*Real.sqrt (complexity g p:ℝ) := by
    rw [one_mul]
    exact hmarks.trans (Real.sqrt_le_sqrt (by exact_mod_cast hcomp))
  have hZ : 0 < Z := Finset.prod_pos (fun i _ => zero_lt_one.trans_le (one_le_boundaryFactor 0 (L i)))
  have hWeight (d : Fin r → ℕ) : 0 ≤ w d := boundaryDegreeWeight_nonneg r L d
  have hF (d : Fin r → ℕ) : 0 ≤ F d ∧ 0 ≤ 1-F d ∧ 1-F d ≤ K*boundaryProfileMoment d := by
    let b := List.replicate q 0 ++ List.ofFn d
    have hlen : b.length = p := by simp [b,p]
    have hd := hcoeff g ((le_max_right _ _).trans hg) p hp hpm b hlen 0 ⟨le_rfl,y₀_pos.le⟩
    have hB := normalized_profile_bounds P g b (by rwa [hlen]) (by omega) 0 ⟨le_rfl,y₀_pos.le⟩
    refine ⟨hB.1,hd.1,hd.2.trans ?_⟩
    have hb : b.sum = ∑ i, d i := by simp [b,List.sum_ofFn]
    have hM : boundaryProfileMoment d = (b.sum:ℝ)*(b.sum+1) := by
      simp only [boundaryProfileMoment,hb,Nat.cast_sum]
    rw [hM]
    dsimp only [K]
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hG.le
    have hsquare : 0 ≤ (p:ℝ)*(b.sum:ℝ)^2 := by positivity
    have hh := mul_nonneg hC.le hsquare
    nlinarith only [hh]
  have hW := boundaryDegreeWeight_summable r L
  have hwF : Summable (fun d => F d*w d) := by
    refine hW.of_nonneg_of_le (fun d => mul_nonneg (hF d).1 (hWeight d)) (fun d => ?_)
    exact mul_le_of_le_one_left (hWeight d) (sub_nonneg.mp (hF d).2.1)
  have hLoss : Summable (fun d => (1-F d)*w d) := by
    convert hW.sub hwF using 1
    ext d
    ring
  have hSum : (∑' d, (1-F d)*w d) = Z -
      boundaryVolumeModel P g p (Fin.append (fun _ : Fin q => 0) L) / volumeModel P g p := by
    rw [boundaryVolumeModel_zero_prefix_div_eq_tsum,show Z = ∑' d, w d from (boundaryDegreeWeight_tsum r L).symm]
    rw [←hW.tsum_sub hwF]
    apply tsum_congr
    intro d
    ring
  have hMoment := boundary_degree_quadratic_moment r hr L
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hBound : (∑' d, (1-F d)*w d) ≤ K * (((r:ℝ)/8 * ∑ i, (L i)^2)*Z) := by
    calc
      _ ≤ ∑' d, K*(boundaryProfileMoment d*w d) :=
        hLoss.tsum_le_tsum (fun d => by
          rw [←mul_assoc]
          exact mul_le_mul_of_nonneg_right (hF d).2.2 (hWeight d)) (hMoment.1.mul_left K)
      _ = K * ∑' d, boundaryProfileMoment d*w d := tsum_mul_left
      _ ≤ _ := mul_le_mul_of_nonneg_left hMoment.2 hK
  have hL' : ∀ i, 0 ≤ (Fin.append (fun _ : Fin q => 0) L) i :=
    (Fin.forall_fin_add _).mpr ⟨fun i => by simp,fun i => by simpa using hL i⟩
  rw [Geometry.wpVolume_eq_boundaryVolumeModel P G g p _ hs hL',
    Geometry.cuspVolume_eq_volumeModel P G g p hs]
  change 0 ≤ 1 - _ / (_*Z) ∧ 1 - _ / (_*Z) ≤ _
  have hDivide : 1-boundaryVolumeModel P g p (Fin.append (fun _ : Fin q => 0) L) /
      (volumeModel P g p*Z) = (∑' d, (1-F d)*w d)/Z := by
    rw [hSum,sub_div,div_self hZ.ne',div_mul_eq_div_div]
  rw [hDivide]
  refine ⟨div_nonneg (tsum_nonneg (fun d => mul_nonneg (hF d).2.1 (hWeight d))) hZ.le,?_⟩
  apply (div_le_iff₀ hZ).2
  convert hBound using 1
  dsimp [K,p]
  ring

/-- Equation (K.8) for all growing length boxes, with the same
WP measure in the numerator and cusp normalizing volume. At zero
length the displayed sinh factor is extended continuously by 1. -/
theorem moving_edge_boundary_volume_K8 (P : PsiTheory)
    (G : External.WeilPeterssonGeometry.{u,v} P) (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ g₀ : ℕ, ∀ (g q : ℕ), g₀ ≤ g →
      ((q+r : ℕ) : ℝ) ≤ Real.sqrt g → ∀ S : ℝ, 0 ≤ S → ∀ L : Fin r → ℝ,
      (∀ i, L i ∈ Icc 0 S) →
      ∃ ε : ℝ, |ε| ≤ C * ((((q+r : ℕ) : ℝ)+1)/g) * (1+r*S)^(r+2) ∧
        External.wpVolume G g (q+r) (Fin.append (fun _ : Fin q => 0) L) =
          External.cuspVolume G g (q+r) *
            (∏ i, if L i = 0 then 1 else Real.sinh (L i/2)/(L i/2)) * (1+ε) := by
  obtain ⟨C,hC,g₀,hbound⟩ := moving_edge_boundary_volume_all_lengths P G
  let B := C*(1+(r:ℝ)^2/8)
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B,hB,max 2 g₀,?_⟩
  intro g q hg hmarks S hS L hL
  have hg₂ : 2 ≤ g := (le_max_left _ _).trans hg
  by_cases hr : r = 0
  · subst r
    refine ⟨0,by simp only [abs_zero]; positivity,?_⟩
    have hz : Fin.append (fun _ : Fin q => (0:ℝ)) L = (fun _ => 0) := by
      funext i
      refine Fin.addCases (m := q) (n := 0) (motive := fun i => Fin.append (fun _ => 0) L i = 0)
        (fun j => by
          change Fin.append (fun _ : Fin q => (0:ℝ)) L (Fin.castAdd 0 j) = 0
          rw [Fin.append_left]) (fun j => Fin.elim0 j) i
    rw [hz]
    simp [External.cuspVolume]
  have hr₁ : 1 ≤ r := by omega
  let p := q+r
  let V := External.wpVolume G g p (Fin.append (fun _ : Fin q => 0) L)
  let V₀ := External.cuspVolume G g p
  let Z := ∏ i, boundaryFactor 0 (L i)
  let ε := V/(V₀*Z)-1
  have hZ : 0 < Z := Finset.prod_pos (fun i _ => boundaryFactor_pos 0 (L i))
  have hp : 1 ≤ p := by dsimp [p]; omega
  have hs : Stable g p := by unfold Stable; omega
  have hV₀ : 0 < V₀ := by
    dsimp only [V₀]
    rw [Geometry.cuspVolume_eq_volumeModel P G g p hs]
    exact WP.Critical.cut_volumeModel_pos P g p hp hs
  have h := hbound g q r ((le_max_right _ _).trans hg) hr₁ hmarks L (fun i => (hL i).1)
  have hε : ε ≤ 0 := by
    have h' : 0 ≤ 1-V/(V₀*Z) := h.1
    dsimp only [ε]
    linarith
  refine ⟨ε,?_,?_⟩
  · rw [abs_of_nonpos hε,show -ε = 1-V/(V₀*Z) by dsimp [ε]; ring]
    have hsum : (∑ i, (L i)^2) ≤ (r:ℝ)*S^2 := by
      calc
        _ ≤ ∑ _ : Fin r, S^2 := Finset.sum_le_sum
          (fun i _ => pow_le_pow_left₀ (hL i).1 (hL i).2 2)
        _ = _ := by simp
    let A := 1+(r:ℝ)*S
    have hA : 1 ≤ A := by dsimp [A]; have := mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) hS; linarith
    have hrR : (1:ℝ) ≤ r := by exact_mod_cast hr₁
    have hSA : S ≤ A := by
      dsimp [A]
      have := mul_le_mul_of_nonneg_right hrR hS
      linarith
    have hSexp : S^2 ≤ A^(r+2) :=
      (pow_le_pow_left₀ hS hSA 2).trans (pow_le_pow_right₀ hA (by omega))
    have hR : (r:ℝ)/8 * ∑ i, (L i)^2 ≤ ((r:ℝ)^2/8)*A^(r+2) := by
      calc
        _ ≤ (r:ℝ)/8 * ((r:ℝ)*S^2) := mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = ((r:ℝ)^2/8)*S^2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hSexp (by positivity)
    refine h.2.trans ?_
    calc
      _ ≤ C * ((((q+r : ℕ):ℝ)+1)/g) * (((r:ℝ)^2/8)*A^(r+2)) :=
        mul_le_mul_of_nonneg_left hR (by positivity)
      _ = (C*((r:ℝ)^2/8)) * ((((q+r : ℕ):ℝ)+1)/g) * A^(r+2) := by ring
      _ ≤ _ := by
        have hCB : C*((r:ℝ)^2/8) ≤ B := by dsimp only [B]; nlinarith only [hC]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCB (by positivity)) (by positivity)
  · simp_rw [← (boundary_factor_endpoints _).1]
    change V = V₀*Z*(1+ε)
    rw [show 1+ε = V/(V₀*Z) by dsimp [ε]; ring, mul_comm (V₀*Z),
      div_mul_cancel₀ _ (mul_ne_zero hV₀.ne' hZ.ne')]

end WP
