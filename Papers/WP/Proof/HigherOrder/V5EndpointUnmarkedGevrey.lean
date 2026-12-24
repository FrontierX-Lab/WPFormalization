import Papers.WP.Proof.HigherOrder.V5PurePsiEndpointGevrey

noncomputable section
namespace WP.HigherOrder.V5
open Filter PowerSeries

lemma endpoint_unmarked_all_orders (P : PsiTheory) :
    ∃ C B : ℝ, 0 < C ∧ 0 < B ∧ ∀ g K : ℕ, 2 ≤ g →
      |External.normalizedZeroInstanton g-
        Analysis.inversePowerTruncation actualZeroInstantonGSeries K g| ≤
        C*B^(K+1)*((K+1).factorial:ℝ)/(g:ℝ)^(K+1) ∧
      |External.normalizedZeroInstanton g-
        Analysis.inversePowerTruncation endpointZ K (2*(g:ℝ)-2)| ≤
        C*B^(K+1)*((K+1).factorial:ℝ)/(g:ℝ)^(K+1) ∧
      |Real.pi*pureC P g (List.replicate (3*g-3) 2)-
        Analysis.inversePowerTruncation actualPurePsiEndpointSeries K g| ≤
        C*B^(K+1)*((K+1).factorial:ℝ)/(g:ℝ)^(K+1) := by
  obtain ⟨Cg,Bg,hCg,hBg,hgerr⟩ := Analysis.GevreyOneSequence.all_orders _ _
    tendsto_natCast_atTop_atTop _ zero_instanton_genus_gevrey_sequence
  obtain ⟨Ch,Bh,hCh,hBh,hherr⟩ := Analysis.GevreyOneSequence.all_orders _ _
    endpoint_base_scale_tendsto _ normalizedZeroInstanton_gevrey_one_sequence
  obtain ⟨Cp,Bp,hCp,hBp,hperr⟩ := purePsiEndpoint_all_orders P
  let C : ℝ := Cg+Ch+Cp
  let B : ℝ := Bg+Bh+Bp
  have hC : 0 < C := by dsimp [C]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hCgC : Cg ≤ C := by dsimp [C]; linarith
  have hChC : Ch ≤ C := by dsimp [C]; linarith
  have hCpC : Cp ≤ C := by dsimp [C]; linarith
  have hBgB : Bg ≤ B := by dsimp [B]; linarith
  have hBhB : Bh ≤ B := by dsimp [B]; linarith
  have hBpB : Bp ≤ B := by dsimp [B]; linarith
  refine ⟨C,B,hC,hB,?_⟩
  intro g K hg
  have hgpos : (0:ℝ) < g := by exact_mod_cast (show 0<g by omega)
  have hgr : (2:ℝ) ≤ g := by exact_mod_cast hg
  have hscale : ((2*g-2:ℕ):ℝ) = 2*(g:ℝ)-2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ 2*g)]
    push_cast
    ring
  have hscalePos : (0:ℝ) < ((2*g-2:ℕ):ℝ) := by rw [hscale]; linarith
  have hscaleGe : (g:ℝ) ≤ ((2*g-2:ℕ):ℝ) := by rw [hscale]; linarith
  refine ⟨?_,?_,?_⟩
  · apply (hgerr g hgpos K).trans
    gcongr
  · have he := hherr g hscalePos K
    rw [hscale] at he
    apply he.trans
    gcongr
    linarith
  · apply (hperr g K hg).trans
    gcongr

end WP.HigherOrder.V5
