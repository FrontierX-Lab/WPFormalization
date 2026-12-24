import Papers.WP.Proof.Volumes.CriticalVolumeLowerProved
import Papers.WP.Proof.Geometry.Bridge

/-! Retained exponential normalization of literal volumeModel and WP volumes.
The independent all-cusp ratio rate is used without any n^2/g smallness.
No raw-tail theorem, volume lower bound field, or desired limit is an input. -/
noncomputable section
namespace WP.V5.Stage1.RetainedTheta
open WP Set Filter
open scoped Topology

/-- Summing actual successive log increments gives the exact triangular loss. -/
lemma triangular_log_sum (f : ℕ → ℝ) (κ g : ℝ) (_hg : 0 < g)
    (hstep : ∀ j : ℕ, |f (j+1)-f j| ≤ κ*((j:ℝ)+1)/g) (n : ℕ) :
    |f n-f 0| ≤ κ*(n:ℝ)*((n:ℝ)+1)/(2*g) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      |f (n+1)-f 0| = |(f (n+1)-f n)+(f n-f 0)| := by congr 1; ring
      _ ≤ |f (n+1)-f n|+|f n-f 0| := abs_add_le _ _
      _ ≤ κ*((n:ℝ)+1)/g+κ*(n:ℝ)*((n:ℝ)+1)/(2*g) := add_le_add (hstep n) ih
      _ = κ*((n+1:ℕ):ℝ)*(((n+1:ℕ):ℝ)+1)/(2*g) := by push_cast; ring

/-- One actual factorial-normalized cusp increment, for arbitrary density. -/
lemma normalized_log_step (P : PsiTheory) (g j : ℕ) (hg : 2 ≤ g)
    (hclosed : 0 < volumeModel P g 0) (C : ℝ) (hC : 0 ≤ C)
    (hsmall : C/(g:ℝ) ≤ 1/2)
    (herr : |(volumeModel P g (j+1)/(2*g*volumeModel P g j))/
      profileC ((j:ℝ)/g)-1| ≤ C/g) :
    |Real.log (normalizedVolume P g (j+1))-Real.log (normalizedVolume P g j)| ≤
      (2*C+2)*((j:ℝ)+1)/g := by
  have hgp : 0 < (g:ℝ) := by exact_mod_cast (show 0 < g by omega)
  have hs := diagonal_cusp_log_increment_error_independent P g j hg hclosed C hC hsmall herr
  have hp := Analysis.chainCuspLogProfile_abs_linear ((j:ℝ)/g) (by positivity)
  have ht := abs_add_le
    (Real.log (normalizedVolume P g (j+1))-Real.log (normalizedVolume P g j)-
      Analysis.chainCuspLogProfile ((j:ℝ)/g))
    (Analysis.chainCuspLogProfile ((j:ℝ)/g))
  simp only [sub_add_cancel] at ht
  calc
    _ ≤ (2*C+2)/(g:ℝ)+2*((j:ℝ)/g) := ht.trans (add_le_add hs hp)
    _ ≤ (2*C+2)*((j:ℝ)+1)/g := by
      rw [show (2*C+2)/(g:ℝ)+2*((j:ℝ)/g) = (2*C+2+2*j)/g by ring]
      apply div_le_div_of_nonneg_right _ hgp.le
      nlinarith [mul_nonneg hC (Nat.cast_nonneg (α:=ℝ) j)]

lemma normalized_log_triangular (P : PsiTheory) (g n : ℕ) (hg : 2 ≤ g)
    (hclosed : 0 < volumeModel P g 0) (C : ℝ) (hC : 0 ≤ C)
    (hsmall : C/(g:ℝ) ≤ 1/2)
    (herr : ∀ j : ℕ, |(volumeModel P g (j+1)/(2*g*volumeModel P g j))/
      profileC ((j:ℝ)/g)-1| ≤ C/g) :
    |Real.log (normalizedVolume P g n)-Real.log (normalizedVolume P g 0)| ≤
      (2*C+2)*(n:ℝ)*((n:ℝ)+1)/(2*g) := by
  exact triangular_log_sum (fun j => Real.log (normalizedVolume P g j)) (2*C+2) g
    (by exact_mod_cast (show 0 < g by omega))
    (fun j => normalized_log_step P g j hg hclosed C hC hsmall (herr j)) n

/-- Two-sided retained exponential loss; no conversion to a relative O(n^2/g)
error, and no hypothesis making that error small. -/
lemma normalized_exp_triangular (P : PsiTheory) (g n : ℕ) (hg : 2 ≤ g)
    (hclosed : 0 < volumeModel P g 0) (C : ℝ) (hC : 0 ≤ C)
    (hsmall : C/(g:ℝ) ≤ 1/2)
    (herr : ∀ j : ℕ, |(volumeModel P g (j+1)/(2*g*volumeModel P g j))/
      profileC ((j:ℝ)/g)-1| ≤ C/g) :
    Real.exp (-(2*C+2)*(n:ℝ)*((n:ℝ)+1)/(2*g)) ≤
      normalizedVolume P g n/normalizedVolume P g 0 ∧
    normalizedVolume P g n/normalizedVolume P g 0 ≤
      Real.exp ((2*C+2)*(n:ℝ)*((n:ℝ)+1)/(2*g)) := by
  have hp (j : ℕ) : 0 < normalizedVolume P g j := by
    unfold normalizedVolume
    exact div_pos (diagonal_volume_pos_from_closed_independent P g hg hclosed j) (by positivity)
  have hh := abs_le.mp (normalized_log_triangular P g n hg hclosed C hC hsmall herr)
  have he : Real.exp (Real.log (normalizedVolume P g n)-Real.log (normalizedVolume P g 0)) =
      normalizedVolume P g n/normalizedVolume P g 0 := by
    rw [Real.exp_sub, Real.exp_log (hp n), Real.exp_log (hp 0)]
  constructor
  · have h := Real.exp_le_exp.mpr hh.1
    rw [he] at h
    simpa only [neg_div, neg_mul] using h
  · simpa only [he] using Real.exp_le_exp.mpr hh.2

/-- The actual all-n large-genus envelope, with the independent closed baseline
and independent cusp-ratio rate. The threshold depends on P, not on n. -/
theorem volumeModel_retained_exponential (P : PsiTheory) :
    ∃ β κ : ℝ, 0 < β ∧ 0 < κ ∧ ∃ G : ℕ, 2 ≤ G ∧
      ∀ g ≥ G, ∀ n : ℕ,
        β * ((2*g+n-3).factorial:ℝ) * (4*Real.pi^2)^(2*g+n-3) / Real.sqrt (g:ℝ) *
          Real.exp (-κ*(n:ℝ)*((n:ℝ)+1)/(2*g)) ≤ volumeModel P g n := by
  obtain ⟨B,hB,GB,hbase⟩ := fixed_cusp_zero_one_error_proved P
  obtain ⟨C,hC,GC,hcusp⟩ := volume_ratios_cusp_all_independent P
  obtain ⟨N,hN⟩ := exists_nat_gt (2*(B+C))
  refine ⟨1/(2*Real.sqrt Real.pi),2*C+2,by positivity,by positivity,
    max (max GB GC) (N+2),by omega,?_⟩
  intro g hg n
  have hg2 : 2 ≤ g := by omega
  have hgp : 0 < (g:ℝ) := by exact_mod_cast (show 0 < g by omega)
  have hNg : (N:ℝ) ≤ g := by exact_mod_cast (show N ≤ g by omega)
  have hb : B/(g:ℝ) ≤ 1/2 := (div_le_iff₀ hgp).mpr (by linarith)
  have hc : C/(g:ℝ) ≤ 1/2 := (div_le_iff₀ hgp).mpr (by linarith)
  have h0 := (hbase g (by omega)).1
  have hclosed := normalizedVolume_closed_pos_of_error P g (by omega) B h0 hb
  have hzero := normalizedVolume_closed_lower_of_error P g (by omega) B h0 hb
  have hnormpos : 0 < normalizedVolume P g 0 := by unfold normalizedVolume; positivity
  have hprod := (normalized_exp_triangular P g n hg2 hclosed C hC.le hc
    (hcusp g (by omega))).1
  have hnorm : (1/(2*Real.sqrt Real.pi))/Real.sqrt (g:ℝ) *
      Real.exp (-(2*C+2)*(n:ℝ)*((n:ℝ)+1)/(2*g)) ≤ normalizedVolume P g n := by
    calc
      _ ≤ normalizedVolume P g 0 * Real.exp (-(2*C+2)*(n:ℝ)*((n:ℝ)+1)/(2*g)) :=
        mul_le_mul_of_nonneg_right hzero (Real.exp_pos _).le
      _ ≤ _ := by nlinarith [(le_div_iff₀ hnormpos).mp hprod]
  have hfac : 0 < ((2*g+n-3).factorial:ℝ)*(4*Real.pi^2)^(2*g+n-3) := by positivity
  calc
    _ = ((1/(2*Real.sqrt Real.pi))/Real.sqrt (g:ℝ) *
        Real.exp (-(2*C+2)*(n:ℝ)*((n:ℝ)+1)/(2*g))) *
        (((2*g+n-3).factorial:ℝ)*(4*Real.pi^2)^(2*g+n-3)) := by ring
    _ ≤ normalizedVolume P g n *
        (((2*g+n-3).factorial:ℝ)*(4*Real.pi^2)^(2*g+n-3)) :=
      mul_le_mul_of_nonneg_right hnorm hfac.le
    _ = _ := by unfold normalizedVolume; field_simp

/-- The same all-density envelope for the geometric WP total volume, transported
through the existing exact geometric volume polynomial. -/
theorem cuspVolume_retained_exponential (P : PsiTheory)
    (G : External.WeilPeterssonGeometry P) :
    ∃ β κ : ℝ, 0 < β ∧ 0 < κ ∧ ∃ g₀ : ℕ, 2 ≤ g₀ ∧
      ∀ g ≥ g₀, ∀ n : ℕ,
        β * ((2*g+n-3).factorial:ℝ) * (4*Real.pi^2)^(2*g+n-3) / Real.sqrt (g:ℝ) *
          Real.exp (-κ*(n:ℝ)*((n:ℝ)+1)/(2*g)) ≤ External.cuspVolume G g n := by
  obtain ⟨β,κ,hβ,hκ,g₀,hg₀,h⟩ := volumeModel_retained_exponential P
  refine ⟨β,κ,hβ,hκ,g₀,hg₀,?_⟩
  intro g hg n
  rw [Geometry.cuspVolume_eq_volumeModel P G g n (by unfold Stable; omega)]
  exact h g hg n

/-- Keep the complete exponential loss in an explicit positive Theta. Its
inverse bound is supplied by the chosen normalization, not by a raw-tail bound.
The conclusion holds for every n once g exceeds the fixed threshold. -/
theorem cuspVolume_retained_theta (P : PsiTheory)
    (G : External.WeilPeterssonGeometry P) :
    ∃ β κ : ℝ, 0 < β ∧ 0 < κ ∧ ∃ g₀ : ℕ, 2 ≤ g₀ ∧
      ∀ g ≥ g₀, ∀ n : ℕ, ∀ Θ : ℝ, 1 ≤ Θ →
        Θ⁻¹ ≤ Real.exp (-κ*(n:ℝ)*((n:ℝ)+1)/(2*g)) →
        β * ((2*g+n-3).factorial:ℝ) * (4*Real.pi^2)^(2*g+n-3) /
          Real.sqrt (g:ℝ) / Θ ≤ External.cuspVolume G g n := by
  obtain ⟨β,κ,hβ,hκ,g₀,hg₀,h⟩ := cuspVolume_retained_exponential P G
  refine ⟨β,κ,hβ,hκ,g₀,hg₀,?_⟩
  intro g hg n Θ _hΘ hΘ
  calc
    _ = (β * ((2*g+n-3).factorial:ℝ) * (4*Real.pi^2)^(2*g+n-3) /
        Real.sqrt (g:ℝ)) * Θ⁻¹ := div_eq_mul_inv _ _
    _ ≤ (β * ((2*g+n-3).factorial:ℝ) * (4*Real.pi^2)^(2*g+n-3) /
        Real.sqrt (g:ℝ)) *
        Real.exp (-κ*(n:ℝ)*((n:ℝ)+1)/(2*g)) :=
      mul_le_mul_of_nonneg_left hΘ (by positivity)
    _ ≤ _ := h g hg n

end WP.V5.Stage1.RetainedTheta
