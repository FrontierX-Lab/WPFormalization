import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointMarked
import Papers.WP.Proof.Tight.SeparatingPrefactor

/-! The intermediate one-marking estimates and the endpoint matching window. -/

noncomputable section
set_option autoImplicit false
open Set WP.V5.GenuineChildCut WP.External

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic

/-- The absolutely convergent series in (6.4) is finite by dimension. -/
theorem joint_dilaton_hasSum (g p : ℕ) (hs : Stable g p) (Y : ℝ) (hY : Y ∈ Icc 0 y₀) :
    HasSum (fun d : ℕ => canonicalDilatonCoefficient Y d *
        normalized jointTheory g (d :: List.replicate p 0) Y)
      ((complexity g p : ℝ) * normalized jointTheory g (List.replicate p 0) Y) := by
  rw [joint_canonical_shifted_dilaton_closed g p hs Y hY]
  apply hasSum_sum_of_ne_finset_zero
  intro d hd
  rw [normalized_excess, mul_zero]
  · simp only [List.length_cons, List.length_replicate, List.sum_cons]
    rw [Finset.mem_range] at hd
    omega

/-- At every regular real parameter the coefficients are the full complex jets. -/
theorem joint_dilaton_coefficient_complex (Y : ℝ) (hY : Y ∈ Ico 0 y₀) (d : ℕ) (hd : 1 ≤ d) :
    (canonicalDilatonCoefficient Y d : ℂ) =
      iteratedDeriv d X Y * (r Y : ℂ)^(d-1) / ((a Y : ℂ) * (oddFactorial d : ℂ)) ∧
    (canonicalDilatonCoefficient Y d : ℂ) = coeff (barH Y) (d-1)/3 := by
  rw [canonicalDilatonCoefficient, ite_eq_left hd]
  constructor
  · have hx : ((iteratedDeriv d X Y).re : ℂ) = iteratedDeriv d X Y := by
      apply Complex.ext <;> simp [iteratedDeriv_X_im_ofReal]
    rw [← dilaton_coefficient Y hY d hd, dilatonCoeff]
    push_cast
    rw [hx]
  · have hh : (realCoeff (barH Y) (d-1) : ℂ) = coeff (barH Y) (d-1) := by
      apply Complex.ext <;> simp [realCoeff,barH_realCoefficients Y (d-1)]
    rw [Complex.ofReal_div,hh]
    norm_num

/-- The marked real quantity recovers the full holomorphic derivative. -/
theorem joint_marked_derivative (g p : ℕ) (hs : Stable g p)
    (Y : ℝ) (hY : Y ∈ Ico 0 y₀) :
    (markedF jointTheory g p (XR Y) : ℂ) = iteratedDeriv p (Phi jointTheory g) (XR Y : ℂ) := by
  rw [markedF, ← joint_string_flow g p hs Y hY, Complex.ofReal_re]

theorem joint_marked_density (Y : ℝ) (hY : Y ∈ Ico 0 y₀) :
    Psi (XR Y) = density Y/2 ∧ Psi (XR Y) = XR Y/(A Y*a Y*r Y) := by
  refine ⟨?_,Psi_XR_eq_kernel_ratio Y hY⟩
  rw [Psi,Analysis.inverseY_eq_of_root _ Y hY.2.le rfl]

/-- The zero-pivot correction in the first difference of the geometric profiles. -/
theorem joint_first_degree_adjacent_formula (p : ℕ) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∃ G : ℕ, ∀ g ≥ G, ∀ t : ℕ, ∀ d : List ℕ, (t::d).length=p →
      (((t::d).sum:ℝ) ≤ (complexity g p:ℝ)/2) → ∀ Y ∈ Icc (0:ℝ) y₀,
      |(profile jointTheory g (t::d) Y-profile jointTheory g ((t+1)::d) Y)-
        A Y * (Theta Y * (2*((t::d).sum:ℝ)+p-3) + 2*moment₁ Y +
          (if t=0 then 2-(zeros d:ℝ) else 0))/(complexity g p:ℝ)| ≤
      C*(((t::d).sum:ℝ)+1)^3/(complexity g p:ℝ)^2 := by
  obtain ⟨C,hC,G,h⟩ := joint_first_degree_adjacent_small p hp
  refine ⟨C,hC,G,?_⟩
  intro g hg t d hd hD Y hY
  simpa only [degreeCorrection_adjacent, hd] using h g hg t d hd hD Y hY

/-- Equation (7.19) for the actual moduli measure and the measured cusp mass. -/
theorem joint_measured_boundary_factor (n : ℕ) (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : ℕ, 1 ≤ g → ∀ L : Fin n → ℝ,
      (∀ i, 0 ≤ L i) →
      let u := (actualWPModuliMeasure g n L Set.univ).toReal /
        (measuredCusp g n * ∏ i, (if L i=0 then 1 else Real.sinh (L i/2)/(L i/2)))
      0 ≤ 1-u ∧ 1-u ≤ C/g * ∑ i, (L i)^2 := by
  exact (joint_growing_boundary_factor n hn).1

/-- Both inequalities in (6.17), with the intermediate ratio left explicit. -/
theorem joint_one_marking_nonseparating :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∃ G : ℕ, ∀ g ≥ G, ∀ Y ∈ Icc (0:ℝ) y₀,
      let w := fun i j => W jointTheory i j Y
      let middle := C/(g:ℝ)^2 * (w (g-1) 4/w g 2) * (w g 2/w g 1)
      w (g-1) 2/w g 1 ≤ middle ∧ middle ≤ D/g := by
  obtain ⟨C,hC,hcusp⟩ := joint_W_cusp_uniform_bound
  obtain ⟨B,hB,G,hInv⟩ := W_one_cusp_inverse_uniform jointTheory
  refine ⟨C^2,C^2*B,by positivity,by positivity,max 2 G,?_⟩
  intro g hg Y hY
  have hg₂ : 2 ≤ g := (le_max_left _ _).trans hg
  have hgp : (0:ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  let w := fun i j => W jointTheory i j Y
  have hw₁ : 0 < w g 1 := W_pos jointTheory g 1 (by omega) (by unfold Stable; omega) Y hY
  have hw₂ : 0 < w g 2 := W_pos jointTheory g 2 (by omega) (by unfold Stable; omega) Y hY
  have hstep (j : ℕ) (hj : 2 ≤ j) :
      (g:ℝ)*w (g-1) j ≤ C*w (g-1) (j+1) := by
    have hh : (g:ℝ) ≤ complexity (g-1) j := by
      exact_mod_cast (show g ≤ complexity (g-1) j by unfold complexity; omega)
    exact (mul_le_mul_of_nonneg_right hh (W_nonneg jointTheory (g-1) j (by omega) Y hY)).trans
      (hcusp (g-1) j (by unfold Stable; omega) Y hY)
  have hlo : (g:ℝ)^2*w (g-1) 2 ≤ C^2*w (g-1) 4 := by
    calc
      _ = (g:ℝ)*((g:ℝ)*w (g-1) 2) := by ring
      _ ≤ (g:ℝ)*(C*w (g-1) 3) := mul_le_mul_of_nonneg_left (hstep 2 (by omega)) hgp.le
      _ = C*((g:ℝ)*w (g-1) 3) := by ring
      _ ≤ C*(C*w (g-1) 4) := mul_le_mul_of_nonneg_left (hstep 3 (by omega)) hC.le
      _ = _ := by ring
  have hhi : w (g-1) 4 ≤ B*(g:ℝ)*w g 1 :=
    (W_genus_exchange_le jointTheory g 2 (by omega) (by omega) Y hY).trans
      (hInv g ((le_max_right _ _).trans hg) Y hY)
  have hm : C^2/(g:ℝ)^2 * (w (g-1) 4/w g 2) * (w g 2/w g 1) =
      (C^2*w (g-1) 4)/((g:ℝ)^2*w g 1) := by field_simp
  change w (g-1) 2/w g 1 ≤ C^2/(g:ℝ)^2 * (w (g-1) 4/w g 2) * (w g 2/w g 1) ∧
    C^2/(g:ℝ)^2 * (w (g-1) 4/w g 2) * (w g 2/w g 1) ≤ C^2*B/g
  rw [hm]
  constructor
  · calc
      _ = ((g:ℝ)^2*w (g-1) 2)/((g:ℝ)^2*w g 1) := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right hlo (by positivity)
  · calc
      _ ≤ (C^2*(B*(g:ℝ)*w g 1))/((g:ℝ)^2*w g 1) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hhi (sq_nonneg _)) (by positivity)
      _ = _ := by field_simp

/-- Both inequalities in (6.18), summing only the positive genus terms. -/
theorem joint_one_marking_separating :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∃ G : ℕ, ∀ g ≥ G, ∀ Y ∈ Icc (0:ℝ) y₀,
      let w := fun i j => W jointTheory i j Y
      let middle := C/(g:ℝ) * (w g 2/w g 1) * separatingT jointTheory g 2 Y
      (∑ j ∈ Finset.Ico 1 g, w j 1*w (g-j) 1) / w g 1 ≤ middle ∧
        middle ≤ D/(g:ℝ)^2 := by
  obtain ⟨C,hC,hcusp⟩ := W_cusp_uniform_bound
  obtain ⟨B,hB,G,hInv⟩ := W_one_cusp_inverse_uniform jointTheory
  obtain ⟨K,hK,H,hT⟩ := joint_separating_T_two_markings
  refine ⟨2*C^2,2*C^2*B*K,by positivity,by positivity,max 2 (max G H),?_⟩
  intro g hg Y hY
  have hg₂ : 2 ≤ g := by omega
  have hgp : (0:ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  let w := fun i j => W jointTheory i j Y
  have hw₁ : 0 < w g 1 := W_pos jointTheory g 1 (by omega) (by unfold Stable; omega) Y hY
  have hw₂ : 0 < w g 2 := W_pos jointTheory g 2 (by omega) (by unfold Stable; omega) Y hY
  have ht : separatingT jointTheory g 2 Y =
      (∑ j ∈ Finset.range (g+1), w j 2*w (g-j) 2)/w g 2 := by simp [separatingT,w]
  have hsum : (g:ℝ)*(∑ j ∈ Finset.Ico 1 g, w j 1*w (g-j) 1) ≤
      (2*C^2)*(∑ j ∈ Finset.range (g+1), w j 2*w (g-j) 2) := by
    calc
      _ ≤ (2*C^2)*(∑ j ∈ Finset.Ico 1 g, w j 2*w (g-j) 2) := by
        rw [Finset.mul_sum,Finset.mul_sum]
        apply Finset.sum_le_sum
        intro j hj
        exact separatingS_one_term_bound C hC.le hcusp jointTheory g j hg₂
          (Finset.mem_Ico.mp hj).2.le Y hY
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro j hj
          exact Finset.mem_range.mpr ((Finset.mem_Ico.mp hj).2.trans (Nat.lt_succ_self _))
        · intro j _ _
          exact mul_nonneg (W_nonneg jointTheory j 2 (by omega) Y hY)
            (W_nonneg jointTheory (g-j) 2 (by omega) Y hY)
  change (∑ j ∈ Finset.Ico 1 g, w j 1*w (g-j) 1) / w g 1 ≤
      2*C^2/(g:ℝ) * (w g 2/w g 1) * separatingT jointTheory g 2 Y ∧
    2*C^2/(g:ℝ) * (w g 2/w g 1) * separatingT jointTheory g 2 Y ≤ 2*C^2*B*K/(g:ℝ)^2
  constructor
  · rw [ht]
    calc
      _ = ((g:ℝ)*(∑ j ∈ Finset.Ico 1 g, w j 1*w (g-j) 1))/((g:ℝ)*w g 1) := by field_simp
      _ ≤ (2*C^2*(∑ j ∈ Finset.range (g+1), w j 2*w (g-j) 2))/((g:ℝ)*w g 1) :=
        div_le_div_of_nonneg_right hsum (by positivity)
      _ = _ := by field_simp
  · have hratio : w g 2 / w g 1 ≤ B*(g:ℝ) := (div_le_iff₀ hw₁).mpr (hInv g (by omega) Y hY)
    have hbound := (le_abs_self _).trans (hT g (by omega) Y hY)
    calc
      _ ≤ (2*C^2/(g:ℝ)) * (w g 2/w g 1) * (K/(g:ℝ)^2) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
      _ ≤ (2*C^2/(g:ℝ)) * (B*(g:ℝ)) * (K/(g:ℝ)^2) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hratio (by positivity)) (by positivity)
      _ = _ := by field_simp

/-- The normalized quotient is a continuous extension of the geometric quotient. -/
theorem joint_prefactor_extension (g p : ℕ) (hs : Stable g p) :
    let q := fun Y =>
        normalized jointTheory g (List.replicate p 0) Y / normalizedMarkedModel g p Y
    ContinuousOn q (Icc (0:ℝ) y₀) ∧
      ∀ Y ∈ Ico (0:ℝ) y₀, q Y = markedF jointTheory g p (XR Y) / markedModel g p Y := by
  refine ⟨continuousOn_iff_continuous_domRestrict.mpr ?_,?_⟩
  · exact (normalized_continuous jointTheory g (List.replicate p 0)).div
      (TightSeparating.normalizedMarkedModel_continuous_closed g p)
      (fun Y => (normalizedMarkedModel_pos g p hs Y Y.property).ne')
  · intro Y hY
    exact (markedF_div_model_eq_normalized jointTheory g p hs Y hY).symm

/-- Uniform matching on the full closed window, with the original 1/h error scale. -/
theorem joint_prefactor_closed_window (p : ℕ) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∃ G : ℕ, ∀ g ≥ G,
      let q := fun Y =>
        normalized jointTheory g (List.replicate p 0) Y / normalizedMarkedModel g p Y
      ContinuousOn q (Icc (0:ℝ) y₀) ∧
      (∀ Y ∈ Ico (0:ℝ) y₀, q Y = markedF jointTheory g p (XR Y) / markedModel g p Y) ∧
      ∀ Y ∈ Icc (0:ℝ) y₀, y₀-Y ≤ 1/(complexity g p:ℝ)^2 →
        |q Y - 1/Real.pi| ≤ C/(complexity g p:ℝ) := by
  obtain ⟨C,hC,G,h⟩ := normalized_critical_anchor jointTheory p hp
  refine ⟨3*C/Real.pi,by positivity,max G (p+2),?_⟩
  intro g hg
  have hs : Stable g p := by unfold Stable; omega
  have hh : 0 < (complexity g p : ℝ) := by
    exact_mod_cast (show 0 < complexity g p by unfold complexity; omega)
  have hf : 0 < (g:ℝ) := by exact_mod_cast (show 0 < g by omega)
  have hle : (complexity g p:ℝ) ≤ 3*(g:ℝ) := by
    exact_mod_cast (show complexity g p ≤ 3*g by unfold complexity; omega)
  obtain ⟨hc,he⟩ := joint_prefactor_extension g p hs
  refine ⟨hc,he,?_⟩
  intro Y hY hw
  have hbound := h g (by omega) Y hY hw
  rw [mul_div_assoc] at hbound
  have hpi (x : ℝ) : |x - 1/Real.pi| = |Real.pi*x-1|/Real.pi := by
    have hx : x - 1/Real.pi = (Real.pi*x-1)/Real.pi := by field_simp
    rw [hx,abs_div,abs_of_pos Real.pi_pos]
  dsimp only
  calc
    _ = |Real.pi*
          (normalized jointTheory g (List.replicate p 0) Y / normalizedMarkedModel g p Y)-1| /
        Real.pi := hpi _
    _ ≤ (C/(g:ℝ))/Real.pi := div_le_div_of_nonneg_right hbound Real.pi_pos.le
    _ ≤ _ := by
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left hle hC.le]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
