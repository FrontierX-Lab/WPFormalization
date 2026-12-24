import Papers.WP.Proof.Volumes.FixedGenusBoundaryCoefficients
import Papers.WP.Proof.Coefficients.V5CoefficientsVolume.GeometricGenerating
import Papers.WP.Proof.Volumes.BoundaryVolumeStableUpper

/-! The original geometric fixed-genus boundary ratio on a compact length box. -/

noncomputable section
open Set Filter
open scoped Topology
universe u v
namespace WP.FixedGenus
open WP.Analysis WP.BoundaryConvolution WP.External
open WP.Task2.CoefficientsWindows WP.V5.CoefficientsVolume

private lemma monotone_box_convergence {p : ℕ} {L₀ : ℝ}
    (F : ℕ → (Fin p → ℝ) → ℝ) (f : (Fin p → ℝ) → ℝ) (hf : Continuous f)
    (hmono : ∀ n, MonotoneOn (F n) (Icc (fun _ => 0) (fun _ => L₀)))
    (hpoint : ∀ x ∈ Icc (fun _ => 0) (fun _ => L₀), Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ Icc (fun _ => 0) (fun _ => L₀), |F n x - f x| ≤ ε := by
  classical
  let K : Set (Fin p → ℝ) := Icc (fun _ => 0) (fun _ => L₀)
  have hk : IsCompact K := isCompact_Icc
  have hlocal (x : K) : ∃ (U : Set (Fin p → ℝ)) (N : ℕ), IsOpen U ∧ (x : Fin p → ℝ) ∈ U ∧
      ∀ n ≥ N, ∀ y ∈ K ∩ U, |F n y - f y| ≤ ε := by
    obtain ⟨δ, hδ, hδf⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := x.val))
      (ε / 4) (by positivity)
    let a : Fin p → ℝ := fun i => max 0 (x.val i - δ / 2)
    let b : Fin p → ℝ := fun i => min L₀ (x.val i + δ / 2)
    have ha (i : Fin p) : a i ≤ x.val i := max_le (x.property.1 i) (by linarith)
    have hb (i : Fin p) : x.val i ≤ b i := le_min (x.property.2 i) (by linarith)
    have haK : a ∈ K := ⟨fun i => le_max_left _ _, fun i => (ha i).trans (x.property.2 i)⟩
    have hbK : b ∈ K := ⟨fun i => (x.property.1 i).trans (hb i), fun i => min_le_left _ _⟩
    have haδ : dist a x.val < δ := by
      apply (dist_pi_lt_iff hδ).mpr
      intro i
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (ha i))]
      have hi : x.val i - δ / 2 ≤ a i := le_max_right _ _
      linarith
    have hbδ : dist b x.val < δ := by
      apply (dist_pi_lt_iff hδ).mpr
      intro i
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hb i))]
      have hi : b i ≤ x.val i + δ / 2 := min_le_right _ _
      linarith
    have hfa := hδf haδ
    have hfb := hδf hbδ
    have hpointA := Metric.tendsto_atTop.mp (hpoint a haK) (ε / 4) (by positivity)
    have hpointB := Metric.tendsto_atTop.mp (hpoint b hbK) (ε / 4) (by positivity)
    obtain ⟨N₁, hN₁⟩ := hpointA
    obtain ⟨N₂, hN₂⟩ := hpointB
    refine ⟨Metric.ball x.val (δ / 2), max N₁ N₂, Metric.isOpen_ball,
      Metric.mem_ball_self (by positivity), ?_⟩
    intro n hn y hy
    have hyδ : dist y x.val < δ / 2 := hy.2
    have hcoord := (dist_pi_lt_iff (show 0 < δ / 2 by positivity)).mp hyδ
    have hAy : a ≤ y := fun i => by
      have hi := hcoord i
      rw [Real.dist_eq, abs_lt] at hi
      exact max_le (hy.1.1 i) (by linarith [hi.1])
    have hBy : y ≤ b := fun i => by
      have hi := hcoord i
      rw [Real.dist_eq, abs_lt] at hi
      exact le_min (hy.1.2 i) (by linarith [hi.2])
    have hlow := hmono n haK hy.1 hAy
    have hhigh := hmono n hy.1 hbK hBy
    have hxfa := hN₁ n ((le_max_left _ _).trans hn)
    have hxfb := hN₂ n ((le_max_right _ _).trans hn)
    have hfy := hδf (show dist y x.val < δ from hyδ.trans (by linarith))
    rw [Real.dist_eq, abs_lt] at hfa hfb hxfa hxfb hfy
    rw [abs_le]
    constructor <;> linarith only [hlow, hhigh, hfa.1, hfa.2, hfb.1, hfb.2, hxfa.1,
      hxfa.2, hxfb.1, hxfb.2, hfy.1, hfy.2, hε]
  choose U N hU hx hN using hlocal
  obtain ⟨s, hs⟩ := hk.elim_finite_subcover U hU (fun x hxK =>
    mem_iUnion.mpr ⟨⟨x, hxK⟩, hx ⟨x, hxK⟩⟩)
  refine ⟨s.sup N, fun n hn x hxK => ?_⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hs hxK)
  exact hN y n ((Finset.le_sup hy).trans hn) x ⟨hxK, hxy⟩

private lemma extend_lengths_twice {p q n : ℕ} (hpq : p ≤ q) (L : Fin p → ℝ) :
    extendBoundaryLengths n (extendBoundaryLengths q L) = extendBoundaryLengths n L := by
  funext i
  by_cases hi : i.val < p
  · have hq : i.val < q := hi.trans_le hpq
    simp [extendBoundaryLengths, hi, hq]
  · by_cases hq : i.val < q <;> simp [extendBoundaryLengths, hi, hq]

private lemma critical_product_extend {p q : ℕ} (hpq : p ≤ q) (L : Fin p → ℝ) :
    (∏ i, boundaryFactor y₀ (extendBoundaryLengths q L i)) = ∏ i, boundaryFactor y₀ (L i) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hpq
  rw [extended_lengths_append, Fin.prod_univ_add]
  simp [boundaryFactor_zero_length]

private lemma fixed_genus_geometric_boundary_ratio_pointwise
    (P : PsiTheory) (G : WeilPeterssonGeometry.{u, v} P) (g p : ℕ)
    (L : Fin p → ℝ) (hL : ∀ i, 0 ≤ L i) :
    Tendsto (fun n : ℕ => wpVolume G g (p + 4 + n) (extendBoundaryLengths (p + 4 + n) L) /
      cuspVolume G g (p + 4 + n)) atTop (𝓝 (∏ i, boundaryFactor y₀ (L i))) := by
  let q := p + 4
  let A := extendBoundaryLengths q L
  have hA := extended_lengths_nonnegative p q L hL
  have hq : 4 ≤ q := by dsimp [q]; omega
  have hpq : p ≤ q := by dsimp [q]; omega
  have hs : Stable g q := by unfold Stable; omega
  have hdeg : 3 ≤ complexity g q + dimension g q := by unfold complexity dimension; omega
  have ht := boundary_cusp_coefficient_ratio_tendsto P g q (by omega) hs hdeg A
  rw [critical_product_extend hpq L] at ht
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  change realCoeff (boundaryG P g q A) n / realCoeff (iteratedDeriv q (Phi P g)) n =
    wpVolume G g (q + n) (extendBoundaryLengths (q + n) L) / cuspVolume G g (q + n)
  have hcoef := congrArg Complex.re (boundaryG_coefficient_stable P g q hs (by omega) A n)
  change realCoeff (boundaryG P g q A) n =
    ((boundaryVolumeModel P g (n + q) (Fin.append (fun _ : Fin n => 0) A) /
      ((2 * Real.pi ^ 2) ^ dimension g (n + q) * n.factorial) : ℝ) : ℂ).re at hcoef
  rw [Complex.ofReal_re] at hcoef
  have hst : Stable g (q + n) := by unfold Stable; omega
  have hv : wpVolume G g (q + n) (extendBoundaryLengths (q + n) L) =
      boundaryVolumeModel P g (n + q) (Fin.append (fun _ : Fin n => 0) A) := by
    rw [Geometry.wpVolume_eq_boundaryVolumeModel P G g (q + n) _ hst
      (extended_lengths_nonnegative p _ L hL)]
    rw [← extend_lengths_twice hpq L, extended_lengths_append]
    exact (boundaryVolumeModel_zero_prefix_eq_suffix P g n q A).symm
  rw [hcoef, derivative_coefficient_volume, hv,
    Geometry.cuspVolume_eq_volumeModel P G _ _ hst]
  have hcusp := congrArg (volumeModel P g) (Nat.add_comm q n)
  rw [hcusp]
  have hD : (2 * Real.pi ^ 2) ^ dimension g (n + q) * (n.factorial : ℝ) ≠ 0 := by positivity
  exact div_div_div_cancel_right₀ hD _ _

private lemma original_volume_monotone_in_length
    (P : PsiTheory) (G : WeilPeterssonGeometry.{u, v} P) (g p n : ℕ) (hn : 3 ≤ n)
    (L A : Fin p → ℝ) (hL : ∀ i, 0 ≤ L i) (hLA : L ≤ A) :
    wpVolume G g n (extendBoundaryLengths n L) / cuspVolume G g n ≤
      wpVolume G g n (extendBoundaryLengths n A) / cuspVolume G g n := by
  have hs : Stable g n := by unfold Stable; omega
  have ha : ∀ i, 0 ≤ A i := fun i => (hL i).trans (hLA i)
  rw [Geometry.wpVolume_eq_boundaryVolumeModel P G g n _ hs
      (extended_lengths_nonnegative p n L hL),
    Geometry.wpVolume_eq_boundaryVolumeModel P G g n _ hs
      (extended_lengths_nonnegative p n A ha),
    Geometry.cuspVolume_eq_volumeModel P G g n hs]
  apply div_le_div_of_nonneg_right _ (volumeModel_nonneg_nonempty P g n (by omega))
  unfold boundaryVolumeModel
  apply Finset.sum_le_sum
  intro d hd
  apply mul_le_mul_of_nonneg_left
  · apply Finset.prod_le_prod₀
    · intro i hi
      exact div_nonneg (pow_nonneg (extended_lengths_nonnegative p n L hL i) _) (by positivity)
    · intro i hi
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply pow_le_pow_left₀ (extended_lengths_nonnegative p n L hL i)
      unfold extendBoundaryLengths
      split_ifs
      · exact hLA _
      · rfl
  · rw [mixedBracket_eq_scaled_normalized_zero]
    exact mul_nonneg (by positivity)
      (normalized_nonneg_nonempty P g (List.ofFn d) (by simp; omega) 0 ⟨le_rfl, y₀_pos.le⟩)

/-- The fixed-genus bounded physical-length box, for the original WP volumes. -/
theorem fixed_genus_geometric_boundary_uniform
    (P : PsiTheory) (G : WeilPeterssonGeometry.{u, v} P) (g p : ℕ)
    (L₀ : ℝ) (_hL₀ : 0 ≤ L₀) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, 3 ≤ N ∧ ∀ j : ℕ, N ≤ j → ∀ L : Fin p → ℝ, (∀ i, L i ∈ Icc 0 L₀) →
      |wpVolume G g (p + j) (extendBoundaryLengths (p + j) L) / cuspVolume G g (p + j) -
        ∏ i, boundaryFactor y₀ (L i)| ≤ ε := by
  let F := fun (n : ℕ) (L : Fin p → ℝ) =>
    wpVolume G g (p + 4 + n) (extendBoundaryLengths (p + 4 + n) L) / cuspVolume G g (p + 4 + n)
  let f := fun L : Fin p → ℝ => ∏ i, boundaryFactor y₀ (L i)
  have hfc : Continuous (boundaryFactor y₀) := by
    have he : boundaryFactor y₀ = fun x : ℝ => (I₀ ((Real.sqrt y₀ : ℂ) * (x : ℂ) / Real.pi)).re :=
      funext fun x => (boundary_factor_endpoints x).2
    rw [he]
    exact Complex.continuous_re.comp (I₀_continuous.comp (by fun_prop))
  have hcont : Continuous f := continuous_finsetProd _ fun i _ => hfc.comp (continuous_apply i)
  let K : Set (Fin p → ℝ) := Icc (fun _ => 0) (fun _ => L₀)
  have hmono (n : ℕ) : MonotoneOn (F n) K := by
    intro L hL A _ hLA
    exact original_volume_monotone_in_length P G g p (p + 4 + n) (by omega) L A hL.1 hLA
  have hpoint (L : Fin p → ℝ) (hL : L ∈ K) : Tendsto (fun n => F n L) atTop (𝓝 (f L)) :=
    fixed_genus_geometric_boundary_ratio_pointwise P G g p L hL.1
  obtain ⟨N, hN⟩ := monotone_box_convergence F f hcont hmono hpoint ε hε
  refine ⟨N + 4, by omega, fun j hj L hL => ?_⟩
  have h := hN (j - 4) (by omega) L ⟨fun i => (hL i).1, fun i => (hL i).2⟩
  have hj' : p + 4 + (j - 4) = p + j := by omega
  have hv := congrArg (fun k : ℕ => wpVolume G g k (extendBoundaryLengths k L)) hj'
  simpa only [F, f, hv, hj'] using h

end WP.FixedGenus
