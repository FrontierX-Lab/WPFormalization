import Papers.WP.Proof.RandomGeometry.V5Dense.DenseCapNonstarCatalog
import Papers.WP.Proof.RandomGeometry.V5Dense.DenseCapNonstarVolume

/-! The source nonstar integral reduces to a finite sum of exact cusp multinomials. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.DenseAllrCutCode
open WP WP.Critical WP.External WP.RandomGeometry WP.RandomGeometry.PlanarCut
open WP.V5.DenseGeometry WP.V5.DenseCapCount
open Finset Set MeasureTheory
open scoped BigOperators ENNReal Classical
universe u v w z

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
    {g n r : ℕ} {a b : Fin r → ℝ}

/-- Only histograms attained by the original nonstar catalogue are kept
when the labels in their fibres are extended to all original assignments. -/
def actualRemainderHistogram (hg : 1 ≤ g) (q : RootedCutShape r)
    (h : Fin (r+1) →₀ ℕ) : Prop :=
  ∃ p : CapRemainderCatalog T g n r a b,
    (capRemainderCode T hg p).1 = q ∧ cutCuspHistogram (capRemainderCode T hg p).2 = h

/-- Zero-boundary WP product for the actual local histograms. -/
def nonstarHistogramVolume (P : PsiTheory) (g r : ℕ) (q : RootedCutShape r)
    (h : Fin (r+1) →₀ ℕ) : ℝ :=
  volumeModel P g (h 0 + shapeDegree q 0) *
    ∏ i : Fin r, volumeModel P 0 (h i.succ + shapeDegree q i.succ)

private theorem coded_zero_volume_eq_histogram (P : PsiTheory) (g : ℕ) (q : RootedCutCode n r) :
    (∏ c : Fin (r+1), volumeModel P ((codedCut g n r q).genus c)
      ((codedCut g n r q).boundaryCount c)) =
      nonstarHistogramVolume P g r q.1 (cutCuspHistogram q.2) := by
  have hroot : (codedCut g n r q).genus (0 : Fin (r+1)) = g := by simp [codedCut]
  have hnonroot (i : Fin r) : (codedCut g n r q).genus i.succ = 0 := by simp [codedCut]
  rw [Fin.prod_univ_succ, nonstarHistogramVolume, hroot, codedCut_boundaryCount_eq_histogram]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [hnonroot, codedCut_boundaryCount_eq_histogram]

theorem nonstarHistogramVolume_nonneg (hg : 2 ≤ g) (hn : 2 ≤ n)
    (q : RootedCutShape r) (h : Fin (r+1) →₀ ℕ)
    (hactual : actualRemainderHistogram T (n := n) (a := a) (b := b) (by omega : 1 ≤ g) q h) :
    0 ≤ nonstarHistogramVolume P g r q h := by
  obtain ⟨p, rfl, rfl⟩ := hactual
  have hdeg := cap_remainder_degree_data T (by omega) p
  let Q := capRemainderCode T (by omega) p
  have hmem : Q ∈ actualCodeImage T (by omega : 1 ≤ g) :=
    (mem_actualCodeImage T _ Q).2 ⟨p.2.val, rfl⟩
  have hs := actualCodeImage_stable T (by omega) Q hmem
  unfold nonstarHistogramVolume
  dsimp only at hdeg
  apply mul_nonneg
  · exact (diagonal_volume_pos_nonempty P _ _ (by omega) (by unfold Stable; omega)).le
  · apply Finset.prod_nonneg
    intro i _
    have hp := hs i.succ
    rw [codedCut_boundaryCount_eq_histogram] at hp
    simp only [codedCut, Fin.succ_ne_zero, if_false] at hp
    exact (diagonal_volume_pos_nonempty P _ _ (by unfold Stable at hp; omega) hp).le

private theorem cap_remainder_term_upper (hg : 2 ≤ g) (hn : 2 ≤ n)
    (p : CapRemainderCatalog T g n r a b)
    (I : Fin r → Set ℝ) (L : ℝ) (hL : 0 ≤ L) (hsub : ∀ i, I i ⊆ Icc 0 L) :
    generalPlanarRemainderMomentTerm T p.2 I ≤
      (Real.exp ((r : ℝ)*L) * (L^2/2)^r) *
        (nonstarHistogramVolume P g r (capRemainderCode T (by omega) p).1
          (cutCuspHistogram (capRemainderCode T (by omega) p).2) / volumeModel P g n) := by
  let q := capRemainderCode T (by omega) p
  let D := codedCut g n r q
  let I₀ := generalPlanarCutWindowIntegral (G := G) (T.cut p.2.val.val) I
  have hmem : q ∈ actualCodeImage T (by omega : 1 ≤ g) :=
    (mem_actualCodeImage T _ q).2 ⟨p.2.val, rfl⟩
  have hst := actualCodeImage_stable T (by omega) q hmem
  have hdeg := cap_remainder_degree_data T (by omega) p
  dsimp only at hdeg
  have hroot (c : Fin (r+1)) (hc : 0 < D.genus c) : 1 ≤ D.boundaryCount c := by
    have he : c = 0 := by
      by_contra hz
      simp [D, codedCut, hz] at hc
    subst c
    change 1 ≤ (codedCut g n r q).boundaryCount (0 : Fin (r+1))
    rw [codedCut_boundaryCount_eq_histogram]
    exact hdeg.1.trans (Nat.le_add_left _ _)
  have hi : I₀ = generalPlanarCutWindowIntegral (G := G) D I := by
    unfold I₀ generalPlanarCutWindowIntegral
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (pants_orthant_measurable r)] with x hx
    have hv : D.volumeProduct G x = (T.cut p.2.val.val).volumeProduct G x :=
      actual_code_volumeProduct T (by omega : 1 ≤ g) p.2.val x hx
    exact congrArg (fun V => pantsWindowTest I x * ENNReal.ofReal V * ∏ i, ENNReal.ofReal (x i))
      hv.symm
  have hv := nonstarHistogramVolume_nonneg T hg hn q.1 (cutCuspHistogram q.2) ⟨p, rfl, rfl⟩
  have hB := diagonal_volume_pos_nonempty P g n (by omega) (by unfold Stable; omega)
  have hu := actual_cut_window_upper_keep_all P G D hst hroot I L hL hsub
  change generalPlanarCutWindowIntegral (G := G) D I ≤
    ENNReal.ofReal (Real.exp ((r:ℝ)*L) *
      (∏ c : Fin (r+1), volumeModel P ((codedCut g n r q).genus c)
        ((codedCut g n r q).boundaryCount c)) * (L^2/2)^r) at hu
  rw [← hi, coded_zero_volume_eq_histogram] at hu
  have hiR := ENNReal.toReal_mono ENNReal.ofReal_ne_top hu
  rw [ENNReal.toReal_ofReal (by positivity)] at hiR
  have hc : (T.coefficient p.2.val.val).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono (by simp : (1:ℝ≥0∞) ≠ ⊤)
      (multicurve_coefficient_le_one T p.2.val.val)
  change (T.coefficient p.2.val.val).toReal * I₀.toReal/volumeModel P g n ≤ _
  calc
    _ ≤ I₀.toReal/volumeModel P g n := div_le_div_of_nonneg_right
      (mul_le_of_le_one_left ENNReal.toReal_nonneg hc) hB.le
    _ ≤ _ := (div_le_div_of_nonneg_right hiR hB.le).trans_eq (by ring)

set_option maxHeartbeats 1200000 in
/-- A selected collection of physical cut-tree shapes is bounded by the
    actual cusp histograms with their exact labelled multinomial weights. -/
theorem cap_remainder_selected_shapes_histogram_upper (hg : 2 ≤ g) (hn : 2 ≤ n)
    (s t a b : Fin r → ℝ) (L : ℝ) (hL₀ : 0 ≤ L)
    (hsub : ∀ (j : CapStarAllocation g n r a b) i,
      capStarScoreWindow P g n r (fun l => (j l).val) s t i ⊆ Icc 0 L) :
    let hg₁ : 1 ≤ g := by omega
    ∀ S : Finset (RootedCutShape r),
      (∑ p ∈ (Finset.univ : Finset (CapRemainderCatalog T g n r a b)).filter
          (fun p => (capRemainderCode T hg₁ p).1 ∈ S),
        generalPlanarRemainderMomentTerm T p.2
          (capStarScoreWindow P g n r (fun i => (p.1 i).val) s t)) ≤
      (Real.exp ((r : ℝ)*L) * (L^2/2)^r) *
        ∑ q ∈ S, ∑ h ∈ finsuppAntidiag Finset.univ n,
          if actualRemainderHistogram T (n := n) (a := a) (b := b) (by omega : 1 ≤ g) q h then
            ((n.factorial : ℝ) / ∏ v : Fin (r+1), ((h v).factorial : ℝ)) *
              (nonstarHistogramVolume P g r q h / volumeModel P g n) else 0 := by
  classical
  intro hg₁ S
  let J (j : CapStarAllocation g n r a b) := capStarScoreWindow P g n r (fun i => (j i).val) s t
  let f (q : RootedCutCode n r) := nonstarHistogramVolume P g r q.1
    (cutCuspHistogram q.2) / volumeModel P g n
  let B := Real.exp ((r : ℝ)*L) * (L^2/2)^r
  let E := (Finset.univ : Finset (CapRemainderCatalog T g n r a b)).filter
    (fun p => (capRemainderCode T hg₁ p).1 ∈ S)
  let A := E.image (capRemainderCode T hg₁)
  let D : Finset (RootedCutCode n r) := S ×ˢ (Finset.univ : Finset (Fin n → Fin (r+1)))
  let U (q : RootedCutShape r) (h : Fin (r+1) →₀ ℕ) : ℝ :=
    if actualRemainderHistogram T (n := n) (a := a) (b := b) hg₁ q h then
      nonstarHistogramVolume P g r q h / volumeModel P g n else 0
  calc
    _ ≤ ∑ p ∈ E, B * f (capRemainderCode T hg₁ p) := by
      exact sum_le_sum (fun p _ => cap_remainder_term_upper T hg hn p (J p.1) L hL₀ (hsub p.1))
    _ = B * (∑ q ∈ A, f q) := by
      rw [Finset.mul_sum]
      have hi : Function.Injective (capRemainderCode T (n := n) (r := r) (a := a) (b := b) hg₁) :=
        capRemainderCode_injective T hg₁
      exact (Finset.sum_image (f := fun q => B * f q)
        (s := E) hi.injOn).symm
    _ ≤ B * (∑ q ∈ D, U q.1 (cutCuspHistogram q.2)) := by
      apply mul_le_mul_of_nonneg_left _ (by dsimp [B]; positivity)
      have he : (∑ q ∈ A, f q) = ∑ q ∈ A, U q.1 (cutCuspHistogram q.2) := by
        apply sum_congr rfl
        intro q hq
        obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hq
        exact (if_pos (show actualRemainderHistogram T hg₁ (capRemainderCode T hg₁ p).1
            (cutCuspHistogram (capRemainderCode T hg₁ p).2) from ⟨p,rfl,rfl⟩)).symm
      rw [he]
      have hAD : A ⊆ D := by
        intro q hq
        obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
        have hpShape : (capRemainderCode T hg₁ p).1 ∈ S := (mem_filter.mp hp).2
        change (capRemainderCode T hg₁ p :
          RootedCutShape r × (Fin n → Fin (r+1))) ∈ S ×ˢ Finset.univ
        exact Finset.mem_product.mpr ⟨hpShape,mem_univ _⟩
      apply sum_le_sum_of_subset_of_nonneg hAD
      intro q _ _
      dsimp only [U]
      split_ifs with h
      · exact div_nonneg (nonstarHistogramVolume_nonneg T hg hn q.1 _ h)
          (diagonal_volume_pos_nonempty P g n (by omega) (by unfold Stable; omega)).le
      · rfl
    _ = _ := by
      congr 1
      change (∑ q ∈ S ×ˢ (Finset.univ : Finset (Fin n → Fin (r+1))),
        U q.1 (cutCuspHistogram q.2)) = _
      rw [Finset.sum_product]
      apply Finset.sum_congr rfl
      intro q _
      rw [WP.V5.Stage1.FullJointMatching.complete_cusp_histogram_real n (r+1) (U q)]
      apply Finset.sum_congr rfl
      intro h _
      dsimp only [U]
      split_ifs <;> simp

/-- Exact real moment of the original labelled nonstar cut catalogue. -/
theorem remainderCapRectangleMoment_eq_orbit_sum (C : CollarGeometry G H T)
    (MI : MirzakhaniIntegration G H T) (hg : 2 ≤ g)
    (s t a b : Fin r → ℝ) (L : ℝ) (hL₀ : 0 ≤ L) (hL : L < 2*Real.arsinh 1)
    (hN : ∀ j : CapStarAllocation g n r a b, (∑ i, ((j i).val+2)) < n)
    (hsub : ∀ (j : CapStarAllocation g n r a b) i,
      capStarScoreWindow P g n r (fun l => (j l).val) s t i ⊆ Icc 0 L) :
    remainderCapRectangleMoment H T g n r s t a b =
      ∑ p : CapRemainderCatalog T g n r a b,
        generalPlanarRemainderMomentTerm T p.2
          (capStarScoreWindow P g n r (fun i => (p.1 i).val) s t) := by
  let J (j : CapStarAllocation g n r a b) := capStarScoreWindow P g n r (fun i => (j i).val) s t
  unfold remainderCapRectangleMoment
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro j _
  exact generalPlanarRemainder_real_moment_eq_sum T C MI hg (hN j) (J j)
    (fun _ => measurableSet_Ioc) L hL₀ hL (hsub j)

/-- The rooted incidence fibres partition the exact ordered WP moment. -/
theorem remainderCapRectangleMoment_eq_shape_sum (C : CollarGeometry G H T)
    (MI : MirzakhaniIntegration G H T) (hg : 2 ≤ g)
    (s t a b : Fin r → ℝ) (L : ℝ) (hL₀ : 0 ≤ L) (hL : L < 2*Real.arsinh 1)
    (hN : ∀ j : CapStarAllocation g n r a b, (∑ i, ((j i).val+2)) < n)
    (hsub : ∀ (j : CapStarAllocation g n r a b) i,
      capStarScoreWindow P g n r (fun l => (j l).val) s t i ⊆ Icc 0 L) :
    remainderCapRectangleMoment H T g n r s t a b =
      ∑ q : RootedCutShape r,
        ∑ p ∈ (Finset.univ : Finset (CapRemainderCatalog T g n r a b)).filter
          (fun p => (capRemainderCode T (by omega) p).1 = q),
          generalPlanarRemainderMomentTerm T p.2
            (capStarScoreWindow P g n r (fun i => (p.1 i).val) s t) := by
  rw [remainderCapRectangleMoment_eq_orbit_sum T C MI hg s t a b L hL₀ hL hN hsub]
  exact (Finset.sum_fiberwise Finset.univ
    (fun p : CapRemainderCatalog T g n r a b => (capRemainderCode T (by omega) p).1)
    (fun p => generalPlanarRemainderMomentTerm T p.2
      (capStarScoreWindow P g n r (fun i => (p.1 i).val) s t))).symm

/-- The original nonstar expectation is dominated by the actual
cusp histograms with their exact labelled multinomial weights. -/
theorem cap_remainder_histogram_upper (C : CollarGeometry G H T)
    (MI : MirzakhaniIntegration G H T) (hg : 2 ≤ g) (hn : 2 ≤ n)
    (s t a b : Fin r → ℝ) (L : ℝ) (hL₀ : 0 ≤ L) (hL : L < 2*Real.arsinh 1)
    (hN : ∀ j : CapStarAllocation g n r a b, (∑ i, ((j i).val+2)) < n)
    (hsub : ∀ (j : CapStarAllocation g n r a b) i,
      capStarScoreWindow P g n r (fun l => (j l).val) s t i ⊆ Icc 0 L) :
    remainderCapRectangleMoment H T g n r s t a b ≤
      (Real.exp ((r : ℝ)*L) * (L^2/2)^r) *
        ∑ q : RootedCutShape r, ∑ h ∈ finsuppAntidiag Finset.univ n,
          if actualRemainderHistogram T (n := n) (a := a) (b := b) (by omega : 1 ≤ g) q h then
            ((n.factorial : ℝ) / ∏ v : Fin (r+1), ((h v).factorial : ℝ)) *
              (nonstarHistogramVolume P g r q h / volumeModel P g n) else 0 := by
  classical
  let hg₁ : 1 ≤ g := by omega
  rw [remainderCapRectangleMoment_eq_orbit_sum T C MI hg s t a b L hL₀ hL hN hsub]
  have h := cap_remainder_selected_shapes_histogram_upper T hg hn s t a b L hL₀ hsub Finset.univ
  have hAll : (Finset.univ : Finset (CapRemainderCatalog T g n r a b)).filter
      (fun p => (capRemainderCode T hg₁ p).1 ∈ (Finset.univ : Finset (RootedCutShape r))) =
      Finset.univ := Finset.filter_true_of_mem (fun _ _ => mem_univ _)
  rw [hAll] at h
  exact h

end WP.V5.DenseAllrCutCode
