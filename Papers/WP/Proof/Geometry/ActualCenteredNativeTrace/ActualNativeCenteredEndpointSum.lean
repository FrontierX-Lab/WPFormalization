import Papers.WP.Proof.Geometry.ActualCenteredNativeTrace.ActualNativeCenteredMassSum

/-! The original actual H1 trace object supplies both endpoint means for
EVERY native physical boundary. Disjoint actual outer strips are summed
before any Poincare estimate. The coefficient is the literal circumference b. -/

noncomputable section

open Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain

theorem signed_H1_centered_endpoint_NN_bound (ell R a : ℝ) (hell : 0 < ell) (hR : 0 ≤ R)
    (hlower : ∀ r ∈ Ioo a (a + 1), R ≤ |r|)
    (hupper : ∀ r ∈ Ioo a (a + 1), |r| ≤ R + 1)
    (f gx gy : Plane → ℂ) (qL qR : ℝ → ℂ)
    (ht : hasCylinderH1Traces a (a + 1) f gx gy qL qR) (c : ℂ) :
    let K := 2 * ((∫⁻ p, ENNReal.ofReal (ell * Real.cosh p.1 * ‖f p - c‖ ^ 2)
      ∂modeCellMeasure a (a + 1)) +
        ∫⁻ p, ENNReal.ofReal (cylinderWeakPhysicalDensity ell gx gy p)
          ∂modeCellMeasure a (a + 1))
    ENNReal.ofReal (ell * Real.cosh R) *
      ENNReal.ofReal (‖(∫ theta, qL theta ∂circleMeasure) - c‖ ^ 2) ≤ K ∧
    ENNReal.ofReal (ell * Real.cosh R) *
      ENNReal.ofReal (‖(∫ theta, qR theta ∂circleMeasure) - c‖ ^ 2) ≤ K := by
  have hb := signed_H1_centered_endpoint_mean_bound ell R a hell hR hlower hupper
    f gx gy qL qR ht c
  have htt := cylinder_H1_traces_sub_const a (a + 1) f gx gy qL qR ht c
  have hM := signed_cylinder_physical_mass_integrable ell R a hell hupper _ htt.2.2.2.2.1
  have hE := signed_cylinder_physical_energy_integrable ell R a hell hupper gx gy
    ht.2.2.2.2.2.1 ht.2.2.2.2.2.2.1
  have hMpos : ∀ p : Plane, 0 ≤ ell * Real.cosh p.1 * ‖f p - c‖ ^ 2 := fun p =>
    mul_nonneg (mul_nonneg hell.le (Real.cosh_pos p.1).le) (sq_nonneg _)
  have hEpos := cylinderWeakPhysicalDensity_nonneg ell hell gx gy
  have hconvert (x : ℝ) (h : (ell * Real.cosh R) * x ≤
      2 * ((∫ p, ell * Real.cosh p.1 * ‖f p - c‖ ^ 2 ∂cylinderMeasure a (a + 1)) +
        ∫ p, cylinderWeakPhysicalDensity ell gx gy p ∂cylinderMeasure a (a + 1))) :
      ENNReal.ofReal (ell * Real.cosh R) * ENNReal.ofReal x ≤
        2 * ((∫⁻ p, ENNReal.ofReal (ell * Real.cosh p.1 * ‖f p - c‖ ^ 2)
          ∂modeCellMeasure a (a + 1)) +
          ∫⁻ p, ENNReal.ofReal (cylinderWeakPhysicalDensity ell gx gy p)
            ∂modeCellMeasure a (a + 1)) := by
    have hh := ENNReal.ofReal_le_ofReal h
    rw [ENNReal.ofReal_mul (p := ell * Real.cosh R) (q := x)
        (mul_nonneg hell.le (Real.cosh_pos R).le),
      ENNReal.ofReal_mul (p := 2) (by norm_num),
      ENNReal.ofReal_add (integral_nonneg hMpos) (integral_nonneg hEpos),
      ofReal_integral_eq_lintegral_ofReal hM (Eventually.of_forall hMpos),
      ofReal_integral_eq_lintegral_ofReal hE (Eventually.of_forall hEpos)] at hh
    simpa only [ENNReal.ofReal_ofNat, modeCellMeasure, cylinderMeasure, cylinderCell] using hh
  exact ⟨hconvert _ hb.1, hconvert _ hb.2⟩

theorem actual_native_centered_endpoint_sum (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (F : Finset (Classes.Primitive Gamma))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
      (Ico 0 (Classes.length Gamma c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))
    (z : ℍ) (hz : z ∈ cutOpen Gamma F) (b : ℝ)
    (hb : ∀ c ∈ F, Classes.length Gamma c < b) (hsmall : b ≤ (2 * Real.exp 1)⁻¹)
    (u : Space (pieceGroup Gamma F z) (actualTrimmedPieceDomain Gamma F z b) → ℂ)
    (hu : MemLp u 2 (canonicalArea (pieceGroup Gamma F z) (actualTrimmedPieceDomain Gamma F z b)))
    (gx gy : Plane → ℂ)
    (hw : WeakGradientOn (planeInterior (actualTrimmedPieceDomain Gamma F z b))
      (domainPlaneLift (pieceGroup Gamma F z) (actualTrimmedPieceDomain Gamma F z b)
        (actual_trimmed_piece_interior_nonempty Gamma F hs hd z hz b hb hsmall) u) gx gy)
    (hE : domainGradientEnergy (pieceGroup Gamma F z)
      (actualTrimmedPieceDomain Gamma F z b) gx gy < ⊤) :
    let K := pieceGroup Gamma F z
    let C := actualTrimmedPieceDomain Gamma F z b
    let B := ConnectedComponents (boundary K (pieceDomain Gamma F z))
    let lift := boundaryComponentLift Gamma F hs hd z hz
    let ell := finiteCutBoundaryPeriod Gamma F hs hd z hz
    let R := fun k : B => physicalTrimmingRadius (ell k) b
    let A := fun k : B => actualCutLiftFrame Gamma (lift k).val.1.val (lift k).val.2
    let hI := actual_trimmed_piece_interior_nonempty Gamma F hs hd z hz b hb hsmall
    let f := fun k : B => (domainPlaneLift K C hI u ∘ moebiusPlane (A k)) ∘ fermiPlane (ell k)
    let dx := fun k : B => framedFermiWeakGradientX (A k) (ell k) gx gy
    let dy := fun k : B => framedFermiWeakGradientY (A k) (ell k) gx gy
    ∃ lo hi : B → ℝ, ∃ qL qR q : B → ℝ → ℂ,
      (∀ k : B, (((lo k = R k ∧ hi k = R k + 1 ∧ q k = qL k) ∨
          (lo k = -(R k + 1) ∧ hi k = -R k ∧ q k = qR k)) ∧
        ((actualCutLiftFermiChart Gamma (lift k).val.1.val (lift k).val.2).symm ''
          (Ioo (lo k) (hi k) ×ˢ (univ : Set ℝ)) ⊆ interior C) ∧
        hasCylinderH1Traces (lo k) (hi k) (f k)
          (cylinderWeakPeriodization (dx k)) (cylinderWeakPeriodization (dy k)) (qL k) (qR k))) ∧
      ∀ c : ℂ, ENNReal.ofReal b *
        (∑' k : B, ENNReal.ofReal (‖(∫ theta, q k theta ∂circleMeasure) - c‖ ^ 2)) ≤
        2 * (quotientCenteredSquareMass K C u c + domainGradientEnergy K C gx gy) := by
  classical
  dsimp only
  let K := pieceGroup Gamma F z
  let C := actualTrimmedPieceDomain Gamma F z b
  let B := ConnectedComponents (boundary K (pieceDomain Gamma F z))
  let lift := boundaryComponentLift Gamma F hs hd z hz
  let ell := finiteCutBoundaryPeriod Gamma F hs hd z hz
  let R := fun k : B => physicalTrimmingRadius (ell k) b
  let A := fun k : B => actualCutLiftFrame Gamma (lift k).val.1.val (lift k).val.2
  let hI := actual_trimmed_piece_interior_nonempty Gamma F hs hd z hz b hb hsmall
  let f := fun k : B => (domainPlaneLift K C hI u ∘ moebiusPlane (A k)) ∘ fermiPlane (ell k)
  let dx := fun k : B => framedFermiWeakGradientX (A k) (ell k) gx gy
  let dy := fun k : B => framedFermiWeakGradientY (A k) (ell k) gx gy
  let E := domainGradientEnergy K C gx gy
  obtain ⟨lo, hi, hspec, henergy, hmass⟩ := actual_all_native_outer_centered_mass_sum
    Gamma F hs hd z hz b hb hsmall u hu gx gy hw
  have hell (k : B) : 0 < ell k := finiteCutBoundaryPeriod_pos Gamma F hs hd z hz k
  have hbk (k : B) : ell k < b := hb (lift k).val.1.val (lift k).val.1.property
  have hR (k : B) : 0 < R k := physicalTrimmingRadius_pos (ell k) b (hell k) (hbk k)
  have hlen (k : B) : hi k = lo k + 1 := by
    rcases (hspec k).1 with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ <;> linarith
  have hbounds (k : B) (r : ℝ) (hr : r ∈ Ioo (lo k) (lo k + 1)) :
      R k ≤ |r| ∧ |r| ≤ R k + 1 := by
    rw [← hlen k] at hr
    rcases (hspec k).1 with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
    · rw [hlo, hhi] at hr
      rw [abs_of_pos ((hR k).trans hr.1)]
      exact ⟨hr.1.le, hr.2.le⟩
    · rw [hlo, hhi] at hr
      rw [abs_of_neg (lt_trans hr.2 (by linarith [hR k]))]
      exact ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have hwidth (k : B) (r : ℝ) (hr : r ∈ Icc (lo k) (hi k)) :
      |r| < Real.arsinh (1 / Real.sinh (ell k / 2)) := by
    have hwid := physical_trimming_outer_unit_lt_standard (ell k) b (hell k) (hbk k) hsmall
    apply lt_of_le_of_lt _ hwid
    rcases (hspec k).1 with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
    · rw [hlo, hhi] at hr
      exact abs_le.mpr ⟨by linarith [hr.1, hR k], hr.2⟩
    · rw [hlo, hhi] at hr
      exact abs_le.mpr ⟨by linarith [hr.1], by linarith [hr.2, hR k]⟩
  have hex (k : B) := actual_child_domain_H1_traces Gamma F hs hd z hz
    (lift k).val.1.val (lift k).val.1.property (lift k).val.2 (lift k).property C
    (actualTrimmedPieceDomain_invariant Gamma F z b) (actualTrimmedPieceDomain_closed Gamma F z b)
    hI (lo k) (hi k) (by rw [hlen k]; linarith) (hspec k).2 (hwidth k) u hu gx gy hw hE
  choose qL qR htrace hpx hpy hbudget using hex
  let q := fun k : B => if lo k = R k then qL k else qR k
  have hside (k : B) : (lo k = R k ∧ hi k = R k + 1 ∧ q k = qL k) ∨
      (lo k = -(R k + 1) ∧ hi k = -R k ∧ q k = qR k) := by
    rcases (hspec k).1 with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
    · exact Or.inl ⟨hlo, hhi, ite_eq_left hlo⟩
    · refine Or.inr ⟨hlo, hhi, ite_eq_right ?_⟩
      intro he
      linarith [hR k]
  refine ⟨lo, hi, qL, qR, q, fun k => ⟨hside k, (hspec k).2, htrace k⟩, ?_⟩
  intro c
  let M (k : B) := ∫⁻ p, ENNReal.ofReal (ell k * Real.cosh p.1 * ‖f k p - c‖ ^ 2)
    ∂modeCellMeasure (lo k) (hi k)
  let W (k : B) := ∫⁻ p, ENNReal.ofReal (cylinderWeakPhysicalDensity (ell k) (dx k) (dy k) p)
    ∂modeCellMeasure (lo k) (hi k)
  have hP (k : B) : (∫⁻ p, ENNReal.ofReal (cylinderWeakPhysicalDensity (ell k)
        (cylinderWeakPeriodization (dx k)) (cylinderWeakPeriodization (dy k)) p)
          ∂modeCellMeasure (lo k) (hi k)) = W k := by
    have hsub : Ioo (lo k) (hi k) ×ˢ Icc (0 : ℝ) 1 ⊆ openCylinder (lo k) (hi k) :=
      fun _ hp => hp.1
    have hx := ae_restrict_of_ae_restrict_of_subset hsub (hpx k)
    have hy := ae_restrict_of_ae_restrict_of_subset hsub (hpy k)
    apply lintegral_congr_ae
    filter_upwards [hx, hy] with p hp hq
    change cylinderWeakPeriodization (dx k) p = dx k p at hp
    change cylinderWeakPeriodization (dy k) p = dy k p at hq
    rw [cylinderWeakPhysicalDensity, cylinderWeakPhysicalDensity, hp, hq]
  have hpoint (k : B) : ENNReal.ofReal b *
      ENNReal.ofReal (‖(∫ theta, q k theta ∂circleMeasure) - c‖ ^ 2) ≤ 2 * (M k + W k) := by
    have ht := htrace k
    rw [hlen k] at ht
    have hh := signed_H1_centered_endpoint_NN_bound (ell k) (R k) (lo k) (hell k) (hR k).le
      (fun r hr => (hbounds k r hr).1) (fun r hr => (hbounds k r hr).2) (f k)
      (cylinderWeakPeriodization (dx k)) (cylinderWeakPeriodization (dy k)) (qL k) (qR k) ht c
    have hcirc : ell k * Real.cosh (R k) = b :=
      physical_trimming_circumference (ell k) b (hell k) (hbk k).le
    rw [hcirc, ← hlen k, hP k] at hh
    rcases hside k with ⟨_hlo, _hhi, hq⟩ | ⟨_hlo, _hhi, hq⟩
    · simpa only [hq] using hh.1
    · simpa only [hq] using hh.2
  let := finite_cut_boundary_components Gamma F hs hd z hz
  let := Fintype.ofFinite B
  rw [tsum_fintype, Finset.mul_sum]
  calc
    _ ≤ ∑ k : B, 2 * (M k + W k) := Finset.sum_le_sum fun k _ => hpoint k
    _ = 2 * ((∑ k : B, M k) + ∑ k : B, W k) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact add_le_add (by simpa only [tsum_fintype] using hmass c)
        (by simpa only [tsum_fintype] using henergy)

end WP.V5.Stage1.FermiCollar
