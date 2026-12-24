import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicWeightedSideFlux

/-! The other local boundary orientations and the charts away from
the original interface, with the same derivative-of-weight term. -/

noncomputable section
set_option autoImplicit false
open Filter Function MeasureTheory Set

namespace WP.Spectral.RelativeGeodesic

private theorem original_graph_volume_zero (g : ℝ → ℝ) (hg : Continuous g) :
    (volume : Measure (ℝ × ℝ)) {p | p.2 = g p.1} = 0 := by
  let E : Set (ℝ × ℝ) := {p | p.2 = g p.1}
  have hE : MeasurableSet E :=
    (isClosed_eq continuous_snd (hg.comp continuous_fst)).measurableSet
  change (volume : Measure (ℝ × ℝ)) E = 0
  rw [Measure.volume_eq_prod,Measure.prod_apply hE]
  have he (t : ℝ) : Prod.mk t ⁻¹' E = {g t} := by
    ext s
    rfl
  simp_rw [he,measure_singleton,lintegral_zero]

private theorem lower_graph_eq_ae_compl_upper (g : ℝ → ℝ) (hg : Continuous g) :
    ({p : ℝ × ℝ | p.2 < g p.1} : Set (ℝ × ℝ)) =ᵐ[volume] {p | g p.1 < p.2}ᶜ := by
  apply ae_iff.mpr
  refine measure_mono_null ?_ (original_graph_volume_zero g hg)
  intro p hp
  change p.2 = g p.1
  by_contra h
  apply hp
  apply propext
  change p.2 < g p.1 ↔ ¬ g p.1 < p.2
  exact ⟨fun hl => not_lt_of_ge hl.le,fun hu => lt_of_le_of_ne (le_of_not_gt hu) h⟩

/-- On a chart entirely inside the original side, weighted Stokes has
only the derivative-of-weight remainder. -/
theorem oriented_whole_chart_weighted_stokes
    (A B W : ℝ × ℝ → ℝ) (hA : ContDiff ℝ 1 A) (hB : ContDiff ℝ 1 B)
    (hW : ContDiff ℝ 1 W) (hWC : HasCompactSupport W) :
    (∫ p : ℝ × ℝ, W p * (fderiv ℝ B p (1,0) - fderiv ℝ A p (0,1))) =
      -∫ p : ℝ × ℝ, (fderiv ℝ W p (1,0) * B p - fderiv ℝ W p (0,1) * A p) := by
  obtain ⟨b,hb⟩ := bddBelow_def.mp (hWC.bddBelow_image continuous_snd.continuousOn)
  let c := b - 1
  let U := {p : ℝ × ℝ | c < p.2}
  have hWU : tsupport W ⊆ U := by
    intro p hp
    have h := hb p.2 ⟨p,hp,rfl⟩
    change b-1 < p.2
    linarith
  have hN (p : ℝ × ℝ) (hp : p ∉ U) : W p = 0 ∧ fderiv ℝ W p = 0 := by
    have hn : p ∉ tsupport W := fun h => hp (hWU h)
    exact ⟨notMem_support.mp (fun h => hn (subset_tsupport W h)),
      notMem_support.mp (fun h => hn (support_fderiv_subset ℝ h))⟩
  have hJ :
      (∫ p in U, W p * (fderiv ℝ B p (1,0) - fderiv ℝ A p (0,1))) =
        ∫ p : ℝ × ℝ, W p * (fderiv ℝ B p (1,0) - fderiv ℝ A p (0,1)) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp => by rw [(hN p hp).1,zero_mul])
  have hR :
      (∫ p in U, fderiv ℝ W p (1,0) * B p - fderiv ℝ W p (0,1) * A p) =
        ∫ p : ℝ × ℝ, fderiv ℝ W p (1,0) * B p - fderiv ℝ W p (0,1) * A p :=
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun p hp => by simp only [(hN p hp).2,zero_apply,zero_mul,sub_self])
  have hBd (u : ℝ) : W (u,c) = 0 :=
    (hN (u,c) (show ¬ c < c from lt_irrefl c)).1
  have hLocal := oriented_upper_graph_side_weighted_stokes (fun _ => c) contDiff_const
    A B W hA hB hW hWC
  change (∫ p in U, _) = (∫ t : ℝ, W (t,c) * _) - ∫ p in U, _ at hLocal
  simp only [hJ,hR,hBd,zero_mul,integral_zero,zero_sub] at hLocal
  exact hLocal

/-- For a lower side, the actual graph boundary term has the opposite
orientation, with exactly the same local weight remainder. -/
theorem oriented_lower_graph_side_weighted_stokes
    (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g) (A B W : ℝ × ℝ → ℝ)
    (hA : ContDiff ℝ 1 A) (hB : ContDiff ℝ 1 B)
    (hW : ContDiff ℝ 1 W) (hWC : HasCompactSupport W) :
    let L := {p : ℝ × ℝ | p.2 < g p.1}
    (∫ p in L, W p * (fderiv ℝ B p (1,0) - fderiv ℝ A p (0,1))) =
      -(∫ t : ℝ, W (t,g t) * (A (t,g t) + deriv g t * B (t,g t))) -
        ∫ p in L, (fderiv ℝ W p (1,0) * B p - fderiv ℝ W p (0,1) * A p) := by
  let U := {p : ℝ × ℝ | g p.1 < p.2}
  let L := {p : ℝ × ℝ | p.2 < g p.1}
  let J (p : ℝ × ℝ) := W p * (fderiv ℝ B p (1,0) - fderiv ℝ A p (0,1))
  let R (p : ℝ × ℝ) := fderiv ℝ W p (1,0) * B p - fderiv ℝ W p (0,1) * A p
  let T (p : ℝ × ℝ) := fderiv ℝ B p (1,0) - fderiv ℝ A p (0,1)
  have hT : Continuous T :=
    ((hB.continuous_fderiv one_ne_zero).clm_apply continuous_const).sub
      ((hA.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hJS : HasCompactSupport (W * T) := HasCompactSupport.mul_right hWC
  have hJI : Integrable J := (hW.continuous.mul hT).integrable_of_hasCompactSupport hJS
  let W₁ (p : ℝ × ℝ) := fderiv ℝ W p (1,0)
  let W₂ (p : ℝ × ℝ) := fderiv ℝ W p (0,1)
  have hW₁ : Continuous W₁ := (hW.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hW₂ : Continuous W₂ := (hW.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hR₁ : HasCompactSupport (W₁ * B) :=
    HasCompactSupport.mul_right (hWC.fderiv_apply ℝ (1,0))
  have hR₂ : HasCompactSupport (W₂ * A) :=
    HasCompactSupport.mul_right (hWC.fderiv_apply ℝ (0,1))
  have hRI : Integrable R :=
    ((hW₁.mul hB.continuous).sub (hW₂.mul hA.continuous)).integrable_of_hasCompactSupport
      (hR₁.sub hR₂)
  have hLC : L =ᵐ[volume] Uᶜ := lower_graph_eq_ae_compl_upper g hg.continuous
  have hUm : MeasurableSet U := (isOpen_lt (hg.continuous.comp continuous_fst) continuous_snd).measurableSet
  have hJ : (∫ p in L, J p) = (∫ p, J p) - ∫ p in U, J p :=
    (setIntegral_congr_set hLC).trans (setIntegral_compl hUm hJI)
  have hR : (∫ p in L, R p) = (∫ p, R p) - ∫ p in U, R p :=
    (setIntegral_congr_set hLC).trans (setIntegral_compl hUm hRI)
  have hWhole : (∫ p : ℝ × ℝ, J p) = -∫ p : ℝ × ℝ, R p :=
    oriented_whole_chart_weighted_stokes A B W hA hB hW hWC
  have hUp := oriented_upper_graph_side_weighted_stokes g hg A B W hA hB hW hWC
  change (∫ p in U, J p) = _ - ∫ p in U, R p at hUp
  change (∫ p in L, J p) = _ - ∫ p in L, R p
  rw [hJ,hR,hWhole,hUp]
  ring

end WP.Spectral.RelativeGeodesic
