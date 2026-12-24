import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualNeatStripMap
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The affine end fibres delimit the exact closed relative strip. -/

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped ContDiff

namespace WP.Spectral.RelativeGeodesic

private theorem first_partial_derivative (G : ℝ × ℝ → ℝ) (hG : ContDiff ℝ 1 G) (t s : ℝ) :
    HasDerivAt (fun u => G (u,s)) (fderiv ℝ G (t,s) (1,0)) t :=
  (hG.differentiable (by simp) (t,s)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t s))

private theorem eventual_start_strip_membership (D : Set ℂ) (F : ℝ × ℝ → ℂ) (H : ℝ × ℝ → ℝ)
    (hH : ContDiff ℝ 1 H) (h0 : ∀ s, H (0,s) = 0)
    (hTrans : fderiv ℝ H (0,0) (1,0) ≠ 0)
    (hHalf : ∀ᶠ p in 𝓝 (0,0), F p ∈ D ↔ H p ≤ 0)
    (hCore : ∀ t ∈ Icc (0 : ℝ) 1, F (t,0) ∈ D) :
    ∀ᶠ p in 𝓝 (0,0), F p ∈ D ↔ 0 ≤ p.1 := by
  let d (p : ℝ × ℝ) := fderiv ℝ H p (1,0)
  have hD : Continuous d := (hH.continuous_fderiv (by simp)).clm_apply continuous_const
  have hNeg : d (0,0) < 0 := by
    by_contra! hn
    have hDpos : 0 < d (0,0) := lt_of_le_of_ne hn (Ne.symm hTrans)
    have hPos : {p | 0 < d p} ∈ 𝓝 ((0 : ℝ),(0 : ℝ)) :=
      (isOpen_lt continuous_const hD).mem_nhds hDpos
    obtain ⟨r,hr,hR⟩ := Metric.mem_nhds_iff.mp (inter_mem hPos hHalf)
    let U := ball (0 : ℝ) r
    have hPosSlice (u : ℝ) (hu : u ∈ U) : 0 < deriv (fun t => H (t,0)) u := by
      rw [(first_partial_derivative H hH u 0).deriv]
      apply (hR ?_).1
      rwa [mem_ball,Prod.dist_eq,max_lt_iff,dist_self,and_iff_left hr]
    have hStrict : StrictMonoOn (fun t => H (t,0)) U :=
      strictMonoOn_of_deriv_pos (convex_ball _ _)
        (hH.continuous.comp (by fun_prop) |>.continuousOn)
        (fun _ hx => hPosSlice _ (interior_subset hx))
    let u := min r 1 / 2
    have hu_pos : 0 < u := div_pos (lt_min hr zero_lt_one) (by norm_num)
    have hu_lt : u < r := by dsimp [u]; linarith [min_le_left r 1]
    have hu_one : u ≤ 1 := by dsimp [u]; linarith [min_le_right r 1]
    have hu : u ∈ U := by rwa [mem_ball,Real.dist_eq,sub_zero,abs_of_pos hu_pos]
    have hPosU := hStrict (mem_ball_self hr) hu hu_pos
    change H (0,0) < H (u,0) at hPosU
    rw [h0] at hPosU
    have hCoreU := hCore u ⟨hu_pos.le,hu_one⟩
    have hHalfU : F (u,0) ∈ D ↔ H (u,0) ≤ 0 := (hR (by
      rwa [mem_ball,Prod.dist_eq,max_lt_iff,dist_self,and_iff_left hr])).2
    exact (not_le.mpr hPosU) (hHalfU.mp hCoreU)
  have hNeighborhood : {p | d p < 0} ∈ 𝓝 ((0 : ℝ),(0 : ℝ)) :=
    (isOpen_lt hD continuous_const).mem_nhds hNeg
  obtain ⟨r,hr,hR⟩ := Metric.mem_nhds_iff.mp (inter_mem hNeighborhood hHalf)
  filter_upwards [ball_mem_nhds ((0 : ℝ),(0 : ℝ)) hr] with p hp
  have hp' := mem_ball.mp hp
  rw [Prod.dist_eq,max_lt_iff] at hp'
  let U := ball (0 : ℝ) r
  have hStrict : StrictAntiOn (fun t => H (t,p.2)) U := by
    apply strictAntiOn_of_deriv_neg (convex_ball _ _)
      (hH.continuous.comp (by fun_prop) |>.continuousOn)
    intro u hu
    change deriv (fun v => H (v,p.2)) u < 0
    rw [(first_partial_derivative H hH u p.2).deriv]
    have hu' : dist u (0 : ℝ) < r := mem_ball.mp (show u ∈ ball (0 : ℝ) r from interior_subset hu)
    exact (hR (by rw [mem_ball,Prod.dist_eq,max_lt_iff]; exact ⟨hu',hp'.2⟩)).1
  have hHalfP : F p ∈ D ↔ H p ≤ 0 := (hR hp).2
  rw [hHalfP]
  have hpU : p.1 ∈ U := hp'.1
  have hZero : (0 : ℝ) ∈ U := mem_ball_self hr
  constructor
  · intro h
    by_contra! hh
    have hP := hStrict hpU hZero hh
    change H (0,p.2) < H (p.1,p.2) at hP
    rw [h0,Prod.eta] at hP
    exact (not_le.mpr hP) h
  · intro h
    rcases eq_or_lt_of_le h with he | hlt
    · have hEq : p = (0,p.2) := Prod.ext he.symm rfl
      rw [hEq,h0]
    · have hP := hStrict hZero hpU hlt
      change H (p.1,p.2) < H (0,p.2) at hP
      rw [h0,Prod.eta] at hP
      exact hP.le

/-- The original affine end sides give a single open neighbourhood
of the compact zero section pulling back the physical cut to the closed strip. -/
theorem exists_actual_neat_strip_side_neighborhood
    (D : Set ℂ) (F : ℝ × ℝ → ℂ) (hF : ContDiff ℝ 1 F)
    (H₀ H₁ : ℝ × ℝ → ℝ) (hH₀ : ContDiff ℝ 1 H₀) (hH₁ : ContDiff ℝ 1 H₁)
    (hZero₀ : ∀ s, H₀ (0,s) = 0) (hZero₁ : ∀ s, H₁ (1,s) = 0)
    (hTrans₀ : fderiv ℝ H₀ (0,0) (1,0) ≠ 0) (hTrans₁ : fderiv ℝ H₁ (1,0) (1,0) ≠ 0)
    (hHalf₀ : ∀ᶠ p in 𝓝 (0,0), F p ∈ D ↔ H₀ p ≤ 0)
    (hHalf₁ : ∀ᶠ p in 𝓝 (1,0), F p ∈ D ↔ H₁ p ≤ 0)
    (hCore : ∀ t ∈ Icc (0 : ℝ) 1, F (t,0) ∈ D)
    (hInterior : ∀ t ∈ Ioo (0 : ℝ) 1, F (t,0) ∈ interior D) :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ (Icc 0 1 ×ˢ {(0 : ℝ)}) ⊆ U ∧
      ∀ p ∈ U, F p ∈ D ↔ p.1 ∈ Icc (0 : ℝ) 1 := by
  let T : ℝ × ℝ → ℝ × ℝ := fun p => (1 - p.1,p.2)
  have hT : ContDiff ℝ 1 T := by dsimp [T]; fun_prop
  have hT₀ : T (0,0) = (1,0) := by simp [T]
  have hT₁ : T (1,0) = (0,0) := by simp [T]
  have h00 : ∀ᶠ p in 𝓝 ((0 : ℝ),(0 : ℝ)), F p ∈ D ↔ 0 ≤ p.1 :=
    eventual_start_strip_membership D F H₀ hH₀ hZero₀ hTrans₀ hHalf₀ hCore
  have hReflHalf : ∀ᶠ p in 𝓝 ((0 : ℝ),(0 : ℝ)), (F ∘ T) p ∈ D ↔ (H₁ ∘ T) p ≤ 0 := by
    have h := hT.continuous.continuousAt (x := ((0 : ℝ),(0 : ℝ))).tendsto
    rw [hT₀] at h
    exact h.eventually hHalf₁
  have hReflD : fderiv ℝ (H₁ ∘ T) (0,0) (1,0) ≠ 0 := by
    have hDiff := hH₁.differentiable (by simp) (T (0,0))
    have hD := first_partial_derivative (H₁ ∘ T) (hH₁.comp hT) 0 0
    have hR : HasDerivAt (fun s : ℝ => 1 - s) (-1) 0 := by
      simpa [Pi.sub_def, id] using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (0 : ℝ))
    have hA : HasDerivAt (fun s : ℝ => T (s,0)) ((-1 : ℝ),(0 : ℝ)) 0 :=
      hR.prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    have hh : HasFDerivAt H₁ (fderiv ℝ H₁ (T (0,0))) ((fun s : ℝ => T (s,0)) 0) :=
      hDiff.hasFDerivAt
    have hD' := HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => T (s,0)) (0 : ℝ) hh hA
    change HasDerivAt (fun u : ℝ => (H₁ ∘ T) (u,0)) _ _ at hD'
    rw [← hD.deriv,hD'.deriv,hT₀,show ((-1 : ℝ),(0 : ℝ)) = -((1 : ℝ),(0 : ℝ)) by norm_num,map_neg]
    exact neg_ne_zero.mpr hTrans₁
  have h11' := eventual_start_strip_membership D (F ∘ T) (H₁ ∘ T) (hH₁.comp hT)
    (fun s => by simp [T,hZero₁]) hReflD hReflHalf
    (fun t ht => hCore (1 - t) ⟨by linarith [ht.2],by linarith [ht.1]⟩)
  have h11 : ∀ᶠ p in 𝓝 ((1 : ℝ),(0 : ℝ)), F p ∈ D ↔ p.1 ≤ 1 := by
    have h := hT.continuous.continuousAt (x := ((1 : ℝ),(0 : ℝ))).tendsto
    rw [hT₁] at h
    filter_upwards [h.eventually h11'] with p hp
    have hTT : T (T p) = p := by ext <;> simp [T]
    change F (T (T p)) ∈ D ↔ 0 ≤ 1 - p.1 at hp
    rwa [hTT,sub_nonneg] at hp
  let S := {p : ℝ × ℝ | F p ∈ D ↔ p.1 ∈ Icc (0 : ℝ) 1}
  refine ⟨interior S,isOpen_interior,?_,?_⟩
  swap
  · intro p hp
    have h : p ∈ S := interior_subset hp
    exact h
  rintro ⟨t,s⟩ ⟨ht,hs⟩
  have hsz : s = 0 := hs
  subst s
  change t ∈ Icc (0 : ℝ) 1 at ht
  apply mem_interior_iff_mem_nhds.mpr
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · subst t
    have h1 : ∀ᶠ p : ℝ × ℝ in 𝓝 ((0 : ℝ),(0 : ℝ)), p.1 < 1 :=
      continuous_fst.continuousAt (Iio_mem_nhds zero_lt_one)
    filter_upwards [h00,h1] with p hp hp1
    exact hp.trans ⟨fun h => ⟨h,hp1.le⟩,fun h => h.1⟩
  · rcases eq_or_lt_of_le ht.2 with h1 | h1
    · subst t
      have h0' : ∀ᶠ p : ℝ × ℝ in 𝓝 ((1 : ℝ),(0 : ℝ)), 0 < p.1 :=
        continuous_fst.continuousAt (Ioi_mem_nhds zero_lt_one)
      filter_upwards [h11,h0'] with p hp hp0
      exact hp.trans ⟨fun h => ⟨hp0.le,h⟩,fun h => h.2⟩
    · have hi : ∀ᶠ p in 𝓝 ((t : ℝ),(0 : ℝ)), F p ∈ interior D :=
        hF.continuous.continuousAt (isOpen_interior.mem_nhds (hInterior t ⟨h0,h1⟩))
      have htI : ∀ᶠ p : ℝ × ℝ in 𝓝 ((t : ℝ),(0 : ℝ)), p.1 ∈ Ioo (0 : ℝ) 1 :=
        continuous_fst.continuousAt (isOpen_Ioo.mem_nhds ⟨h0,h1⟩)
      filter_upwards [hi,htI] with p hp hpi
      exact ⟨fun _ => ⟨hpi.1.le,hpi.2.le⟩,fun _ => interior_subset hp⟩

end WP.Spectral.RelativeGeodesic
