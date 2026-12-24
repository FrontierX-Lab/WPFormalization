import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicRoundedLevelCharts
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Gluing signed local equations along a smooth regular frontier. -/

noncomputable section
set_option autoImplicit false

open Filter Set SignType
open scoped ContDiff Manifold Topology

namespace WP.Spectral.RelativeGeodesic

/-- Two local equations that agree in sign at a common zero cannot have
opposite strict derivatives along any line through that zero. -/
theorem signed_level_fderiv_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {x v : E} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hf0 : f x = 0) (hg0 : g x = 0)
    (hSign : ∀ᶠ y in 𝓝 x, sign (f y) = sign (g y))
    (hPos : 0 < fderiv ℝ f x v) : 0 ≤ fderiv ℝ g x v := by
  by_contra! hNeg
  let path (t : ℝ) := x + t • v
  have hPath0 : path 0 = x := by simp [path]
  have hdPath : HasDerivAt path v 0 := by
    simpa only [path, one_smul, id_eq] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hf' : HasFDerivAt f (fderiv ℝ f x) (path 0) := hPath0.symm ▸ hf.hasFDerivAt
  have hg' : HasFDerivAt g (fderiv ℝ g x) (path 0) := hPath0.symm ▸ hg.hasFDerivAt
  have hfPath : HasDerivAt (f ∘ path) (fderiv ℝ f x v) 0 :=
    hf'.comp_hasDerivAt 0 hdPath
  have hgPath : HasDerivAt (g ∘ path) (fderiv ℝ g x v) 0 :=
    hg'.comp_hasDerivAt 0 hdPath
  have hfp : ∀ᶠ t : ℝ in 𝓝 0, sign ((f ∘ path) t) = sign (t - 0) :=
    eventually_nhdsWithin_sign_eq_of_deriv_pos (by rwa [hfPath.deriv]) (by simpa [hPath0])
  have hgn : ∀ᶠ t : ℝ in 𝓝 0, sign ((g ∘ path) t) = sign (0 - t) :=
    eventually_nhdsWithin_sign_eq_of_deriv_neg (by rwa [hgPath.deriv]) (by simpa [hPath0])
  have hPath : Tendsto path (𝓝 0) (𝓝 x) := hPath0 ▸ hdPath.continuousAt
  have hagree : ∀ᶠ t in 𝓝 (0 : ℝ), sign ((f ∘ path) t) = sign ((g ∘ path) t) :=
    hPath.eventually hSign
  have hBad : ∀ᶠ t : ℝ in 𝓝[>] 0, (1 : SignType) = -1 := by
    filter_upwards [hfp.filter_mono nhdsWithin_le_nhds, hgn.filter_mono nhdsWithin_le_nhds,
      hagree.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t h₁ h₂ h₃ ht
    have ht' : 0 < t := ht
    rw [h₁, h₂, sub_zero, zero_sub, sign_pos ht', sign_neg (neg_neg_of_pos ht')] at h₃
    exact h₃
  obtain ⟨_, h⟩ := hBad.exists
  exact (by decide : (1 : SignType) ≠ -1) h

/-- A finite weighted sum of smoothly signed equations is regular at
their common zero whenever at least one positive-weight term is regular. -/
theorem weighted_agreeing_signed_levels_regular
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (w f : ι → E → ℝ) (x : E)
    (hwSmooth : ∀ i ∈ s, DifferentiableAt ℝ (w i) x)
    (hfSmooth : ∀ i ∈ s, DifferentiableAt ℝ (f i) x)
    (hw : ∀ i ∈ s, ∀ y, 0 ≤ w i y)
    (hZero : ∀ i ∈ s, 0 < w i x → f i x = 0)
    (hSigns : ∀ i ∈ s, 0 < w i x → ∀ j ∈ s, 0 < w j x →
      ∀ᶠ y in 𝓝 x, sign (f i y) = sign (f j y))
    (hRegular : ∃ i ∈ s, 0 < w i x ∧ fderiv ℝ (f i) x ≠ 0) :
    fderiv ℝ (fun y => ∑ i ∈ s, w i y * f i y) x ≠ 0 := by
  obtain ⟨i, hi, hwi, hdi⟩ := hRegular
  obtain ⟨a, ha⟩ : ∃ a, fderiv ℝ (f i) x a ≠ 0 := by
    by_contra! h
    apply hdi
    ext a
    exact h a
  obtain ⟨v, hv⟩ : ∃ v, 0 < fderiv ℝ (f i) x v := by
    rcases lt_or_gt_of_ne ha with h | h
    · exact ⟨-a, by rw [map_neg]; exact neg_pos.mpr h⟩
    · exact ⟨a, h⟩
  have hTerm (j : ι) (hj : j ∈ s) :
      fderiv ℝ (fun y => w j y * f j y) x v = w j x * fderiv ℝ (f j) x v := by
    rw [fderiv_fun_mul (hwSmooth j hj) (hfSmooth j hj)]
    rcases (hw j hj x).eq_or_lt with h | h
    · have hMin : IsLocalMin (w j) x :=
        Filter.Eventually.of_forall (fun y => by rw [← h]; exact hw j hj y)
      rw [hMin.fderiv_eq_zero]
      simp only [smul_zero, add_zero, smul_apply, smul_eq_mul]
    · simp only [hZero j hj h, zero_smul, add_zero, smul_apply, smul_eq_mul]
  have hSum : 0 < fderiv ℝ (fun y => ∑ j ∈ s, w j y * f j y) x v := by
    change 0 < fderiv ℝ (fun y => ∑ j ∈ s, (w j * f j) y) x v
    rw [fderiv_fun_sum (fun j hj => (hwSmooth j hj).mul (hfSmooth j hj))]
    simp only [sum_apply]
    change 0 < ∑ j ∈ s, fderiv ℝ (fun y => w j y * f j y) x v
    rw [Finset.sum_congr rfl hTerm]
    refine Finset.sum_pos' (fun j hj => ?_) ⟨i, hi, mul_pos hwi hv⟩
    rcases (hw j hj x).eq_or_lt with h | h
    · simp [← h]
    · exact mul_nonneg h.le (signed_level_fderiv_nonneg (hfSmooth i hi) (hfSmooth j hj)
        (hZero i hi hwi) (hZero j hj h) (hSigns i hi hwi j hj h) hv)
  intro he
  rw [he, zero_apply] at hSum
  exact (lt_irrefl 0) hSum

/-- A subordinate smooth partition glues local equations without losing
the sign on the designated set. Pulling back by a smooth coordinate map
preserves regularity wherever the map takes a neighborhood into the
designated set and the covering equations are regular. -/
theorem exists_smooth_glued_signed_level
    {ι M H F E : Type*} [TopologicalSpace H] [TopologicalSpace M] [T2Space M]
    [SigmaCompactSpace M] [ChartedSpace H M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (I : ModelWithCorners ℝ F H) [IsManifold I (⊤ : ℕ∞) M]
    (O : ι → Set M) (hO : ∀ i, IsOpen (O i)) (hCover : (univ : Set M) ⊆ ⋃ i, O i)
    (g : ι → M → ℝ) (hg : ∀ i, ContMDiffOn I 𝓘(ℝ) (⊤ : ℕ∞) (g i) (O i))
    (D : Set M) (d : M → ℝ)
    (hSign : ∀ i y, y ∈ O i → y ∈ D → sign (g i y) = sign (d y))
    (p : E → M) (V : Set E) (hV : IsOpen V) (hpV : MapsTo p V D)
    (hp : ContMDiffOn 𝓘(ℝ, E) I (⊤ : ℕ∞) p V)
    (hReg : ∀ i x, x ∈ V → p x ∈ O i → d (p x) = 0 → fderiv ℝ (g i ∘ p) x ≠ 0) :
    ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) f ∧
      (∀ y ∈ D, sign (f y) = sign (d y)) ∧
      ∀ x ∈ V, d (p x) = 0 → fderiv ℝ (f ∘ p) x ≠ 0 := by
  classical
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ O hO hCover
  let f (y : M) := ∑ᶠ i, ρ i y • g i y
  refine ⟨f, hρ.contMDiff_finsum_smul hO hg, ?_, ?_⟩
  · intro y hy
    have hActive (i : ι) (hi : i ∈ ρ.finsupport y) : sign (g i y) = sign (d y) :=
      hSign i y (hρ i ((subset_tsupport (ρ i)) ((ρ.mem_finsupport y).mp hi))) hy
    have hNonzero (i : ι) (hi : i ∈ ρ.finsupport y) : 0 < ρ i y :=
      lt_of_le_of_ne (ρ.nonneg i y) (Ne.symm ((ρ.mem_finsupport y).mp hi))
    obtain ⟨j, hj⟩ := ρ.exists_pos_of_mem (mem_univ y)
    have hj' : j ∈ ρ.finsupport y := (ρ.mem_finsupport y).mpr hj.ne'
    change sign (∑ᶠ i, ρ i y • g i y) = _
    rw [← ρ.sum_finsupport_smul_eq_finsum y g]
    simp only [smul_eq_mul]
    rcases lt_trichotomy (d y) 0 with h | h | h
    · have hNeg (i : ι) (hi : i ∈ ρ.finsupport y) : g i y < 0 :=
        sign_eq_neg_one_iff.mp ((hActive i hi).trans (sign_neg h))
      rw [sign_neg h, sign_neg (Finset.sum_neg'
        (fun i hi => (mul_neg_of_pos_of_neg (hNonzero i hi) (hNeg i hi)).le)
        ⟨j, hj', mul_neg_of_pos_of_neg hj (hNeg j hj')⟩)]
    · have hZero (i : ι) (hi : i ∈ ρ.finsupport y) : g i y = 0 :=
        sign_eq_zero_iff.mp ((hActive i hi).trans (by rw [h, sign_zero]))
      rw [h, Finset.sum_eq_zero (fun i hi => by rw [hZero i hi, mul_zero])]
    · have hPos (i : ι) (hi : i ∈ ρ.finsupport y) : 0 < g i y :=
        sign_eq_one_iff.mp ((hActive i hi).trans (sign_pos h))
      rw [sign_pos h, sign_pos (Finset.sum_pos'
        (fun i hi => (mul_pos (hNonzero i hi) (hPos i hi)).le)
        ⟨j, hj', mul_pos hj (hPos j hj')⟩)]
  · intro x hx hZero
    let J := ρ.fintsupport (p x)
    have hpAt := hp.contMDiffAt (hV.mem_nhds hx)
    have hw (i : ι) : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => ρ i (p y)) x :=
      ((ρ i).contMDiff.contMDiffAt.comp x hpAt).contDiffAt
    have hIn (i : ι) (hi : i ∈ J) : p x ∈ O i :=
      hρ i ((ρ.mem_fintsupport_iff (p x) i).mp hi)
    have hgi (i : ι) (hi : i ∈ J) : ContDiffAt ℝ (⊤ : ℕ∞) (g i ∘ p) x :=
      (((hg i).contMDiffAt ((hO i).mem_nhds (hIn i hi))).comp x hpAt).contDiffAt
    have hMem (i : ι) (hi : i ∈ J) : ∀ᶠ y in 𝓝 x, p y ∈ O i :=
      hpAt.continuousAt.eventually ((hO i).mem_nhds (hIn i hi))
    have hD : ∀ᶠ y in 𝓝 x, p y ∈ D := (show ∀ᶠ y in 𝓝 x, y ∈ V from hV.mem_nhds hx).mono hpV
    have hAgrees (i : ι) (hi : i ∈ J) (j : ι) (hj : j ∈ J) :
        ∀ᶠ y in 𝓝 x, sign ((g i ∘ p) y) = sign ((g j ∘ p) y) := by
      filter_upwards [hMem i hi, hMem j hj, hD] with y hyi hyj hyD
      exact (hSign i (p y) hyi hyD).trans (hSign j (p y) hyj hyD).symm
    have hLocalZero (i : ι) (hi : i ∈ J) : (g i ∘ p) x = 0 := by
      apply sign_eq_zero_iff.mp
      rw [Function.comp_apply, hSign i _ (hIn i hi) (hpV hx), hZero, sign_zero]
    obtain ⟨i, hi⟩ := ρ.exists_pos_of_mem (mem_univ (p x))
    have hiJ : i ∈ J :=
      ρ.finsupport_subset_fintsupport (p x) ((ρ.mem_finsupport (p x)).mpr hi.ne')
    have hLocalRegular := weighted_agreeing_signed_levels_regular J
      (fun i y => ρ i (p y)) (fun i => g i ∘ p) x
      (fun i _ => (hw i).differentiableAt (by simp))
      (fun i hi => (hgi i hi).differentiableAt (by simp))
      (fun i _ y => ρ.nonneg i (p y)) (fun i hi _ => hLocalZero i hi)
      (fun i hi _ j hj _ => hAgrees i hi j hj) ⟨i, hiJ, hi, hReg i x hx (hIn i hiJ) hZero⟩
    have hLoc : (f ∘ p) =ᶠ[𝓝 x] fun y => ∑ i ∈ J, ρ i (p y) * (g i ∘ p) y := by
      have ht := hpAt.continuousAt.eventually (ρ.eventually_finsupport_subset (p x))
      filter_upwards [ht] with y hy
      change (∑ᶠ i, ρ i (p y) • g i (p y)) = _
      rw [← ρ.sum_finsupport_smul_eq_finsum (p y) g]
      simp only [smul_eq_mul, Function.comp_apply]
      apply Finset.sum_subset hy
      intro j _ hj
      have hWeightZero : ρ j (p y) = 0 := by
        by_contra h
        exact hj ((ρ.mem_finsupport (p y)).mpr h)
      rw [hWeightZero, zero_mul]
    rw [hLoc.fderiv_eq]
    exact hLocalRegular

end WP.Spectral.RelativeGeodesic
