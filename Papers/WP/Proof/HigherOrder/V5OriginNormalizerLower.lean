import Papers.WP.Proof.Volumes.OriginNormalizerLower

/-! The actual extraction normalizer on a whole linear small-density regime.
The exponential loss is explicit, so it can be absorbed in the fixed-circle
G1 comparison. Zero frequency is handled by its original exact value. -/
noncomputable section
open Set Filter
open scoped Topology
namespace WP.Analysis.V5
lemma extractionQ_normalized_linear_lower_of_source (p : ℕ) (S Bc : ℂ → ℂ) (ρs : ℝ)
    (hρs : 0 < ρs) (hρsx : ρs < xCritical) (hS : AnalyticAt ℂ S 0)
    (hS0 : S 0 = 0) (hSd : deriv S 0 = 2)
    (hSr : ∀ x ∈ Icc (0 : ℝ) ρs, S (x : ℂ) = (extractionS x : ℂ))
    (hBr : ∀ x ∈ Icc (0 : ℝ) ρs, Bc (x : ℂ) = (extractionB p x : ℂ))
    (hBn : ∀ x ∈ Icc (0 : ℝ) ρs, ‖Bc (x : ℂ)-1‖ ≤ 1/2) :
    ∃ κcap C : ℝ, 0 < κcap ∧ 0 < C ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κcap →
      ∀ g : ℕ, 1 ≤ (complexity g p : ℝ) → ∀ k : ℕ,
      (k : ℝ) ≤ κ*(complexity g p : ℝ) →
      (Real.exp (-C*κ^2*(complexity g p : ℝ))/4)*(2*(complexity g p : ℝ))^k /
        (k.factorial : ℝ) ≤ Real.pi*extractionQ g p k/markedModel g p 0 := by
  obtain ⟨r,C,hr,hrs,hC,hdata⟩:=origin_normalizer_data_of_source p S Bc ρs hρs hρsx hS hS0 hSd hSr hBr hBn
  have hrx:r<xCritical:=hrs.trans hρsx
  let κcap : ℝ := r/2
  have hκcap : 0 < κcap := half_pos hr
  refine ⟨κcap,C,hκcap,hC,?_⟩
  intro κ hκ hκcap' g hg k hk
  let h:ℝ:=complexity g p
  have hh:0<h:=zero_lt_one.trans_le hg
  have hst:Stable g p:=by
    have hn:0<complexity g p:=by exact_mod_cast (show (0:ℝ)<(complexity g p:ℝ) from hh)
    unfold Stable complexity at *
    omega
  have hM0:markedModel g p 0≠0:=(markedModel_pos_parameter g p hst 0 ⟨le_rfl,y₀_pos⟩).ne'
  by_cases hk0:k=0
  · subst k
    simp only[pow_zero,mul_one,Nat.factorial_zero,Nat.cast_one,div_one]
    have he:Real.pi*extractionQ g p 0/markedModel g p 0=1:=by
      rw[extractionQ_zero_exact]
      field_simp [hM0,Real.pi_ne_zero]
    rw[he]
    have he : Real.exp (-C*κ^2*h) ≤ 1 := Real.exp_le_one_iff.mpr (by
      have hm : 0 ≤ C*κ^2*h := by positivity
      nlinarith)
    linarith
  have hkpos:0<k:=Nat.pos_of_ne_zero hk0
  let ν:ℝ:=(k:ℝ)/h
  let x:ℝ:=XR (densityY (2*ν))
  have hν:0<ν:=div_pos (by exact_mod_cast hkpos) hh
  have hroot:=physicalDensitySaddle_spec ν hν
  have hνκ : ν ≤ κ := (div_le_iff₀ hh).mpr hk
  have hκr : κ < r := hκcap'.trans_lt (half_lt_self hr)
  have hx : x ∈ Ioo (0:ℝ) r := by
    refine ⟨hroot.1.1,?_⟩
    by_contra hnot
    have hxr : r ≤ x := not_lt.mp hnot
    have hm := Psi_strictMonoOn.monotoneOn ⟨hr,hrx⟩ hroot.1 hxr
    have hPr : r ≤ Psi r := (hdata r ⟨hr.le,le_rfl⟩).2.1
    rw [hroot.2] at hm
    exact (not_lt_of_ge (hPr.trans hm)) (hνκ.trans_lt hκr)
  have hd:=hdata x ⟨hx.1.le,hx.2.le⟩
  have hxk:h*x≤(k:ℝ):=by
    calc
      _≤h*Psi x:=mul_le_mul_of_nonneg_left hd.2.1 hh.le
      _=(k:ℝ):=by rw[hroot.2];dsimp[ν];field_simp
  have hv:0<euler Psi x:=mul_pos hx.1 (Psi_deriv_pos_interior x ⟨hx.1.le,hx.2.trans hrx⟩)
  have hn:=poisson_saddle_normalizer_lower h x (extractionS x) (extractionB p x) (euler Psi x) C (κ*Real.sqrt h) k
    hh hx.1 hv hkpos hC.le (by positivity) hd.1 hd.2.2.2 hxk (by
      calc (k:ℝ) ≤ κ*h := hk
           _ = (κ*Real.sqrt h)*Real.sqrt h := by rw [mul_assoc,←pow_two,Real.sq_sqrt hh.le]) hd.2.2.1
  have hf:=extractionQ_factorization_positive g p k hk0 hh
  have he:Real.pi*extractionQ g p k/markedModel g p 0=
      (Real.exp (h*extractionS x)*x⁻¹^k*poissonCenter k)*
        (extractionB p x*Real.sqrt (ν/euler Psi x)):=by
    rw[hf]
    dsimp only[h,ν,x]
    field_simp [hM0,Real.pi_ne_zero]
  rw[he]
  have he : -C*(κ*Real.sqrt h)^2 = -C*κ^2*h := by
    rw [mul_pow,Real.sq_sqrt hh.le]
    ring
  simpa only [he] using hn
end WP.Analysis.V5
