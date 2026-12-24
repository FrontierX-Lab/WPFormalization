import Papers.WP.Proof.Spectral.Huang.CriticalKernel.CriticalNonseparatingKernel
import Papers.WP.Proof.Spectral.Huang.CriticalKernel.CriticalCanonicalSeparatingKernel
import Papers.WP.Proof.Spectral.Huang.CriticalKernel.RecordKernelBookkeeping

noncomputable section
set_option autoImplicit false
universe u v
namespace WP.V5.Spectral.RetainedProof
open WP WP.External WP.V5.Spectral.RawFollowup Filter Finset Real
open scoped Topology

def CriticalKernelAtGenus {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (M θ : ℝ) (C g : ℕ) : Prop :=
  (∀ n t : ℕ, (n+1 : ℝ) ≤ M*sqrt g → (t : ℝ) ≤ (g : ℝ)^θ →
    ((C*t : ℕ) : ℝ)^C*(n+1 : ℝ) ≤ g) ∧
  (∀ n R : ℕ, (n+1 : ℝ) ≤ M*sqrt g → ((R+1 : ℕ) : ℝ) ≤ (g : ℝ)^θ →
    ∀ x : ℝ, 0 ≤ x →
    |huangNonseparatingKernel G g n x-simpleLeadingKernel x-
      ∑ j ∈ Icc 1 R, nonseparatingVolumeCoefficient G n j x/(g : ℝ)^j| ≤
      (n+1 : ℝ)^(R+1)/(g : ℝ)^(R+1)*((C*(R+1) : ℕ) : ℝ)^(C*(R+1))*
        (1+x)^(2*R+2)*exp x) ∧
  (∀ n R : ℕ, (n+1 : ℝ) ≤ M*sqrt g → ((R+1 : ℕ) : ℝ) ≤ (g : ℝ)^θ →
    ∀ x : ℝ, 0 ≤ x →
    |orderedSeparatingTail G g n 0 x-
      ∑ j ∈ Icc 1 R, canonicalSeparatingKernelCoefficient G n j x/(g : ℝ)^j| ≤
      (n+1 : ℝ)^(R+2)/(g : ℝ)^(R+1)*((C*(R+1) : ℕ) : ℝ)^(C*(R+1))*
        (1+x)^(2*R+2)*exp x) ∧
  ∀ {k : ℕ} (p : CarrierPattern k) (n h a R : ℕ), 3 ≤ 2*h+a+k →
    (n+1 : ℝ) ≤ M*sqrt g → (intrinsicKernelOrder R h a k : ℝ) ≤ (g : ℝ)^θ →
    (2*R < ambientFactorialIndex g n ∧ ∀ r : RetainedRecord p h a R, r.val.shift h < g) ∧
    ∀ x : Fin k → ℝ, (∀ i, 0 ≤ x i) →
    |actualCarrierKernel G p g n h a x-
      ∑ j ∈ Icc 1 R, canonicalRetainedKernelCoefficient G p n h a j x/(g : ℝ)^j| ≤
      (n+1 : ℝ)^(R+2)/(g : ℝ)^(R+1)*
        ((C*intrinsicKernelOrder R h a k : ℕ) : ℝ)^(C*intrinsicKernelOrder R h a k)*
          (1+∑ i, x i)^(2*intrinsicKernelOrder R h a k)*exp (∑ i, x i)

def CommonRecordPrefactorBound {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P) (C : ℕ) : Prop :=
  ∀ {k : ℕ} (p : CarrierPattern k) (h a R n : ℕ) (r : RetainedRecord p h a R),
    3 ≤ 2*h+a+k → ∀ x : Fin k → ℝ, (∀ i, 0 ≤ x i) →
    |recordFullPrefactor G r n x| ≤ (n+1 : ℝ)^(r.val.outside a)*
      ((C*(r.val.deficit h a+1) : ℕ) : ℝ)^(C*(r.val.deficit h a+1))*
        (1+∑ i, x i)^k*exp ((∑ i, x i)-(∑ i ∈ r.val.star.val, x i)/2)

def ExactRetainedRecordCount : Prop :=
  ∀ {k : ℕ} (p : CarrierPattern k) (h a R d n : ℕ), 3 ≤ 2*h+a+k →
    (Fintype.card {r : RetainedRecord p h a R // r.val.deficit h a=d} ≤
      p.blocks.card*(d+3)^(2*(p.blocks.card-1))) ∧
    Fintype.card {r : RetainedRecord p h a R // r.val.deficit h a=d ∧ r.val.outside a ≤ n} ≤
      p.blocks.card*(d+3)^(2*(p.blocks.card-1))

def KernelCanonicalConsistency {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P) : Prop :=
  (∀ {k : ℕ} (p : CarrierPattern k) (n h a R j : ℕ), 3 ≤ 2*h+a+k → 1 ≤ j → j ≤ R →
    ∀ x : Fin k → ℝ, (∀ i, 0 ≤ x i) →
      retainedKernelCoefficient G p n h a R j x=canonicalRetainedKernelCoefficient G p n h a j x) ∧
  ∀ n R j : ℕ, 1 ≤ j → j ≤ R → ∀ x : ℝ, 0 ≤ x →
    separatingKernelCoefficient G n R j x=canonicalSeparatingKernelCoefficient G n j x

/-- All source conclusions are conclusions here, never fields of a supplied
interface: common critical thresholds, three kernel errors, exact recording
budgets/prefactor/count and true truncation-independent coefficients. -/
def CriticalKernelTarget {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (M θ : ℝ) (C : ℕ) : Prop :=
  (∀ᶠ g : ℕ in atTop, CriticalKernelAtGenus G M θ C g) ∧
  CommonRecordPrefactorBound G C ∧ RecordKernelBookkeeping ∧ ExactRetainedRecordCount ∧
  KernelCanonicalConsistency G ∧
  (∀ {k : ℕ} (p : CarrierPattern k) (h a R : ℕ), 3 ≤ 2*h+a+k →
    R < carrierComplexity h a k → IsEmpty (RetainedRecord p h a R)) ∧
  ∀ {k : ℕ} (p : CarrierPattern k) (h a R n : ℕ) (r : RetainedRecord p h a R)
    (x : Fin k → ℝ), n < r.val.outside a → recordFullPrefactor G r n x=0

theorem critical_kernel_complete {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (M : ℝ) (hM : 0 < M) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1/4 ∧ ∃ C : ℕ, 8 ≤ C ∧ θ*(C : ℝ) < 1/2 ∧
      CriticalKernelTarget G M θ C := by
  obtain ⟨θc, hθc, Cc, hCc, hc⟩ := critical_canonical_carrier_kernel_error G M hM
  obtain ⟨θn, hθn, Cn, hCn, hn⟩ := critical_nonseparating_kernel_error G M hM
  obtain ⟨θs, hθs, Cs, hCs, hs⟩ := critical_canonical_separating_kernel_error G M hM
  obtain ⟨Cp, hCp, hpref⟩ := source_record_prefactor_bound P G
  let C := max (max Cc Cn) (max Cs Cp)
  have hCcC : Cc ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hCnC : Cn ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hCsC : Cs ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCpC : Cp ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hC : 8 ≤ C := hCc.trans hCcC
  have hCR : 0 < (C : ℝ) := by exact_mod_cast (show 0 < C by omega)
  let θ₀ := min θc (min θn θs)
  let θ := min (1/8) (min θ₀ (1/(4*(C : ℝ))))
  have hθ₀ : 0 < θ₀ := lt_min hθc (lt_min hθn hθs)
  have hθ : 0 < θ := lt_min (by norm_num) (lt_min hθ₀ (by positivity))
  have hquarter : θ < 1/4 := (min_le_left _ _).trans_lt (by norm_num)
  have hθbase : θ ≤ θ₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hθc' : θ ≤ θc := hθbase.trans (min_le_left _ _)
  have hθn' : θ ≤ θn := hθbase.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hθs' : θ ≤ θs := hθbase.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hθC : θ*(C : ℝ) < 1/2 := by
    have hh : θ ≤ 1/(4*(C : ℝ)) := (min_le_right _ _).trans (min_le_right _ _)
    have hh' := mul_le_mul_of_nonneg_right hh hCR.le
    have he : 1/(4*(C : ℝ))*(C : ℝ)=1/4 := by field_simp
    rw [he] at hh'
    linarith
  refine ⟨θ, hθ, hquarter, C, hC, hθC, ?_⟩
  refine ⟨?_, ?_, source_record_kernel_bookkeeping, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hc, hn, hs, critical_record_genus_domain_nat M θ C hM hθC,
      eventually_ge_atTop (1 : ℕ)] with g hcg hng hsg hdomain hg
    have hgR : (1 : ℝ) ≤ g := by exact_mod_cast hg
    have hpowc := rpow_le_rpow_of_exponent_le hgR hθc'
    have hpown := rpow_le_rpow_of_exponent_le hgR hθn'
    have hpows := rpow_le_rpow_of_exponent_le hgR hθs'
    refine ⟨hdomain, ?_, ?_, ?_⟩
    · intro n R hnenv ht x hx
      have hh := hng n R hnenv (ht.trans hpown) x hx
      apply hh.trans
      have hcost := full_cost_power_mono Cn C (R+1) (by omega) (by omega) hCnC
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcost (by positivity)) (by positivity)) (exp_pos x).le
    · intro n R hnenv ht x hx
      have hh := hsg n R hnenv (ht.trans hpows) x hx
      apply hh.trans
      have hcost := full_cost_power_mono Cs C (R+1) (by omega) (by omega) hCsC
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcost (by positivity)) (by positivity)) (exp_pos x).le
    · intro k p n h a R hst hnenv ht
      have hd := hdomain n (intrinsicKernelOrder R h a k) hnenv ht
      have hrec := reconstruction_from_intrinsic_domain C g n h a k R hC hd
      refine ⟨⟨hrec.1, fun r => hrec.2 p r hst⟩, ?_⟩
      intro x hx
      have hh := hcg p n h a R hst hnenv (ht.trans hpowc) x hx
      apply hh.trans
      have hlen : 0 ≤ ∑ i, x i := sum_nonneg (fun i _hi => hx i)
      have ht1 := (intrinsic_order_budgets R h a k hst).1
      have hcost := full_cost_power_mono Cc C (intrinsicKernelOrder R h a k) (by omega) ht1 hCcC
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcost (by positivity)) (by positivity)) (exp_pos _).le
  · intro k p h a R n r hst x hx
    apply (hpref p h a R n r hst x hx).trans
    have hlen : 0 ≤ ∑ i, x i := sum_nonneg (fun i _hi => hx i)
    have hcost := full_cost_power_mono Cp C (r.val.deficit h a+1) (by omega) (by omega) hCpC
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcost (by positivity)) (by positivity)) (exp_pos _).le
  · intro k p h a R d n hst
    exact ⟨retained_records_exact_deficit_card p h a R d hst,
      available_retained_records_exact_deficit_card p h a R d n hst⟩
  · exact ⟨retained_kernel_coefficient_eq_canonical G, separating_kernel_coefficient_eq_canonical G⟩
  · exact retained_record_empty_above_order
  · intro k p h a R n r x hn
    exact recordFullPrefactor_unavailable G r n hn x

end WP.V5.Spectral.RetainedProof
