import Papers.WP.Proof.HigherOrder.V5PolynomialCertificateCompletion.MVWeighted
import Papers.WP.Proof.HigherOrder.V5PolynomialCertificateCompletion.MVSubstitution
import Papers.WP.Proof.HigherOrder.V5PolynomialCertificateCompletion.ScalarAnalytic
import Papers.WP.Proof.HigherOrder.V5PolynomialCertificateCompletion.PositiveComparison
import Mathlib.RingTheory.MvPowerSeries.Equiv

set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WP.V5.PolynomialRemainder
open WP.V5.PolynomialCertificate.Completion PowerSeries
open scoped BigOperators

def axis : PowerSeries ℝ →ₐ[ℝ] MV := PowerSeries.toMvPowerSeries none

theorem axis_coeff (f : PowerSeries ℝ) (n : ℕ) :
    MvPowerSeries.coeff (Finsupp.single none n) (axis f) = PowerSeries.coeff n f := by
  have hh := MvPowerSeries.coeff_embDomain_rename (Function.Embedding.punit (none : Option (Fin 4)))
    f (Finsupp.single () n)
  rw [Finsupp.embDomain_single] at hh
  simpa [axis,PowerSeries.toMvPowerSeries_apply,Function.Embedding.punit,PowerSeries.coeff] using hh

theorem axis_coeff_zero (f : PowerSeries ℝ) (α : MVIndex)
    (hα : α ∉ Set.range (Finsupp.single none : ℕ → MVIndex)) : MvPowerSeries.coeff α (axis f)=0 := by
  apply MvPowerSeries.coeff_rename_eq_zero (fun _ : Unit => (none : Option (Fin 4))) f
  rintro ⟨β,rfl⟩
  apply hα
  refine ⟨β (),?_⟩
  ext s
  simp [Finsupp.mapDomain,Finsupp.single_apply,Finsupp.sum_fintype]

theorem axis_constant (f : PowerSeries ℝ) : MvPowerSeries.constantCoeff (axis f)=constantCoeff f := by
  simpa only [Finsupp.single_zero,MvPowerSeries.coeff_zero_eq_constantCoeff,PowerSeries.coeff_zero_eq_constantCoeff]
    using axis_coeff f 0

theorem axis_positive (f : PowerSeries ℝ) (hf : psPositive f) : mvPositive (axis f) := by
  intro α
  by_cases hα : α ∈ Set.range (Finsupp.single none : ℕ → MVIndex)
  · obtain ⟨n,rfl⟩ := hα
    rw [axis_coeff]
    exact hf n
  · rw [axis_coeff_zero f α hα]

def scalarSummable (f : PowerSeries ℝ) (r : ℝ) : Prop := mvSummable (axis f) r
def scalarMass (f : PowerSeries ℝ) (r : ℝ) : ℝ := mvMass (axis f) r

theorem scalarSummable_iff (f : PowerSeries ℝ) (r : ℝ) :
    scalarSummable f r ↔ Summable (fun n : ℕ => PowerSeries.coeff n f*r^n) := by
  have hi : Function.Injective (Finsupp.single none : ℕ → MVIndex) := Finsupp.single_injective none
  have hz (α : MVIndex) (hα : α ∉ Set.range (Finsupp.single none : ℕ → MVIndex)) :
      mvWeight (axis f) r α=0 := by simp only [mvWeight,axis_coeff_zero f α hα,zero_mul]
  have he (n : ℕ) : mvWeight (axis f) r (Finsupp.single none n)=PowerSeries.coeff n f*r^n := by
    simp [mvWeight,axis_coeff,WP.multiDegree]
  simpa only [scalarSummable,mvSummable,Function.comp_def,he] using (hi.summable_iff hz).symm

theorem scalarMass_eq (f : PowerSeries ℝ) (r : ℝ) : scalarMass f r=∑' n : ℕ, PowerSeries.coeff n f*r^n := by
  have hi : Function.Injective (Finsupp.single none : ℕ → MVIndex) := Finsupp.single_injective none
  have hs : Function.support (mvWeight (axis f) r) ⊆ Set.range (Finsupp.single none : ℕ → MVIndex) := by
    intro α hα
    by_contra h
    exact hα (by simp only [mvWeight,axis_coeff_zero f α h,zero_mul])
  have hh := hi.tsum_eq hs
  simpa [scalarMass,mvMass,mvWeight,axis_coeff,WP.multiDegree] using hh.symm

theorem scalarSummable_C (c r : ℝ) : scalarSummable (C c) r := by
  simpa only [scalarSummable,axis,PowerSeries.toMvPowerSeries_C] using mvSummable_C c r
theorem scalarMass_C (c r : ℝ) : scalarMass (C c) r=c := by
  simpa only [scalarMass,axis,PowerSeries.toMvPowerSeries_C] using mvMass_C c r

theorem scalarSummable_X (r : ℝ) : scalarSummable (PowerSeries.X : PowerSeries ℝ) r := by
  simpa only [scalarSummable,axis,PowerSeries.toMvPowerSeries_X] using mvSummable_X none r
theorem scalarMass_X (r : ℝ) : scalarMass (PowerSeries.X : PowerSeries ℝ) r=r := by
  simpa only [scalarMass,axis,PowerSeries.toMvPowerSeries_X] using mvMass_X none r

theorem scalarSummable_one (r : ℝ) : scalarSummable (1 : PowerSeries ℝ) r := scalarSummable_C 1 r
theorem scalarSummable_add {f g : PowerSeries ℝ} {r : ℝ} (hf : scalarSummable f r) (hg : scalarSummable g r) :
    scalarSummable (f+g) r := by simpa only [scalarSummable,map_add] using mvSummable_add hf hg
theorem scalarSummable_sub {f g : PowerSeries ℝ} {r : ℝ} (hf : scalarSummable f r) (hg : scalarSummable g r) :
    scalarSummable (f-g) r := by
  exact ((scalarSummable_iff f r).1 hf |>.sub ((scalarSummable_iff g r).1 hg)).congr
    (fun n => by simp [map_sub,sub_mul]) |> (scalarSummable_iff (f-g) r).2
theorem scalarMass_add {f g : PowerSeries ℝ} {r : ℝ} (hf : scalarSummable f r) (hg : scalarSummable g r) :
    scalarMass (f+g) r=scalarMass f r+scalarMass g r := by
  simpa only [scalarMass,map_add] using mvMass_add hf hg
theorem scalarSummable_mul {f g : PowerSeries ℝ} {r : ℝ} (hf : scalarSummable f r) (hg : scalarSummable g r)
    (hfp : psPositive f) (hgp : psPositive g) (hr : 0≤r) : scalarSummable (f*g) r := by
  simpa only [scalarSummable,map_mul] using mvSummable_mul hf hg (axis_positive f hfp) (axis_positive g hgp) hr
theorem scalarMass_mul {f g : PowerSeries ℝ} {r : ℝ} (hf : scalarSummable f r) (hg : scalarSummable g r)
    (hfp : psPositive f) (hgp : psPositive g) (hr : 0≤r) : scalarMass (f*g) r=scalarMass f r*scalarMass g r := by
  simpa only [scalarMass,map_mul] using mvMass_mul hf hg (axis_positive f hfp) (axis_positive g hgp) hr
theorem scalarSummable_pow {f : PowerSeries ℝ} {r : ℝ} (hf : scalarSummable f r) (hfp : psPositive f)
    (hr : 0≤r) (n : ℕ) : scalarSummable (f^n) r := by
  simpa only [scalarSummable,map_pow] using mvSummable_pow hf (axis_positive f hfp) hr n
theorem scalarMass_pow {f : PowerSeries ℝ} {r : ℝ} (hf : scalarSummable f r) (hfp : psPositive f)
    (hr : 0≤r) (n : ℕ) : scalarMass (f^n) r=(scalarMass f r)^n := by
  simpa only [scalarMass,map_pow] using mvMass_pow hf (axis_positive f hfp) hr n

theorem axis_inverse (f : PowerSeries ℝ) (hf : constantCoeff f=1) : axis (f⁻¹)=(axis f)⁻¹ := by
  apply (MvPowerSeries.eq_inv_iff_mul_eq_one (by rw [axis_constant,hf]; norm_num)).2
  rw [←map_mul,PowerSeries.inv_mul_cancel f (by rw [hf]; norm_num),map_one]

theorem scalarSummable_inverse {f : PowerSeries ℝ} {r : ℝ} (hf : scalarSummable f r)
    (hfp : psPositive f) (hr : 0≤r) (hf0 : constantCoeff f=0) (hsmall : scalarMass f r<1) :
    scalarSummable ((1-f)⁻¹) r := by
  unfold scalarSummable
  rw [axis_inverse (1-f) (by simp [hf0]),map_sub,map_one]
  exact mvSummable_geometric_inverse hf (axis_positive f hfp) hr (by rw [axis_constant,hf0]) hsmall
theorem scalarMass_inverse {f : PowerSeries ℝ} {r : ℝ} (hf : scalarSummable f r)
    (hfp : psPositive f) (hr : 0≤r) (hf0 : constantCoeff f=0) (hsmall : scalarMass f r<1) :
    scalarMass ((1-f)⁻¹) r=(1-scalarMass f r)⁻¹ := by
  unfold scalarMass
  rw [axis_inverse (1-f) (by simp [hf0]),map_sub,map_one]
  exact mvMass_geometric_inverse hf (axis_positive f hfp) hr (by rw [axis_constant,hf0]) hsmall

end WP.V5.PolynomialRemainder
