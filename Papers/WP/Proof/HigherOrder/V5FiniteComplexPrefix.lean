import Papers.WP.Proof.HigherOrder.V5ComplexPathShiftSum

noncomputable section
namespace WP.HigherOrder.V5
open PowerSeries

/-- Equality of ordinary formal coefficients below a finite order. -/
def ComplexPrefix (N : ℕ) (f g : PowerSeries ℂ) : Prop :=
  ∀ n < N, PowerSeries.coeff n f = PowerSeries.coeff n g

lemma ComplexPrefix.refl (N : ℕ) (f : PowerSeries ℂ) : ComplexPrefix N f f := fun _ _ => rfl

lemma ComplexPrefix.mul {N : ℕ} {f g u v : PowerSeries ℂ}
    (hf : ComplexPrefix N f g) (hu : ComplexPrefix N u v) : ComplexPrefix N (f*u) (g*v) := by
  intro n hn
  rw [PowerSeries.coeff_mul,PowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [hf _ (by omega),hu _ (by omega)]

lemma ComplexPrefix.shift {N : ℕ} {f g : PowerSeries ℂ} (hf : ComplexPrefix N f g) (c : ℂ) :
    ComplexPrefix N (ComplexCanonical.complexityShift c f) (ComplexCanonical.complexityShift c g) := by
  intro n hn
  simp only [ComplexCanonical.complexityShift,ComplexCanonical.shiftVariable,complex_shift_coeff_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hf i (by have := Finset.mem_range.mp hi;omega)]

/-- A genuinely finite jet polynomial; coefficients are the original ones. -/
def complexFiniteJet (N : ℕ) (f : PowerSeries ℂ) : PowerSeries ℂ :=
  ∑ i ∈ Finset.range N, PowerSeries.C (PowerSeries.coeff i f)*PowerSeries.X^i

lemma complexFiniteJet_prefix (N : ℕ) (f : PowerSeries ℂ) : ComplexPrefix N f (complexFiniteJet N f) := by
  intro n hn
  simp only [complexFiniteJet,map_sum,PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow]
  rw [Finset.sum_eq_single n]
  · simp
  · intro i hi hin
    simp [Ne.symm hin]
  · simp [Finset.mem_range.mpr hn]

lemma complex_shift_finite_jet (N : ℕ) (f : PowerSeries ℂ) :
    ComplexCanonical.complexityShift 1 (complexFiniteJet N f) =
      ∑ i ∈ Finset.range N, PowerSeries.C (PowerSeries.coeff i f)*ComplexCanonical.shiftVariable 1^i := by
  have hsub := PowerSeries.HasSubst.of_constantCoeff_zero' (ComplexCanonical.shiftVariable_constant (1:ℂ))
  unfold ComplexCanonical.complexityShift complexFiniteJet
  rw [←PowerSeries.coe_substAlgHom hsub,map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_mul,map_pow]
  simp only [PowerSeries.coe_substAlgHom,PowerSeries.subst_C,PowerSeries.subst_X hsub]
  rfl

lemma finite_scalar_pair_grouping {A : Type*} [AddCommMonoid A] (N : ℕ) (F : ℕ → ℕ → A) :
    (∑ i1 ∈ Finset.range N, ∑ i2 ∈ Finset.range N, if i1+i2 < N then F i1 i2 else 0) =
      ∑ i ∈ Finset.range N, ∑ i1 ∈ Finset.range (i+1), F i1 (i-i1) := by
  classical
  let S := ((Finset.range N) ×ˢ (Finset.range N)).filter (fun x : ℕ × ℕ => x.1+x.2 < N)
  let T := (Finset.range N).sigma (fun i => Finset.range (i+1))
  have hleft : (∑ i1 ∈ Finset.range N, ∑ i2 ∈ Finset.range N, if i1+i2 < N then F i1 i2 else 0) =
      ∑ x ∈ S, F x.1 x.2 := by
    simp only [S,Finset.sum_filter,Finset.sum_product]
  have hright : (∑ i ∈ Finset.range N, ∑ i1 ∈ Finset.range (i+1), F i1 (i-i1)) =
      ∑ x ∈ T, F x.2 (x.1-x.2) := by rw [Finset.sum_sigma']
  rw [hleft,hright]
  apply Finset.sum_bij (fun x hx => (⟨x.1+x.2,x.1⟩ : Sigma fun _ : ℕ => ℕ))
  · intro x hx
    simp only [S,Finset.mem_filter,Finset.mem_product,Finset.mem_range] at hx
    simp only [T,Finset.mem_sigma,Finset.mem_range]
    omega
  · intro x hx y hy he
    have h1 := congrArg Sigma.fst he
    have h2 := (Sigma.mk.inj_iff.mp he).2
    simp only [heq_eq_eq] at h2
    apply Prod.ext <;> dsimp at h1 h2 ⊢ <;> omega
  · intro y hy
    simp only [T,Finset.mem_sigma,Finset.mem_range] at hy
    refine ⟨(y.2,y.1-y.2),?_,?_⟩
    · simp only [S,Finset.mem_filter,Finset.mem_product,Finset.mem_range]
      omega
    · apply Sigma.ext
      · dsimp
        omega
      · rfl
  · intro x hx
    dsimp
    congr 1
    omega

end WP.HigherOrder.V5
