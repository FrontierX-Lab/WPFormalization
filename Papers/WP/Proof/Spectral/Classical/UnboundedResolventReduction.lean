import Papers.WP.Proof.Spectral.V5UnboundedSpectrum

/-! Reduction of the original unbounded resolvent to the spectrum of its
bounded inverse. All equations retain the original partial operator domain. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace WP.V5.Task2.CriticalMoving.PartialSpectral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (A : H →ₗ.[ℂ] H)

private def shiftedMap (z : ℂ) : A.domain →ₗ[ℂ] H :=
  A.toFun - z • A.domain.subtype

private theorem shiftedMap_apply (z : ℂ) (v : A.domain) :
    shiftedMap A z v = A v - z • (v : H) := rfl

private theorem shiftedMap_add (z δ : ℂ) (v : A.domain) :
    shiftedMap A (z+δ) v = shiftedMap A z v - δ • (v : H) := by
  simp only [shiftedMap_apply,add_smul]
  abel

/-- A two-sided bounded real resolvent of a symmetric partial operator
is itself self-adjoint as a bounded Hilbert-space operator. -/
theorem bounded_real_resolvent_selfAdjoint [CompleteSpace H]
    (hA : A.IsFormalAdjoint A) (β : ℝ) (R : H →L[ℂ] H)
    (hRight : ∀ y : H, ∃ hy : R y ∈ A.domain,
      A ⟨R y,hy⟩ - (β : ℂ) • R y = y) : IsSelfAdjoint R := by
  let f (y : H) : A.domain := ⟨R y,(hRight y).choose⟩
  have hf (y : H) : shiftedMap A (β : ℂ) (f y) = y := (hRight y).choose_spec
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro x y
  change inner ℂ (R x) y = inner ℂ x (R y)
  calc
    _ = inner ℂ (R x) (shiftedMap A (β : ℂ) (f y)) := by rw [hf y]
    _ = inner ℂ (shiftedMap A (β : ℂ) (f x)) (R y) := by
      have h := hA (f x) (f y)
      change inner ℂ (A (f x)) (R y) = inner ℂ (R x) (A (f y)) at h
      simp only [shiftedMap_apply,show (∀ u, (f u : H) = R u) from fun _ => rfl,
        inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,Complex.conj_ofReal,h]
    _ = _ := by rw [hf x]

/-- The second resolvent identity in both orders on the genuine Hilbert
space, obtained from the two domain-sensitive inverse identities. -/
private theorem resolvent_shift_commuting {β δ : ℂ} (R S : H →L[ℂ] H)
    (hRright : ∀ y : H, ∃ hy : R y ∈ A.domain, shiftedMap A β ⟨R y,hy⟩ = y)
    (hRleft : ∀ v : A.domain, R (shiftedMap A β v) = (v : H))
    (hSright : ∀ y : H, ∃ hy : S y ∈ A.domain, shiftedMap A (β+δ) ⟨S y,hy⟩ = y)
    (hSleft : ∀ v : A.domain, S (shiftedMap A (β+δ) v) = (v : H)) (y : H) :
    S y = R y + δ • R (S y) ∧ S y = R y + δ • S (R y) := by
  constructor
  · obtain ⟨hy,hS⟩ := hSright y
    have hR : R (shiftedMap A β ⟨S y,hy⟩) = S y := hRleft ⟨S y,hy⟩
    have hEq : shiftedMap A β ⟨S y,hy⟩ = y+δ • S y := by
      rw [shiftedMap_add] at hS
      exact sub_eq_iff_eq_add.mp hS
    rw [hEq,map_add,map_smul] at hR
    exact hR.symm
  · obtain ⟨hy,hR⟩ := hRright y
    have hS : S (shiftedMap A (β+δ) ⟨R y,hy⟩) = R y := hSleft ⟨R y,hy⟩
    rw [shiftedMap_add,hR,map_sub,map_smul] at hS
    exact sub_eq_iff_eq_add.mp hS

/-- A shifted resolvent produces the literal bounded resolvent of the
bounded inverse at a reciprocal point. -/
theorem bounded_resolvent_inverse_notMem_spectrum
    (β z : ℂ) (hz : z ≠ 0) (R : H →L[ℂ] H)
    (hRright : ∀ y : H, ∃ hy : R y ∈ A.domain,
      A ⟨R y,hy⟩ - β • R y = y)
    (hRleft : ∀ v : A.domain, R (A v - β • (v : H)) = (v : H))
    (hS : IsResolventAt A (β+z⁻¹)) :
    z ∉ spectrum ℂ R := by
  let δ := z⁻¹
  have hzd : z*δ = 1 := mul_inv_cancel₀ hz
  have hdz : δ*z = 1 := inv_mul_cancel₀ hz
  have hddz : (δ*δ)*z = δ := by rw [mul_assoc,hdz,mul_one]
  obtain ⟨S,hSright,hSleft⟩ := hS
  let B : H →L[ℂ] H := δ • 1 + (δ*δ) • S
  apply spectrum.notMem_iff.mpr
  change z ∈ resolventSet ℂ R
  apply spectrum.mem_resolventSet_of_left_right_inverse (b := B) (c := B)
  · ext y
    have h := congrArg (δ • ·) (resolvent_shift_commuting A R S hRright hRleft hSright hSleft y).1
    simp only [smul_add,smul_smul] at h
    change z • (δ • y + (δ*δ) • S y) - R (δ • y + (δ*δ) • S y) = y
    simp only [smul_add,smul_smul,map_add,map_smul,hzd,←mul_assoc z δ δ,one_mul,one_smul]
    rw [←h,add_sub_cancel_right]
  · ext y
    have h := congrArg (δ • ·) (resolvent_shift_commuting A R S hRright hRleft hSright hSleft y).2
    simp only [smul_add,smul_smul] at h
    change δ • (z • y - R y) + (δ*δ) • S (z • y - R y) = y
    simp only [map_sub,map_smul,smul_sub,smul_smul,hdz,hddz,one_smul]
    calc
      _ = y + δ • S y - (δ • R y + (δ*δ) • S (R y)) := by abel
      _ = y := by rw [←h,add_sub_cancel_right]

/-- Conversely a nonzero point of the bounded resolvent set reconstructs
an inverse on the original partial operator domain at the reciprocal shift. -/
theorem bounded_resolvent_inverse_shift_of_notMem_spectrum
    (β z : ℂ) (hz : z ≠ 0) (R : H →L[ℂ] H)
    (hRright : ∀ y : H, ∃ hy : R y ∈ A.domain,
      A ⟨R y,hy⟩ - β • R y = y)
    (hRleft : ∀ v : A.domain, R (A v - β • (v : H)) = (v : H))
    (hzSpec : z ∉ spectrum ℂ R) : IsResolventAt A (β+z⁻¹) := by
  let δ := z⁻¹
  have hzd : z*δ=1 := mul_inv_cancel₀ hz
  have hdz : δ*z=1 := inv_mul_cancel₀ hz
  let E := H →L[ℂ] H
  obtain ⟨F,hF⟩ := spectrum.notMem_iff.mp hzSpec
  let C : E := (F⁻¹ : Eˣ)
  have hFC : (F : E)*C=1 := F.val_inv
  have hCF : C*(F : E)=1 := F.inv_val
  have hRight (y : H) : z • C y - R (C y) = y := by
    rw [hF] at hFC
    exact congrArg (fun f : E => f y) hFC
  have hLeft (y : H) : C (z • y - R y) = y := by
    rw [hF] at hCF
    exact congrArg (fun f : E => f y) hCF
  let S := R.comp (z • C)
  refine ⟨S,?_,?_⟩
  · intro y
    obtain ⟨hDom,hEval⟩ := hRright (z • C y)
    refine ⟨hDom,?_⟩
    change shiftedMap A (β+δ) ⟨R (z • C y),hDom⟩ = y
    rw [shiftedMap_add,show shiftedMap A β ⟨R (z • C y),hDom⟩ = z • C y from hEval]
    change z • C y - δ • R (z • C y) = y
    rw [map_smul,smul_smul,hdz,one_smul]
    exact hRight y
  · intro v
    let x := shiftedMap A β v
    have hx : R x = (v : H) := hRleft v
    have he : shiftedMap A (β+δ) v = δ • (z • x - R x) := by
      rw [shiftedMap_add,smul_sub,smul_smul,hdz,one_smul,hx]
    change R (z • C (shiftedMap A (β+δ) v)) = (v : H)
    have hc : C (δ • (z • x - R x)) = δ • x := by rw [map_smul,hLeft]
    rw [he,hc,smul_smul,hzd,one_smul,hx]

end WP.V5.Task2.CriticalMoving.PartialSpectral
