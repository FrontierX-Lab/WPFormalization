import Papers.WP.Proof.Local.GenuineCutModuli.PhysicalTwistLattice

/-! The actual child restriction fibres are parametrized by integer
periods. Real twist covariance then determines the action in each fibre. -/

noncomputable section
set_option autoImplicit false

open Function

namespace WP.V5.GenuineChildCut

/-- An onto child restriction with exactly the physical periods in its
kernel has the product parametrization required for fixed-length unfolding. -/
theorem exists_physical_twist_orbit_splitting {r : ℕ} (x : PositiveLengths r)
    {K H Y : Type*} [Group K] [Group H] [Nonempty Y]
    [MulAction K ((Fin r → ℝ) × Y)] [MulAction H Y]
    (φ : K →* H) (hφ : Surjective φ)
    (hChild : ∀ (k : K) (t : Fin r → ℝ) (y : Y), (k • (t,y)).2 = φ k • y)
    (hTwist : ∀ (k : K) (t s : Fin r → ℝ) (y : Y), k • (s+t,y) =
      (s+(k • (t,y)).1,(k • (t,y)).2))
    (hPeriod : ∀ n : Fin r → ℤ, ∃ k : K, φ k = 1 ∧
      ∀ (t : Fin r → ℝ) (y : Y), k • (t,y) = (physicalTwistPeriodVector x n+t,y))
    (hKernel : ∀ k : K, φ k = 1 → ∃ n : Fin r → ℤ,
      ∀ b : K, φ b = 1 →
        (∀ (t : Fin r → ℝ) (y : Y), b • (t,y) = (physicalTwistPeriodVector x n+t,y)) → k = b) :
    ∃ (e : H × (Fin r → ℤ) ≃ K) (shift : H → Y → Fin r → ℝ),
      ∀ h n (t : Fin r → ℝ) (y : Y), e (h,n) • (t,y) =
        (shift h y + physicalTwistPeriodVector x n + t,h • y) := by
  classical
  choose lift hLift using hφ
  choose period hPeriodMem hPeriodAction using hPeriod
  let y₀ : Y := Classical.choice inferInstance
  have hDistinct : Injective period := by
    intro n m hnm
    have hn := hPeriodAction n (0 : Fin r → ℝ) y₀
    have hm := hPeriodAction m (0 : Fin r → ℝ) y₀
    rw [hnm] at hn
    have hEqual := congrArg Prod.fst (hn.symm.trans hm)
    simp only [add_zero] at hEqual
    funext i
    have hi := congrFun hEqual i
    change (n i : ℝ) * x.val i = (m i : ℝ) * x.val i at hi
    exact_mod_cast (mul_right_cancel₀ (ne_of_gt (x.property i)) hi)
  have hActualKernel (k : K) (hk : φ k = 1) : ∃ n, period n = k := by
    obtain ⟨n,hOne⟩ := hKernel k hk
    exact ⟨n,(hOne (period n) (hPeriodMem n) (hPeriodAction n)).symm⟩
  let f : H × (Fin r → ℤ) → K := fun q => period q.2 * lift q.1
  have hApply (q : H × (Fin r → ℤ)) : φ (f q) = q.1 := by
    change φ (period q.2 * lift q.1) = q.1
    rw [map_mul,hPeriodMem,hLift,one_mul]
  have hInjective : Injective f := by
    rintro ⟨h,n⟩ ⟨h',n'⟩ he
    have hh : h = h' := (hApply (h,n)).symm.trans ((congrArg φ he).trans (hApply (h',n')))
    subst h'
    change period n * lift h = period n' * lift h at he
    obtain rfl : n = n' := hDistinct (mul_right_cancel he)
    rfl
  have hSurjective : Surjective f := by
    intro k
    have hIn : φ (k * (lift (φ k))⁻¹) = 1 := by rw [map_mul,map_inv,hLift,mul_inv_cancel]
    obtain ⟨n,hn⟩ := hActualKernel (k * (lift (φ k))⁻¹) hIn
    refine ⟨(φ k,n),?_⟩
    change period n * lift (φ k) = k
    rw [hn,inv_mul_cancel_right]
  refine ⟨Equiv.ofBijective f ⟨hInjective,hSurjective⟩,
    fun h y => (lift h • ((0 : Fin r → ℝ),y)).1,fun h n t y => ?_⟩
  change (period n * lift h) • (t,y) = _
  rw [mul_smul]
  have hAction := hTwist (lift h) 0 t y
  rw [add_zero,hChild,hLift] at hAction
  rw [hAction,hPeriodAction]
  congr 1
  simp only [add_comm,add_left_comm]

end WP.V5.GenuineChildCut
