import Papers.WP.Proof.Geometry.ActualCuspOrbitRepointing

/-! A normalized arc specifies an ordered pants relation based at
the original peripheral word. The stabilizer is simultaneous inner
conjugacy of the two oriented cuffs and the distinguished end. -/

noncomputable section
set_option autoImplicit false

namespace WP.Geometry.HyperbolicGaps

variable {G : Type*} [Group G] (p : G)

def cuspPantsPair (a : G) : G × G := (a⁻¹, a * p⁻¹)

theorem cuspPantsPair_product (a : G) :
    p * (cuspPantsPair p a).1 * (cuspPantsPair p a).2 = 1 := by
  change p * a⁻¹ * (a * p⁻¹) = 1
  group

/-- This is an actual bijection before taking the common basepoint
quotient. The inverse reads the first ordered cuff. -/
def cuspPantsRelationEquiv : G ≃ {z : G × G // p * z.1 * z.2 = 1} where
  toFun a := ⟨cuspPantsPair p a, cuspPantsPair_product p a⟩
  invFun z := z.val.1⁻¹
  left_inv a := inv_inv a
  right_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · exact inv_inv _
    · change z.val.1⁻¹ * p⁻¹ = z.val.2
      rw [← mul_inv_rev]
      exact inv_eq_of_mul_eq_one_right z.property

theorem cuspPantsPair_swap (a : G) :
    cuspPantsPair p (p * a⁻¹) =
      ((cuspPantsPair p a).2, p * (cuspPantsPair p a).1 * p⁻¹) := by
  simp only [cuspPantsPair, mul_inv_rev, inv_inv]

def transportsBasedPants (A : MulAut G) (a b : G) : Prop :=
  ∃ d : G, A p = d * p * d⁻¹ ∧
    A (cuspPantsPair p a).1 = d * (cuspPantsPair p b).1 * d⁻¹ ∧
    A (cuspPantsPair p a).2 = d * (cuspPantsPair p b).2 * d⁻¹

private theorem transportsBasedPants_iff (A : MulAut G) (a b : G) :
    transportsBasedPants p A a b ↔ ∃ d : G,
      A p = d * p * d⁻¹ ∧ A a = d * b * d⁻¹ := by
  constructor
  · rintro ⟨d, hp, h₁, _⟩
    change A a⁻¹ = d * b⁻¹ * d⁻¹ at h₁
    refine ⟨d, hp, ?_⟩
    rw [map_inv] at h₁
    simpa only [inv_inv, mul_inv_rev, mul_assoc] using congrArg Inv.inv h₁
  rintro ⟨d, hp, ha⟩
  refine ⟨d, hp, ?_, ?_⟩
  · change A a⁻¹ = d * b⁻¹ * d⁻¹
    rw [map_inv, ha]
    group
  · change A (a * p⁻¹) = d * (b * p⁻¹) * d⁻¹
    rw [map_mul, map_inv, ha, hp]
    group

theorem repointOrbit_iff_transportsBasedPants (hc : cyclicCuspCentralizer p)
    {K : Type*} [Group K] (A : K →* MulAut G)
    (hA : ∀ k, ∃ d : G, A k p = d * p * d⁻¹)
    (k : K) (a b : G) :
    repointOrbit p A hA k (cuspOrbit p a) = cuspOrbit p b ↔
      transportsBasedPants p (A k) a b := by
  rw [transportsBasedPants_iff]
  constructor
  · intro h
    obtain ⟨d, hd⟩ := hA k
    rw [repointOrbit_mk p hc A hA k d hd, cuspOrbit_eq_iff] at h
    obtain ⟨n, rfl⟩ := h
    refine ⟨d * (p ^ n)⁻¹, ?_, ?_⟩
    · have he := cuspConjugate_period p (-n)
      rw [cuspConjugate, zpow_neg] at he
      calc
        _ = d * p * d⁻¹ := hd
        _ = d * ((p ^ n)⁻¹ * p * ((p ^ n)⁻¹)⁻¹) * d⁻¹ := by rw [he]
        _ = _ := by group
    · rw [cuspConjugate, basedCuspAut_apply]
      group
  · rintro ⟨d, hd, ha⟩
    rw [repointOrbit_mk p hc A hA k d hd, basedCuspAut_apply, ha]
    exact congrArg (cuspOrbit p) (by group)

end WP.Geometry.HyperbolicGaps
