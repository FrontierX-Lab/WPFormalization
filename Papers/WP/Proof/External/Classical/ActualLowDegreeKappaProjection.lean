import Papers.WP.Proof.AlgebraicGeometry.ActualTrinionTopPairing
import Papers.WP.Proof.External.Classical.ActualGeometricPsiFromTopPairing

/-!
# The first geometric pairings and projection in complex dimension one

The trinion uses its actual point degree. In complex dimension one only
the first kappa class is present. Its projection is forced by equality
with the cotangent class and the string equation one marking higher.
-/

noncomputable section
set_option autoImplicit false

namespace WP.External.TopPairing

open WP.AlgebraicGeometry

/-- The actual trinion has the required initial value independent of all other spaces. -/
theorem geometricPsi_of_actualTrinion (D : ∀ g n, DMClasses.{0} g n)
    (h : D 0 3 = actualTrinionPointClasses) :
    geometricPsi D 0 [0, 0, 0] = 1 := by
  rw [geometricPsi_trinion, h]
  exact actualTrinionPointClasses_integral_one

/-- The forgetful pullback from the point is just the ground algebra map.
The squared new cotangent class vanishes on the four-marked curve. -/
theorem trinion_pullback (C : DMClasses.{0} 0 4) (hk : C.kappa₁ = C.psi 0)
    (hsq : C.psi 0 ^ 2 = 0) :
    ∃ f : actualTrinionPointClasses.Carrier →+* C.Carrier,
      (∀ a, actualTrinionPointClasses.integral (actualTrinionPointClasses.kappa₁ * a) =
        C.integral (C.psi 0 ^ 2 * f a)) ∧
      f actualTrinionPointClasses.kappa₁ = C.kappa₁ - C.psi 0 ∧
      ∀ i : Fin 3, C.psi 0 ^ 2 * f (actualTrinionPointClasses.psi i) =
        C.psi 0 ^ 2 * C.psi i.succ := by
  refine ⟨algebraMap ℝ C.Carrier, ?_, ?_, ?_⟩
  · intro a
    rw [hsq, zero_mul, map_zero]
    change actualTrinionPointClasses.integral (0 * a) = 0
    rw [zero_mul, map_zero]
  · change algebraMap ℝ C.Carrier 0 = _
    rw [map_zero, hk, sub_self]
  · intro i
    rw [hsq, zero_mul, zero_mul]

private theorem four_point_psi (P : PsiTheory) : P.psi 0 [1, 0, 0, 0] = 1 := by
  have he := P.dilaton 0 [0, 0, 0] (by decide)
  norm_num [P.base₀] at he
  exact he

private theorem five_point_psi_sq (P : PsiTheory) : P.psi 0 [2, 0, 0, 0, 0] = 1 := by
  have hx := P.vanish 0 [2, -1, 0, 0] (Or.inr (Or.inl ⟨-1, by decide, by decide⟩))
  have hy := P.vanish 0 [2, 0, -1, 0] (Or.inr (Or.inl ⟨-1, by decide, by decide⟩))
  have hz := P.vanish 0 [2, 0, 0, -1] (Or.inr (Or.inl ⟨-1, by decide, by decide⟩))
  have he := P.string 0 [2, 0, 0, 0] (by decide)
  norm_num [Finset.sum_range_succ, hx, hy, hz, four_point_psi] at he
  exact (P.symmetry 0 _ [0, 2, 0, 0, 0] (by decide)).trans he

private theorem four_marked_projection (D : ∀ g n, DMClasses.{0} g n) (P : PsiTheory)
    (hpsi : geometricPsi D = P.psi) (hk : (D 0 4).kappa₁ = (D 0 4).psi 0) :
    (D 0 4).integral (D 0 4).kappa₁ = (D 0 5).integral ((D 0 5).psi 0 ^ 2) := by
  have h4 : geometricPsi D 0 [1, 0, 0, 0] = 1 := by rw [hpsi, four_point_psi]
  have h5 : geometricPsi D 0 [2, 0, 0, 0, 0] = 1 := by rw [hpsi, five_point_psi_sq]
  norm_num [geometricPsi, Stable] at h4 h5
  change (D 0 4).integral (∏ i : Fin 4,
    (D 0 4).psi i ^ ([1, 0, 0, 0] : List ℕ)[i.val]'i.isLt) = 1 at h4
  change (D 0 5).integral (∏ i : Fin 5,
    (D 0 5).psi i ^ ([2, 0, 0, 0, 0] : List ℕ)[i.val]'i.isLt) = 1 at h5
  norm_num [Fin.prod_univ_succ] at h4 h5
  rw [hk]
  exact h4.trans h5.symm

private theorem one_marked_projection (D : ∀ g n, DMClasses.{0} g n) (P : PsiTheory)
    (hpsi : geometricPsi D = P.psi) (hk : (D 1 1).kappa₁ = (D 1 1).psi 0) :
    (D 1 1).integral (D 1 1).kappa₁ = (D 1 2).integral ((D 1 2).psi 0 ^ 2) := by
  have h1 : geometricPsi D 1 [1] = 1 / 24 := by rw [hpsi, P.base₁]
  have h2 : geometricPsi D 1 [2, 0] = 1 / 24 := by
    rw [hpsi, P.symmetry 1 _ [0, 2] (by decide), psi_1_0_2]
  rw [geometricPsi_torus] at h1
  norm_num [geometricPsi, Stable] at h2
  change (D 1 2).integral (∏ i : Fin 2,
    (D 1 2).psi i ^ ([2, 0] : List ℕ)[i.val]'i.isLt) = 1 / 24 at h2
  norm_num [Fin.prod_univ_succ] at h2
  rw [hk]
  exact h1.trans h2.symm

/-- In dimension at least two the one-point projection is still geometric input. -/
def HigherKappaProjection (D : ∀ g n, DMClasses.{0} g n) : Prop :=
  ∀ (g m : ℕ) (d : List ℕ), Stable g d.length → 2 ≤ dimension g d.length →
    d.sum + (m + 1) = dimension g d.length →
    let C := D g (d.length + 1)
    mixedIntegral (D g d.length) (m + 1) (fun i => d[i]) =
      C.integral ((C.kappa₁ - C.psi 0) ^ m *
        (C.psi 0 ^ 2 * ∏ i : Fin d.length, C.psi i.succ ^ d[i]))

/-- The dimension-one projection needs only the class equality on each of the two
curves. No integral relation across these spaces is assumed. -/
theorem kappaProjection_of_higher (D : ∀ g n, DMClasses.{0} g n) (P : PsiTheory)
    (hpsi : geometricPsi D = P.psi) (hk₀ : (D 0 4).kappa₁ = (D 0 4).psi 0)
    (hk₁ : (D 1 1).kappa₁ = (D 1 1).psi 0) (hh : HigherKappaProjection D) :
    KappaProjection D := by
  intro g m d hs hd
  by_cases h : 2 ≤ dimension g d.length
  · exact hh g m d hs h hd
  have hm : m = 0 := by omega
  have hz : d = List.replicate d.length 0 := by
    have hsum : d.sum = 0 := by omega
    have hs0 : ∀ k ∈ d, k = 0 := by
      intro k hk
      have hle := List.single_le_sum (fun x _ => Nat.zero_le x) k hk
      omega
    exact List.eq_replicate_iff.mpr ⟨rfl, hs0⟩
  have hc : (g = 0 ∧ d.length = 4) ∨ (g = 1 ∧ d.length = 1) := by
    unfold Stable at hs
    unfold dimension at h hd
    omega
  subst m
  rcases hc with ⟨rfl, hn⟩ | ⟨rfl, hn⟩
  · rw [hn] at hz
    subst d
    simpa [mixedIntegral, Fin.prod_univ_succ] using four_marked_projection D P hpsi hk₀
  · rw [hn] at hz
    subst d
    simpa [mixedIntegral, Fin.prod_univ_succ] using one_marked_projection D P hpsi hk₁

/-- The trinion and the two one-dimensional projection cases are discharged before
passing to the remaining geometric comparison. -/
def intersectionRealizationOfActualTrinion (D : ∀ g n, DMClasses.{0} g n) (P : PsiTheory)
    (htri : D 0 3 = actualTrinionPointClasses)
    (htorus : (D 1 1).integral ((D 1 1).psi 0) = 1 / 24)
    (hdvv : GeometricTopDVV D) (hk₀ : (D 0 4).kappa₁ = (D 0 4).psi 0)
    (hk₁ : (D 1 1).kappa₁ = (D 1 1).psi 0) (hh : HigherKappaProjection D) :
    IntersectionRealization.{0} P := by
  have h₀ := geometricPsi_of_actualTrinion D htri
  have h₁ := (geometricPsi_torus D).trans htorus
  exact intersectionRealizationOfTopDVV D P h₀ h₁ hdvv (kappaProjection_of_higher D P
    (geometricPsi_eq_of_topDVV D P h₀ h₁ hdvv) hk₀ hk₁ hh)

end WP.External.TopPairing
