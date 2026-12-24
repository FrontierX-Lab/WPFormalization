import Papers.WP.Proof.Local.CoreEnds.Definitions
import Mathlib.Algebra.Group.Int.Units

/-! The two original peripheral generators in the pants case occupy
distinct physical ends with unit powers. The third oriented class is
their signed sum in the actual abelianization. -/

noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace WP.V5.Local.CoreEnds

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.RankTwo

universe u
variable {G : Type u} [Group G]

/-- The integral coordinates of the actual group element, before tensoring with ℚ. -/
def integralH1 (e : H1Marking G) (a : G) : ℤ × ℤ :=
  Multiplicative.toAdd (e (Abelianization.of a))

private theorem integralH1_in_span (e : H1Marking G) (a b : G)
    (hgen : Subgroup.closure ({a, b} : Set G) = ⊤) (g : G) :
    ∃ m n : ℤ, integralH1 e g = m • integralH1 e a + n • integralH1 e b := by
  have hg : g ∈ Subgroup.closure ({a, b} : Set G) := by rw [hgen]; trivial
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact ⟨1, 0, by simp⟩
    · exact ⟨0, 1, by simp⟩
  | one => exact ⟨0, 0, by simp [integralH1]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨m, n, hm⟩ := hx
    obtain ⟨p, q, hp⟩ := hy
    refine ⟨m + p, n + q, ?_⟩
    have hxy : integralH1 e (x * y) = integralH1 e x + integralH1 e y := by
      simp [integralH1]
    rw [hxy, hm, hp, add_zsmul, add_zsmul]
    abel
  | inv x _ hx =>
    obtain ⟨m, n, hm⟩ := hx
    refine ⟨-m, -n, ?_⟩
    have hInv : integralH1 e x⁻¹ = -integralH1 e x := by simp [integralH1]
    rw [hInv, hm, neg_add, neg_zsmul, neg_zsmul]

private def intDet (x y : ℤ × ℤ) : ℤ := x.1 * y.2 - x.2 * y.1

private theorem intDet_linear (x y : ℤ × ℤ) (m n p q : ℤ) :
    intDet (m • x + n • y) (p • x + q • y) = (m * q - n * p) * intDet x y := by
  simp [intDet]
  ring

private theorem generating_pair_integral_det_unit (e : H1Marking G) (a b : G)
    (hgen : Subgroup.closure ({a, b} : Set G) = ⊤) :
    IsUnit (intDet (integralH1 e a) (integralH1 e b)) := by
  have hSurj (x : ℤ × ℤ) : ∃ g : G, integralH1 e g = x := by
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (e.symm (Multiplicative.ofAdd x))
    change Abelianization.of g = e.symm (Multiplicative.ofAdd x) at hg
    exact ⟨g, by simp [integralH1, hg]⟩
  obtain ⟨g, hg⟩ := hSurj (1, 0)
  obtain ⟨k, hk⟩ := hSurj (0, 1)
  obtain ⟨m, n, hm⟩ := integralH1_in_span e a b hgen g
  obtain ⟨p, q, hp⟩ := integralH1_in_span e a b hgen k
  have he := congrArg₂ intDet (hg.symm.trans hm) (hk.symm.trans hp)
  rw [intDet_linear] at he
  change (1 : ℤ) = _ at he
  exact isUnit_iff_dvd_one.mpr ⟨m * q - n * p, by rw [mul_comm]; exact he⟩

private theorem integralH1_conj_power (e : H1Marking G) (a b : G) (n : ℤ) :
    integralH1 e (b * a ^ n * b⁻¹) = n • integralH1 e a := by
  simp only [integralH1, map_mul, map_zpow, map_inv, toAdd_mul, toAdd_zpow, toAdd_inv]
  abel

private theorem third_boundary_class (i j : Fin 3) (hij : i ≠ j) :
    ∃ k : Fin 3, i ≠ k ∧ j ≠ k ∧
      pantsBoundaryH1 k = -(pantsBoundaryH1 i + pantsBoundaryH1 j) := by
  revert i j
  decide

/-- Under the existing physical pants marking, actual generation forces
unit winding around two different ends. In the actual H1 the third
boundary has coefficients of modulus one in these original generators. -/
theorem pants_generating_peripheral_ends_integral (Γ : SurfaceGroup)
    (P : PantsCoreMarking Γ) (a b : Deck Γ)
    (hgen : Subgroup.closure ({a, b} : Set (Deck Γ)) = ⊤)
    (ha : CorePeripheral Γ a) (hb : CorePeripheral Γ b) :
    ∃ (i j k : Fin 3) (u v : Deck Γ) (m n : ℤ),
      i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ IsUnit m ∧ IsUnit n ∧
      a = u * (P.ends i).generator ^ m * u⁻¹ ∧
      b = v * (P.ends j).generator ^ n * v⁻¹ ∧
      integralH1 P.h1 (P.ends k).generator =
        (-m) • integralH1 P.h1 a + (-n) • integralH1 P.h1 b := by
  obtain ⟨i, u, m, hai⟩ := P.exhaustive a ha
  obtain ⟨j, v, n, hbj⟩ := P.exhaustive b hb
  have hAi : integralH1 P.h1 a = m • pantsBoundaryH1 i := by
    rw [hai, integralH1_conj_power]
    exact congrArg (fun x : ℤ × ℤ => m • x) (P.boundaryH1 i)
  have hBj : integralH1 P.h1 b = n • pantsBoundaryH1 j := by
    rw [hbj, integralH1_conj_power]
    exact congrArg (fun x : ℤ × ℤ => n • x) (P.boundaryH1 j)
  have hdet := generating_pair_integral_det_unit P.h1 a b hgen
  rw [hAi, hBj] at hdet
  have hScaling :
      intDet (m • pantsBoundaryH1 i) (n • pantsBoundaryH1 j) =
        (m * n) * intDet (pantsBoundaryH1 i) (pantsBoundaryH1 j) := by
    simp [intDet]
    ring
  rw [hScaling] at hdet
  have hij : i ≠ j := by
    intro h
    subst j
    have hzero : intDet (pantsBoundaryH1 i) (pantsBoundaryH1 i) = 0 := by
      unfold intDet
      ring
    rw [hzero, mul_zero] at hdet
    exact not_isUnit_zero hdet
  obtain ⟨k, hik, hjk, hk⟩ := third_boundary_class i j hij
  obtain ⟨hm, hn⟩ := IsUnit.mul_iff.mp (IsUnit.mul_iff.mp hdet).1
  refine ⟨i, j, k, u, v, m, n, hij, hik, hjk, hm, hn, hai, hbj, ?_⟩
  rw [show integralH1 P.h1 (P.ends k).generator = pantsBoundaryH1 k from P.boundaryH1 k,
    hk, hAi, hBj]
  rcases Int.isUnit_iff.mp hm with rfl | rfl <;>
    rcases Int.isUnit_iff.mp hn with rfl | rfl <;> simp [add_comm]

end WP.V5.Local.CoreEnds
