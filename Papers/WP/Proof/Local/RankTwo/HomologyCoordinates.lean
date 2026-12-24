import Papers.WP.Proof.Local.RankTwo.LinearObstruction
import Papers.WP.Proof.Local.RankTwo.ActualGroup

/-! Coordinates of the ACTUAL group's abelianization. A geometric core
marking may supply its ordinary integral-H1 isomorphism e; no arbitrary
function to vectors or spanning assertion is a field. Product, power and
spanning facts are proved from the same group's operations and generators. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Local.RankTwo
open Set
universe u
variable {G : Type u} [Group G]

abbrev H1Marking (G : Type u) [Group G] := Abelianization G ≃* Multiplicative (ℤ × ℤ)

def h1coords (e : H1Marking G) (g : G) : ℚ × ℚ :=
  let z := Multiplicative.toAdd (e (Abelianization.of g))
  (z.1, z.2)

@[simp] theorem h1coords_one (e : H1Marking G) : h1coords e 1 = 0 := by
  ext <;> simp [h1coords]

@[simp] theorem h1coords_mul (e : H1Marking G) (g h : G) :
    h1coords e (g*h) = h1coords e g + h1coords e h := by
  ext <;> simp [h1coords, map_mul]

@[simp] theorem h1coords_inv (e : H1Marking G) (g : G) : h1coords e g⁻¹ = -h1coords e g := by
  ext <;> simp [h1coords]

@[simp] theorem h1coords_zpow (e : H1Marking G) (g : G) (n : ℤ) :
    h1coords e (g^n) = n • h1coords e g := by
  ext <;> simp [h1coords, map_zpow]

theorem h1coords_conjugate_power (e : H1Marking G) (g b : G) (n : ℤ) :
    h1coords e (b*g^n*b⁻¹) = n • h1coords e g := by
  rw [h1coords_mul, h1coords_mul, h1coords_inv, h1coords_zpow]
  abel

def h1span (e : H1Marking G) (u v : G) : Submodule ℚ (ℚ × ℚ) :=
  Submodule.span ℚ ({h1coords e u, h1coords e v} : Set (ℚ × ℚ))

theorem h1coords_mem_span (e : H1Marking G) (u v : G)
    (hgen : Subgroup.closure ({u,v} : Set G) = ⊤) (g : G) :
    h1coords e g ∈ h1span e u v := by
  have hg : g ∈ Subgroup.closure ({u,v} : Set G) := by rw [hgen]; trivial
  refine Subgroup.closure_induction (p := fun x _ => h1coords e x ∈ h1span e u v) ?_ ?_ ?_ ?_ hg
  · intro x hx
    apply Submodule.subset_span
    rcases Set.mem_insert_iff.mp hx with he | he
    · exact Set.mem_insert_iff.mpr (Or.inl (congrArg (h1coords e) he))
    · exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr
        (congrArg (h1coords e) (Set.mem_singleton_iff.mp he))))
  · rw [h1coords_one]
    exact (h1span e u v).zero_mem
  · intro x y hx hy hi hj
    rw [h1coords_mul]
    exact (h1span e u v).add_mem hi hj
  · intro x hx hi
    rw [h1coords_inv]
    exact (h1span e u v).neg_mem hi

theorem integer_coords_surjective (e : H1Marking G) (z : ℤ × ℤ) :
    ∃ g : G, h1coords e g = ((z.1 : ℚ), (z.2 : ℚ)) := by
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (e.symm (Multiplicative.ofAdd z))
  change Abelianization.of g = e.symm (Multiplicative.ofAdd z) at hg
  exact ⟨g, by simp [h1coords, hg]⟩

theorem h1span_eq_top (e : H1Marking G) (u v : G)
    (hgen : Subgroup.closure ({u,v} : Set G) = ⊤) : h1span e u v = ⊤ := by
  obtain ⟨g₁, hg₁⟩ := integer_coords_surjective e (1,0)
  obtain ⟨g₂, hg₂⟩ := integer_coords_surjective e (0,1)
  have h₁ : ((1,0) : ℚ × ℚ) ∈ h1span e u v := by
    have hh := h1coords_mem_span e u v hgen g₁
    simpa only [hg₁, Int.cast_one, Int.cast_zero] using hh
  have h₂ : ((0,1) : ℚ × ℚ) ∈ h1span e u v := by
    have hh := h1coords_mem_span e u v hgen g₂
    simpa only [hg₂, Int.cast_one, Int.cast_zero] using hh
  apply top_unique
  intro w hw
  have hh := (h1span e u v).add_mem ((h1span e u v).smul_mem w.1 h₁)
    ((h1span e u v).smul_mem w.2 h₂)
  have he : w.1 • ((1,0) : ℚ × ℚ) + w.2 • ((0,1) : ℚ × ℚ) = w := by ext <;> simp
  rwa [he] at hh

end WP.V5.Local.RankTwo
