import Papers.WP.Proof.Local.RankTwo.HomologyCoordinates

/-! Independence is DERIVED from the same actual group's generation and
actual abelianization marking. No H1 spanning/independence field is used. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Local.RankTwo
open Set

def detRight (u : ℚ × ℚ) : (ℚ × ℚ) →ₗ[ℚ] ℚ where
  toFun := det u
  map_add' v w := by
    rcases u with ⟨u₁,u₂⟩; rcases v with ⟨v₁,v₂⟩; rcases w with ⟨w₁,w₂⟩
    dsimp [det]
    ring
  map_smul' a v := by
    rcases u with ⟨u₁,u₂⟩; rcases v with ⟨v₁,v₂⟩
    dsimp [det]
    ring

theorem zero_det_and_span_forces_first_zero (u v : ℚ × ℚ) (hd : det u v = 0)
    (hs : Submodule.span ℚ ({u,v} : Set (ℚ × ℚ)) = ⊤) : u = 0 := by
  have hker : Submodule.span ℚ ({u,v} : Set (ℚ × ℚ)) ≤ LinearMap.ker (detRight u) := by
    apply Submodule.span_le.mpr
    intro x hx
    change det u x = 0
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · dsimp [det]; ring
    · rwa [Set.mem_singleton_iff.mp hx]
  have hall (x : ℚ × ℚ) : det u x = 0 := hker (by rw [hs]; trivial)
  have h₁ : u.1 = 0 := by simpa [det] using hall (0,1)
  have h₂ : u.2 = 0 := by simpa [det] using hall (1,0)
  exact Prod.ext h₁ h₂

theorem det_ne_zero_of_span_top (u v : ℚ × ℚ)
    (hs : Submodule.span ℚ ({u,v} : Set (ℚ × ℚ)) = ⊤) : det u v ≠ 0 := by
  intro hd
  have hu := zero_det_and_span_forces_first_zero u v hd hs
  have hvd : det v u = 0 := by
    calc
      _ = -det u v := by dsimp [det]; ring
      _ = 0 := by rw [hd]; ring
  have hvs : Submodule.span ℚ ({v,u} : Set (ℚ × ℚ)) = ⊤ := by simpa [Set.pair_comm] using hs
  have hv := zero_det_and_span_forces_first_zero v u hvd hvs
  have hh : ((1,0) : ℚ × ℚ) ∈ Submodule.span ℚ ({u,v} : Set (ℚ × ℚ)) := by rw [hs]; trivial
  simp [hu, hv] at hh

universe u
variable {G : Type u} [Group G]

theorem h1coords_det_ne_zero (e : H1Marking G) (a b : G)
    (hgen : Subgroup.closure ({a,b} : Set G) = ⊤) : det (h1coords e a) (h1coords e b) ≠ 0 :=
  det_ne_zero_of_span_top _ _ (h1span_eq_top e a b hgen)

theorem pants_products_not_all_peripheral (e : H1Marking G) (a b : G)
    (hgen : Subgroup.closure ({a,b} : Set G) = ⊤)
    (ha : PantsPeripheral (h1coords e a)) (hb : PantsPeripheral (h1coords e b))
    (hab : PantsPeripheral (h1coords e (a*b))) (habInv : PantsPeripheral (h1coords e (a*b⁻¹))) : False := by
  apply pants_four_peripheral_impossible _ _ (h1coords_det_ne_zero e a b hgen) ha hb
  · simpa only [h1coords_mul] using hab
  · simpa only [h1coords_mul, h1coords_inv, sub_eq_add_neg] using habInv

/-- The one-ended torus case has zero peripheral H1, so two such elements
cannot generate this same rank-two H1 group. -/
theorem zero_generator_coords_impossible (e : H1Marking G) (a b : G)
    (hgen : Subgroup.closure ({a,b} : Set G) = ⊤)
    (ha : h1coords e a = 0) (hb : h1coords e b = 0) : False := by
  have hh := h1coords_det_ne_zero e a b hgen
  apply hh
  rw [ha, hb]
  simp [det]

open WP.V5.Local WP.V5.Local.Representation

theorem actual_generators_h1_independent (Gamma : SurfaceGroup) (a b : Deck Gamma)
    (e : H1Marking (Deck (twoGeneratorSurface Gamma a b))) :
    det (h1coords e (leftGenerator Gamma a b)) (h1coords e (rightGenerator Gamma a b)) ≠ 0 :=
  h1coords_det_ne_zero e _ _ (generators_generate Gamma a b)

/-- The original literal L=<a,b> supplies the spanning theorem internally. -/
theorem actual_pants_products_not_all_peripheral (Gamma : SurfaceGroup) (a b : Deck Gamma)
    (e : H1Marking (Deck (twoGeneratorSurface Gamma a b)))
    (ha : PantsPeripheral (h1coords e (leftGenerator Gamma a b)))
    (hb : PantsPeripheral (h1coords e (rightGenerator Gamma a b)))
    (hab : PantsPeripheral (h1coords e ((leftGenerator Gamma a b)*(rightGenerator Gamma a b))))
    (habInv : PantsPeripheral (h1coords e ((leftGenerator Gamma a b)*(rightGenerator Gamma a b)⁻¹))) : False :=
  pants_products_not_all_peripheral e _ _ (generators_generate Gamma a b) ha hb hab habInv

theorem actual_zero_generator_coords_impossible (Gamma : SurfaceGroup) (a b : Deck Gamma)
    (e : H1Marking (Deck (twoGeneratorSurface Gamma a b)))
    (ha : h1coords e (leftGenerator Gamma a b) = 0)
    (hb : h1coords e (rightGenerator Gamma a b) = 0) : False :=
  zero_generator_coords_impossible e _ _ (generators_generate Gamma a b) ha hb

end WP.V5.Local.RankTwo
