import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Abel

/-! Stabilize two finite projective chart frames on their same actual
Laurent overlap by swapping its two split copies in a free sum. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry

variable {S E A B : Type} [Ring S]
  [AddCommGroup E] [AddCommGroup A] [AddCommGroup B] [Module S E] [Module S A] [Module S B]
  (i₀ : E →ₗ[S] A) (s₀ : A →ₗ[S] E) (i₁ : E →ₗ[S] B) (s₁ : B →ₗ[S] E)

private abbrev p₀ : A →ₗ[S] A := i₀.comp s₀
private abbrev p₁ : B →ₗ[S] B := i₁.comp s₁

/-- The first copy of the original overlap is the image of this
projector on the stabilized free module. -/
def actualTwoProjectiveCharts_leftProjector : (A × B) →ₗ[S] A × B :=
  (p₀ i₀ s₀).prodMap 0

/-- The second copy of the original overlap is the image of this
projector on the stabilized free module. -/
def actualTwoProjectiveCharts_rightProjector : (A × B) →ₗ[S] A × B :=
  (0 : A →ₗ[S] A).prodMap (p₁ i₁ s₁)

private def swap : (A × B) →ₗ[S] A × B :=
  ((LinearMap.id - p₀ i₀ s₀).coprod (i₀.comp s₁)).prod
    ((i₁.comp s₀).coprod (LinearMap.id - p₁ i₁ s₁))

variable (h₀ : s₀.comp i₀ = LinearMap.id) (h₁ : s₁.comp i₁ = LinearMap.id)

include h₀ h₁ in
private theorem swap_sq :
    (swap i₀ s₀ i₁ s₁).comp (swap i₀ s₀ i₁ s₁) = LinearMap.id := by
  have hp (x : E) : s₀ (i₀ x) = x := LinearMap.congr_fun h₀ x
  have hq (x : E) : s₁ (i₁ x) = x := LinearMap.congr_fun h₁ x
  apply LinearMap.ext
  intro x
  change ((x.1 - i₀ (s₀ x.1) + i₀ (s₁ x.2)) -
      i₀ (s₀ (x.1 - i₀ (s₀ x.1) + i₀ (s₁ x.2))) +
      i₀ (s₁ (i₁ (s₀ x.1) + (x.2 - i₁ (s₁ x.2)))),
    i₁ (s₀ (x.1 - i₀ (s₀ x.1) + i₀ (s₁ x.2))) +
      ((i₁ (s₀ x.1) + (x.2 - i₁ (s₁ x.2))) -
        i₁ (s₁ (i₁ (s₀ x.1) + (x.2 - i₁ (s₁ x.2)))))) = x
  have ha : s₀ (x.1 - i₀ (s₀ x.1) + i₀ (s₁ x.2)) = s₁ x.2 := by
    rw [map_add, map_sub, hp, hp, sub_self, zero_add]
  have hb : s₁ (i₁ (s₀ x.1) + (x.2 - i₁ (s₁ x.2))) = s₀ x.1 := by
    rw [map_add, map_sub, hq, hq, sub_self, add_zero]
  rw [ha, hb]
  apply Prod.ext <;> abel_nf

/-- The Laurent transition exchanges the two original split overlap
images and fixes each complementary submodule. -/
def actualTwoProjectiveCharts_stabilizedTransition : (A × B) ≃ₗ[S] A × B :=
  LinearEquiv.ofLinearMap (swap i₀ s₀ i₁ s₁) (swap i₀ s₀ i₁ s₁)
    (swap_sq i₀ s₀ i₁ s₁ h₀ h₁) (swap_sq i₀ s₀ i₁ s₁ h₀ h₁)

include h₀ in
private theorem left_sq :
    (actualTwoProjectiveCharts_leftProjector i₀ s₀ (B := B)).comp
      (actualTwoProjectiveCharts_leftProjector i₀ s₀) =
      actualTwoProjectiveCharts_leftProjector i₀ s₀ := by
  apply LinearMap.ext
  intro x
  change (i₀ (s₀ (i₀ (s₀ x.1))), (0 : B)) = (i₀ (s₀ x.1), 0)
  exact Prod.ext (congrArg i₀ (LinearMap.congr_fun h₀ (s₀ x.1))) rfl

include h₁ in
private theorem right_sq :
    (actualTwoProjectiveCharts_rightProjector (A := A) i₁ s₁).comp
      (actualTwoProjectiveCharts_rightProjector i₁ s₁) =
      actualTwoProjectiveCharts_rightProjector i₁ s₁ := by
  apply LinearMap.ext
  intro x
  change ((0 : A), i₁ (s₁ (i₁ (s₁ x.2)))) = (0, i₁ (s₁ x.2))
  exact Prod.ext rfl (congrArg i₁ (LinearMap.congr_fun h₁ (s₁ x.2)))

include h₀ h₁ in
/-- The two actual chart projectors are idempotent and the original
stabilized transition intertwines them. -/
theorem actualTwoProjectiveCharts_stabilizedTransition_projectors :
    let P := actualTwoProjectiveCharts_leftProjector (B := B) i₀ s₀
    let Q := actualTwoProjectiveCharts_rightProjector (A := A) i₁ s₁
    let e := actualTwoProjectiveCharts_stabilizedTransition i₀ s₀ i₁ s₁ h₀ h₁
    P.comp P = P ∧ Q.comp Q = Q ∧ P.comp e.toLinearMap = e.toLinearMap.comp Q := by
  refine ⟨left_sq i₀ s₀ h₀, right_sq i₁ s₁ h₁, ?_⟩
  have hp (x : E) : s₀ (i₀ x) = x := LinearMap.congr_fun h₀ x
  have hq (x : E) : s₁ (i₁ x) = x := LinearMap.congr_fun h₁ x
  apply LinearMap.ext
  intro x
  change (i₀ (s₀ (x.1 - i₀ (s₀ x.1) + i₀ (s₁ x.2))), (0 : B)) =
    (0 - i₀ (s₀ 0) + i₀ (s₁ (i₁ (s₁ x.2))),
      i₁ (s₀ 0) + (i₁ (s₁ x.2) - i₁ (s₁ (i₁ (s₁ x.2)))))
  simp only [map_add, map_sub, map_zero, hp, hq, sub_self, zero_add, add_zero]

include h₀ h₁ in
/-- On the original second split image, the stabilized transition is
literally the original overlap element in the first split image. -/
theorem actualTwoProjectiveCharts_stabilizedTransition_right (x : E) :
    actualTwoProjectiveCharts_stabilizedTransition i₀ s₀ i₁ s₁ h₀ h₁ (0, i₁ x) =
      (i₀ x, 0) := by
  change (0 - i₀ (s₀ 0) + i₀ (s₁ (i₁ x)),
    i₁ (s₀ 0) + (i₁ x - i₁ (s₁ (i₁ x)))) = _
  rw [show s₁ (i₁ x) = x from LinearMap.congr_fun h₁ x]
  simp

end WP.AlgebraicGeometry
