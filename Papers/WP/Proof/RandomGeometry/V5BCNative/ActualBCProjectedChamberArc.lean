import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualBCProjectedTwoArcs

/-! Project clipped arcs using the exact finite-chamber collision
classification, so only the prescribed endpoint mates can be identified. -/

noncomputable section
set_option autoImplicit false
open Set
open scoped MatrixGroups UpperHalfPlane unitInterval

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common OpeningHead WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation
open WP.External.ShortLoopStraighteningGeometry

variable (t : StrictFiniteTree 0) (R : FiniteRealization t.val)
variable (v : Vertex (.inl t.val))

local notation "D" => R.geometry.atlas
local notation "Γ" => actualGroup R.geometry.atlas R.geometry.holonomy

/-- Projection from the same physical chart in which the arcs are clipped. -/
def bcProjectFiniteChart (z : ℍ) : OrbitSurface Γ := projection Γ ((D).chart v • z)

theorem bc_project_finite_chart_continuous : Continuous (bcProjectFiniteChart t R v) :=
  (continuous_projection Γ).comp (continuous_const_smul ((D).chart v))

private theorem bc_projected_chamber_equals_off_fold {x y : ℍ}
    (hx : (D).chart v • x ∈ bcFiniteDevelopedClosedTiles t R)
    (hy : (D).chart v • y ∈ bcFiniteDevelopedClosedTiles t R)
    (hNo : (D).chart v • y ∉ bcFiniteDevelopedFolds t R)
    (h : bcProjectFiniteChart t R v x = bcProjectFiniteChart t R v y) : x = y := by
  obtain ⟨d,hd⟩ := (projection_eq_iff Γ _ _).mp h
  have he := actual_bc_finite_deck_collision_off_fold t R _ _ d hd hx hy hNo
  rw [he,one_smul] at hd
  exact MulAction.injective ((D).chart v) hd

/-- At a specified original fold contact, chamber projection can identify
only the contact and its mate under the corresponding original deck map. -/
theorem actual_bc_chamber_projection_fold_candidates
    (a : OpeningFoldIndex t.val) (positive : Bool) {y m : ℍ}
    (hy : y ∈ bcRelativeChartWall D v a.val (if positive then 1 else 2))
    (hm : let g := if positive then actualFiniteLeafDeck D R.geometry.holonomy a
        else (actualFiniteLeafDeck D R.geometry.holonomy a)⁻¹
      (g : PSL2) • ((D).chart v • m) = (D).chart v • y)
    (x : ℍ) (hx : (D).chart v • x ∈ bcFiniteDevelopedClosedTiles t R)
    (heq : bcProjectFiniteChart t R v x = bcProjectFiniteChart t R v y) : x = y ∨ x = m := by
  obtain ⟨s,hs⟩ := hy
  have hChart : (D).chart v • y = (D).chart a.val • sidePoint (if positive then 1 else 2) s := by
    rw [←hs]
    change (D).chart v • (((D).chart v)⁻¹ * (D).chart a.val) •
      sidePoint (if positive then 1 else 2) s = _
    rw [mul_smul,smul_inv_smul]
  obtain ⟨d,hd⟩ := (projection_eq_iff Γ _ _).mp heq
  have hx' := hx
  rw [actual_bc_finite_closed_chamber_eq_closure] at hx'
  change (d : PSL2) • ((D).chart v • x) = (D).chart v • y at hd
  rcases actual_bc_finite_deck_collision_at_fold t R a positive s _ d
      (hd.trans hChart) hx' with h | h
  · left
    rw [h] at hd
    simpa only [Subgroup.coe_one,one_smul] using MulAction.injective ((D).chart v) (by
      simpa only [Subgroup.coe_one,one_smul] using hd)
  · right
    rw [h] at hd
    exact MulAction.injective ((D).chart v) (MulAction.injective _ (hd.trans hm.symm))

/-- An original clipped arc projects injectively unless its point can
be identified with the specified mate of one of its endpoints. -/
theorem actual_bc_projected_clipped_arc_candidates {z w z' w' : ℍ} {S : Set ℍ}
    (F : BCClippedAxisArc ((fun u : ℍ => (D).chart v • u) ⁻¹' bcFiniteDevelopedClosedTiles t R)
      ((fun u : ℍ => (D).chart v • u) ⁻¹' bcFiniteDevelopedFolds t R) S z w)
    (hZ : ∀ x, (D).chart v • x ∈ bcFiniteDevelopedClosedTiles t R →
      bcProjectFiniteChart t R v x = bcProjectFiniteChart t R v z → x = z ∨ x = z')
    (hW : ∀ x, (D).chart v • x ∈ bcFiniteDevelopedClosedTiles t R →
      bcProjectFiniteChart t R v x = bcProjectFiniteChart t R v w → x = w ∨ x = w')
    (s : unitInterval) (x : ℍ) (hx : (D).chart v • x ∈ bcFiniteDevelopedClosedTiles t R)
    (h : bcProjectFiniteChart t R v x = bcProjectFiniteChart t R v (F.path s)) :
    x = F.path s ∨ (s = 0 ∧ x = z') ∨ (s = 1 ∧ x = w') := by
  by_cases hs : s = 0
  · subst s
    rw [F.path.source] at h ⊢
    rcases hZ x hx h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨rfl,h⟩)
  by_cases ht : s = 1
  · subst s
    rw [F.path.target] at h ⊢
    rcases hW x hx h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨rfl,h⟩)
  exact Or.inl (bc_projected_chamber_equals_off_fold t R v hx (F.chamber s)
    (F.no_fold s ⟨lt_of_le_of_ne s.2.1 (Ne.symm hs),lt_of_le_of_ne s.2.2 ht⟩) h)

end WP.V5.Brownian.BC.FiniteForestGeometry
