import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointCapMove

/-! Relabelling commutes with the exterior differential, also on the small domains. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.JointCap

open WP.Geometry.Prestable WP.Geometry.Cohomology ComplexEtale Pieces StableMarkedFamilyOver
open Forget Clutch.Contract Forget.Tail Filter
open scoped _root_.Topology ContDiff

local notation "K" => Spec (CommRingCat.of ℂ)
local notation "o" => IsLocalRing.closedPoint ℂ

variable {g n : ℕ}

open Transfer

variable {d k : ℕ} {ι : Type} {Y : ι → Family g n}
    [∀ i, LocallyOfFiniteType (Y i).ground] {P : Pieces Y d}
    (R : P.Pairs) (ha : StableMarkedFamilyOver.chartAtlas Y)
    (hr : 2 < 2 * g + n) (σ : Equiv.Perm (Fin n))

local notation "V" => RealModel d
local notation "c" => complexify d
local notation "D" => realDiagram R

def movedLinear (k : ℕ) : (D).forms k →ₗ[ℝ] (D).forms k where
  toFun := moved R ha hr σ
  map_add' w u := by
    apply Subtype.ext
    funext i x
    by_cases hx : x ∈ (D).chart i
    · obtain ⟨j,f,hf⟩ := across_exists R ha hr σ hx
      exact ((moved_read R ha hr σ (w + u) hx hf.self_of_nhds).trans
        (congrArg₂ (· + ·) (moved_read R ha hr σ w hx hf.self_of_nhds).symm
          (moved_read R ha hr σ u hx hf.self_of_nhds).symm))
    exact ((moved R ha hr σ (w + u)).property.2.1 i x hx).trans
      (((moved R ha hr σ w) + (moved R ha hr σ u)).property.2.1 i x hx).symm
  map_smul' r w := by
    apply Subtype.ext
    funext i x
    by_cases hx : x ∈ (D).chart i
    · obtain ⟨j,f,hf⟩ := across_exists R ha hr σ hx
      exact (moved_read R ha hr σ (r • w) hx hf.self_of_nhds).trans
        (congrArg (r • ·) (moved_read R ha hr σ w hx hf.self_of_nhds).symm)
    exact ((moved R ha hr σ (r • w)).property.2.1 i x hx).trans
      ((r • moved R ha hr σ w).property.2.1 i x hx).symm

theorem moved_differential (w : (D).forms k) :
    (D).differential k (movedLinear R ha hr σ k w) =
      movedLinear R ha hr σ (k + 1) ((D).differential k w) := by
  apply Subtype.ext
  funext i x
  by_cases hx : x ∈ (D).chart i
  · obtain ⟨j,f,hf⟩ := across_exists R ha hr σ hx
    have h := hf.self_of_nhds
    have hm := (D).smoothAt w j h.2.1
    change ((D).chart i).indicator (extDeriv ((moved R ha hr σ w).val i)) x =
      movedValue R ha hr σ ((D).differential k w) i x
    rw [Set.indicator_of_mem hx, (moved_germ R ha hr σ w hx hf).extDeriv_eq,
      extDeriv_pullback (hm.differentiableAt (by simp)) h.1 (by simp),
      moved_read R ha hr σ _ hx h]
    exact congrArg (fun v : OpenSmoothChartArrows.ModelForm V (k + 1) =>
      v.compContinuousLinearMap (fderiv ℝ f x)) (Set.indicator_of_mem h.2.1 _).symm
  exact (((D).differential k (movedLinear R ha hr σ k w)).property.2.1 i x hx).trans
    ((movedLinear R ha hr σ (k+1) ((D).differential k w)).property.2.1 i x hx).symm

def movedClosed (k : ℕ) : (D).closedForms k →ₗ[ℝ] (D).closedForms k :=
  ((movedLinear R ha hr σ k).comp ((D).closedForms k).subtype).codRestrict
    ((D).closedForms k) fun w => by
      change (D).differential k (movedLinear R ha hr σ k w.val) = 0
      rw [moved_differential, show (D).differential k w.val = 0 from w.property, map_zero]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.JointCap
