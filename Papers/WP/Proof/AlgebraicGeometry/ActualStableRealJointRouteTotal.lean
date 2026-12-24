import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPatchTotalChart

/-! An affine chart of the total space in dimension d+1 at a regular point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Fibre

open Tail SepTree.Cutting

open Metric

variable {hr : 2 < 2 * g + n} {P : Pieces Y d} {Q : Pieces Z e}
    {F : Projection (stableSystem hr) Q P} {C : StableMarkedCurveFamily k g n}

namespace Patch

variable {j : Index Y} {x : Model d}

local notation "Y₀" => Pieces.family P j

variable [∀ a, SmoothOfRelativeDimension d (Y a).ground]

theorem regular_total_chart (hx : x ∈ (P j).coordinates.domain)
    (v : Point (Y₀).family.prestable.curve)
    (hv : v ≫ (Y₀).family.prestable.projection = (P j).coordinates.point x)
    (hsm : letI := (Y₀).family.prestable.lfp
      v (IsLocalRing.closedPoint ℂ) ∈ (Y₀).family.prestable.projection.smoothLocus) :
    ∃ (U : Scheme.{0}) (_ : IsAffine U) (u : U ⟶ (Y₀).family.prestable.curve)
      (_ : IsOpenImmersion u)
      (A : LocalChart (u ≫ (Y₀).family.prestable.projection ≫ (Y₀).ground) (d + 1))
      (w : Model (d + 1)), w ∈ A.domain ∧ A.point w ≫ u = v := by
  let q := (Y₀).family.prestable.projection
  let _ := (Y₀).family.prestable.lfp
  let l := q.smoothLocus.ι
  have hs : Set.range v ⊆ Set.range l := by
    rintro _ ⟨t,rfl⟩
    rw [Subsingleton.elim t (IsLocalRing.closedPoint ℂ)]
    exact ⟨⟨_,hsm⟩,rfl⟩
  let a := IsOpenImmersion.lift l v hs
  have ha : a ≫ l = v := IsOpenImmersion.lift_fac _ _ _
  let _ := smoothLocus_openRestriction_smooth q
  let _ := RationalGluing.smooth_open_dimension (Y₀).family l
  let _ := ground_dimension (P := P) (j := j)
  let p := (l ≫ q) ≫ (Y₀).ground
  have hd : SmoothOfRelativeDimension (d + 1) p := by
    rw [Nat.add_comm]
    exact inferInstanceAs (SmoothOfRelativeDimension (1 + d) ((l ≫ q) ≫ (Y₀).ground))
  obtain ⟨U,hU,u,hu,f,hf,b,hb,hf'⟩ := smooth_coordinate (d := d + 1) p a
  have he : b ≫ u ≫ p = 𝟙 _ := by
    rw [← Category.assoc,hb,show p = (l ≫ q) ≫ (Y₀).ground from rfl,
      ← Category.assoc,← Category.assoc,ha,show v ≫ q = _ from hv]
    exact (P j).coordinates.ground_eq hx
  have hf₀ : f ≫ scalar (d + 1) = (u ≫ l) ≫ q ≫ (Y₀).ground := by
    rw [hf',Category.assoc]
    exact congrArg (u ≫ ·) (Category.assoc _ _ _)
  obtain ⟨A,_,h₁,h₂⟩ := LocalChart.exists_at hf₀ (by
    rw [← hf₀,hf']
    exact he : b ≫ (u ≫ l) ≫ q ≫ (Y₀).ground = 𝟙 _)
  exact ⟨_,hU,u ≫ l,inferInstance,A,A.read b,h₁,by rw [h₂,← Category.assoc,hb,ha]⟩
end Patch

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
