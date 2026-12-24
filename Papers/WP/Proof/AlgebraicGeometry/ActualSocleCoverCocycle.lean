import Papers.WP.Proof.AlgebraicGeometry.ActualConicParameterMovement
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteCechDifferenceFromH1
import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedSocleDerivation
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineModuleNativeH1

/-! Lifting global functions along a one-dimensional square-zero thickening. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.MarkedCurves

namespace WP.AlgebraicGeometry.MarkedCurves.SocleCover

variable {X Y Z : Scheme.{0}} {U V W : X.Opens} {n : ℕ}

abbrev res (h : V ≤ U) : Γ(X, U) →+* Γ(X, V) :=
  (X.presheaf.map (homOfLE h).op).hom

theorem res_res (h : W ≤ V) (k : V ≤ U) (a : Γ(X, U)) :
    res h (res k a) = res (h.trans k) a := by
  change (X.presheaf.map (homOfLE k).op ≫ X.presheaf.map (homOfLE h).op) a = _
  rw [← Functor.map_comp]
  rfl

theorem app_res (f : Y ⟶ X) (h : V ≤ U) (a : Γ(X, U)) :
    f.app V (res h a) = res (f.preimage_mono h) (f.app U a) := by
  change (X.presheaf.map (homOfLE h).op ≫ f.app V) a = _
  rw [f.naturality]
  rfl

variable (j : Y ⟶ X) (E : Γ(X, ⊤))
  (hJ : ∀ (U : X.Opens), IsAffineOpen U → ∀ d : Γ(X, U),
    j.app U d = 0 ↔ res le_top E * d = 0)
  (O : Fin n → X.Opens) (hO : ∀ k, IsAffineOpen (O k))
  (a : ∀ k, Γ(X, O k)) (d : ∀ k l, Γ(X, O k ⊓ O l))
  (hd : ∀ k l, res le_top E * d k l =
    res inf_le_right (a l) - res inf_le_left (a k))

include hd in
theorem restrict_difference (k l : Fin n) (hk : W ≤ O k) (hl : W ≤ O l) :
    res le_top E * res (le_inf hk hl) (d k l) =
      res hl (a l) - res hk (a k) := by
  have h := congrArg (res (le_inf hk hl)) (hd k l)
  rw [map_mul, map_sub, res_res, res_res, res_res] at h
  exact h

include hO hd hJ in
theorem difference_cocycle [X.IsSeparated] :
    IsOpenCoverOneCocycle (structureAb Y) (fun k => j ⁻¹ᵁ O k)
      (fun k l => j.app _ (d k l)) := by
  intro k l m S hk hl hm
  let T := (O k ⊓ O l) ⊓ O m
  have hT : IsAffineOpen T := ((hO k).inf (hO l)).inf (hO m)
  have h : S ≤ j ⁻¹ᵁ T := le_inf (le_inf hk hl) hm
  have tk : T ≤ O k := inf_le_left.trans inf_le_left
  have tl : T ≤ O l := inf_le_left.trans inf_le_right
  have tm : T ≤ O m := inf_le_right
  have q : j.app T (res (le_inf tk tl) (d k l) + res (le_inf tl tm) (d l m) -
      res (le_inf tk tm) (d k m)) = 0 := by
    rw [hJ T hT, mul_sub, mul_add, restrict_difference E O a d hd _ _ tk tl,
      restrict_difference E O a d hd _ _ tl tm, restrict_difference E O a d hd _ _ tk tm]
    abel
  rw [map_sub, map_add, sub_eq_zero, app_res, app_res, app_res] at q
  have v := congrArg (res h) q
  rw [map_add, res_res, res_res, res_res] at v
  exact v

end WP.AlgebraicGeometry.MarkedCurves.SocleCover
