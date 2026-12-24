import Papers.WP.Proof.AlgebraicGeometry.ActualDelignePencilFibre

/-! A non-zero-divisor on the pencil chart gives cancellation on
arbitrary opens of every frame, by flat affine restriction. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.GroundSections WP.AlgebraicGeometry.CurveGenus
open scoped DirectSum

open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.ProjectiveLineSpecialPoints WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Split

local notation:max "pt " K:max => Spec (CommRingCat.of K)

variable {K : Type} [Field K] {X : Scheme.{0}} {ι : Type}
    (q : X ⟶ pt K) (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))

variable {U V T : X.Opens}

private theorem flat_res (h : V ≤ U) (hV : IsAffineOpen V) (hU : IsAffineOpen U) :
    (X.presheaf.map (homOfLE h).op).hom.Flat := by
  have h' : V ≤ (𝟙 X) ⁻¹ᵁ U := h
  simpa [Scheme.Hom.appLE] using Scheme.Hom.flat_appLE (𝟙 X) hU hV h'

set_option maxHeartbeats 750000 in
-- The restricted coefficient uses the literal sheaf action.
theorem regular_res (hU : IsAffineOpen U) (hV : IsAffineOpen V) (i : V ≤ U)
    (z : Γ(X, U)) (hz : IsLeftRegular z) :
    IsLeftRegular (openCoefficientRestriction i z) := by
  let R := Γ(X,U)
  let S := Γ(X,V)
  let : Algebra R S := (openCoefficientRestriction i).toAlgebra
  let : Module.Flat R S :=
    (RingHom.flat_algebraMap_iff (R := R) (S := S)).mp (flat_res i hV hU)
  have hReg : IsRegular z := ⟨hz,hz.right_of_commute (fun _ => Commute.all _ _)⟩
  exact fun _ _ h => Module.Flat.isSMulRegular_of_isRegular (M := S) hReg h

private theorem local_inj (hU : IsAffineOpen U) (h : T ≤ U) (z : Γ(X,U))
    (a b : Γ(X,T)) (he : openCoefficientRestriction h z * a =
      openCoefficientRestriction h z * b) (x : X) (hx : x ∈ T) (hV : IsAffineOpen V)
    (h' : V ≤ U) (hxV : x ∈ V) (hz : IsLeftRegular (openCoefficientRestriction h' z)) :
    ∃ (W : X.Opens) (i : W ≤ T), x ∈ W ∧
      openCoefficientRestriction i a = openCoefficientRestriction i b := by
  obtain ⟨f, hf, hxf⟩ := hU.exists_basicOpen_le (V := T ⊓ V) ⟨x,hx,hxV⟩ (h hx)
  let i := hf.trans inf_le_left
  let j := hf.trans inf_le_right
  refine ⟨_, i, hxf, ?_⟩
  have hl := regular_res hV (hU.basicOpen f) j _ hz
  rw [← RingHom.comp_apply, ← openCoefficientRestriction_trans] at hl
  have he' := congrArg (openCoefficientRestriction i) he
  rw [map_mul, map_mul, ← RingHom.comp_apply, ← openCoefficientRestriction_trans] at he'
  exact hl he'

theorem extend_regular (hU : IsAffineOpen U) (b z : Γ(X,U))
    (h : U ≤ X.basicOpen b ⊔ X.basicOpen z)
    (hz : IsLeftRegular (openCoefficientRestriction (X.basicOpen_le b) z)) (i : T ≤ U) :
    IsLeftRegular (openCoefficientRestriction i z) := by
  intro a c he
  apply X.IsSheaf.section_ext
  intro x hx
  rcases h (i hx) with hb | hd
  · exact local_inj hU i z a c he x hx (hU.basicOpen b) (X.basicOpen_le b) hb hz
  · exact local_inj hU i z a c he x hx (hU.basicOpen z) (X.basicOpen_le z) hd
      (X.toRingedSpace.isUnit_res_basicOpen z).isRegular.left

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split
