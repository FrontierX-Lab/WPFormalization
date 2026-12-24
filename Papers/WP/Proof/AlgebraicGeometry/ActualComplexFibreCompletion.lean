import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreProjection

/-! Positive linear coordinates for a submersion of real relative dimension two. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MeasureTheory Filter WP.Geometry.Cohomology
open scoped ENNReal NNReal Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
open WP.External.TopPairing Pieces

namespace FibrePatch



variable {d e : ℕ} (h : e = d + 1)

theorem split_base :
    ∃ I : RealModel d →L[ℝ] RealModel e, ∀ x, projection h (I x) = x := by
  have hs : Function.Surjective (projection h) :=
    fun x => ⟨coordinates h (x,0),projection_coordinates h (x,0)⟩
  obtain ⟨I,hI⟩ := (projection h).toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hs)
  exact ⟨I.toContinuousLinearMap,LinearMap.ext_iff.mp hI⟩

theorem complete_linear (L : RealModel e →L[ℝ] RealModel d) (hs : Function.Surjective L) :
    ∃ A : RealModel e →L[ℝ] RealModel e, A.det ≠ 0 ∧ ∀ y, projection h (A y) = L y := by
  let p := (projection h).toLinearMap
  let l := L.toLinearMap
  obtain ⟨I,hI⟩ := split_base h
  have hp : Function.Surjective p := fun x => ⟨I x,hI x⟩
  have hd : Module.finrank ℝ l.ker = Module.finrank ℝ p.ker := by
    have h₁ := l.finrank_range_add_finrank_ker
    have h₂ := p.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (show Function.Surjective l from hs)] at h₁
    rw [LinearMap.range_eq_top.mpr hp] at h₂
    exact Nat.add_left_cancel (h₁.trans h₂.symm)
  let J := LinearEquiv.ofFinrankEq _ _ hd
  obtain ⟨r,hr⟩ := l.ker.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr l.ker.subtype_injective)
  let A := I.toLinearMap.comp l + p.ker.subtype.comp (J.toLinearMap.comp r)
  have ha (x) : p (A x) = l x := by
    change p (I (l x) + (J (r x)).val) = _
    rw [map_add, show p (I (l x)) = l x from hI _,LinearMap.mem_ker.mp (J (r x)).property,
      add_zero]
  have hi : Function.Injective A := by
    apply (injective_iff_map_eq_zero A).mpr
    intro x hx
    have he : l x = 0 := by rw [← ha,hx,map_zero]
    let v : l.ker := ⟨x,he⟩
    have hv : r x = v := LinearMap.ext_iff.mp hr v
    change I (l x) + (J (r x)).val = 0 at hx
    rw [he,map_zero,zero_add,hv] at hx
    have hz : v = 0 := J.injective ((Subtype.ext hx).trans (map_zero J).symm)
    exact congrArg Subtype.val hz
  let B := LinearEquiv.ofBijective A ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
  exact ⟨A.toContinuousLinearMap,B.isUnit_det'.ne_zero,ha⟩
end FibrePatch

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
