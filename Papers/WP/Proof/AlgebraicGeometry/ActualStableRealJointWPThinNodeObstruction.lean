import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinEtaleSheet
import Papers.WP.Proof.AlgebraicGeometry.ActualIndependentNodeBranches
import Papers.WP.Proof.AlgebraicGeometry.ActualIndependentNodeSmoothTest

/-! The two first-order axes give an obstructed joint lift at the origin. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
open scoped Topology

open WP.Geometry.Prestable WP.Geometry.NodeAlgebra
open WP.AlgebraicGeometry.UniversalSmoothing WP.AlgebraicGeometry.UniversalSmoothing.NodeTensor
open WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Sheet

open Smoothing Forget.Fibre.Jet Polynomial PencilSlice

abbrev thick := TrivSqZeroExt dual dual
abbrev crossed := TrivSqZeroExt ℂ (ℂ × ℂ)

def projection : thick →+* crossed where
  toFun a := (a.fst.fst,a.fst.snd,a.snd.fst)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' a b := by
    apply TrivSqZeroExt.ext
    · rfl
    apply Prod.ext
    · rfl
    · simp [TrivSqZeroExt.snd_mul]

theorem projection_onto : Function.Surjective projection :=
  fun x => ⟨((x.fst,x.snd.1),x.snd.2,0),rfl⟩

theorem ker_nil {A B : Type} [CommRing A] [CommRing B] (q : A →+* B)
    (h : ∀ a, q a = 0 → ∀ b, q b = 0 → a * b = 0) : IsNilpotent (RingHom.ker q) := by
  refine ⟨2,?_⟩
  change RingHom.ker q ^ 2 = ⊥
  rw [pow_two,eq_bot_iff]
  exact Ideal.mul_le.mpr h

theorem projection_nil : IsNilpotent (RingHom.ker projection) := by
  apply ker_nil
  intro a ha b hb
  have he (x : thick) (hx : projection x = 0) : x.fst = 0 :=
    TrivSqZeroExt.ext (congrArg (fun z : crossed => z.fst) hx)
      (congrArg (fun z : crossed => z.snd.1) hx)
  change a * b = 0
  exact TrivSqZeroExt.ext (by simp [he _ ha]) (by simp [he _ ha,he _ hb])

theorem incompatible_axes (x y : thick) (hx : projection x = (0, 1, 0))
    (hy : projection y = (0, 0, 1)) : x * y ≠ 0 := by
  intro he
  have hx₁ : x.fst.fst = 0 := congrArg TrivSqZeroExt.fst hx
  have hx₂ : x.fst.snd = 1 := congrArg (fun z : crossed => z.snd.1) hx
  have hy₁ : y.fst.fst = 0 := congrArg TrivSqZeroExt.fst hy
  have hy₂ : y.fst.snd = 0 := congrArg (fun z : crossed => z.snd.1) hy
  have hy₃ : y.snd.fst = 1 := congrArg (fun z : crossed => z.snd.2) hy
  have h := congrArg (fun z : thick => z.snd.snd) he
  simp [TrivSqZeroExt.snd_mul,hx₁,hx₂,hy₁,hy₂,hy₃] at h

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Sheet
