import Papers.WP.Proof.AlgebraicGeometry.ActualComplexUltrafilterProperLimit

/-! Convergence on an affine base gives the lower arrow of the valuative square. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Ultra

open Filter _root_.Topology

local notation:max "pt " R:max => Spec (CommRingCat.of R)

variable {I : Type} (l : Ultrafilter I) {X W Y : Scheme.{0}} (p : X ⟶ pt ℂ)

local notation "V" => (finite l : Type)
local notation "F" => FieldOf l

variable [IsAffine Y] (q : Y ⟶ pt ℂ)

theorem over_limit (a : I → Rational q) (v : Point Y)
    (h : PointLimit (fun i => (a i).val) (l : Filter I) v) :
    ∃ b : pt V ⟶ Y, b ≫ q = Spec.algebraMap ℂ V ∧
      residue l ≫ b = v ∧ inclusion l ≫ b = generic l q a := by
  let f := sample l (fun i => (a i).val)
  have hn (r : Γ(Y, ⊤)) : Near l (f r) (complexPointEval v r) :=
    near_coe.mpr (h r)
  let g := f.codRestrict (finite l) (fun r => ⟨_,hn r⟩)
  refine ⟨write g,?_,?_,?_⟩
  · apply (over_iff _ _ _).mpr
    rw [read_write]
    apply RingHom.ext
    intro z
    apply Subtype.ext
    exact Germ.coe_eq.mpr (Eventually.of_forall fun i => complexPointEval_scalar (a i).property z)
  · apply read_injective
    rw [residue,read_map,read_write]
    exact RingHom.ext fun r => (near_standard l (g r)).unique (hn r)
  · apply read_injective
    rw [inclusion,read_map,read_write,generic,read_write]
    rfl

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Ultra
