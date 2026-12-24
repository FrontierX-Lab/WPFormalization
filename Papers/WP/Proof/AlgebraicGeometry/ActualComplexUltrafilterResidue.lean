import Papers.WP.Proof.AlgebraicGeometry.ActualComplexUltrafilterValuation

/-! Residue of a bounded germ and the constant section. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter Topology

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Ultra

variable {I : Type} (l : Ultrafilter I)


def constant : ℂ →+* ↥(finite l) where
  toFun z := ⟨(fun _ : I => z), z, near_coe.mpr tendsto_const_nhds⟩
  map_zero' := Subtype.ext Germ.coe_zero
  map_one' := Subtype.ext Germ.coe_one
  map_add' a b := Subtype.ext (Germ.coe_add (fun _ => a) (fun _ => b))
  map_mul' a b := Subtype.ext (Germ.coe_mul (fun _ => a) (fun _ => b))

def standard : ↥(finite l) →+* ℂ where
  toFun x := x.property.choose
  map_zero' := Near.unique (Exists.choose_spec (0 : ↥(finite l)).property)
    ⟨0,Germ.coe_zero,tendsto_const_nhds⟩
  map_one' := Near.unique (Exists.choose_spec (1 : ↥(finite l)).property)
    ⟨1,Germ.coe_one,tendsto_const_nhds⟩
  map_add' a b := Near.unique (Exists.choose_spec (a + b).property)
    (Near.add (Exists.choose_spec a.property) (Exists.choose_spec b.property))
  map_mul' a b := Near.unique (Exists.choose_spec (a * b).property)
    (Near.mul (Exists.choose_spec a.property) (Exists.choose_spec b.property))

theorem near_standard (x : ↥(finite l)) : Near l x.val (standard l x) :=
  Exists.choose_spec x.property

theorem standard_const (z : ℂ) : standard l (constant l z) = z :=
  (near_standard l _).unique (near_coe.mpr tendsto_const_nhds)

instance : Algebra ℂ ↥(finite l) := (constant l).toAlgebra

instance : Algebra ℂ (FieldOf l) := ((finite l).subtype.comp (constant l)).toAlgebra

theorem map_ground (z : ℂ) : algebraMap ℂ (FieldOf l) z =
    ((fun _ : I => z) : FieldOf l) := rfl


end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Ultra
