import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeMatrix

/-! A framed affine open in a family of unmarked stable curves of genus four. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.Hodge

universe u

open WP.Geometry.Prestable

structure Site where
  ring : CommRingCat.{0}
  family : StableMarkedCurveFamily (Spec ring) 4 0
  frame : Primal 4 family.prestable.projection

namespace Site
variable (a : Site)

abbrev projection := a.family.prestable.projection

theorem paired (j k : Fin 4) :
    a.frame.dualBasis j (a.frame k) = if k = j then 1 else 0 :=
  a.frame.dualBasis_apply_self _ _

theorem proper : IsProper a.projection := a.family.prestable.proper

theorem compact : CompactSpace ↥(a.family.prestable.curve) :=
  let _ := a.proper
  QuasiCompact.compactSpace_of_compactSpace a.projection

theorem separated : a.family.prestable.curve.IsSeparated :=
  let _ := a.proper
  ⟨by rw [← terminal.comp_from a.projection]; infer_instance⟩

end Site

/-- An affine overlap is tested using actual Cartesian arrows to the local families. -/
structure Leg {L : Type} [CommRing L] {Y : Scheme.{0}}
    (p : Y ⟶ Spec (CommRingCat.of L)) where
  site : Site
  alg : Algebra site.ring L
  flat : let _ := alg
         Module.Flat site.ring L
  arrow : Y ⟶ site.family.prestable.curve
  square : let _ := alg
           IsPullback arrow p site.projection (Spec.algebraMap site.ring L)

namespace Leg

variable {L : Type} [CommRing L] {Y : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of L)}

def basis (a : Leg p) : Primal 4 p := by
  let _ := a.alg
  let _ : Module.Flat a.site.ring L := a.flat
  let _ := a.site.compact
  let _ := a.site.separated
  exact move a.square a.site.frame

def matrix (a b : Leg p) : Matrix (Fin 4) (Fin 4) L := transition a.basis b.basis

theorem gluing (a b c : Leg p) :
    a.matrix a = 1 ∧ a.matrix b * b.matrix a = 1 ∧
    a.matrix b * b.matrix c = a.matrix c :=
  ⟨transition_self _, transition_inverse _ _, transition_triple _ _ _⟩

variable {M : Type} [CommRing M] [Algebra L M] [Module.Flat L M] {Z : Scheme.{0}}
    [CompactSpace Y] [IsAffineHom (pullback.diagonal (terminal.from Y))]
    {r : Z ⟶ Spec (CommRingCat.of M)} {f : Z ⟶ Y}
    (G : IsPullback f r p (Spec.algebraMap L M))

def restrict (G : IsPullback f r p (Spec.algebraMap L M)) (a : Leg p) : Leg r := by
  let _ := a.alg
  let _ : Module.Flat a.site.ring L := a.flat
  let _ : Algebra a.site.ring M := (algebraMap L M).comp (algebraMap a.site.ring L) |>.toAlgebra
  let _ : IsScalarTower a.site.ring L M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h : Module.Flat a.site.ring M := Module.Flat.trans a.site.ring L M
  refine ⟨a.site,inferInstance,h,f ≫ a.arrow,?_⟩
  have he := G.paste_horiz a.square
  rw [Spec.algebraMap,Spec.algebraMap,← Spec.map_comp,← CommRingCat.ofHom_comp] at he
  exact he

theorem basis_restrict (a : Leg p) : (a.restrict G).basis = move G a.basis := by
  let _ := a.alg
  let _ : Module.Flat a.site.ring L := a.flat
  let _ : Algebra a.site.ring M := (a.restrict G).alg
  let _ : Module.Flat a.site.ring M := (a.restrict G).flat
  let _ := a.site.compact
  let _ := a.site.separated
  exact (move_comp a.square G (a.restrict G).square rfl a.site.frame).symm

theorem matrix_restrict (a b : Leg p) :
    (a.restrict G).matrix (b.restrict G) = (a.matrix b).map (algebraMap L M) := by
  rw [matrix,basis_restrict,basis_restrict,transition_move]
  rfl

end Leg

end WP.AlgebraicGeometry.MarkedCurves.Hodge
