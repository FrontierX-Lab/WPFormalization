import Papers.WP.Proof.AlgebraicGeometry.ActualRationalChainOpenFibre

/-! Component stability of the five-marked two-conic product. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.ComponentStability
open WP.Geometry.ProjectiveNodeComponents WP.Geometry.NonzeroProjectiveLine
open WP.Geometry.ProjectiveLineSpecialPoints WP.Geometry.ProjectiveLineRigidity
open WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.ConicContraction

variable {X Y U V D : Scheme.{0}} {K : Type} [Field K]

variable {B : Scheme.{0}} (q : X ⟶ B)

/-- A strip is modelled on an open of a conic with a pair of polynomial charts
and an affine node chart. -/
structure Strip where
  source : Scheme.{0}
  target : Scheme.{0}
  outer : Scheme.{0}
  inner : Scheme.{0}
  centre : Scheme.{0}
  inclusion : source ⟶ X
  comparison : X ⟶ target
  ground : target ⟶ B
  pole : outer ⟶ target
  opposite : inner ⟶ target
  node : centre ⟶ target
  compat : comparison ≫ ground = q
  chart : IsOpenImmersion inclusion
  embeds : IsOpenImmersion (inclusion ≫ comparison)
  node_open : IsOpenImmersion node
  node_affine : IsAffine centre
  pole_open : IsOpenImmersion pole
  pole_irr : GeometricallyIrreducible (pole ≫ ground)
  opposite_irr : GeometricallyIrreducible (opposite ≫ ground)
  cover : ∀ t, t ∈ Set.range opposite ∨ t ∈ Set.range pole ∨ t ∈ Set.range node

variable {q}
attribute [local instance] Strip.chart Strip.embeds Strip.node_open Strip.node_affine
  Strip.pole_open Strip.pole_irr Strip.opposite_irr

def Strip.marked (A : Strip q) : Set X :=
  Set.range A.inclusion ∩ A.comparison ⁻¹' Set.range A.pole

theorem Strip.open_marked (A : Strip q) : IsOpen A.marked :=
  A.inclusion.isOpenEmbedding.isOpen_range.inter
    (A.pole.isOpenEmbedding.isOpen_range.preimage A.comparison.continuous)

theorem Strip.hit [IsAlgClosed K] (A : Strip q) (y : Spec (CommRingCat.of K) ⟶ B)
    [IsReduced (pullback q y)] (h : PrestableFieldFibre (pullback.snd q y) 0)
    (T : Set X) (ht : T = A.comparison ⁻¹' Set.range A.opposite)
    (hc : ∀ x, x ∈ Set.range A.inclusion ∨ x ∈ T)
    (Z : IrreducibleComponent (pullback q y))
    (hz : ∀ x ∈ Z.val, x ∉ (pullback.fst q y) ⁻¹' T) :
    (Z.val ∩ ((pullback.fst q y) ⁻¹' A.marked)).Nonempty := by
  refine side_hits q y h A.inclusion A.comparison A.node A.pole T hc ?_ Z hz
  intro x
  rw [ht]
  exact A.cover (A.comparison x)

theorem strips_stable (F : PointedPrestableFamily B 0 5)
    (A D' : Strip F.projection)
    (ha : Set.range D'.inclusion = A.comparison ⁻¹' Set.range A.opposite)
    (hb : Set.range A.inclusion = D'.comparison ⁻¹' Set.range D'.opposite)
    (hc : ∀ x, x ∈ Set.range A.inclusion ∨ x ∈ Set.range D'.inclusion)
    (h₀ : ∀ t, F.marks 0 t ∈ A.marked) (h₁ : ∀ t, F.marks 1 t ∈ A.marked)
    (h₂ : ∀ t, F.marks 2 t ∈ Set.range A.inclusion ∩ Set.range D'.inclusion)
    (h₃ : ∀ t, F.marks 3 t ∈ D'.marked) (h₄ : ∀ t, F.marks 4 t ∈ D'.marked) :
    HasFiniteGeometricAutomorphisms F := by
  intro L _ _ y
  have := actualPointedPrestableGeometricFibre_isReduced F y
  have := actualPointedPrestableGeometricFibre_connectedSpace F y
  have hf := F.geometricFibres L y
  have : Finite (IrreducibleComponent (pullback F.projection y)) :=
    (actual_prestable_fibre_finite_componentOverlaps hf).1
  let z := IsLocalRing.closedPoint L
  let f := pullback.fst F.projection y
  apply finite_of_triples _ hf _ (actualPointedPrestableGeometricFibre_section F y)
  refine chain_open_triples _ z (fibre_mark_injective F y z)
    (f ⁻¹' Set.range A.inclusion) (f ⁻¹' Set.range D'.inclusion)
    (f ⁻¹' A.marked) (f ⁻¹' D'.marked)
    (A.inclusion.isOpenEmbedding.isOpen_range.preimage f.continuous)
    (D'.inclusion.isOpenEmbedding.isOpen_range.preimage f.continuous)
    (A.open_marked.preimage f.continuous) (D'.open_marked.preimage f.continuous)
    (preirreducible_strip A.ground _ y A.inclusion A.comparison A.compat A.pole)
    (preirreducible_strip D'.ground _ y D'.inclusion D'.comparison D'.compat D'.pole)
    ?_ (fun _ h => h.1) (fun _ h => h.1) (fun x => hc (f x))
    ?_ ?_ ?_ ?_ ?_ (A.hit y hf _ ha hc) (D'.hit y hf _ hb fun x => (hc x).symm)
  · rw [ha]
    exact preirreducible_strip A.ground _ y A.inclusion A.comparison A.compat A.opposite
  · exact show f _ ∈ A.marked from (fibre_mark_location F y z 0).symm ▸ h₀ (y z)
  · exact show f _ ∈ A.marked from (fibre_mark_location F y z 1).symm ▸ h₁ (y z)
  · change pullback.fst F.projection y (fibreMarks F y 2 z) ∈
      Set.range A.inclusion ∩ Set.range D'.inclusion
    rw [fibre_mark_location]
    exact h₂ _
  · exact show f _ ∈ D'.marked from (fibre_mark_location F y z 3).symm ▸ h₃ (y z)
  exact show f _ ∈ D'.marked from (fibre_mark_location F y z 4).symm ▸ h₄ (y z)

end WP.AlgebraicGeometry.MarkedCurves.ConicContraction
