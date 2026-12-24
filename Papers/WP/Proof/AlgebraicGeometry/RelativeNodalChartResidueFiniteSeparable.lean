import Mathlib.FieldTheory.SeparableDegree
import Papers.WP.Proof.AlgebraicGeometry.RelativeEtaleResidueExtension
import Papers.WP.Proof.AlgebraicGeometry.RelativeNodalChartRationalFieldPullback

/-! The ground extension at the actual node-chart point is finite separable. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory IsLocalRing
open WP.Geometry.NodeAlgebra WP.Geometry.Prestable

namespace WP.AlgebraicGeometry

variable {K : Type} [Field K] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of K)} {x : X}

/-- The original chart point's field map is the residue of its actual ground-stalk map. -/
theorem nodeChartResidueGround_eq_residue (c : NodeNeighbourhood q x) :
    nodeChartResidueGround c = (residue (c.U.presheaf.stalk c.point)).comp
      (groundStalkScalar (c.toCurve ≫ q) c.point) := by
  have h : Spec.preimage (c.U.fromSpecResidueField c.point ≫ c.toCurve ≫ q) =
      Spec.preimage (c.U.fromSpecStalk c.point ≫ (c.toCurve ≫ q)) ≫ c.U.residue c.point := by
    apply Spec.map_inj.mp
    rw [Spec.map_preimage, Spec.map_comp, Spec.map_preimage, Scheme.fromSpecResidueField, Category.assoc]
  exact congrArg CommRingCat.Hom.hom h

private def nodeOriginRationalPoint (K : Type) [Field K] : Spec (CommRingCat.of K) ⟶ NodeModel K :=
  Spec.map (CommRingCat.ofHom (nodeResidue K).toRingHom)

private theorem nodeOriginRationalPoint_ground (K : Type) [Field K] :
    nodeOriginRationalPoint K ≫ nodeGround K = 𝟙 (Spec (CommRingCat.of K)) := by
  have h : CommRingCat.ofHom (algebraMap K (CoordinateRing K)) ≫
      CommRingCat.ofHom (nodeResidue K).toRingHom = 𝟙 (CommRingCat.of K) := by
    ext r
    exact (nodeResidue K).commutes r
  rw [nodeOriginRationalPoint, nodeGround, ← Spec.map_comp, h, Spec.map_id]

private theorem nodeOriginRationalPoint_point (K : Type) [Field K] :
    nodeOriginRationalPoint K (closedPoint K) = nodeOrigin K := by
  apply PrimeSpectrum.ext
  change (maximalIdeal K).comap (nodeResidue K).toRingHom = RingHom.ker (nodeResidue K).toRingHom
  rw [maximalIdeal_eq_bot, RingHom.ker_eq_comap_bot]

private theorem finiteSeparable_through_surjective {E L : Type} [Field E] [Field L] [Algebra E L]
    [Module.Finite E L] [Algebra.IsSeparable E L] (f : K →+* E) (hf : Function.Surjective f) :
    letI : Algebra K L := ((algebraMap E L).comp f).toAlgebra
    Module.Finite K L ∧ Algebra.IsSeparable K L := by
  let : Algebra K E := f.toAlgebra
  let : Algebra K L := ((algebraMap E L).comp f).toAlgebra
  let : IsScalarTower K E L := IsScalarTower.of_algebraMap_eq' rfl
  let : Module.Finite K E := Module.Finite.of_surjective (Algebra.ofId K E).toLinearMap hf
  let : Algebra.IsSeparable K E := ⟨fun x => by
    obtain ⟨r, rfl⟩ := hf x
    exact isSeparable_algebraMap r⟩
  exact ⟨Module.Finite.trans E L, Algebra.IsSeparable.trans K E L⟩

/-- The actual finite separable extension of the ground field of a node chart is its own residue field. -/
theorem nodeChartResidueGround_finiteSeparable (c : NodeNeighbourhood q x) :
    let L := c.U.residueField c.point
    letI : Algebra K L := (nodeChartResidueGround c).toAlgebra
    Module.Finite K L ∧ Algebra.IsSeparable K L := by
  intro L
  let y := c.toNode c.point
  let R := (NodeModel K).presheaf.stalk y
  let B := c.U.presheaf.stalk c.point
  let g := (c.toNode.stalkMap c.point).hom
  let ground := (residue R).comp (groundStalkScalar (nodeGround K) y)
  have hGround : Function.Surjective ground := by
    change Function.Surjective ((residue ((NodeModel K).presheaf.stalk y)).comp (groundStalkScalar (nodeGround K) y))
    rw [show y = nodeOrigin K from c.origin_point, ← nodeOriginRationalPoint_point K]
    exact (groundRationalPoint_residue_bijective (nodeGround K) (nodeOriginRationalPoint K)
      (nodeOriginRationalPoint_ground K)).2
  let : Algebra R B := g.toAlgebra
  let : IsLocalHom (algebraMap R B) := inferInstanceAs (IsLocalHom g)
  let : Etale c.toNode := c.nodeEtale
  obtain ⟨hFin, hSep⟩ := etaleStalkResidue_finiteSeparable c.toNode c.point
  let : Module.Finite (ResidueField R) (ResidueField B) := hFin
  let : Algebra.IsSeparable (ResidueField R) (ResidueField B) := hSep
  have hmap : algebraMap (ResidueField R) (ResidueField B) = ResidueField.map (algebraMap R B) := by
    apply Ideal.Quotient.ringHom_ext
    ext r
    rfl
  have hTower : (algebraMap (ResidueField R) (ResidueField B)).comp ground = nodeChartResidueGround c := by
    rw [hmap, nodeChartResidueGround_eq_residue, c.ground_square, ← groundStalkScalar_natural]
    change (ResidueField.map g).comp ((residue R).comp (groundStalkScalar (nodeGround K) y)) = _
    rw [← RingHom.comp_assoc, ResidueField.map_comp_residue, RingHom.comp_assoc]
  have H := finiteSeparable_through_surjective (L := ResidueField B) ground hGround
  rw [hTower] at H
  exact H

end WP.AlgebraicGeometry
