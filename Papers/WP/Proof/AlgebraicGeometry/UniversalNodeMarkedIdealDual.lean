import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeMarkedSyzygies
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Algebra.Module.FinitePresentation

/-! The actual module dual of the section ideal presented by its two coordinate values. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Polynomial WP.Geometry.NodeAlgebra
open scoped Polynomial.Bivariate

namespace WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

variable {B : Type*} [CommRing B] (u v : B)

local instance originalRingCommRing : CommRing (OriginalRing u v) :=
  inferInstanceAs (CommRing (NodeTensor.CoordinateRing B (u * v)))

/-- The augmentation ideal of the actual chosen section. -/
abbrev MarkedNodeIdeal := RingHom.ker (originalMark u v).toRingHom

def firstMarkGenerator : MarkedNodeIdeal u v :=
  ⟨firstMarkEquation u v, by rw [MarkedNodeIdeal, markIdeal_eq]; exact Ideal.subset_span (by simp)⟩

def secondMarkGenerator : MarkedNodeIdeal u v :=
  ⟨secondMarkEquation u v, by rw [MarkedNodeIdeal, markIdeal_eq]; exact Ideal.subset_span (by simp)⟩

private def generatorMap :
    OriginalRing u v × OriginalRing u v →ₗ[OriginalRing u v] MarkedNodeIdeal u v where
  toFun p := p.1 • firstMarkGenerator u v + p.2 • secondMarkGenerator u v
  map_add' p q := by simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
  map_smul' r p := by simp [smul_add, smul_smul, smul_eq_mul]

private theorem generatorMap_surjective : Function.Surjective (generatorMap u v) := by
  intro z
  have hz := z.property
  change (z : OriginalRing u v) ∈ RingHom.ker (originalMark u v).toRingHom at hz
  rw [markIdeal_eq] at hz
  obtain ⟨r,s,h⟩ := Ideal.mem_span_pair.mp hz
  exact ⟨⟨r,s⟩, Subtype.ext h⟩

private def coefficientPairing (a b : OriginalRing u v) :
    OriginalRing u v × OriginalRing u v →ₗ[OriginalRing u v] OriginalRing u v where
  toFun p := p.1 * a + p.2 * b
  map_add' p q := by simp only [Prod.fst_add, Prod.snd_add]; ring
  map_smul' r p := by simp [smul_eq_mul]; ring

/-- On the literal node, the two coordinate values of a dual section obey only the
two actual marked-ideal relations. -/
theorem markedNodeIdealDual_exists_unique (a b : OriginalRing u v)
    (h₁ : nodeQuotient u v (Polynomial.C (Polynomial.C v)) * a +
      nodeQuotient u v (innerX B) * b = 0)
    (h₂ : secondMarkEquation u v * a - firstMarkEquation u v * b = 0) :
    ∃! F : MarkedNodeIdeal u v →ₗ[OriginalRing u v] OriginalRing u v,
      F (firstMarkGenerator u v) = a ∧ F (secondMarkGenerator u v) = b := by
  let g := generatorMap u v
  let e := g.quotKerEquivOfSurjective (generatorMap_surjective u v)
  let l := coefficientPairing u v a b
  have hKer : LinearMap.ker g ≤ LinearMap.ker l := by
    rintro ⟨p,q⟩ hp
    have hpq : p * firstMarkEquation u v + q * secondMarkEquation u v = 0 :=
      congrArg Subtype.val (LinearMap.mem_ker.mp hp)
    obtain ⟨r,s,hr,hs⟩ := markedNodeSyzygies_generate u v p q hpq
    change p * a + q * b = 0
    rw [hr,hs]
    linear_combination r*h₁+s*h₂
  let F := ((LinearMap.ker g).liftQ l hKer).comp e.symm.toLinearMap
  have hF (p : OriginalRing u v × OriginalRing u v) : F (g p) = l p := by
    change (LinearMap.ker g).liftQ l hKer (e.symm (g p)) = l p
    rw [LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply]
  have hLeft : g (1,0) = firstMarkGenerator u v := by
    change (1 : OriginalRing u v) • firstMarkGenerator u v +
      (0 : OriginalRing u v) • secondMarkGenerator u v = firstMarkGenerator u v
    simp
  have hRight : g (0,1) = secondMarkGenerator u v := by
    change (0 : OriginalRing u v) • firstMarkGenerator u v +
      (1 : OriginalRing u v) • secondMarkGenerator u v = secondMarkGenerator u v
    simp
  have hFa : F (firstMarkGenerator u v) = a := by
    rw [← hLeft, hF]
    change 1*a+0*b = a
    simp
  have hFb : F (secondMarkGenerator u v) = b := by
    rw [← hRight, hF]
    change 0*a+1*b = b
    simp
  refine ⟨F,⟨hFa,hFb⟩,fun H hH => ?_⟩
  ext z
  obtain ⟨⟨p,q⟩,rfl⟩ := generatorMap_surjective u v z
  change H (p • firstMarkGenerator u v + q • secondMarkGenerator u v) = F (g (p,q))
  rw [hF,map_add,map_smul,map_smul,hH.1,hH.2]
  rfl

/-- The original marked ideal is finitely presented over the original node ring. -/
theorem markedNodeIdeal_finitePresentation :
    Module.FinitePresentation (OriginalRing u v) (MarkedNodeIdeal u v) := by
  let A := OriginalRing u v
  let p : A × A := (nodeQuotient u v (Polynomial.C (Polynomial.C v)), nodeQuotient u v (innerX B))
  let q : A × A := (secondMarkEquation u v, -firstMarkEquation u v)
  have hKer : LinearMap.ker (generatorMap u v) = Submodule.span A {p,q} := by
    apply le_antisymm
    · rintro ⟨r,s⟩ hz
      have h : r*firstMarkEquation u v+s*secondMarkEquation u v = 0 :=
        congrArg Subtype.val (LinearMap.mem_ker.mp hz)
      obtain ⟨a,b,ha,hb⟩ := markedNodeSyzygies_generate u v r s h
      apply Submodule.mem_span_pair.mpr
      refine ⟨a,b,Prod.ext ?_ ?_⟩
      · exact ha.symm
      · change a * nodeQuotient u v (innerX B) + b*(-firstMarkEquation u v) = s
        rw [hb]
        ring
    · apply Submodule.span_le.mpr
      rintro z (hz | hz)
      · rw [hz]
        apply LinearMap.mem_ker.mpr
        exact Subtype.ext (markEquation_relation_x u v)
      · rw [hz]
        apply LinearMap.mem_ker.mpr
        apply Subtype.ext
        change secondMarkEquation u v * firstMarkEquation u v +
          (-firstMarkEquation u v)*secondMarkEquation u v = 0
        ring
  apply Module.finitePresentation_of_surjective (generatorMap u v) (generatorMap_surjective u v)
  rw [hKer]
  exact Submodule.fg_span ((Set.finite_singleton q).insert p)

end WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
