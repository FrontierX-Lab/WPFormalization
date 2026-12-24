import Papers.WP.Proof.AlgebraicGeometry.ActualSmoothAtEtaleDescent
import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedEtaleExpansionFieldFibres
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! The original field-fibre nodality condition on actual étale source charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.Geometry.Prestable

/-- The common actual node leg composes with an étale source chart, and
the smooth alternative descends at the lifted point. -/
theorem actualNodalPoint_of_etaleLift {K : Type} [Field K] {X Z : Scheme.{0}}
    (q : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType q]
    (j : Z ⟶ X) [Etale j] (z : Z)
    (h : SmoothAt (j ≫ q) z ∨ Nonempty (NodeNeighbourhood (j ≫ q) z)) :
    SmoothAt q (j z) ∨ Nonempty (NodeNeighbourhood q (j z)) := by
  rcases h with hs | hn
  · exact Or.inl (actualSmoothAt_of_etaleLift q j z hs)
  · obtain ⟨c⟩ := hn
    let : Etale c.toCurve := c.curveEtale
    let : Etale c.toNode := c.nodeEtale
    exact Or.inr ⟨{
      U := c.U
      toCurve := c.toCurve ≫ j
      toNode := c.toNode
      point := c.point
      curve_point := by rw [Scheme.Hom.comp_apply, c.curve_point]
      origin_point := c.origin_point
      ground_square := by simpa only [Category.assoc] using c.ground_square
    }⟩

/-- Field nodality persists after an actual étale change of the source. -/
theorem actualNodalFieldFibres_precompEtale {X Y Z : Scheme.{0}} (f : X ⟶ Y) (j : Z ⟶ X) [Etale j]
    (H : ∀ (K : Type) [Field K] (v : Spec (CommRingCat.of K) ⟶ Y), AtWorstNodal (pullback.snd f v))
    {K : Type} [Field K] (v : Spec (CommRingCat.of K) ⟶ Y) :
    AtWorstNodal (pullback.snd (j ≫ f) v) := by
  let h := (IsPullback.of_hasPullback f v).flip
  let h' := (IsPullback.of_hasPullback (j ≫ f) v).flip
  let g := h.lift (pullback.snd (j ≫ f) v) (pullback.fst (j ≫ f) v ≫ j)
    (by rw [h'.w, Category.assoc])
  have hCart : IsPullback (pullback.fst (j ≫ f) v) g j (pullback.fst f v) :=
    (h'.of_right' h).flip
  let : Etale g := MorphismProperty.of_isPullback (P := @Etale) hCart inferInstance
  have hg : g ≫ pullback.snd f v = pullback.snd (j ≫ f) v := h.lift_fst _ _ _
  rw [← hg]
  exact atWorstNodal_comp_etale g _ (H K v)

/-- All of the original actual field fibres are nodal if they are nodal on
actual étale charts through each point of the family. -/
theorem actualNodalFieldFibres_of_pointwiseEtaleCharts {X Y : Scheme.{0}} (f : X ⟶ Y)
    [LocallyOfFiniteType f]
    (H : ∀ x : X, ∃ (Q : Scheme.{0}) (j : Q ⟶ X) (z : Q), j z = x ∧ Etale j ∧
      ∀ (K : Type) [Field K] (v : Spec (CommRingCat.of K) ⟶ Y),
        AtWorstNodal (pullback.snd (j ≫ f) v))
    (K : Type) [Field K] (v : Spec (CommRingCat.of K) ⟶ Y) :
    AtWorstNodal (pullback.snd f v) := by
  intro x
  obtain ⟨Q, j, z, hz, hj, hNodal⟩ := H (pullback.fst f v x)
  let h := (IsPullback.of_hasPullback f v).flip
  let h' := (IsPullback.of_hasPullback (j ≫ f) v).flip
  let g := h.lift (pullback.snd (j ≫ f) v) (pullback.fst (j ≫ f) v ≫ j)
    (by rw [h'.w, Category.assoc])
  have hCart : IsPullback (pullback.fst (j ≫ f) v) g j (pullback.fst f v) :=
    (h'.of_right' h).flip
  let : Etale g := MorphismProperty.of_isPullback (P := @Etale) hCart hj
  have hg : g ≫ pullback.snd f v = pullback.snd (j ≫ f) v := h.lift_fst _ _ _
  obtain ⟨w, _, hw⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := j) (g := pullback.fst f v) z x hz
  let u := hCart.isoPullback.inv w
  have hu : g u = x := by
    change (hCart.isoPullback.inv ≫ g) w = x
    rw [hCart.isoPullback_inv_snd]
    exact hw
  have hn : AtWorstNodal (g ≫ pullback.snd f v) := hg.symm ▸ hNodal K v
  exact hu ▸ actualNodalPoint_of_etaleLift (pullback.snd f v) g u (hn u)

end WP.Geometry.Prestable
