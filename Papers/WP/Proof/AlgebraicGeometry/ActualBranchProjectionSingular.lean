import Papers.WP.Proof.AlgebraicGeometry.ActualBranchProjectionSpecialNode

/-! The centre of a nodal coordinate window misses every marked section. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover


open WP.AlgebraicGeometry.UniversalSmoothing WP.Geometry.NodeAlgebra
open NodeLaurent Polynomial IsLocalRing
open SepTree SepTree.AxisChart
open scoped WP.AlgebraicGeometry.UniversalSmoothing.BaseChange

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {T : Scheme.{0}}
    {p : T ⟶ Spec (CommRingCat.of R)} {x : T}
    [IsLocalRing R] {d : R}

local notation "k" => ResidueField R
local notation "ι" => Spec.map (CommRingCat.ofHom (residue R))

theorem Window.node_singular (W : Window p x (NodeRing R d))
    (hx : nodeX d ∈ W.centre.asIdeal) (hy : nodeY d ∈ W.centre.asIdeal)
    (h : p x = closedPoint R)
    (z : ↥(pullback p (ι))) (hz : pullback.fst p (ι) z = x) :
    ¬ SmoothAt (pullback.snd p (ι)) z := by
  obtain ⟨u, hu, ho⟩ := origin_change d W.centre (W.centre_base.trans h) hx hy
  have : IsClosedImmersion (ι) := IsClosedImmersion.spec_of_surjective _ residue_surjective
  let i := pullback.fst W.coord u
  let v := pullback.snd W.coord u
  let g := nodeGround (k)
  let j := i ≫ W.inc
  let q := v ≫ g
  have H : IsPullback i q (W.inc ≫ p) (ι) := by
    rw [W.base]
    exact (IsPullback.of_hasPullback W.coord u).paste_vert hu
  let w : pullback W.coord u ⟶ pullback p (ι) := pullback.lift j q
    ((Category.assoc _ _ _).trans H.w)
  have hw : IsPullback i w W.inc (pullback.fst p (ι)) := by
    refine IsPullback.of_bot ?_ (pullback.lift_fst _ _ _).symm (.of_hasPullback _ _)
    rw [show w ≫ pullback.snd p (ι) = q from pullback.lift_snd _ _ _]
    exact H
  obtain ⟨t, ht, ht'⟩ := Scheme.exists_preimage_of_isPullback
    (IsPullback.of_hasPullback W.coord u) W.point (nodeOrigin (k)) ho.symm
  have he : w t = z := by
    apply (pullback.fst p (ι)).isEmbedding.injective
    change (w ≫ pullback.fst _ _) t = _
    rw [show w ≫ pullback.fst _ _ = j from pullback.lift_fst _ _ _, hz]
    change W.inc (i t) = x
    rw [show i t = _ from ht, W.atPoint]
  intro hs
  have : IsOpenImmersion w := MorphismProperty.of_isPullback hw W.inc_open
  have hv := actualSmoothAt_etaleLift (pullback.snd p (ι)) w (x := t) (he.symm ▸ hs)
  rw [show w ≫ pullback.snd _ _ = q from pullback.lift_snd _ _ _] at hv
  have : LocallyOfFiniteType g := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    (RingHom.finiteType_algebraMap.mpr inferInstance)
  have hh := actualSmoothAt_of_etaleLift g v t hv
  exact actualSplitNodeOrigin_not_smoothAt (k) (ht' ▸ hh)

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
