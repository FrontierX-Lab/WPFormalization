import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedIdealProjNodalChart
import Papers.WP.Proof.AlgebraicGeometry.RelativeMarkedCommonEtaleIdeal
import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-! The actual global Proj comparison on a common affine étale neighbourhood of the original mark. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X : Scheme.{0}} [IsLocallyNoetherian X] [IsAffineHom (pullback.diagonal (terminal.from X))]
  (I : X.IdealSheafData) (U : X.affineOpens)
variable {B : Type} [CommRing B] (u v : B)

local instance originalMarkedChartNodeRing : CommRing (OriginalRing u v) :=
  inferInstanceAs (CommRing (UniversalSmoothing.NodeTensor.CoordinateRing B (u * v)))

private abbrev R := Γ(X, U.val)

variable [Algebra B (R U)] {S : Type} [CommRing S] [Algebra B S] [IsNoetherianRing S]

private theorem etale_isFormallyEtale {A D : Type} [CommRing A] [CommRing D]
    (f : A →+* D) (h : f.Etale) : f.FormallyEtale := by
  let : Algebra A D := f.toAlgebra
  let : Algebra.Etale A D := h
  exact show Algebra.FormallyEtale A D from inferInstance

omit [IsNoetherianRing S] in
private theorem localize_twice_etale (d : S) (c : Localization.Away d) :
    ((algebraMap (Localization.Away d) (Localization.Away c)).comp
      (algebraMap S (Localization.Away d))).Etale :=
  RingHom.Etale.stableUnderComposition _ _
    (RingHom.etale_algebraMap.mpr (Algebra.Etale.of_isLocalizationAway d))
    (RingHom.etale_algebraMap.mpr (Algebra.Etale.of_isLocalizationAway c))

/-- The actual marking-ideal Proj and the original nodal expansion agree over a
common affine étale neighbourhood through the whole lifted section. -/
theorem actualIdealDualRelativeProj_etaleNeighbourhood_exists
    (p : R U →ₐ[B] B) (q : S →ₐ[B] B)
    (j : R U →ₐ[B] S) (k : OriginalRing u v →ₐ[B] S)
    (hj : j.toRingHom.Etale) (hk : k.toRingHom.Etale)
    (hp : q.comp j = p) (ho : q.comp k = originalMark u v)
    (hI : I.ideal U = RingHom.ker p.toRingHom) :
    ∃ (d : S) (c : Localization.Away d), q d = 1 ∧
      let T := Localization.Away c
      let a := (algebraMap (Localization.Away d) T).comp (algebraMap S (Localization.Away d))
      ∃ (r : T →ₐ[B] B) (n : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of (OriginalRing u v))),
        (∀ s, r (a s) = q s) ∧
        Etale n ∧
        Spec.map (CommRingCat.ofHom r.toRingHom) ≫ n =
          Spec.map (CommRingCat.ofHom (originalMark u v).toRingHom) ∧
        ∃ f : expandedEtaleChart u v n ⟶ actualIdealDualRelativeProj I,
          IsPullback f (expandedEtaleChart_toOriginal u v n) (actualIdealDualRelativeProj_toBase I)
            (Spec.map (CommRingCat.ofHom (a.comp j.toRingHom)) ≫ U.property.fromSpec) := by
  obtain ⟨d, hd, q', c, _, hq', r, hr, h₁, h₂⟩ := relativeMarkedCommonEtaleIdeal p (originalMark u v) q j k
    (etale_isFormallyEtale _ hj) (etale_isFormallyEtale _ hk) hp ho
  let T := Localization.Away c
  let a := (algebraMap (Localization.Away d) T).comp (algebraMap S (Localization.Away d))
  let j' := a.comp j.toRingHom
  let k' := a.comp k.toRingHom
  have ha : a.Etale := localize_twice_etale d c
  have hJ : j'.Etale := RingHom.Etale.stableUnderComposition _ _ hj ha
  have hK : k'.Etale := RingHom.Etale.stableUnderComposition _ _ hk ha
  let n : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of (OriginalRing u v)) :=
    Spec.map (CommRingCat.ofHom k')
  have hn : Etale n :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr hK
  have hr' (s : S) : r (a s) = q s := by
    change r (algebraMap (Localization.Away d) T (algebraMap S (Localization.Away d) s)) = q s
    rw [hr, hq']
  have hy : Spec.map (CommRingCat.ofHom r.toRingHom) ≫ n =
      Spec.map (CommRingCat.ofHom (originalMark u v).toRingHom) := by
    dsimp only [n]
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro p
    change r (a (k p)) = originalMark u v p
    rw [hr']
    exact AlgHom.congr_fun ho p
  let : Algebra (R U) T := j'.toAlgebra
  let : Algebra (OriginalRing u v) T := k'.toAlgebra
  let : Module.Flat (R U) T := (RingHom.Etale.iff_flat_and_formallyUnramified.mp hJ).1
  let : Module.Flat (OriginalRing u v) T := (RingHom.Etale.iff_flat_and_formallyUnramified.mp hK).1
  have hi : (I.ideal U).map (algebraMap (R U) T) = extendedMarkedNodeIdeal u v T := by
    rw [hI]
    exact h₁.symm.trans h₂
  exact ⟨d, c, hd, r, n, hr', hn, hy, actualIdealDualRelativeProj_nodalChart_isPullback I U u v T hi⟩

end WP.AlgebraicGeometry.MarkedCurves
