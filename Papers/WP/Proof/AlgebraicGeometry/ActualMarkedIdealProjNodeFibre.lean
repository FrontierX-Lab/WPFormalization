import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedIdealProjEtaleNeighbourhood
import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeExceptionalFibreChange

/-! The genuine exceptional fibre at the original chosen point of the global marked Proj. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry
open WP.Geometry.ProjectiveNodeComponents WP.Geometry.ProjectiveLineSpecialPoints
open WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X : Scheme.{0}} [IsLocallyNoetherian X] [IsAffineHom (pullback.diagonal (terminal.from X))]
  (I : X.IdealSheafData) (U : X.affineOpens)

private abbrev R := Γ(X, U.val)

variable {B : Type} [CommRing B] [Algebra B (R U)] (u v : B)

local instance originalMarkedFibreNodeRing : CommRing (OriginalRing u v) :=
  inferInstanceAs (CommRing (UniversalSmoothing.NodeTensor.CoordinateRing B (u * v)))

/-- For the original marking ideal read through a common actual affine chart, each
nodal field-valued choice has the genuine exceptional projective line in the
global Proj. The distinguished point is induced by the original lifted mark. -/
theorem actualIdealDualRelativeProj_nodeFibre_exists
    {S : Type} [CommRing S] [Algebra B S] [IsNoetherianRing S]
    (p : R U →ₐ[B] B) (q : S →ₐ[B] B)
    (j : R U →ₐ[B] S) (k : OriginalRing u v →ₐ[B] S)
    (hj : j.toRingHom.Etale) (hk : k.toRingHom.Etale)
    (hp : q.comp j = p) (ho : q.comp k = originalMark u v)
    (hI : I.ideal U = RingHom.ker p.toRingHom)
    {K : Type} [Field K] (f : B →+* K) (hᵤ : f u = 0) (hᵥ : f v = 0) :
    ∃ (i : projectiveLine K ⟶ actualIdealDualRelativeProj I)
      (m : Spec (CommRingCat.of B) ⟶ actualIdealDualRelativeProj I),
      IsPullback i (NonzeroProjectiveLine.lineStructureMorphism K) (actualIdealDualRelativeProj_toBase I)
        (Spec.map (CommRingCat.ofHom (f.comp p.toRingHom)) ≫ U.property.fromSpec) ∧
      m ≫ actualIdealDualRelativeProj_toBase I =
        Spec.map (CommRingCat.ofHom p.toRingHom) ≫ U.property.fromSpec ∧
      affinePoint K 1 ≫ i = Spec.map (CommRingCat.ofHom f) ≫ m := by
  obtain ⟨d, c, _, r, n, hr, _, hy, l, hl⟩ :=
    actualIdealDualRelativeProj_etaleNeighbourhood_exists I U u v p q j k hj hk hp ho hI
  let T := Localization.Away c
  let a := (algebraMap (Localization.Away d) T).comp (algebraMap S (Localization.Away d))
  let σ := Spec.map (CommRingCat.ofHom r.toRingHom)
  let m := expandedEtaleChart_mark u v n σ hy ≫ l
  let g := Spec.map (CommRingCat.ofHom (a.comp j.toRingHom)) ≫ U.property.fromSpec
  have hg : σ ≫ g = Spec.map (CommRingCat.ofHom p.toRingHom) ≫ U.property.fromSpec := by
    dsimp only [g, σ]
    rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have he : r.toRingHom.comp (a.comp j.toRingHom) = p.toRingHom := by
      apply RingHom.ext
      intro x
      change r (a (j x)) = p x
      rw [hr]
      exact AlgHom.congr_fun hp x
    rw [he]
  obtain ⟨i, hi, him⟩ := expandedEtaleChart_exceptionalFibre u v f n σ hy hᵤ hᵥ
  have hs : (Spec.map (CommRingCat.ofHom f) ≫ σ) ≫ g =
      Spec.map (CommRingCat.ofHom (f.comp p.toRingHom)) ≫ U.property.fromSpec := by
    rw [Category.assoc, hg, ← Category.assoc, ← Spec.map_comp]
    rfl
  have hf := hi.paste_horiz hl
  rw [hs] at hf
  refine ⟨i ≫ l, m, hf, ?_, ?_⟩
  · rw [Category.assoc, hl.w, ← Category.assoc, expandedEtaleChart_mark_contract, hg]
  · rw [← Category.assoc, him, Category.assoc]

end WP.AlgebraicGeometry.MarkedCurves
