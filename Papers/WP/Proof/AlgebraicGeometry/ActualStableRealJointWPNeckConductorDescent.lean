import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckConductorFinite

/-! A map on the normalization descends exactly when its branch values agree. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale

namespace Surface
namespace Realizable

local notation "k₀" => Spec (CommRingCat.of ℂ)
variable {X Y : Scheme.{0}}

variable [IsReduced X] [IsNoetherian X] (q : X ⟶ k₀) [LocallyOfFiniteType q]
  (hn : AtWorstNodal q) (hDim : topologicalKrullDim X ≤ 1)
  {m : ℕ} (e : Fin (m + 1) ≃ IrreducibleComponent X)

local notation "N" => fun t => actualIntegralSchemeNormalization (actualReducedCurveComponent (e t))
local notation "π" => actualReducedCurveComponentNormalizationMap e
local notation "ν" j:max => Sigma.ι (N) j ≫ (π)
local notation "f₀" => Scheme.Hom.fromNormalization (actualGenericStalkCoproductMap X)
local notation "Z₀" => Scheme.Hom.normalization (actualGenericStalkCoproductMap X)
local notation "g₀" => actualNodalSingularι q
local notation "Σ₀" => actualNodalSingularScheme q
local notation "Ξ₀" => actualNodalNormalizedConductor q

include hn hDim e in
theorem descend_normalization (a : Z₀ ⟶ Y) (ha : ∀ p r : Point Z₀,
    p ≫ f₀ ≫ q = 𝟙 _ → r ≫ f₀ ≫ q = 𝟙 _ → p ≫ f₀ = r ≫ f₀ → p ≫ a = r ≫ a) :
    ∃! b : X ⟶ Y, f₀ ≫ b = a := by
  let f := f₀
  let g := g₀
  let _ : Finite ↥(Σ₀) := actualNodalSingularScheme_finite q hn hDim
  let _ : Finite ↥(pullback f g) := actualNodalNormalizedConductor_finite q e hn hDim
  let _ : IsReduced (pullback f g) := actualNodalNormalizedConductor_isReduced q hn
  let _ : IsFinite f := actualGenericStalkNormalization_isFinite q e
  let _ : Surjective f := actualGenericStalkNormalization_surjective q e
  let H := actualNodalNormalizedConductor_isPushout q hn e
  have hc : pullback.fst f g ≫ f ≫ q = pullback.snd f g ≫ g ≫ q := by
    rw [← Category.assoc,pullback.condition,Category.assoc]
  obtain ⟨d,hd,hu⟩ := conductor_desc (g ≫ q) (pullback.snd f g)
    (pullback.fst f g ≫ a) (by
      intro p r hp hr he
      rw [← Category.assoc,← Category.assoc r]
      apply ha
      · rw [Category.assoc,hc,hp]
      · rw [Category.assoc,hc,hr]
      rw [Category.assoc,Category.assoc,pullback.condition,← Category.assoc,
        ← Category.assoc r,he])
  refine ⟨H.desc a d hd.symm,H.inl_desc _ _ _,?_⟩
  intro b hb
  apply H.hom_ext
  · exact hb.trans (H.inl_desc _ _ _).symm
  refine (hu (g ≫ b) ?_).trans (H.inr_desc _ _ _).symm
  change pullback.snd f g ≫ g ≫ b = pullback.fst f g ≫ a
  change f ≫ b = a at hb
  rw [← Category.assoc,← pullback.condition,Category.assoc,hb]

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
