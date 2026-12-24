import Papers.WP.Proof.AlgebraicGeometry.ActualFramedPowerDualVanishing
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneFibreSectionLiftTransport
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalAffineSubopen

/-! A finite curve over a line with an affine positive cover has zero dual sections. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.PositiveTest

open ValuedPower

variable {X : Scheme.{0}} {N : X.Modules} {ι : Type} (O : ι → X.Opens) (I : Atlas N O)

private abbrev unit (X : Scheme.{0}) := SheafOfModules.unit X.ringCatSheaf

open WP.Geometry.GroundSections

def Positive : Prop :=
  ∀ x : X, ∃ (d : ℕ) (_ : 0 < d) (s : actualZariskiLinePowerSections O (frameCoeff O I) d),
    IsAffineOpen (actualZariskiLinePowerSections_nonvanishing O (frameCoeff O I) s) ∧
      x ∈ actualZariskiLinePowerSections_nonvanishing O (frameCoeff O I) s

private theorem properCurve_not_isAffine {K : Type} [Field K] {Y : Scheme.{0}}
    (r : Y ⟶ Spec (CommRingCat.of K)) [IsProper r] (hd : topologicalKrullDim Y = 1) :
    ¬ IsAffine Y := by
  intro h
  let _ := h
  let _ : IsFinite r := IsFinite.iff_isProper_and_isAffineHom.mpr ⟨inferInstance, inferInstance⟩
  have hFin := r.finite_preimage_singleton (IsLocalRing.closedPoint K)
  have hAll : r ⁻¹' ({IsLocalRing.closedPoint K} : Set (Spec (CommRingCat.of K))) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    exact Subsingleton.elim _ _
  rw [hAll, Set.finite_univ_iff] at hFin
  let _ : Finite ↥Y := hFin
  let _ : JacobsonSpace ↥Y := LocallyOfFiniteType.jacobsonSpace r
  let _ : DiscreteTopology ↥Y := inferInstance
  have h₀ := topologicalKrullDim_zero_of_discreteTopology ↥Y
  rw [hd] at h₀
  exact (show ¬ (1 : WithBot ℕ∞) ≤ 0 by decide) h₀


set_option maxHeartbeats 1100000 in
-- Compare the pulled atlas with the original transition functions on all overlaps.
theorem Positive.pull {Y : Scheme.{0}} {M : Y.Modules}
    (hO : iSup O = ⊤) (f : Y ⟶ X) [IsAffineHom f]
    (e : (Scheme.Modules.pullback f).obj N ≅ M) (h : Positive O I) :
    Positive (fun i => f ⁻¹ᵁ O i) (actualRankOneFrame_pullback O I f e hO) := by
  intro x
  obtain ⟨d, hd, s, hs, hx⟩ := h (f x)
  let V := fun i => f ⁻¹ᵁ O i
  let B := actualRankOneFrame_pullback O I f e hO
  let t := actualZariskiLinePowerSections_pullback O (frameCoeff O I) f d s
  have ht := actualZariskiLinePowerSections_nonvanishing_pullback O (frameCoeff O I) f s
  have he : frameCoeff V B = actualZariskiGluedLine_restrictTransition O (frameCoeff O I) f :=
    actualRankOneFrame_pullback_transition O I f e hO
  obtain ⟨z, hz⟩ := actualZariskiLinePowerSections_nonvanishing_of_coefficients_eq V he.symm t
  refine ⟨d, hd, z, ?_⟩
  rw [hz.trans ht]
  exact ⟨hs.preimage f, hx⟩

theorem Positive.dual {K : Type} [Field K] [IsIntegral X] [IsNoetherian X]
    (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q] (hD : topologicalKrullDim X = 1)
    (hc : Function.Surjective (constants q)) (hO : iSup O = ⊤) (h : Positive O I) :
    Subsingleton (N ⟶ unit X) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty ↥X)
  obtain ⟨d, _, s, hs, hx⟩ := h x
  apply dual_vanish O I q hc hO s x hx
  intro he
  rw [he] at hs
  let _ : IsAffine (⊤ : X.Opens).toScheme := hs
  exact properCurve_not_isAffine q hD (IsAffine.of_isIso X.topIso.inv)

end WP.AlgebraicGeometry.MarkedCurves.PositiveTest
