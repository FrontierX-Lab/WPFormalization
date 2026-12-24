import Papers.WP.Proof.Geometry.ActualCutCollarSide.ActualSimpleCollarAxisAvoidance

/-! Inside the actual embedded standard collar, membership of every smaller
ambient metric tube is reflected by the genuine cyclic inclusion. Thus an
outer radial point cannot re-enter the removed tube via a different lift. -/

noncomputable section

open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.FermiCollar

open WP.Geometry.HyperbolicModel Axial Axial.Classification Axial.CyclicCoordinates
open WP.Geometry.HyperbolicCollar WP.External.ShortLoopStraighteningGeometry

theorem actual_simple_cyclicTube_membership_iff (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (f : ClosedLoop (OrbitSurface Gamma)) (hf : f.Simple)
    (F : C(unitInterval, ℍ)) (hF : ∀ t, OrbitSurface.projection Gamma (F t) = f.map t)
    (gamma : Gamma) (hend : F 1 = (gamma : SL(2, ℝ)) • F 0)
    (hgamma : 2 < |Matrix.trace (gamma : SL(2, ℝ)).val|) (R : ℝ)
    (hR : R ≤ Real.arsinh (1 / Real.sinh (translationLength gamma / 2))) :
    let := cyclic_discreteTopology gamma hgamma
    let := cyclic_isCancelSMul gamma hgamma
    ∀ q ∈ cyclicTube gamma hgamma
      (Real.arsinh (1 / Real.sinh (translationLength gamma / 2))),
      cyclicInclusion Gamma gamma q ∈
        {x | infDist x (OrbitSurface.projection Gamma ''
          range (hyperbolicAxis gamma hgamma)) < R} ↔ q ∈ cyclicTube gamma hgamma R := by
  let := cyclic_discreteTopology gamma hgamma
  let := cyclic_isCancelSMul gamma hgamma
  dsimp only
  intro q hq
  have hsub : cyclicTube gamma hgamma R ⊆ cyclicTube gamma hgamma
      (Real.arsinh (1 / Real.sinh (translationLength gamma / 2))) :=
    fun _ hp => hp.trans_le hR
  constructor
  · intro hp
    rw [← image_cyclicTube Gamma gamma hgamma R] at hp
    obtain ⟨q', hq', he⟩ := hp
    have heq := simple_lift_cyclicInclusion_injOn Gamma f hf F hF gamma hend hgamma
      (hsub hq') hq he
    rwa [← heq]
  · intro hp
    rw [← image_cyclicTube Gamma gamma hgamma R]
    exact ⟨q, hp, rfl⟩

theorem actual_simple_Fermi_outside_subtube (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (f : ClosedLoop (OrbitSurface Gamma)) (hf : f.Simple)
    (F : C(unitInterval, ℍ)) (hF : ∀ t, OrbitSurface.projection Gamma (F t) = f.map t)
    (gamma : Gamma) (hend : F 1 = (gamma : SL(2, ℝ)) • F 0)
    (hgamma : 2 < |Matrix.trace (gamma : SL(2, ℝ)).val|) (R : ℝ)
    (hR : R ≤ Real.arsinh (1 / Real.sinh (translationLength gamma / 2)))
    (z : ℍ) (hz : |(axialFermiChart gamma hgamma z).1| <
      Real.arsinh (1 / Real.sinh (translationLength gamma / 2)))
    (houter : R ≤ |(axialFermiChart gamma hgamma z).1|) :
    OrbitSurface.projection Gamma z ∉
      {x | infDist x (OrbitSurface.projection Gamma ''
        range (hyperbolicAxis gamma hgamma)) < R} := by
  let := cyclic_discreteTopology gamma hgamma
  let := cyclic_isCancelSMul gamma hgamma
  have hq : OrbitSurface.projection (Subgroup.zpowers (gamma : SL(2, ℝ))) z ∈
      cyclicTube gamma hgamma
        (Real.arsinh (1 / Real.sinh (translationLength gamma / 2))) := by
    change infDist _ _ < _
    rwa [actual_cyclic_distance_Fermi]
  intro hm
  have hsmall := (actual_simple_cyclicTube_membership_iff Gamma f hf F hF gamma hend
    hgamma R hR _ hq).mp hm
  change infDist _ _ < R at hsmall
  rw [actual_cyclic_distance_Fermi] at hsmall
  exact (not_lt_of_ge houter) hsmall

end WP.V5.Stage1.FermiCollar
