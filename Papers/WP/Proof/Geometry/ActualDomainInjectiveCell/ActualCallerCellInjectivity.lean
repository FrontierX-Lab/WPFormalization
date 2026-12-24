import Papers.WP.Proof.Geometry.ActualFermiWeakPullback.ActualCallerWeakPeriodicity
import Papers.WP.Proof.Geometry.ActualCutNegativeHalf.ActualClosedFermiBandArea

/-! The original embedded simple collar makes the entire actual half-open
period cell injective. Translating the genuine lift preserves that conclusion;
the SAME child projection inherits it from its actual ambient map. -/

noncomputable section

open Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open Axial Axial.Classification Axial.CyclicCoordinates WP.Geometry.HyperbolicCollar FreeLoops
open WP.External.ShortLoopStraighteningGeometry

theorem actual_simple_closed_cell_projection_inj (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (f : ClosedLoop (OrbitSurface Gamma)) (hf : f.Simple)
    (F : C(unitInterval, ℍ)) (hF : ∀ t, OrbitSurface.projection Gamma (F t) = f.map t)
    (gamma : Gamma) (hend : F 1 = (gamma : SL(2, ℝ)) • F 0)
    (hgamma : 2 < |Matrix.trace (gamma : SL(2, ℝ)).val|) (lo hi : ℝ)
    (hwidth : ∀ r ∈ Icc lo hi, |r| <
      Real.arsinh (1 / Real.sinh (translationLength gamma / 2))) :
    InjOn (OrbitSurface.projection Gamma)
      ((axialFermiChart gamma hgamma).symm '' (Icc lo hi ×ˢ Ico (0 : ℝ) 1)) := by
  let _cyclicDiscrete : DiscreteTopology (Subgroup.zpowers (gamma : SL(2, ℝ))) :=
    cyclic_discreteTopology gamma hgamma
  let _cyclicFree : IsCancelSMul (Subgroup.zpowers (gamma : SL(2, ℝ))) ℍ :=
    cyclic_isCancelSMul gamma hgamma
  let H := (axialFermiChart gamma hgamma).symm '' (Icc lo hi ×ˢ Ico (0 : ℝ) 1)
  have hi0 := simple_lift_cyclicInclusion_injOn Gamma f hf F hF gamma hend hgamma
  have ht : OrbitSurface.projection (Subgroup.zpowers (gamma : SL(2, ℝ))) '' H ⊆
      cyclicTube gamma hgamma (Real.arsinh (1 / Real.sinh (translationLength gamma / 2))) := by
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    change infDist _ _ < _
    rw [actual_cyclic_distance_Fermi, Homeomorph.apply_symm_apply]
    exact hwidth p.1 hp.1
  have hsub : H ⊆ axialFermiPeriodCell gamma hgamma (lo - 1) (hi + 1) := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨p, ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩, rfl⟩
  intro x hx y hy heq
  have he := hi0 (ht ⟨x, hx, rfl⟩) (ht ⟨y, hy, rfl⟩) heq
  exact axialFermiPeriodCell_projection_injective gamma hgamma (lo - 1) (hi + 1)
    (hsub hx) (hsub hy) he

theorem actual_primitive_closed_cell_projection_inj (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ] (c : Classes.Primitive Gamma)
    (hi : InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
      (Ico 0 (Classes.length Gamma c))) (lo high : ℝ)
    (hwidth : ∀ r ∈ Icc lo high, |r| <
      Real.arsinh (1 / Real.sinh (Classes.length Gamma c / 2))) :
    InjOn (OrbitSurface.projection Gamma)
      ((actualPrimitiveFermiChart Gamma c).symm '' (Icc lo high ×ˢ Ico (0 : ℝ) 1)) := by
  let u := Classes.representative Gamma c
  let gamma := (deckEquiv Gamma).symm u.deck
  have hdeck : u.deck = deckEquiv Gamma gamma :=
    ((deckEquiv Gamma).apply_symm_apply u.deck).symm
  have hg := representedAxis_hyperbolic Gamma u gamma hdeck
  have hper : Classes.length Gamma c = translationLength gamma :=
    representedAxis_period_eq Gamma u gamma hdeck
  apply actual_simple_closed_cell_projection_inj Gamma (primitiveLoop Gamma u)
    (primitiveLoop_simple_of_period_inj Gamma u hi) (primitiveLift Gamma u) (fun _ => rfl)
    gamma (primitiveLift_endpoints Gamma u) hg lo high
  simpa only [← hper] using hwidth

theorem actual_lift_closed_cell_projection_inj (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ] (c : Classes.Primitive Gamma)
    (delta : Gamma)
    (hi : InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
      (Ico 0 (Classes.length Gamma c))) (lo high : ℝ)
    (hwidth : ∀ r ∈ Icc lo high, |r| <
      Real.arsinh (1 / Real.sinh (Classes.length Gamma c / 2))) :
    InjOn (OrbitSurface.projection Gamma)
      ((actualCutLiftFermiChart Gamma c delta).symm '' (Icc lo high ×ˢ Ico (0 : ℝ) 1)) := by
  have hinj := actual_primitive_closed_cell_projection_inj Gamma c hi lo high hwidth
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ heq
  rw [actualCutLiftFermiChart_symm, actualCutLiftFermiChart_symm] at heq ⊢
  have hp0 : OrbitSurface.projection Gamma
      ((delta : SL(2, ℝ)) • (actualPrimitiveFermiChart Gamma c).symm p) =
        OrbitSurface.projection Gamma ((actualPrimitiveFermiChart Gamma c).symm p) := by
    simpa only [Subgroup.smul_def] using OrbitSurface.projection_smul Gamma delta
      ((actualPrimitiveFermiChart Gamma c).symm p)
  have hq0 : OrbitSurface.projection Gamma
      ((delta : SL(2, ℝ)) • (actualPrimitiveFermiChart Gamma c).symm q) =
        OrbitSurface.projection Gamma ((actualPrimitiveFermiChart Gamma c).symm q) := by
    simpa only [Subgroup.smul_def] using OrbitSurface.projection_smul Gamma delta
      ((actualPrimitiveFermiChart Gamma c).symm q)
  rw [hp0, hq0] at heq
  exact congrArg (fun z : ℍ => (delta : SL(2, ℝ)) • z)
    (hinj ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩ heq)

theorem actual_child_lift_closed_cell_projection_inj (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (F : Finset (Classes.Primitive Gamma)) (z : ℍ) (c : Classes.Primitive Gamma)
    (delta : Gamma)
    (hi : InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
      (Ico 0 (Classes.length Gamma c))) (lo high : ℝ)
    (hwidth : ∀ r ∈ Icc lo high, |r| <
      Real.arsinh (1 / Real.sinh (Classes.length Gamma c / 2))) :
    InjOn (OrbitSurface.projection (pieceGroup Gamma F z))
      ((actualCutLiftFermiChart Gamma c delta).symm '' (Icc lo high ×ˢ Ico (0 : ℝ) 1)) := by
  intro x hx y hy heq
  apply actual_lift_closed_cell_projection_inj Gamma c delta hi lo high hwidth hx hy
  exact congrArg (ambientMap Gamma F z) heq

end WP.V5.Stage1.FermiCollar
