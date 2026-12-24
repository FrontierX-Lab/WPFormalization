import Papers.WP.Proof.Geometry.HyperbolicPeriodicDiskCurves
import Papers.WP.Proof.Geometry.HyperbolicAxisBoundaryRange
import Papers.WP.Proof.Topology.PeriodicPath.ClosedLoopPeriodicLift

noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
open Set Filter
open WP.External.ShortLoopStraighteningGeometry
open WP.Topology.PeriodicPathLift

namespace WP.Geometry.HyperbolicModel.FreeLoops

open Axial Axial.Classification Axial.PrimitiveRoots
open WP.Geometry.HyperbolicBoundary

variable (Γ : Subgroup SL(2, ℝ))

/-- The actual deck action as homeomorphisms, with composition equal to the
original subgroup product. -/
def deckHomeomorph : Γ →* (ℍ ≃ₜ ℍ) where
  toFun γ := Homeomorph.smul (γ : SL(2, ℝ))
  map_one' := by
    apply Homeomorph.ext
    intro z
    exact one_smul (SL(2, ℝ)) z
  map_mul' γ δ := by
    apply Homeomorph.ext
    intro z
    exact mul_smul (γ : SL(2, ℝ)) (δ : SL(2, ℝ)) z

/-- A hyperbolic actual element has no nonzero integer power equal to one,
proved on its actual isometric axis rather than by an abstract torsion axiom. -/
theorem zpow_ne_one_of_hyperbolic (γ : Γ)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|) (n : ℤ) (hn : n ≠ 0) : γ ^ n ≠ 1 := by
  intro he
  have hs : (γ : SL(2, ℝ)) ^ n = 1 := congrArg (fun g : Γ => (g : SL(2, ℝ))) he
  have hx := zpow_smul_axis γ (hyperbolicAxis γ hγ) (translationLength γ)
    (hyperbolicAxis_translates γ hγ) n 0
  rw [hs, one_smul] at hx
  have hr := (isometry_hyperbolicAxis γ hγ).injective hx
  simp only [zero_add] at hr
  have hz : (n : ℝ) = 0 := (mul_eq_zero.mp hr.symm).resolve_right
    (Classification.translationLength_pos γ hγ).ne'
  exact hn (by exact_mod_cast hz)

theorem deckHomeomorph_zpow_no_fixed [IsCancelSMul Γ ℍ] (γ : Γ)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|) :
    ∀ n : ℤ, n ≠ 0 → ∀ z : ℍ, ((deckHomeomorph Γ γ) ^ n) z ≠ z := by
  intro n hn z he
  rw [← map_zpow] at he
  change (γ ^ n) • z = z at he
  exact zpow_ne_one_of_hyperbolic Γ γ hγ n hn (IsCancelSMul.eq_one_of_smul he)

/-- Literal whole-real-line lift of the given actual segment. -/
def wholeLift (F : C(unitInterval, ℍ)) (γ : Γ)
    (hγ : F 1 = (γ : SL(2, ℝ)) • F 0) : C(ℝ, ℍ) :=
  periodicExtension (deckHomeomorph Γ γ) F hγ

theorem wholeLift_on_unit (F : C(unitInterval, ℍ)) (γ : Γ)
    (hγ : F 1 = (γ : SL(2, ℝ)) • F 0) (t : unitInterval) :
    wholeLift Γ F γ hγ (t : ℝ) = F t := periodicExtension_on_unit _ _ _ t

theorem wholeLift_add_one (F : C(unitInterval, ℍ)) (γ : Γ)
    (hγ : F 1 = (γ : SL(2, ℝ)) • F 0) (t : ℝ) :
    wholeLift Γ F γ hγ (t + 1) = (γ : SL(2, ℝ)) • wholeLift Γ F γ hγ t :=
  periodicExtension_add_one _ _ _ t

theorem wholeLift_injective [IsCancelSMul Γ ℍ] (f : ClosedLoop (OrbitSurface Γ))
    (hsimple : f.Simple) (F : C(unitInterval, ℍ))
    (hF : ∀ t, OrbitSurface.projection Γ (F t) = f.map t) (γ : Γ)
    (hγ : F 1 = (γ : SL(2, ℝ)) • F 0)
    (hhyper : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|) :
    Function.Injective (wholeLift Γ F γ hγ) :=
  periodicExtension_injective_of_simple (deckHomeomorph Γ γ) F hγ
    (OrbitSurface.projection Γ) (OrbitSurface.projection_smul Γ γ)
    f hsimple hF (deckHomeomorph_zpow_no_fixed Γ γ hhyper)

theorem wholeLift_projected_trace (f : ClosedLoop (OrbitSurface Γ))
    (F : C(unitInterval, ℍ)) (hF : ∀ t, OrbitSurface.projection Γ (F t) = f.map t)
    (γ : Γ) (hγ : F 1 = (γ : SL(2, ℝ)) • F 0) :
    Set.range (fun t : ℝ => OrbitSurface.projection Γ (wholeLift Γ F γ hγ t)) = f.trace :=
  periodicExtension_original_trace (deckHomeomorph Γ γ) F hγ
    (OrbitSurface.projection Γ) (OrbitSurface.projection_smul Γ γ) f hF

/-- The original simple positive loop produces the actual continuous injective
whole-line equivariant lift. Neither its existence nor its injectivity is a new
field or hypothesis. -/
theorem exists_wholeLift_of_simple_positive [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (f : ClosedLoop (OrbitSurface Γ)) (hsimple : f.Simple)
    (hpositive : f.PositiveHomotopyLength) :
    ∃ γ : Γ, 2 < |Matrix.trace (γ : SL(2, ℝ)).val| ∧
      ∃ G : C(ℝ, ℍ), Function.Injective G ∧
        (∀ t : ℝ, G (t + 1) = (γ : SL(2, ℝ)) • G t) ∧
        Set.range (fun t : ℝ => OrbitSurface.projection Γ (G t)) = f.trace := by
  obtain ⟨F, γ, hF, hγ, hhyper⟩ :=
    exists_hyperbolic_deck_lift_of_positiveHomotopyLength Γ f hpositive
  exact ⟨γ, hhyper, wholeLift Γ F γ hγ,
    wholeLift_injective Γ f hsimple F (congrFun hF) γ hγ hhyper,
    wholeLift_add_one Γ F γ hγ,
    wholeLift_projected_trace Γ f F (congrFun hF) γ hγ⟩

end WP.Geometry.HyperbolicModel.FreeLoops
