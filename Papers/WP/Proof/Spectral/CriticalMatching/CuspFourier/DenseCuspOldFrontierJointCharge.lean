import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.DenseCuspPeripheralVariation
import Papers.WP.Proof.Geometry.ActualCoreLoopPrimitive.Endpoint

/-! The same old frontier carries all geodesic and parabolic charges.
A geodesic return and a parabolic return cannot share an old circle. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.DenseCuspZero

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FreeLoops
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.External.ShortLoopStraighteningGeometry

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
local notation "Q" => OrbitSurface Γ
local notation "π" => OrbitSurface.projection Γ
local notation "P" => (Measure.hausdorffMeasure 1 : Measure Q)

/-- Count each old boundary circle only once across the hyperbolic and
parabolic labels. Non-overlap is derived from its actual monodromy. -/
theorem original_core_perimeter_of_joint_old_frontier
    (β : ℝ) (hβ : 0 < β) (D : Set Q)
    (hCore : closure D ⊆ deepParabolicTruncation Γ (circumferenceDepth β))
    {r n k : ℕ} (κ : Fin r → Classes.Primitive Γ) (f : Fin k → ClosedLoop Q)
    (hSimple : ∀ i, (f i).Simple) (hFront : frontier D = ⋃ i, (f i).trace)
    (hDisjoint : Pairwise fun i j => Disjoint (f i).trace (f j).trace)
    (i : Fin r ↪ Fin k) (j : Fin n ↪ Fin k)
    (hGeo : ∀ a,
      (primitiveLoop Γ (Classes.representative Γ (κ a))).UnorientedFreelyHomotopic (f (i a)))
    (hPar : ∀ b, ∃ (L : C(unitInterval, ℍ)) (g : Γ),
      π ∘ L = (f (j b)).map ∧ L 1 = (g : SL(2, ℝ)) • L 0 ∧
      g ≠ 1 ∧ |Matrix.trace (g : SL(2, ℝ)).val| = 2) :
    ENNReal.ofReal ((∑ a, Classes.length Γ (κ a)) + β * n) ≤ P (frontier D) := by
  classical
  have hSeparate (a : Fin r) (b : Fin n) : i a ≠ j b := by
    intro he
    let u := Classes.representative Γ (κ a)
    let uΓ := (deckEquiv Γ).symm u.deck
    obtain ⟨L, g, hL, hEnd, _, hg⟩ := hPar b
    have hLift : π ∘ L = (f (i a)).map := he.symm ▸ hL
    have hrel := conjugateOrInverse_of_unorientedFreelyHomotopic Γ
      (primitiveLoop Γ u) (f (i a)) (hGeo a) (primitiveLift Γ u) L rfl hLift
      uΓ g (primitiveLift_endpoints Γ u) hEnd
    have hTrace := WP.V5.Stage1.CoreLoopPrimitive.trace_conjugate_or_inverse Γ uΓ g hrel
    have hHyperbolic := representedAxis_hyperbolic Γ u uΓ ((deckEquiv Γ).apply_symm_apply u.deck).symm
    rw [← hTrace, hg] at hHyperbolic
    exact (lt_irrefl _ hHyperbolic)
  let index : Fin r ⊕ Fin n → Fin k := Sum.elim i j
  have hInject : Function.Injective index := by
    intro a b h
    cases a <;> cases b
    · exact congrArg Sum.inl (i.injective h)
    · exact (hSeparate _ _ h).elim
    · exact (hSeparate _ _ h.symm).elim
    · exact congrArg Sum.inr (j.injective h)
  apply original_core_joint_perimeter_penalty Γ β hβ D hCore κ (f ∘ index)
  · exact fun a => hSimple (index a)
  · intro a
    rw [hFront]
    exact subset_iUnion (fun i => (f i).trace) (index a)
  · exact fun _ _ h => hDisjoint (hInject.ne h)
  · exact hGeo
  · intro b
    obtain ⟨L, g, hL, hEnd, hg, hTrace⟩ := hPar b
    exact ⟨f (j b), L, g, Or.inl (WP.Critical.ShortConfiguration.ClosedLoop.homotopy_refl _),
      hL, hg, hTrace, hEnd⟩

end WP.V5.Stage1.DenseCuspZero
