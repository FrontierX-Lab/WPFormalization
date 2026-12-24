import Papers.WP.Proof.Local.FiberLocalization.Radius
import Papers.WP.Proof.Local.SupportConjugation.Relative

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal
namespace WP.V5.Local.FiberLocalization
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FixedTuple
open WP.V5.Local.FunnelMover WP.V5.Local.FunnelConfinement WP.V5.Local.SupportConjugation
open WP.External.HyperbolicPacking
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.FiniteCut WP.Geometry.HyperbolicModel.PrimitiveAxisBridge

variable (Delta : Subgroup SL(2,ℝ)) [DiscreteTopology Delta] [IsCancelSMul Delta UpperHalfPlane]
  (hf : OrbitSurface.area Delta univ≠⊤) (F : Finset (Classes.Primitive Delta))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Delta ∘ (Classes.representative Delta c).axis)
    (Ico 0 (Classes.length Delta c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c≠d → Disjoint (Classes.trace Delta c) (Classes.trace Delta d))
  (z : UpperHalfPlane) (hz : z ∈ cutOpen Delta F)
local notation "S" => finiteCutQuotientSurface Delta hf F hs hd z hz

/-- Literal actual full-core tuple sum VANISHES outside the true R/2 core
neighborhood. Full-support-to-confinement is a proved input theorem, not a
new premise on this count identity. The complete group may have infinite area. -/
theorem native_tupleSum_vanishes_outside (h : DeckRegularity (S))
    (hCore : (S).domain=CoreCover.coreDomain (sourceDeck (S)))
    (Gamma : SurfaceGroup) (hGroup : sourceDeck (S)=Gamma.val.group)
    (R : ℝ) (hR : 0≤R) (j : ℕ) (f : (Fin j → PSL2) → ℝ≥0∞) (fr : PSL2)
    (hFar : R/2 < infDist (fr • UpperHalfPlane.I) (S).domain) :
    tupleSum Gamma R j (relativeCoreSubset (S) Gamma j) f fr=0 := by
  unfold tupleSum
  apply ENNReal.tsum_eq_zero.mpr
  intro a
  by_cases ha : a ∈ relativeCoreSubset (S) Gamma j
  · have hNo : fr∉windowFrames Gamma R j a := by
      intro hW
      have hx : fr • UpperHalfPlane.I∉(S).domain := by
        intro hx
        rw [infDist_zero_of_mem hx] at hFar
        linarith
      have haG : ∀ i, (a.val i : PSL2) ∈ sourceDeck (S) := by
        intro i
        rw [hGroup]
        exact (a.val i).property
      have hConf := native_full_support_root_confinement Delta hf F hs hd z hz h hCore
        (fun i => (a.val i : PSL2)) haG ha (fr • UpperHalfPlane.I) hx R (fun i => by
          rw [displacement_frame_basepoint]
          exact hW i)
      exact hFar.not_ge hConf
    simp only [ha,ite_true,Set.indicator_of_notMem hNo]
  · simp only [ha,ite_false]

end WP.V5.Local.FiberLocalization
