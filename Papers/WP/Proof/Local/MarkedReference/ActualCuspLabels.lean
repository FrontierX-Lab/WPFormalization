import Papers.WP.Proof.Local.CoreEnds.ActualMarkedCatalog
import Papers.WP.Proof.Spectral.Funnel.CuspClasses.PeripheralCuspClassEquivalence

/-! The labelled cusps of an original target are the actual signed cusp
circles on its compact finite-cut core. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.MarkedReference

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.CoreEnds WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicModel.ConvexDomain PrimitiveAxisBridge FiniteCut
open WP.Geometry.HyperbolicModel.FiniteCut.PhysicalCuspLabels

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ))
variable (hs : ∀ c ∈ F, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
variable (z : ℍ) (hz : z ∈ cutOpen Δ F)
variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
variable (hD : pieceGroup Δ F z = l.group)
variable (hC : pieceDomain Δ F z = CoreCover.coreDomain (Deck Γ))

local notation "D" => pieceGroup Δ F z
local notation "L" => coherentLiftOnEqualSubgroup l D hD

/-- Each original target label selects precisely one literal cusp of the cut. -/
def labelledCutCuspEquiv {a : ℕ} (Q : PeripheralSystem Γ a) :
    Fin a ≃ ParabolicCuspClass D := by
  let : DiscreteTopology (L).group := SubgroupLoops.discrete_of_le D Δ (pieceGroup_le Δ F z)
  let : IsCancelSMul (L).group ℍ := SubgroupLoops.free_of_le D Δ (pieceGroup_le Δ F z)
  exact peripheralCuspClassEquiv Γ L Q

/-- The original cut generator on the labelled circle is the original target
peripheral generator up to literal deck conjugacy and inversion. -/
theorem labelledCutCusp_generator {a : ℕ} (Q : PeripheralSystem Γ a) (i : Fin a) :
    pslConjugateOrInverse
      (actualMarkedCoreEnd Δ F hs hd z hz Γ l hD hC
        (.inr (labelledCutCuspEquiv Δ F z Γ l hD Q i))).generator
      (Q.generator i) := by
  let m := L
  let : DiscreteTopology m.group := SubgroupLoops.discrete_of_le D Δ (pieceGroup_le Δ F z)
  let : IsCancelSMul m.group ℍ := SubgroupLoops.free_of_le D Δ (pieceGroup_le Δ F z)
  let c := labelledCutCuspEquiv Δ F z Γ l hD Q i
  let p := cuspClassPrimitive D c
  let q := peripheralPrimitive Γ m Q i
  have he : (Quotient.mk (parabolicCuspSetoid D) p : ParabolicCuspClass D) =
      Quotient.mk (parabolicCuspSetoid D) q := Quotient.out_eq c
  have hq : m.equivalence q.val = Q.generator i := peripheralLift_project Γ m Q i
  obtain ⟨b,hb|hb⟩ := (parabolicCuspClass_eq_iff D p q).mp he
  · refine ⟨m.equivalence b,Or.inl ?_⟩
    rw [actualMarkedCoreEnd_generator]
    change Q.generator i = m.equivalence b * m.equivalence p.val * (m.equivalence b)⁻¹
    simpa only [map_mul,map_inv,hq] using congrArg m.equivalence hb
  · refine ⟨m.equivalence b,Or.inr ?_⟩
    rw [actualMarkedCoreEnd_generator]
    change Q.generator i = m.equivalence b * (m.equivalence p.val)⁻¹ * (m.equivalence b)⁻¹
    simpa only [map_mul,map_inv,hq] using congrArg m.equivalence hb

end WP.V5.Local.MarkedReference
