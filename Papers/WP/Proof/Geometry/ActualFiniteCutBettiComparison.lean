import Papers.WP.Proof.Topology.FiniteCWActualBettiCounts

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set _root_.Topology

namespace WP.Geometry.HyperbolicModel.FiniteCut
open PrimitiveAxisBridge ConvexDomain WP.Topology

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)
variable (hf : OrbitSurface.area Δ univ ≠ ⊤)
variable (hs : ∀ c ∈ F, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))

/-- The actual Core13 inclusion identifies every genuine rational Betti number of
this exact original Ke and Q; it does not discard degree two. -/
theorem finiteCut_core_quotient_finrank (n : ℕ) :
    Module.finrank ℚ (RationalHomology.group (finiteCutCompactCore Δ F z hz) n) =
      Module.finrank ℚ
        (RationalHomology.group (finiteCutQuotientSurface Δ hf F hs hd z hz).Point n) :=
  RationalHomology.finrank_eq_of_homotopyEquiv
    (finiteCutQuotientCoreHomotopyEquiv Δ F z hz hf hs hd) n

/-- The existing singular Betti expression is transported on the SAME original Q.
Joint import with the frozen Fold chi constant remains a separate module-identity obligation. -/
theorem finiteCut_quotient_bettiEuler_eq_core :
    RationalRelativeDisk.bettiEuler (finiteCutQuotientSurface Δ hf F hs hd z hz).Point =
      RationalRelativeDisk.bettiEuler (finiteCutCompactCore Δ F z hz) := by
  unfold RationalRelativeDisk.bettiEuler
  rw [← finiteCut_core_quotient_finrank Δ F z hz hf hs hd 0,
    ← finiteCut_core_quotient_finrank Δ F z hz hf hs hd 1,
    ← finiteCut_core_quotient_finrank Δ F z hz hf hs hd 2]

/-- Actual Core13 also transports finite dimensionality and higher vanishing.
The input here is proved by the actual Ke CW, with no hypothesis that H₂ vanishes. -/
theorem finiteCut_quotient_homology_of_core
    (hFin : ∀ n, Module.Finite ℚ (RationalHomology.group (finiteCutCompactCore Δ F z hz) n))
    (hZero : ∀ n, CategoryTheory.Limits.IsZero
      (RationalHomology.group (finiteCutCompactCore Δ F z hz) (n + 3))) :
    (∀ n, Module.Finite ℚ
      (RationalHomology.group (finiteCutQuotientSurface Δ hf F hs hd z hz).Point n)) ∧
    (∀ n, CategoryTheory.Limits.IsZero
      (RationalHomology.group (finiteCutQuotientSurface Δ hf F hs hd z hz).Point (n + 3))) := by
  let e := finiteCutQuotientCoreHomotopyEquiv Δ F z hz hf hs hd
  constructor
  · intro n
    let _ := hFin n
    exact (RationalHomology.homotopyEquivIso e n).toLinearEquiv.finiteDimensional
  · intro n
    exact (hZero n).of_iso (RationalHomology.homotopyEquivIso e (n + 3)).symm

end WP.Geometry.HyperbolicModel.FiniteCut
