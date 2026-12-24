import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalNegativePhase

/-! The return followed by a cuff interval has the product of the two literal decks. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.Geometry.HyperbolicGaps.Normal

open Filter Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups _root_.Topology
open WP.V5.Stage1.FermiCollar
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicCollar
open WP.Geometry.HyperbolicModel.ConvexDomain
variable {G : Subgroup SL(2, ℝ)} {U : Set ℍ} (hG : Invariant G U)
    (o : ℍ) (ho : o ∈ interior U) (i : BoundaryWall U)
open WP.Geometry.HyperbolicModel.Axial.Periods



open WP.Critical.ShortConfiguration WP.External.ShortRegularNeighborhoodGeometry
open WP.V5.Stage1.GeodesicNeighborhood WP.V5.Stage1.LeafNeighborhood
open WP.External.ShortLoopStraighteningGeometry
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed.Trinion.Walk
open scoped unitInterval

variable [DiscreteTopology G] [IsCancelSMul G ℍ]
local notation "π" => WP.Geometry.HyperbolicModel.OrbitSurface.projection G
local notation "Y" => WP.Geometry.HyperbolicModel.OrbitSurface G

theorem corner_word (u a : ℝ → ℍ) (hu : Continuous u) (ha : Continuous a)
    (T t v : ℝ) (b q : G) (h0 : a 0 = u 0) (hT : a T = b • u t) (hv : u v = q • u 0)
    (h₀ : π (a 0) = π (u 0)) (h₁ : π (a T) = π (u t)) (h₂ : π (u v) = π (u 0))
    (f : ClosedLoop Y) (hf : f.Simple) :
    let P := affinePhasePath (π ∘ a) ((OrbitSurface.continuous_projection G).comp ha) 0 T
    let Q := (affinePhasePath (π ∘ u) ((OrbitSurface.continuous_projection G).comp hu) t v).cast
      h₁ (h₀.trans h₂.symm)
    f.UnorientedFreelyHomotopic (twoArmClosedLoop P Q) →
      ∃ W : Loop G (b * q), W.trace ⊆ f.trace := by
  intro P Q h
  let y := fun r => (b : SL(2, ℝ)) • u r
  have hy : Continuous y := hu.const_smul _
  let p := affinePhasePath a ha 0 T
  let r := (affinePhasePath y hy t v).cast hT rfl
  let A := (p.trans r).toContinuousMap
  have hc : A 1 = ((b * q : G) : SL(2, ℝ)) • A 0 := by
    change (p.trans r) 1 = _ • (p.trans r) 0
    rw [(p.trans r).source,(p.trans r).target]
    change b • u v = (b * q) • a 0
    rw [hv,mul_smul,h0]
  apply homotopic f hf A hc
  have he : SubgroupLoops.projectedLoop G A (b * q) hc = twoArmClosedLoop P Q := by
    apply ClosedLoop.ext_map
    ext z
    change π ((p.trans r) z) = (P.trans Q) z
    rw [Path.trans_apply,Path.trans_apply]
    split
    · rfl
    exact OrbitSurface.projection_smul G b _
  rw [he]
  exact h

end WP.Geometry.HyperbolicGaps.Normal
