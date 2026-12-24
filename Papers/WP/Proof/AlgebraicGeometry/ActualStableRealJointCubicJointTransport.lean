import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointOverlap

/-! Transport an actual pair measurement, its differential and the WP energy across charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource
open Physical Physical.SmoothCurves Physical.Holonomy Physical.Holonomy.Goldman
open Physical.Holonomy.Goldman.Periods
open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open Drop Drop.Extension Drop.Genus Pieces.Moving
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal Physical.Surgery
open Physical.Boundary

open Collision (stable_succ)
open Surface Forget.Fibre Forget.Fibre.System Relative

namespace Drop.MeasuredCut

variable {g n : ℕ} {hr : 2 < 2 * g + n} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a)
local notation "hr₁" => stable_succ hr
local notation "d₁" => WP.dimension g (n + 1)
local notation "V" => RealModel d₁
local notation "c₁" => complexify d₁
local notation "I₁" => Index (families hr₁)

local notation "P₁" => actualWPPeripheral g (n + 1) hr₁
local notation "D₁" => actualWPPants g (n + 1) hr₁
local notation "Raw" => BorderedWP.MarkedRepresentation (P₁) 0
local notation "Y₁" i:max z:max => Pieces.curve (domains hr₁) i (c₁ z)
attribute [local instance] finiteType
open Sparse
local notation "Y₀" => realDiagram (arrows hr)
local notation "J₀" => SmoothCurves.rotation d₁

variable {u : Fin n} {b : ℝ} (L : MeasuredCut hr u b) {τ : Equiv.Perm (Fin (n + 1))}
    {i j : Index (families (stable_succ hr))} {x : RealModel (WP.dimension g (n + 1))}
    {φ : RealModel (WP.dimension g (n + 1)) → RealModel (WP.dimension g (n + 1))}

private theorem transfer_relabelled {Y Z : Object g (n + 1)}
    (ha : Nonempty (relabelStableFamily Y τ ⟶ Z)) (hx : Smooth Y.prestable.projection) :
    Smooth Z.prestable.projection :=
  smooth_transfer ha.some hx

theorem pair_interior (hp : PairPath (hr := hr) τ i j φ x) (hx : x ∈ interior hr i) :
    φ x ∈ interior hr j := by
  have ha := hp.2.2.2.2.self_of_nhds
  exact ⟨hp.2.1,(Sparse.Transfer.inside hr).sub _ hp.2.1,transfer_relabelled ha hx.2.2⟩

def otherMoment (τ : Equiv.Perm (Fin (n + 1))) (u : Fin n) (i : I₁) : V → ℝ :=
  pairMoment (τ 0) (τ u.succ) ∘ K.projection i

theorem pair_germ (hK : ActualReflection hr₁ K.J) (hL : ActualReflection hr₁ L.J)
    (hp : PairPath (hr := hr) τ i j φ x) (hx : x ∈ interior hr i) :
    K.otherMoment τ u i =ᶠ[𝓝 x] L.moment j ∘ φ := by
  have ht := hp.1.continuousAt.eventually
    ((smooth_open hr₁ j).eventually_mem (pair_interior hp hx).2)
  filter_upwards [ht,hp.2.2.2.2,(smooth_open hr₁ i).eventually_mem hx.2] with z hz ha hi
  exact (K.joint_moment_change hK L hL hi hz ha 0 u.succ).symm

theorem pair_differential (hK : ActualReflection hr₁ K.J) (hL : ActualReflection hr₁ L.J)
    (hp : PairPath (hr := hr) τ i j φ x) (hx : x ∈ interior hr i)
    (hs : L.moment j (φ x) < b / 2) :
    fderiv ℝ (K.otherMoment τ u i) x =
      (fderiv ℝ (L.moment j) (φ x)).comp (fderiv ℝ φ x) := by
  rw [(K.pair_germ L hK hL hp hx).fderiv_eq]
  exact fderiv_comp x ((L.strip_smooth j ⟨pair_interior hp hx,hs⟩).differentiableAt
    (by simp)) (hp.1.differentiableAt (by simp))

theorem pair_energy (hK : ActualReflection hr₁ K.J) (hN : GoodPotential hr₁ K.N)
    (hL : ActualReflection hr₁ L.J) (hM : GoodPotential hr₁ L.N)
    (hp : PairPath (hr := hr) τ i j φ x) (hx : x ∈ interior hr i) (v : V) :
    K.N.metrics.curvature 0 i x ![v,J₀ v] =
      L.N.metrics.curvature 0 j (φ x) ![fderiv ℝ φ x v,J₀ (fderiv ℝ φ x v)] := by
  rw [K.joint_curvature hK hN L hL hM hx.2 (pair_interior hp hx).2
    (hp.1.of_le (by simp)) hp.2.2.2.2, hp.2.2.2.1]

end Drop.MeasuredCut
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
