import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicTwoFixed
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCrossFixedPolynomial

/-! Transport both measured curvature and the other collision representative in the same chart. -/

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

open Physical.Weak Forget.Descent WP.External.TopPairing
local notation "S₀" => arrows hr
local notation "V₀" => cover hr
local notation "b₀" => Fin (Exists.choose (finite hr))
local notation "i₀" b:max => Cutoff.target (FiniteCover.piece V₀ b)
local notation "Ω₁" i:max y:max => K.N.metrics.curvature 0 i y

open Sparse.Cubic.JointCap

variable {u : Fin n} {b : ℝ} (L : MeasuredCut hr u b)
    {τ : Equiv.Perm (Fin (n + 1))} {i j : Index (families (stable_succ hr))}
    {x : RealModel (WP.dimension g (n + 1))}
    {φ : RealModel (WP.dimension g (n + 1)) → RealModel (WP.dimension g (n + 1))}

theorem pair_across (hp : PairPath (hr := hr) τ i j φ x) :
    Across (arrows hr) τ.symm i j φ x := by
  refine ⟨hp.1,hp.2.1,?_⟩
  filter_upwards [hp.2.2.2.2] with z hz
  exact ⟨(relabelStableFamily_cancel _ τ).inv ≫ (relabelStableFamilyFunctor τ.symm).map hz.some⟩

theorem moved_cap_read (hp : PairPath (hr := hr) τ i j φ x) (hx : x ∈ (Y₀).chart i)
    (t : Fin n) (ε : ℝ) :
    (onInterior hr (movedCap hr τ.symm t ε)).form i x =
      (-(localized hr t ε).curvature.val j (φ x)).compContinuousLinearMap (fderiv ℝ φ x) :=
  moved_read (arrows hr) (StableReal.atlas hr₁) hr₁ τ.symm
    (-cotangentForm (localized hr t ε)).val hx (pair_across hp)

theorem pair_form (hK : ActualReflection hr₁ K.J) (hN : GoodPotential hr₁ K.N)
    (hL : ActualReflection hr₁ L.J) (hM : GoodPotential hr₁ L.N)
    (hp : PairPath (hr := hr) τ i j φ x) (hx : x ∈ interior hr i) :
    Ω₁ i x = (L.N.metrics.curvature 0 j (φ x)).compContinuousLinearMap (fderiv ℝ φ x) := by
  ext v
  have h := K.joint_curvature hK hN L hL hM hx.2 (pair_interior hp hx).2
    (hp.1.of_le (by simp)) hp.2.2.2.2 (v 0) (v 1)
  have he : ![v 0,v 1] = v := by ext k; fin_cases k <;> rfl
  have he' : ![fderiv ℝ φ x (v 0), fderiv ℝ φ x (v 1)] = (fderiv ℝ φ x) ∘ v := by
    funext k
    fin_cases k <;> rfl
  rw [he,he'] at h
  exact h

end Drop.MeasuredCut
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
