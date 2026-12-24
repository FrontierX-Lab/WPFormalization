import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointCurvature

/-! The measured projection reads every relabelled pair on the same physical overlap. -/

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

theorem joint_projection (hK : ActualReflection hr₁ K.J)
    (i : I₁) {x : V} (hx : x ∈ smoothOpen hr₁ i) (ρ : Raw)
    (hu : letI := hx.2; UniformizedBy hr₁ (Y₁ i x) ρ) (b c : Fin (n + 1)) :
    pairMoment b c (K.projection i x) = pairMoment b c (toModuli ρ) := by
  let _ := hx.2
  obtain ⟨_,e,_,_,he,κ,ht,hread⟩ := hK
  unfold projection
  rw [Identification.point_eq _ _ _ _ hx,hread _ hx.2 ρ]
  · exact pair_mirror e he ρ (κ ρ) (ht ρ) b c
  exact UniformizedBy.unique hr₁ _ ρ ((Surface.uniformizes hr₁) (Y₁ i x)).choose_spec hu

theorem joint_moment_change (hK : ActualReflection hr₁ K.J)
    {u : Fin n} {b : ℝ} (L : MeasuredCut hr u b) (hL : ActualReflection hr₁ L.J)
    {i j : I₁} {x y : V} (hx : x ∈ smoothOpen hr₁ i) (hy : y ∈ smoothOpen hr₁ j)
    {τ : Equiv.Perm (Fin (n + 1))}
    (ha : Nonempty (relabelStableFamily (Y₁ i x) τ ⟶ Y₁ j y)) (p q : Fin (n + 1)) :
    pairMoment p q (L.projection j y) = pairMoment (τ p) (τ q) (K.projection i x) := by
  let _ := hx.2
  let _ := hy.2
  obtain ⟨ρ,hρ⟩ := Surface.uniformizes hr₁ (Y₁ i x)
  obtain ⟨σ,hσ⟩ := Surface.uniformizes hr₁ (Y₁ j y)
  rw [L.joint_projection hL j hy σ hσ,K.joint_projection hK i hx ρ hρ]
  exact joint_moment ha.some hρ hσ p q

end Drop.MeasuredCut
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
