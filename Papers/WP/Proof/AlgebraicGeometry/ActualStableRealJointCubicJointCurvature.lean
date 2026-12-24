import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointPairing
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinNativeTrace

/-! Pull the actual WP form across an overlap which reorders the labels. -/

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

theorem joint_read (hK : ActualReflection hr₁ K.J) (hN : GoodPotential hr₁ K.N)
    {j : Fin d₁} (R : Cut (D₁) j) (hp : ∀ b ∈ ends R, ForwardEnd (P₁) b)
    (hl : (ends R).length = n + 1) (i : I₁) {x : V} (hx : x ∈ smoothOpen hr₁ i) :
    ∃ (f : V → Raw) (hf : Regular f x),
      (∀ᶠ z in 𝓝 x, ∃ _ : Smooth (Y₁ i z).prestable.projection,
        UniformizedBy hr₁ (Y₁ i z) (f z)) ∧
      ∀ v w, K.N.metrics.curvature 0 i x ![v, w] =
        -surfaceFunctional hf R (fun d hd => (hp d hd).peripheral) w v := by
  let _ := actual_marking_countable hr₁
  have hd : 0 < d₁ := by rw [Collision.dimension_succ hr]; omega
  obtain ⟨μ,hm⟩ := thick_metric hr₁
  obtain ⟨W,hW⟩ := adapted_windows (frames hr₁) hr₁
  let N := markedScalar μ hW (flat_nodes hr₁ hm)
  have hc := native_recharts (Nat.succ_pos _) hd K.J hK μ hW hm
  have he := native_curvature_eq (Nat.succ_pos _) _ K.N N K.height hN K.cuffs K.plots hc hx
  rw [he]
  exact marked_read μ hW hm j R hp hl i x hx

set_option maxHeartbeats 1900000 in
-- Compare the two measured scalar curvatures through the pointed surface pairing.
theorem joint_curvature (hK : ActualReflection hr₁ K.J) (hN : GoodPotential hr₁ K.N)
    {u : Fin n} {b : ℝ} (L : MeasuredCut hr u b)
    (hL : ActualReflection hr₁ L.J) (hM : GoodPotential hr₁ L.N)
    {i j : I₁} {x : V} (hx : x ∈ smoothOpen hr₁ i) {φ : V → V}
    (hy : φ x ∈ smoothOpen hr₁ j) (hφ : ContDiffAt ℝ 1 φ x)
    {τ : Equiv.Perm (Fin (n + 1))}
    (ha : ∀ᶠ z in 𝓝 x, Nonempty (relabelStableFamily (Y₁ i z) τ ⟶
      Pieces.curve (domains hr₁) j (c₁ (φ z)))) (v w : V) :
    K.N.metrics.curvature 0 i x ![v,w] =
      L.N.metrics.curvature 0 j (φ x) ![fderiv ℝ φ x v,fderiv ℝ φ x w] := by
  have hd : 0 < d₁ := by rw [Collision.dimension_succ hr]; omega
  obtain ⟨R,hp,hl⟩ := marked_cut (D₁) ⟨0,hd⟩ (actualWPPeripheral_positive _ _ _)
  obtain ⟨f,hf,h₁,h₂⟩ := K.joint_read hK hN R hp hl i hx
  obtain ⟨q,hq,h₃,h₄⟩ := L.joint_read hL hM R hp hl j hy
  rw [h₂,h₄,joint_pairing (Nat.succ_pos _) R hp hl hφ ha hf hq h₁ h₃]

end Drop.MeasuredCut
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
