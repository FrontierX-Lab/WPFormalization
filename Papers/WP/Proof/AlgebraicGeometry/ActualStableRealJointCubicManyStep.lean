import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicManyForm
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicManyLocal

/-! Remove an arbitrary axis in the original marking. -/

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

open Sparse.Cubic.JointCap Sparse.Cubic.ManyCap
variable {m : ℕ} (u : Fin (m + 1) → Fin n) (L : ∀ j, MeasuredCut hr (u j) a)
    (σ : Fin (m + 1) → Equiv.Perm (Fin (n + 1))) (r : Fin (m + 1) → ℕ)
local notation "mv" ρ:max => movedClosed (arrows hr) (StableReal.atlas hr₁) hr₁ ρ 2

open Sparse.Cubic.HighCap

set_option maxHeartbeats 2400000 in
-- Use the single common bound for every term after moving the selected marking.
theorem many_raw_step (hK : ActualReflection hr₁ K.J) (hN : GoodPotential hr₁ K.N)
    (hL : ∀ j, ActualReflection hr₁ (L j).J) (hM : ∀ j, GoodPotential hr₁ (L j).N)
    (h₀ : Function.Injective fun j => σ j 0)
    (h₁ : ∀ b j, σ b 0 ≠ σ j (u j).succ)
    (ε z : Fin (m + 1) → ℝ) (j : Fin (m + 1)) (q : ℕ)
    (hq : r j = q + 1) (hd : q < d₁) :
    Tendsto (fun s => K.manyRaw u σ r (manyForm hr u σ ε z) s +
      ∑ b : Fin (d₁ + 1), signed q b * K.manyRaw u σ (Function.update r j 0)
        (manyForm hr u σ ε (z + Pi.single j (node b))) s) (𝓝[>] 0) (𝓝 0) := by
  let τ := fun b => (σ b).trans (σ j).symm
  have hj : τ j = Equiv.refl _ := Equiv.self_trans_symm _
  have h₀' (b : Fin (m + 1)) (hb : b ≠ j) : τ b 0 ≠ 0 := by
    intro he
    exact hb (h₀ ((σ j).symm_apply_eq.mp he))
  have h₁' (b : Fin (m + 1)) (_ : b ≠ j) : τ b 0 ≠ (u j).succ :=
    fun he => h₁ b j ((σ j).symm_apply_eq.mp he)
  obtain ⟨C,hC⟩ := many_local_rate u L τ r hL hM j hj h₀' h₁' q hq hd (ε j)
    ((mv (σ j)) (manyForm hr u σ ε z))
  have ha := K.positive
  have ht : Tendsto (fun s : ℝ => s * C) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from
      tendsto_id.mono_right nhdsWithin_le_nhds).mul_const C)
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [hC,self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (by positivity : 0 < a / 12))] with s h hs hs'
  change 0 < s at hs
  change s < a / 12 at hs'
  have hu : 3 * s ≤ a / 4 := by linarith
  have he (b : Fin (d₁ + 1)) :=
    K.many_raw_move u L σ (Function.update r j 0) hK hN hL hM
      (manyForm hr u σ ε (z + Pi.single j (node b))) j hs hu
  rw [K.many_raw_move u L σ r hK hN hL hM _ j hs hu]
  simp_rw [he,many_form_step]
  exact h

end Drop.MeasuredCut
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
