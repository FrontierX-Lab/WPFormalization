import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicManyRate
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicManyRaw
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicManyPeel
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicManySample
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicHighCapProbe

/-! Remove one axis after moving it to the origin. -/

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
-- The passive slots are reindexed by succAbove in the two projection formulas.
theorem many_local_rate (hL : ∀ j, ActualReflection hr₁ (L j).J)
    (hM : ∀ j, GoodPotential hr₁ (L j).N) (j : Fin (m + 1)) (hj : σ j = Equiv.refl _)
    (h₀ : ∀ b, b ≠ j → σ b 0 ≠ 0) (h₁ : ∀ b, b ≠ j → σ b 0 ≠ (u j).succ)
    (q : ℕ) (hq : r j = q + 1) (hd : q < d₁) (ε : ℝ) (E : (Y₀).closedForms 2) :
    ∃ C : ℝ, ∀ᶠ s in 𝓝[>] (0:ℝ), ‖(L j).manyRaw u σ r E s +
      ∑ b : Fin (d₁ + 1), signed q b *
        (L j).manyRaw u σ (Function.update r j 0)
          (E + node b • (-cotangentForm (localized hr (u j) ε))) s‖ ≤ s * C := by
  let U := u ∘ j.succAbove
  let M := fun b => L (j.succAbove b)
  let τ := σ ∘ j.succAbove
  let k := r ∘ j.succAbove
  let hA := fun b => hL (j.succAbove b)
  let D := onInterior hr E
  have hc : ∀ i, ContinuousOn (D.form i) ((Y₀).chart i) :=
    fun i => (E.val.property.1 i).continuousOn
  obtain ⟨C,hC⟩ := (L j).many_step_rate U M τ k D hc (hL j) (hM j) hA
    (fun b => hM (j.succAbove b))
    (fun b => h₀ _ (Fin.succAbove_ne j b)) (fun b => h₁ _ (Fin.succAbove_ne j b)) ε q hd
  have ha := (L j).positive
  refine ⟨C,?_⟩
  filter_upwards [hC,self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (by positivity : 0 < a / 12))] with s h hs hs'
  change 0 < s at hs
  change s < a / 12 at hs'
  have hu : 3 * s ≤ a / 4 := by linarith
  let G := (L j).manyWeight U M τ (hL j) hA k hs hu
  let W := (L j).manyWeight u L σ (hL j) hL r hs hu
  let W' := (L j).manyWeight u L σ (hL j) hL (Function.update r j 0) hs hu
  have hw (i : I₁) (y : V) :
      W.value i y = G.value i y * iteratedDeriv (q+1) (rise s) ((L j).moment i y) := by
    rw [← hq]
    exact many_peel u L σ r hL hs hu j hj i y
  have hh := h hs hu
  change ‖(L j).manyMass (onInterior hr E) G ε 0 (q+1) s +
    orderWeight q * (L j).manyMass (onInterior hr E) G ε (q+1) 0 s‖ ≤ _ at hh
  rw [(L j).many_zero_mass E G W ε _ s hw,
    (L j).many_cap_mass E G W' ε q s (many_peel_zero u L σ r hL hs hu j hj),
    Finset.mul_sum] at hh
  simp only [← mul_assoc] at hh
  exact hh

end Drop.MeasuredCut
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
