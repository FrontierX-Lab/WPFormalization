import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicManyStep
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicManyEnd
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicManySum

/-! Remove all disjoint collars at a common scale and identify the resulting atlas mass. -/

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

open Sparse.Cubic

def completeMass (E : (Y₀).closedForms 2) :=
  ∑ l : b₀, ∫ y, ((V₀).normalized S₀ l).realWeight y *
    liouville (Ω₁ (i₀ l) y + E.val.val (i₀ l) y)

theorem many_raw_end (hK : ActualReflection hr₁ K.J)
    (hL : ∀ j, ActualReflection hr₁ (L j).J) (E : (Y₀).closedForms 2) :
    Tendsto (K.manyRaw u σ 0 E) (𝓝[>] 0) (𝓝 (K.completeMass E)) := by
  apply K.many_end u L σ hK hL E
  exact Eventually.of_forall fun _ _ _ => rfl

theorem many_raw_limit (hK : ActualReflection hr₁ K.J) (hN : GoodPotential hr₁ K.N)
    (hL : ∀ j, ActualReflection hr₁ (L j).J) (hM : ∀ j, GoodPotential hr₁ (L j).N)
    (h₀ : Function.Injective fun j => σ j 0)
    (h₁ : ∀ b j, σ b 0 ≠ σ j (u j).succ)
    (ε : Fin (m + 1) → ℝ) (k : Fin (m + 1) → ℕ) (hd : ∀ i, k i < d₁) :
    Tendsto (K.manyRaw u σ (fun i => k i + 1) 0) (𝓝[>] 0)
      (𝓝 ((-1 : ℝ) ^ (m+1) * HighCap.sample d₁ k
        (fun j => K.completeMass (manyForm hr u σ ε (fun i => node (j i)))))) := by
  let F := fun r z => K.manyRaw u σ r (manyForm hr u σ ε z)
  have hs := many_sum F k d₁ (fun r z i hi =>
    K.many_raw_step u L σ r hK hN hL hM h₀ h₁ ε z i (k i) hi (hd i))
  have hh : Tendsto (fun s => HighCap.sample d₁ k
      (fun j => F 0 (fun i => node (j i)) s)) (𝓝[>] 0)
      (𝓝 (HighCap.sample d₁ k
        (fun j => K.completeMass (manyForm hr u σ ε (fun i => node (j i)))))) := by
    refine tendsto_finsetSum Finset.univ fun j _ => ?_
    exact (K.many_raw_end u L σ hK hL (manyForm hr u σ ε (fun i => node (j i)))).const_mul _
  have h := hs.add (hh.const_mul ((-1 : ℝ) ^ (m+1)))
  simpa only [F,many_form_zero,sub_add_cancel,zero_add] using h

end Drop.MeasuredCut
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
