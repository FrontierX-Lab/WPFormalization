import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicManyRaw

/-! Add one compact curvature parameter in the active marking. -/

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

def manyForm (hr : 2 < 2 * g + n) (u : Fin (m + 1) → Fin n)
    (σ : Fin (m + 1) → Equiv.Perm (Fin (n + 1))) (ε z : Fin (m + 1) → ℝ) :
    (realDiagram (arrows hr)).closedForms 2 :=
  ∑ j, z j • movedClosed (arrows hr) (StableReal.atlas (stable_succ hr)) (stable_succ hr)
    (σ j).symm 2 (-cotangentForm (localized hr (u j) (ε j)))

variable (ε z : Fin (m + 1) → ℝ)

set_option maxHeartbeats 1200000 in
-- Composition acts on the submodule of global closed two-forms.
theorem many_form_step (j : Fin (m + 1)) (x : ℝ) :
    (mv (σ j)) (manyForm hr u σ ε (z + Pi.single j x)) =
      (mv (σ j)) (manyForm hr u σ ε z) + x • (-cotangentForm (localized hr (u j) (ε j))) := by
  let T (i : Fin (m + 1)) := -cotangentForm (localized hr (u i) (ε i))
  have he : manyForm hr u σ ε (z + Pi.single j x) = manyForm hr u σ ε z +
      x • (mv (σ j).symm) (T j) := by
    simp only [manyForm,Pi.add_apply,add_smul,Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single j]
    · rw [Pi.single_eq_same]
    · intro b _ hb
      rw [Pi.single_eq_of_ne hb,zero_smul]
    · simp
  have hT : (mv (σ j)) ((mv (σ j).symm) (T j)) = T j := by
    rw [← moved_comp,Equiv.self_trans_symm,moved_refl]
  rw [he,map_add,map_smul,hT]

theorem many_form_zero (hr : 2 < 2 * g + n) :
    manyForm hr u σ ε 0 = 0 := by simp [manyForm]

end Drop.MeasuredCut
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
