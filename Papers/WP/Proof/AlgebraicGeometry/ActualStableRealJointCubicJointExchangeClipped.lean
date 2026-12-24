import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointExchangeShift
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointExchangeOperator

/-! Apply trace exchange to the inclusions of both complete copies of the drop atlas. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Pieces Forget Forget.Descent WP.External.TopPairing
open Collision (stable_succ)
open Physical OpenSmoothChartArrows MeasureTheory WP.External
open Physical.SmoothCurves Physical.Boundary Weak
open Sparse

namespace Drop.MeasuredCut

attribute [local instance] finiteType
variable {g n : ℕ} (hr : 2 < 2 * g + n)

local notation "S₀" => arrows hr
local notation "Y₀" => realDiagram S₀
local notation "V₀" => cover hr
local notation "d₀" => WP.dimension g (n + 1)
local notation "hr₁" => stable_succ hr
local notation "J₀" => Index (families hr₁)
local notation "W₁" => FiniteCover.tracePartition S₀ V₀
local notation "V" => RealModel d₀
local notation "b₀" => Fin (Exists.choose (finite hr))
local notation "i₀" b:max => Cutoff.target (FiniteCover.piece V₀ b)
local notation "W₂" => heightWeight (hr := hr)

variable {hr} (τ : Equiv.Perm (Fin (n + 1)))
local notation "R₀" => Relabel.pairs τ (arrows hr) (StableReal.atlas hr₁) hr₁
local notation "D₀" => realDiagram R₀
local notation "I₀" => Index (Relabel.copies τ (families hr₁))

theorem full_density_exchange {F F' : J₀ → V → ℝ}
    (hF : FullDensity (hr := hr) F) (hF' : FullDensity (hr := hr) F')
    (h : MixedDensity (hr := hr) τ F F') :
    (∑ l, ∫ y, ((V₀).normalized S₀ l).realWeight y * F (i₀ l) y) =
      ∑ l, ∫ y, ((V₀).normalized S₀ l).realWeight y * F' (i₀ l) y := by
  let p := Relabel.full τ (S₀) (StableReal.atlas hr₁) hr₁
  have hc (i : I₀) (y : V) (hy : y ∈ (D₀).chart i) :
      ContinuousAt (combineDensity (hr := hr) τ F F' i) y := by
    unfold combineDensity
    split
    · exact hF.1 (Relabel.forget τ i) _ hy
    exact hF'.1 (Relabel.forget τ i) _ hy
  have he := scalar_exchange (R₀) ((p true).push V₀) ((p false).push V₀)
    (combineDensity (hr := hr) τ F F') hc (combined_shift τ hF hF' h)
  have hw (b : Bool) (l : b₀) (x : V) :
      (((p b).push V₀).normalized (R₀) l).realWeight x =
        ((V₀).normalized S₀ l).realWeight x :=
    ((p b).normalized_eq V₀ l (complexify d₀ x)).symm
  simp_rw [hw] at he
  exact he

theorem clipped_exchange (H : Height hr₁) (R : ℝ) (hR : 0 < R)
    {F F' : J₀ → V → ℝ}
    (hc : ∀ i, ∀ y ∈ interior hr i, ContinuousAt (F i) y)
    (hc' : ∀ i, ∀ y ∈ interior hr i, ContinuousAt (F' i) y)
    (hF : DensityCompatible hr F) (hF' : DensityCompatible hr F')
    (h : DensityRelabel hr τ F F') :
    (∑ l, ∫ y, ((V₀).normalized S₀ l).realWeight y *
      (relabelCutoff (hr := hr) H R τ * F) (i₀ l) y) =
      ∑ l, ∫ y, ((V₀).normalized S₀ l).realWeight y *
        (exchangeCutoff (hr := hr) H R * F') (i₀ l) y :=
  full_density_exchange τ
    (cutoff_density hc hF (fun _ _ hx => relabel_cutoff_continuous H R τ hR hx)
      (fun _ _ hx hi => relabel_cutoff_off H R τ hR hx hi)
      (fun e _ hx => relabel_cutoff_arrow H R τ e hx))
    (cutoff_density hc' hF' (fun _ _ hx => exchange_cutoff_continuous H R hR hx)
      (fun _ _ hx hi => exchange_cutoff_off H R hR hx hi)
      (fun e _ hx => exchange_cutoff_arrow H R e hx))
    (fun _ _ _ _ hx hp => cutoff_mixed H R τ h hx hp)

end Drop.MeasuredCut
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
