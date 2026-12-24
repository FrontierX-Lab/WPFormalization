import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicTwoPencil

/-! The doubly weighted coefficient defines an integrable density on the interior. -/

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

variable (E : FixedClosed hr) (G W : CrossWeight hr)

def pencilDensity (p : ℕ) (i : I₁) (y : V) :=
  G.value i y * (W.value i y * orderVolume (Ω₁ i y) (E.form i y) p)

private theorem pencil_cont_aux {d : ℕ} (p : ℕ) {x : RealModel d}
    {Q T : RealModel d → Alt d 2} {f k : RealModel d → ℝ}
    (hQ : ContinuousAt Q x) (hT : ContinuousAt T x)
    (hf : ContinuousAt f x) (hk : ContinuousAt k x) :
    ContinuousAt (fun y => f y * (k y * orderVolume (Q y) (T y) p)) x := by
  have hp : ContinuousAt (fun y => (Q y,T y)) x := hQ.prodMk hT
  have hu := (volume_continuous (d := d) p).continuousAt.comp hp
  exact hf.mul (hk.mul hu)

theorem pencil_continuous (p : ℕ) (i : I₁) (y : V) (hy : y ∈ interior hr i) :
    ContinuousAt (K.pencilDensity E G W p i) y :=
  pencil_cont_aux p (scalar_closed hr K.N i hy.2).1 (E.closed i y hy).1
    (G.smooth i y hy).continuousAt (W.smooth i y hy).continuousAt

theorem pencil_compatible (p : ℕ) (e : Arrow S₀) (x : V) (hx : x ∈ (Y₀).overlap e)
    (hy : x ∈ interior hr e.i) :
    K.pencilDensity E G W p e.i x =
      (fderiv ℝ ((Y₀).arrow e) x).det * K.pencilDensity E G W p e.j ((Y₀).arrow e x) := by
  have hg : G.value e.i x = G.value e.j ((Y₀).arrow e x) := G.invariant e x hx hy
  have hw : W.value e.i x = W.value e.j ((Y₀).arrow e x) := W.invariant e x hx hy
  have hq : Ω₁ e.i x = (Ω₁ e.j ((Y₀).arrow e x)).compContinuousLinearMap
      (fderiv ℝ ((Y₀).arrow e) x) := scalar_compatible hr K.N K.height e x hx hy
  have he : E.form e.i x = (E.form e.j ((Y₀).arrow e x)).compContinuousLinearMap
      (fderiv ℝ ((Y₀).arrow e) x) := E.invariant e x hx hy
  rw [pencilDensity,pencilDensity,hg,hw,hq,he,volume_pullback]
  ring

theorem pencil_integrable (hc : ∀ i, ContinuousOn (E.form i) ((Y₀).chart i))
    (p : ℕ) (l : b₀) :
    Integrable fun y => ((V₀).normalized S₀ l).realWeight y *
      K.pencilDensity E G W p (i₀ l) y := by
  have ht := K.fixed_degree_integrable E.form hc l p
  have hh := W.integrable_mul l ht (fun _ hw => by rw [hw,zero_mul])
  have hi := G.integrable_mul l hh (fun _ hw => by rw [hw,zero_mul,mul_zero])
  refine hi.congr (Eventually.of_forall fun y => ?_)
  simp only [pencilDensity]
  ring

end Drop.MeasuredCut
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
