import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLiouvillePeriodLevi

/-! A single set of period data for both the primitive and its positivity. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n

open Pieces.Moving Pieces.Moving.FibreIntegral SmoothCurves
open scoped Real
namespace Liouville



local notation "U₀" => complexAtlas hr
local notation "R₀" => comparisons hr
local notation "c₀" => complexify (WP.dimension g n)


variable {hr} {L : Fin n → ℝ} {N : Scalar hr L} {i : Index (families hr)}
    {x : RealModel (WP.dimension g n)}

local notation "J₀" => SmoothCurves.rotation (WP.dimension g n)


local notation "Z" => Model (WP.dimension g n) × Model (WP.dimension g n)
local notation "I₀" => Fin (WP.dimension g n)
local notation "Δ" => diagonalMap (WP.dimension g n)
variable {A : (Model (WP.dimension g n) × Model (WP.dimension g n)) → ℂ}
    {T : Fin (WP.dimension g n) → (Model (WP.dimension g n) × Model (WP.dimension g n)) → ℂ}
    {l : Fin (WP.dimension g n) → RealModel (WP.dimension g n) → ℝ}


def FramedReadout (f : V → ℝ) (l : I₀ → V → ℝ) (T : I₀ → Z → ℂ) (x : V) : Prop :=
  ∃ (U W : Set (Model d₀)) (a : Model d₀) (p : I₀ → Z → ℂ) (q : Model d₀ → ℂ),
    Convex ℝ U ∧ IsOpen U ∧ IsOpen W ∧ a ∈ U ∧ Δ x ∈ U ×ˢ W ∧
    (∀ y ∈ U ×ˢ W, ∀ j, ContDiffAt ℂ ∞ (p j) y) ∧
    (∀ y ∈ U ×ˢ W, ∀ j, ContDiffAt ℂ ∞ (T j) y) ∧
    (∀ y ∈ W, ContDiffAt ℂ ∞ q y) ∧ (∀ y ∈ U ×ˢ W, PeriodFrame p T y) ∧
    ∀ᶠ y in 𝓝 x, (∀ j, p j (Δ y) = (l j y : ℂ) ∧ imagPart (T j) y = 0) ∧
      f y = 4 * π * (actionIntegral a p T q (Δ y)).im

theorem integral_of_frame {f : V → ℝ} (h : FramedReadout f l T x) :
    ActionReadout f l T x := by
  obtain ⟨U,W,a,p,q,hu,ho,hw,ha,hx,hp,ht,hq,hi,he⟩ := h
  exact ⟨U,W,a,p,q,hu,ho,hw,ha,hx,hp,ht,hq,framed_isotropic hi,he⟩

theorem frame_congr {f q : V → ℝ} (h : FramedReadout f l T x) (he : q =ᶠ[𝓝 x] f) :
    FramedReadout q l T x := by
  obtain ⟨U,W,a,p,c,hu,ho,hw,ha,hx,hp,ht,hq,hi,hf⟩ := h
  refine ⟨U,W,a,p,c,hu,ho,hw,ha,hx,hp,ht,hq,hi,?_⟩
  filter_upwards [hf,he] with z hz he'
  rwa [he']

theorem readout_positive (hx : x ∈ smoothOpen hr i)
    (h : FramedReadout (N.value i) l T x) (hl : ∀ j, DifferentiableAt ℝ (l j) x) :
    N.Positive i x := by
  obtain ⟨A,hg⟩ := generated_of_readout (integral_of_frame h)
  obtain ⟨U,W,a,p,q,_,_,_,_,hz,hp,_,_,hi,he⟩ := h
  exact positive_of_frame hx hg hl (hp _ hz) (he.mono fun _ hy j => (hy.1 j).1) (hi _ hz)


end Liouville

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
