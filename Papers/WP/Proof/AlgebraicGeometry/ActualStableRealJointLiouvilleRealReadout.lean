import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLiouvilleMeasuredPeriods

/-! Recover the action integral and strict positivity using period relations on real points only. -/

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



def RealReadout (f : V → ℝ) (l : I₀ → V → ℝ) (T : I₀ → Z → ℂ) (x : V) : Prop :=
  ∃ (U W : Set (Model d₀)) (a : Model d₀) (p : I₀ → Z → ℂ) (q : Model d₀ → ℂ),
    Convex ℝ U ∧ IsOpen U ∧ IsOpen W ∧ a ∈ U ∧ Δ x ∈ U ×ˢ W ∧
    (∀ y ∈ U ×ˢ W, ∀ j, ContDiffAt ℂ ∞ (p j) y) ∧
    (∀ y ∈ U ×ˢ W, ∀ j, ContDiffAt ℂ ∞ (T j) y) ∧
    (∀ y ∈ W, ContDiffAt ℂ ∞ q y) ∧
    ∀ᶠ y in 𝓝 x, RealPeriods l (fun j => realPart (T j)) y ∧
      (∀ j, p j (Δ y) = (l j y : ℂ) ∧ imagPart (T j) y = 0) ∧
      f y = 4 * π * (actionIntegral a p T q (Δ y)).im

theorem real_readout {f : V → ℝ} (h : RealReadout f l T x) :
    ActionReadout f l T x ∧ ∃ p, (∀ j, ContDiffAt ℂ ∞ (p j) (Δ x)) ∧
      (∀ᶠ y in 𝓝 x, ∀ j, p j (Δ y) = (l j y : ℂ)) ∧ PeriodFrame p T (Δ x) := by
  obtain ⟨U,W,a,p,q,hu,ho,hw,ha,hx,hp,ht,hq,he⟩ := h
  have hi : ∀ᶠ y in 𝓝 x, PeriodFrame p T (Δ y) := by
    filter_upwards [he,eventually_eventually_nhds.mpr he,(Δ).continuous.continuousAt.eventually
      ((ho.prod hw).eventually_mem hx)] with y hy hy' hy''
    refine frame_of_measured (hp _ hy'') (ht _ hy'') ?_ hy.1
    filter_upwards [hy'] with z hz
    intro j
    refine ⟨(hz.2.1 j).1,Complex.ext rfl ?_⟩
    rw [Complex.ofReal_im]
    exact (hz.2.1 j).2
  obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp hw _ hx.2
  let W' := Metric.ball (Δ x).2 r
  have hx' : Δ x ∈ U ×ˢ W' := ⟨hx.1,Metric.mem_ball_self hr⟩
  have hm : U ×ˢ W' ⊆ U ×ˢ W := Set.prod_mono_right hb
  have hs := diagonal_isotropic hu (convex_ball _ _) ho Metric.isOpen_ball hx'
    (fun z hz => hp z (hm hz)) (fun z hz => ht z (hm hz)) hi
  exact ⟨⟨U,W',a,p,q,hu,ho,Metric.isOpen_ball,ha,hx',
    fun z hz => hp z (hm hz),fun z hz => ht z (hm hz),fun z hz => hq z (hb hz),
    hs,he.mono fun _ h => h.2⟩,p,hp _ hx,he.mono fun _ h j => (h.2.1 j).1,hi.self_of_nhds⟩

theorem real_congr {f q : V → ℝ} (h : RealReadout f l T x) (he : q =ᶠ[𝓝 x] f) :
    RealReadout q l T x := by
  obtain ⟨U,W,a,p,c,hu,ho,hw,ha,hx,hp,ht,hq,hf⟩ := h
  refine ⟨U,W,a,p,c,hu,ho,hw,ha,hx,hp,ht,hq,?_⟩
  filter_upwards [hf,he] with z hz he'
  rwa [he']

theorem real_positive (hx : x ∈ smoothOpen hr i)
    (h : RealReadout (N.value i) l T x) (hl : ∀ j, DifferentiableAt ℝ (l j) x) :
    N.Positive i x := by
  obtain ⟨ha,p,hp,he,hi⟩ := real_readout h
  obtain ⟨A,hg⟩ := generated_of_readout ha
  exact positive_of_frame hx hg hl hp he hi

end Liouville

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
