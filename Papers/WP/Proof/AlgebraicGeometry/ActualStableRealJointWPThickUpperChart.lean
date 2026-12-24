import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickImages
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickOldDisk
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickExclude

/-! A single separated chart near every active source point. -/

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
open Forget Forget.Descent Pieces Pieces.Moving
open Collision (stable_succ dimension_succ)
open Collision.FibrePatch Forget.Fibre.System
open Physical Physical.SmoothCurves Physical.Holonomy.Goldman.Periods
namespace Drop

attribute [local instance] finiteType
local notation "hr₁" => stable_succ hr
local notation "V" => RealModel (WP.dimension g n)
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n
local notation "c₀" => complexify d₀
local notation "R₀" => comparisons hr
local notation "D₀" => dimension_succ hr

open scoped Real


open Physical.Boundary
local notation "d₁" => WP.dimension g (n + 1)
local notation "R₁" => comparisons hr₁
local notation "J₁" => Index (families hr₁)

variable {hr} (μ : SourceMetric hr) (N : InteriorSource hr)
    {W : NormalWindows (frames hr)} (hW : AdaptedWindows W)
    {i : Index (families hr)} {x : RealModel (WP.dimension g n)}

local notation "Y" => Pieces.curve (domains hr) i (c₀ x)
local notation "Sys" => Forget.Fibre.System (forget hr) (Y)

open Moving.FibreIntegral Moving.FibreIntegral.Relative.Density

open Forget.Fibre Physical.Liouville

open Surface
variable (U : UniformizesCurves hr)


local notation "Q" => source hr


open WP.Geometry.Prestable WP.Geometry.SectionConormal Tail
local notation "k₀" => Spec (CommRingCat.of ℂ)
local notation "h₃" => (of_decide_eq_true rfl : 2 < 2 * 0 + 3)
variable {h : 2 < 2 * 0 + n} (V₀ : UniformizesCurves h)
    (C : StableMarkedCurveFamily k₀ 0 3) [Smooth C.prestable.projection]
    (s : unit k₀ ≅ markedCotangent C 0) (M : SourceMetric h)

local notation "Q₀" => source h
local notation "I₀" => Index (families (stable_succ h))
local notation "d₊" => WP.dimension 0 (n + 1)

open Sphere Metric WP.Geometry.ComponentStability
open scoped Manifold

variable (R : StableMarkedCurveFamily k₀ 0 n) [Smooth R.prestable.projection]


open Filling WP.V5.Local.BorderedWP WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.FilledComplex
local notation "U₃" => genusZero_uniformizes h₃
local notation "Δ₀" => linearGroup (markedImage (Classical.choose ((U₃) C)))
local notation "J₃" => develop h₃ (U₃) C
local notation "L₀" => loc h₃ C false

open Clutch.Contract Extension

local notation "h₄" => (of_decide_eq_true rfl : 2 < 2 * 0 + 4)
local notation "P₄" => domains h₄
local notation "F₄" => forget h₄
local notation "Q₄" => source h₄
local notation "I₅" => Index (families (stable_succ h₄))
local notation "d₅" => WP.dimension 0 (4 + 1)
variable (V₄ : UniformizesCurves h₄) (M₄ : SourceMetric h₄)
    (hf : FlatAtSites h₄ (specialSites h₄) M₄) (j : I₅)
local notation "i₄" => Projection.onIndex (F₄) j
local notation "A₄" => Pieces.family (P₄) (i₄)
local notation "H₄" => StableMarkedFamilyOver.family (A₄)
local notation "base" => FramedChart.coordinates ((P₄) (i₄))
local notation "X₄" y:max => LocalChart.point (base) (Projection.onChart (F₄) j y)
local notation "ρ" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable (H₄))
local notation "m₀" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable (H₄))
local notation "b₀" => StableMarkedFamilyOver.ground (A₄)


include s hf
set_option maxHeartbeats 650000 in
-- The chosen trinion map need not be the same in different charts.
theorem upper_chart {x : Model d₅} (hx : x ∈ (Q₄ j).coordinates.domain)
    (hu : (Q₄).orbit ⟨j, x, hx⟩ ∈ activeCurvature h₄ M₄) :
    ∃ b : ℝ, ∀ᶠ y in 𝓝 x, Smooth ((Q₄).curve j y).prestable.projection →
      Real.log (hyperbolicSquare h₄ V₄ j y) - Real.log (M₄.normSq j y) ≤ b := by
  let _ := ((P₄) (i₄)).affine
  let _ := reduced_piece (P₄) (i₄)
  obtain ⟨h₁,h₂⟩ := active_regular h₄ hf j hx hu
  let u := ((F₄).fixed j hx (𝟙 _)).point
  have ha t : u ≠ (cartesianStableFamily (H₄) (X₄ x)).prestable.marks t := by
    intro h'
    exact h₂ t (((F₄).zero_iff h₄ j t hx).mpr
      ((((F₄).fixed j hx (𝟙 _)).point_eq_iff t).mp h'))
  have hg (y) (hy : y ∈ (Q₄ j).coordinates.domain) : (X₄ y) ≫ (b₀) = 𝟙 _ :=
    (base).ground_eq ((F₄).mapsChart j hy)
  obtain ⟨w,q,hq,hw,hc,hi⟩ := separating_map (A₄) (X₄ x) (hg x hx) u h₁ ha C
  obtain ⟨f,a,hf',ha',ht⟩ := trinion_samples C (F₄) j hx q hq
  have hb (y) (hy : y ∈ (Q₄ j).coordinates.domain)
      (hy' : ∀ i, (a i y).point = (X₄ y) ≫ (m₀) i ≫ q) (i : Fin 3) :
      a (w i) y = Surface.marked h₃ i := by
    apply Surface.ext
    rw [hy',hw,← Category.assoc,hg y hy,Category.id_comp]
    rfl
  have hs (i) : f x ≠ a i x := by
    intro h'
    have he := congrArg Surface.point h'
    rw [ht.self_of_nhds.2 hx,ht.self_of_nhds.1] at he
    exact hc i he
  have ho (i) : f x ≠ Surface.marked h₃ i :=
    (hs (w i)).trans_eq (hb _ hx ht.self_of_nhds.1 i)
  obtain ⟨r,hr,hr'⟩ := exclude C f a hf' ha' ho hs
  obtain ⟨b,hb'⟩ := separated_bound V₄ C s M₄ (f x) ho hr
  refine ⟨b,?_⟩
  filter_upwards [ht,hr',hf'.eventually hb',(Q₄ j).coordinates.isOpen.mem_nhds hx]
    with y hy ht' hy' hv hsm
  let A := (F₄).fixed j hv (𝟙 _)
  let R := cartesianStableFamily (H₄) (X₄ y)
  obtain ⟨hR,hn⟩ := smooth_old A hsm
  let _ : Smooth R.prestable.projection := hR
  obtain ⟨J,hJ,hp⟩ := trinion_images C (A₄) (X₄ y) h₄ (hg y hv) q hq
    (hi _ (hg y hv) hR) (fun i => a i y) hy.1
  obtain ⟨D,hD,⟨α⟩⟩ := chart_disk A hn
  have h₀ := mem_ball_self (x := (0 : ℂ)) D.disk.pos
  rw [chart_same M₄ V₄ j D.i hv (D.lands 0) α]
  apply hy' R D J (fun i => ⟨w i,(hJ _).trans (hb y hv hy.1 i)⟩) 0 h₀
    (fun i => hD.trans_ne (hn i))
  · apply Surface.ext
    rw [hp,param_point _ _ h₀,hD]
    exact (hy.2 hv).symm
  intro t h' i
  rw [hJ]
  exact ht' t h' i

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
