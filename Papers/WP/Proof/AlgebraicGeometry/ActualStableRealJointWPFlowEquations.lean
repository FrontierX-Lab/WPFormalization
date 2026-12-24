import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowPost

/-! The Beltrami coefficient for a motion of the uniformizing disk. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric Set
open scoped Manifold ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Surface.Variation

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
open WP.Geometry.Prestable IsManifold
open Collision (stable_succ dimension_succ)

attribute [local instance] finiteType
local notation "K₀" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ} {hr : 2 < 2 * g + n}

variable {j : Index (families hr)} {x : Model (WP.dimension g n)}
  (hx : x ∈ (domains hr j).coordinates.domain)
  [Smooth ((domains hr).curve j x).prestable.projection]
  (S : System (Drop.forget hr) ((domains hr).curve j x))
  (i k : Fin S.size) {z v : ℂ}
local notation "Y" => Pieces.curve (domains hr) j x
local notation "X" => Surface hr Y
local notation "V" => Model (WP.dimension g n)
local notation "base" => StableMarkedFamilyOver.family (Pieces.family (domains hr) j)
local notation "pr" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base)
local notation "X₀" => PointedPrestableFamily.curve (StableMarkedCurveFamily.prestable base)
local notation "place" => Point X₀
local notation "coords" => FramedChart.coordinates (domains hr j)
local notation "π₀" => pullback.fst pr (LocalChart.point coords x)
local notation "p" i:max => parametrization hr (S.disk i)
local notation "r" i:max => Disk.r (Disk.small (System.disk S i))
local notation "H" i:max => Patch.familyPoint (S.patch i) (comparisons hr) hx
  (dimension_succ hr) (atlas hr) (atlas (stable_succ hr))
local notation "Q" i:max => Patch.recover (S.patch i) (comparisons hr) hx
  (dimension_succ hr) (atlas hr) (atlas (stable_succ hr))
local notation "core" => (V × ℂ) × Model S.size
local notation "germ" => System.FamilyGerm (P := domains hr) (j := j)

variable (I : Finset (Fin S.size)) (a : Fin S.size → Model (WP.dimension g n) → ℂ)
local notation "F₀" => (V → X → place)

local notation "s₀" => sample S i
local notation "u₀" => Travels hx S Finset.univ

local notation "Z" y:max => Pieces.curve (domains hr) j y
local notation "Y₁" y:max => Surface hr (Z y)
local notation "A" y:max => above (hr := hr) (j := j) (x := y)

open scoped UpperHalfPlane MatrixGroups
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.GenuineChildCut WP.V5.Local.BorderedWP WP.V5.Local.WPSource
open Physical.Holonomy.Goldman.Periods.Filling
open Physical.Holonomy.Goldman.Periods.Filling.Developing
open WP.Analysis.PlanarRegularity WP.Analysis.PlanarRegularity.Beltrami
open Surface.Path
local notation "𝔻₀" => ball (0 : ℂ) 1
local notation "R₀" => actualWPReference g n hr
local notation "Cₛ" => CompleteSurface (Subtype.val (R₀))
local notation "SL₂" => SL(2, ℝ)

theorem mark_patch (G : F₀) (h : u₀ G) (hz : z ∈ ball 0 (r i)) :
    ∃ r' : ℝ, 0 < r' ∧ ∃ (Φ : V → C(↥(closedBall z r'), ℂ)) (f : V → ℂ → ℂ),
      AnalyticAt ℂ Φ x ∧
      ∀ᶠ q : V × ℂ in 𝓝 (x, z), G q.1 ((p i) q.2) = (H i) (q.1, f q.1 q.2) ∧
        (germ) (H i) (Q i) (q.1, f q.1 q.2) ∧
        ∀ h : q.2 ∈ closedBall z r', Φ x ⟨q.2, h⟩ = 0 ∧ ContDiffAt ℝ 1 (f q.1) q.2 ∧
          dbar (f q.1) q.2 = Φ q.1 ⟨q.2, h⟩ * dz (f q.1) q.2 := by
  obtain ⟨T,hT,ht,hg⟩ := local_identity hx S i G h hz
  let P : V →L[ℂ] core := ((ContinuousLinearMap.id ℂ V).prod 0).prod 0
  let b := fun w : ℂ => sample S i (0,w)
  have he (y : V) (w : ℂ) : P y + b w = sample S i (y,w) := by
    simp [P,b,sample]
  have ha : AnalyticAt ℂ T (P x + b z) := he x z ▸ hT
  have hb : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ 1 b w := by
    filter_upwards [isOpen_ball.eventually_mem hz] with w hw
    exact ((sample_smooth S i (q := (0,w)) hw).comp w
      (contDiffAt_const.prodMk contDiffAt_id)).of_le (by simp)
  have he' (y : V) (w : ℂ) : Beltrami.offset P b T y w = T (s₀ (y,w)) := by
    rw [Beltrami.offset,he]
  obtain ⟨r',hr',Φ,hΦ,hp⟩ := coefficient P b T ha hb (by simpa only [he'] using ht)
  refine ⟨r',hr',Φ,Beltrami.offset P b T,hΦ,?_⟩
  have hc := hT.continuousAt.comp (sample_smooth S i (q := (x,z)) hz).continuousAt
  have hn := (continuousAt_fst.prodMk hc).tendsto
  rw [Function.comp_apply,ht.self_of_nhds] at hn
  filter_upwards [hp,hg,hn.eventually (genuine hx S i hz)] with q hq hg' hn'
  refine ⟨?_,?_,hq⟩
  · rw [he']; exact hg'
  · rw [he']; exact hn'


def PlaneLift (G : F₀) (P : ℂ → X) (L : V → ℂ → ℂ) : Prop :=
  ∀ᶠ y in 𝓝 x, L y 0 = 0 ∧ (∃ u : ↥𝔻₀ ≃ₜ ↥𝔻₀, ∀ w : ↥𝔻₀, L y w = (u w).val) ∧
    ∃ (_ : Smooth (Z y).prestable.projection) (E : Cₛ ≃ₜ Y₁ y) (U : ℍ ≃ₜ ℍ) (T : SL₂),
      y ∈ (coords).domain ∧ Path.BasedPlane hr (Z y) E U ∧
      ∀ z, G y (P z) = (A y) (Path.plane hr (Z y) E U T (L y z))

theorem plane_equations (G : F₀) (h : u₀ G) {E : Cₛ ≃ₜ X} {F : ℍ ≃ₜ ℍ}
    {T₀ : SL₂} (hb₀ : Path.BasedPlane hr Y E F) (L : V → ℂ → ℂ)
    (hL : PlaneLift G (Path.plane hr Y E F T₀) L) :
    Working x L 𝔻₀ := by
  apply paste_coefficients (G := Path.plane hr Y E F T₀) (fun _ hz =>
    (plane_smooth hr Y T₀ hb₀ hz).continuousAt.continuousWithinAt)
  intro u
  obtain ⟨l,z,hz,rfl⟩ := cover S u
  obtain ⟨d,hd,Φ,f,hΦ,hp⟩ := mark_patch hx S l G h hz
  let R := diskChart hr Y (S.disk l)
  let D := R ∘ (Path.plane hr Y E F T₀)
  have hz' : z ∈ R.target := ball_subset_ball (S.disk l).small_lt.le hz
  obtain ⟨U,hU,W,hW,hq⟩ := mem_nhds_prod_iff.mp (eventually_eventually_nhds.mpr hp)
  obtain ⟨hc,hp'⟩ := local_read S l hz
  refine ⟨_,inter_mem (R.open_source.mem_nhds (R.map_target hz'))
    (hc (inter_mem hW (closedBall_mem_nhds _ hd))),?_⟩
  intro T hT ht hu
  have ha (w) (hw : w ∈ T) : AnalyticAt ℂ D w ∧ deriv D w ≠ 0 :=
    plane_regular hr Y T₀ hb₀ (S.disk l) (ht hw) (hu hw).1
  have hb : MapsTo D T (closedBall z d) := fun _ hw => (hu hw).2.2
  apply working_patch hT ha hb hΦ (f := f)
  filter_upwards [hL,hU] with y hy hy'
  obtain ⟨_,⟨v,hv⟩,hY,E',F',T',h₁,hb',h₂⟩ := hy
  intro w hw
  have hf := hq (show (y,D w) ∈ U ×ˢ W from ⟨hy',(hu hw).2.1⟩)
  obtain ⟨_,hg,h₃⟩ := hf.self_of_nhds
  obtain ⟨h₄,h₅,h₆⟩ := h₃ (hb hw)
  refine ⟨h₄,h₅,h₆,?_⟩
  have h₇ := homeo_at hv
  apply plane_post (T₀ := T') h₁ hb'
    (h₇.2.1.continuousAt (isOpen_ball.mem_nhds (ht hw)))
    (h₇.1 (ht hw)) hg
  have hn := (continuousAt_const (y := y)).prodMk (ha w hw).1.continuousAt
  filter_upwards [hn.eventually hf, (plane_smooth hr Y T₀ hb₀ (ht hw)).continuousAt.eventually
    (R.open_source.eventually_mem (hu hw).1)] with b he hu'
  have hs : (p l) (D b) = (Path.plane hr Y E F T₀) b := R.left_inv hu'
  exact he.1.symm.trans ((congrArg (G y) hs).trans (h₂ b))

end Surface.Variation
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
