import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointExchangePath

/-! Transport the same proper cutoff across both copies of the relabelled atlas. -/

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

variable {hr} (H : Height (stable_succ hr)) (R : ℝ) (τ : Equiv.Perm (Fin (n + 1)))
  {i j : Index (families (stable_succ hr))}
  {φ : RealModel (WP.dimension g (n + 1)) → RealModel (WP.dimension g (n + 1))}
  {x y : RealModel (WP.dimension g (n + 1))}

local notation "Y₁" i:max z:max => Pieces.curve (domains hr₁) i (complexify d₀ z)

theorem exchange_cutoff_rel (hx : x ∈ (Y₀).chart i) (hy : y ∈ (Y₀).chart j)
    (h : Nonempty ((Y₁ i x) ⟶ (Y₁ j y))) :
    exchangeCutoff (hr := hr) H R i x = exchangeCutoff (hr := hr) H R j y := by
  obtain ⟨e,ha,hb,ho,he⟩ := (real_overlap_iff (S₀) i j ⟨x,hx⟩ ⟨y,hy⟩).mp h
  have hh := exchange_cutoff_arrow H R e ho
  rw [ha,hb,he] at hh
  exact hh

def relabelCutoff (i : J₀) (x : V) : ℝ := by
  classical
  exact if h : x ∈ (Y₀).chart i then
    let p := pair_path τ h
    exchangeCutoff (hr := hr) H R p.choose (p.choose_spec.choose x)
    else 0

theorem relabel_cutoff_rel (hx : x ∈ (Y₀).chart i) (hy : y ∈ (Y₀).chart j)
    (h : Nonempty (relabelStableFamily (Y₁ i x) τ ⟶ (Y₁ j y))) :
    relabelCutoff (hr := hr) H R τ i x = exchangeCutoff (hr := hr) H R j y := by
  rw [relabelCutoff, dite_eq_left hx]
  have hp := (pair_path τ hx).choose_spec.choose_spec.self_of_nhds
  exact exchange_cutoff_rel H R hp.2.1 hy
    ⟨Groupoid.inv hp.2.2.2.2.self_of_nhds.some ≫ h.some⟩

theorem relabel_cutoff_arrow (e : Arrow S₀) (hx : x ∈ (Y₀).overlap e) :
    relabelCutoff (hr := hr) H R τ e.i x = relabelCutoff (hr := hr) H R τ e.j ((Y₀).arrow e x) := by
  have hy : (Y₀).arrow e x ∈ (Y₀).chart e.j := (Y₀).mapsTo _ hx
  obtain ⟨j,φ,hφ⟩ := pair_path τ hy
  have hp := hφ.self_of_nhds
  have hh := hp.2.2.2.2.self_of_nhds
  have hf := (relabelStableFamilyFunctor τ).map (Transfer.rel_arrow e hx).some
  exact (relabel_cutoff_rel H R τ ((Y₀).overlapSub e hx) hp.2.1 ⟨hf ≫ hh.some⟩).trans
    (relabel_cutoff_rel H R τ hy hp.2.1 hh).symm

theorem relabel_cutoff_germ (hx : x ∈ (Y₀).chart i) (hp : PairPath (hr := hr) τ i j φ x) :
    relabelCutoff (hr := hr) H R τ i =ᶠ[𝓝 x] exchangeCutoff (hr := hr) H R j ∘ φ := by
  filter_upwards [((Y₀).chartOpen i).mem_nhds hx, hp.2.2.2.2,
    hp.1.continuousAt.eventually (((Y₀).chartOpen j).eventually_mem hp.2.1)] with z hz ha hb
  exact relabel_cutoff_rel H R τ hz hb ha

theorem relabel_cutoff_off (hR : 0 < R) (hx : x ∈ (Y₀).chart i) (hi : x ∉ interior hr i) :
    relabelCutoff (hr := hr) H R τ i =ᶠ[𝓝 x] 0 := by
  obtain ⟨j,φ,hφ⟩ := pair_path τ hx
  have hp := hφ.self_of_nhds
  have he := exchange_cutoff_off H R hR hp.2.1 (mt (pair_interior_iff hx hp).mpr hi)
  exact (relabel_cutoff_germ H R τ hx hp).trans (he.comp_tendsto hp.1.continuousAt)

theorem relabel_cutoff_continuous (hR : 0 < R) (hx : x ∈ (Y₀).chart i) :
    ContinuousAt (relabelCutoff (hr := hr) H R τ i) x := by
  obtain ⟨j,φ,hφ⟩ := pair_path τ hx
  have hp := hφ.self_of_nhds
  exact ((exchange_cutoff_continuous H R hR hp.2.1).comp hp.1.continuousAt).congr_of_eventuallyEq
    (relabel_cutoff_germ H R τ hx hp)

end Drop.MeasuredCut
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
