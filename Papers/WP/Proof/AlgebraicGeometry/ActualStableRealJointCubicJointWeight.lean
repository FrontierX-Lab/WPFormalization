import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointTransport
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCrossFluxWeight

/-! Use the actual measurement of another pair as an invariant Stokes weight. -/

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

local notation "Z₁" => realDiagram (comparisons hr₁)
def jointProfile {u : Fin n} {b : ℝ} (L : MeasuredCut hr u b)
    (hK : ActualReflection hr₁ K.J) (hL : ActualReflection hr₁ L.J)
    (τ : Equiv.Perm (Fin (n + 1))) {f : ℝ → ℝ} {c C : ℝ} (hf : ContDiff ℝ 1 f)
    (hc : ∀ z, b / 4 ≤ z → f z = c) (hm : ∀ z, ‖f z‖ ≤ C) : CrossWeight hr where
  value i := f ∘ K.otherMoment τ u i
  smooth i y hy := by
    obtain ⟨j,φ,hφ⟩ := pair_path τ hy.1
    have hp := hφ.self_of_nhds
    have h := ((L.cap_profile hf hc j (pair_interior hp hy)).1.comp y
      (hp.1.of_le (by simp)))
    apply h.congr_of_eventuallyEq
    filter_upwards [K.pair_germ L hK hL hp hy] with x hx
    exact congrArg f hx
  invariant e y hy hi := by
    obtain ⟨v,hs,ht,hv,he⟩ := source_arrow hr e hy
    have hu : y ∈ smoothOpen hr₁ v.i := hs.symm ▸ (show y ∈ smoothOpen hr₁ e.i from hi.2)
    have hx : K.otherMoment τ u v.i y = K.otherMoment τ u v.j ((Z₁).arrow v y) :=
      congrArg (pairMoment (τ 0) (τ u.succ)) (moduli_overlap hr K.waist K.J K.O v hv hu)
    rw [hs,ht,he.self_of_nhds] at hx
    exact congrArg f hx
  bounded := ⟨C,fun _ _ _ => hm _⟩

theorem joint_profile_deriv {u : Fin n} {b : ℝ} (L : MeasuredCut hr u b)
    (hK : ActualReflection hr₁ K.J) (hL : ActualReflection hr₁ L.J)
    (τ : Equiv.Perm (Fin (n + 1))) {f : ℝ → ℝ} {c C : ℝ} (hf : ContDiff ℝ 1 f)
    (hc : ∀ z, b / 4 ≤ z → f z = c) (hm : ∀ z, ‖f z‖ ≤ C)
    (i : I₁) {y : V} (hy : y ∈ interior hr i) :
    fderiv ℝ ((K.jointProfile L hK hL τ hf hc hm).value i) y =
      deriv f (K.otherMoment τ u i y) • fderiv ℝ (K.otherMoment τ u i) y := by
  change fderiv ℝ (f ∘ K.otherMoment τ u i) y = _
  obtain ⟨j,φ,hφ⟩ := pair_path τ hy.1
  have hp := hφ.self_of_nhds
  have he := K.pair_germ L hK hL hp hy
  rcases L.band j (pair_interior hp hy) with h|h
  · have ha := L.positive
    have ht : ∀ᶠ z in 𝓝 y, b ≤ K.otherMoment τ u i z := by
      filter_upwards [he,hp.1.continuousAt.eventually h] with z hz hz'
      rw [hz]
      exact hz'
    have hh : f ∘ K.otherMoment τ u i =ᶠ[𝓝 y] fun _ => c :=
      ht.mono fun z hz => hc _ (le_trans (by linarith : b / 4 ≤ b) hz)
    have hg : f =ᶠ[𝓝 (K.otherMoment τ u i y)] fun _ => c := by
      filter_upwards [le_mem_nhds (show b / 4 < K.otherMoment τ u i y by
        linarith [ht.self_of_nhds])] with z hz using hc z hz
    rw [hh.fderiv_eq,hg.deriv_eq,deriv_const,fderiv_const_apply,zero_smul]
  have hd := (h.comp y (hp.1.of_le (by simp))).congr_of_eventuallyEq he
  exact ((hf.differentiable one_ne_zero _).hasDerivAt.comp_hasFDerivAt y
    (hd.differentiableAt one_ne_zero).hasFDerivAt).fderiv

end Drop.MeasuredCut
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
