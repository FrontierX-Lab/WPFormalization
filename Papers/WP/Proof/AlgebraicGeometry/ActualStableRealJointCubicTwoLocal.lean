import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicTwoFast

/-! The fast field estimate holds on an entire chart, including points off the second divisor. -/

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

local notation "F₁" => actualWPStableFN g (n + 1) (stable_succ hr) 0 (fun _ => le_rfl)
variable {u : Fin n} {b : ℝ} (L : MeasuredCut hr u b)
    {τ : Equiv.Perm (Fin (n + 1))} {i : Index (families (stable_succ hr))}
    {x : RealModel (WP.dimension g (n + 1))}

theorem local_spin (hK : ActualReflection hr₁ K.J) (hN : GoodPotential hr₁ K.N)
    (hL : ActualReflection hr₁ L.J) (hM : GoodPotential hr₁ L.N)
    (hx : x ∈ (Y₀).chart i)
    (ε : ℝ) (N : ℕ) :
    ∃ δ C D F : ℝ, 0 < δ ∧ 0 < C ∧ 0 < D ∧ 0 < F ∧
      ∀ᶠ y in 𝓝 x, y ∈ interior hr i → ∀ s : ℝ, 0 < s → s < δ →
        let m := K.otherMoment τ u i y
        m ≤ 3 * s ^ 2 → s / 2 ≤ K.moment i y →
        ∃ v : V, ‖collisionAngular hr t ε i y ![v]‖ ≤ C * m ^ (N + 2) ∧
          ‖v‖ ≤ D * m ^ (N + 3) ∧
          ∀ z, ((fderiv ℝ (K.otherMoment τ u i) y + capSlot (Ω₁ i y) v) z) ^ 2 ≤
            F * m ^ (2 * N + 6) * (Ω₁ i y) ![z,J₀ z] := by
  obtain ⟨j,φ,hφ⟩ := pair_path τ hx
  have he := hφ.self_of_nhds
  by_cases hz : (sectionAt hr u).coord j (φ x) = 0
  · exact K.fast_spin L hK hN hL hM hx hφ hz ε N
  obtain ⟨r,hp,hh⟩ := away_pair hr (sectionFN (F₁) L.waist) L.O L.J L.reads j
    he.2.1 u hz
  refine ⟨min 1 (r / 3),1,1,1,by positivity,one_pos,one_pos,one_pos,?_⟩
  have ht := he.1.continuousAt.eventually (eventually_nhdsWithin_iff.mp hh)
  filter_upwards [ht,hφ] with y hy hy' hi s hs hs' m hm _
  have hj := pair_interior hy' hi
  have hq : m = L.moment j (φ y) := (K.pair_germ L hK hL hy' hi).self_of_nhds
  have h₁ : r ≤ L.moment j (φ y) := hy hj.2
  obtain ⟨h₂,h₃⟩ := lt_min_iff.mp hs'
  exfalso
  nlinarith

end Drop.MeasuredCut
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
