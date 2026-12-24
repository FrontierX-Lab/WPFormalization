import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicTwoSpin

/-! Lift a fast waist field and bound its slow angular component and WP energy. -/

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

variable {u : Fin n} {b : ℝ} (L : MeasuredCut hr u b)
    {τ : Equiv.Perm (Fin (n + 1))} {i j : Index (families (stable_succ hr))}
    {x : RealModel (WP.dimension g (n + 1))}
    {φ : RealModel (WP.dimension g (n + 1)) → RealModel (WP.dimension g (n + 1))}

theorem fast_spin (hK : ActualReflection hr₁ K.J) (hN : GoodPotential hr₁ K.N)
    (hL : ActualReflection hr₁ L.J) (hM : GoodPotential hr₁ L.N)
    (hx : x ∈ (Y₀).chart i)
    (hp : ∀ᶠ y in 𝓝 x, PairPath (hr := hr) τ i j φ y)
    (hz : (sectionAt hr u).coord j (φ x) = 0) (ε : ℝ) (N : ℕ) :
    ∃ δ C D F : ℝ, 0 < δ ∧ 0 < C ∧ 0 < D ∧ 0 < F ∧
      ∀ᶠ y in 𝓝 x, y ∈ interior hr i → ∀ s : ℝ, 0 < s → s < δ →
        let m := K.otherMoment τ u i y
        m ≤ 3 * s ^ 2 → s / 2 ≤ K.moment i y →
        ∃ v : V, ‖collisionAngular hr t ε i y ![v]‖ ≤ C * m ^ (N + 2) ∧
          ‖v‖ ≤ D * m ^ (N + 3) ∧
          ∀ z, ((fderiv ℝ (K.otherMoment τ u i) y + capSlot (Ω₁ i y) v) z) ^ 2 ≤
            F * m ^ (2 * N + 6) * (Ω₁ i y) ![z,J₀ z] := by
  have he := hp.self_of_nhds
  obtain ⟨A,hA,hv⟩ := lift_bound (he.1.of_le (by simp)) he.2.2.1
  obtain ⟨Y,δ,C,D,κ,B,hδ,hC,hD,hκ,hB,hY⟩ :=
    Surface.Realizable.waist_local_exp hr j he.2.1 u L hL hM hz ε (2 * N + 6)
  obtain ⟨d,T,hd,hT,ht⟩ := K.cross_transition i id contDiffAt_id hx ε (N + 2)
    hκ (mul_pos hA hB)
  have hb := L.positive
  refine ⟨min d (min (1 / 3) (min δ (b / 2) / 3)),T,A * C,D,by positivity,hT,
    by positivity,hD,?_⟩
  filter_upwards [hp,hv,he.1.continuousAt.eventually hY,ht] with y hy hw hy' ht'
  intro hi s hs hs' m hm hm'
  have hj := pair_interior hy hi
  obtain ⟨hd',hs₁,hδ'⟩ := show s < d ∧ s < 1 / 3 ∧ s < min δ (b / 2) / 3 by
    simpa only [lt_min_iff] using hs'
  have hq : m = L.moment j (φ y) := (K.pair_germ L hK hL hy hi).self_of_nhds
  have hm₀ : 0 < m := hq.symm ▸ L.moment_pos j hj
  have hm₁ : m ≤ 3 * s := hm.trans (by nlinarith)
  have hm₂ : m < min δ (b / 2) := by linarith
  have hm₃ : L.moment j (φ y) < min δ (b / 2) := hq ▸ hm₂
  obtain ⟨hmδ,hmb⟩ := lt_min_iff.mp hm₃
  obtain ⟨_,hy₁,hy₂,_,_,hy₃⟩ := hy' ⟨hj,hmb⟩ hmδ
  obtain ⟨v,hv⟩ := (LinearEquiv.ofInjectiveEndo (fderiv ℝ φ y).toLinearMap
    hy.2.2.1).surjective (Y (φ y))
  change fderiv ℝ φ y v = Y (φ y) at hv
  have hn := hw v
  rw [hv] at hn
  have hxp : ‖v‖ * Real.exp (8 * κ / Real.sqrt (2 * m)) < A * B := by
    rw [hq]
    refine (mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le).trans_lt ?_
    rw [mul_assoc]
    exact mul_lt_mul_of_pos_left hy₁ hA
  refine ⟨v,?_,?_,?_⟩
  · simpa using ht' hi s m v hs hd' hm₀ hm hm' hxp
  · rw [mul_assoc]
    apply hn.trans
    apply mul_le_mul_of_nonneg_left _ hA.le
    rw [← hq] at hy₂
    exact hy₂.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hm₀.le (by linarith) (by omega)) hC.le)
  intro z
  rw [K.spin_transport L hK hN hL hM hy hi hmb,K.pair_energy L hK hN hL hM hy hi,
    hv,hq]
  exact hy₃ _

end Drop.MeasuredCut
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
