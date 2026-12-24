import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicHighFirstBand

/-! All fast powers of the transported bend on the compact chart support. -/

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
    (τ : Equiv.Perm (Fin (n + 1)))

theorem pair_high_bend_bound (hK : ActualReflection hr₁ K.J) (hN : GoodPotential hr₁ K.N)
    (hL : ActualReflection hr₁ L.J) (hM : GoodPotential hr₁ L.N)
    (ε : ℝ) (j N : ℕ) (hj : j < d₁) (l : b₀) :
    let i := i₀ l
    ∃ B : V → ℝ, Integrable B ∧ (∀ y, 0 ≤ B y) ∧
      ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ y ∈ interior hr i,
        let m := K.otherMoment τ u i y
        0 < m → m ≤ 3 * s ^ 2 → s / 2 ≤ K.moment i y →
        ‖K.pairBend τ u ε j l y‖ ≤ m ^ (N + 2) * B y := by
  intro i
  let S := ((V₀).piece l).realSupport
  have h (p : S) :
      ∃ (δ : ℝ) (B : V → ℝ), 0 < δ ∧ Integrable B ∧ (∀ y, 0 ≤ B y) ∧
      ∀ᶠ y in 𝓝 p.val, y ∈ interior hr i → ∀ s : ℝ, 0 < s → s < δ →
        let m := K.otherMoment τ u i y
        0 < m → m ≤ 3 * s ^ 2 → s / 2 ≤ K.moment i y →
        ‖K.pairBend τ u ε j l y‖ ≤ m ^ (N + 2) * B y := by
    obtain ⟨δ,C,D,F,hδ,hC,_,hF,ht⟩ :=
      K.local_spin L (τ := τ) hK hN hL hM (((V₀).piece l).inside p.property) ε N
    obtain ⟨B,hi,hn,hb⟩ := K.cross_bend_majorant hN ε l j hj N D hC.le hF.le
    refine ⟨min δ (1/6),B,by positivity,hi,hn,?_⟩
    filter_upwards [ht] with y hy hi s hs hs' m hm hm' hm''
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hs'
    obtain ⟨v,hv,hv',hv''⟩ := hy hi s hs h₁ hm' hm''
    have hq : m ≤ K.moment i y := hm'.trans (le_trans (by nlinarith : 3*s^2 ≤ s/2) hm'')
    exact hb y hi m v _ hm hq hv hv' hv''
  choose δ B hd hi hn hh using h
  obtain ⟨A,hA⟩ := ((V₀).piece l).compactReal.elim_nhds_subcover' _ fun y hy => hh ⟨y,hy⟩
  have hnn (y : V) := Finset.sum_nonneg (s := A) fun p _ => hn p y
  refine ⟨fun y => ∑ p ∈ A, B p y,integrable_finsetSum _ fun p _ => hi p,hnn,?_⟩
  have hδ : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ p ∈ A, s < δ p :=
    (eventually_all_finset A).mpr fun p _ =>
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (hd p))
  filter_upwards [hδ,self_mem_nhdsWithin] with s hs' hs y hy m hm hm' hm''
  by_cases hw : ((V₀).normalized S₀ l).realWeight y = 0
  · dsimp only [pairBend]
    rw [hw,zero_mul,norm_zero]
    exact mul_nonneg (pow_nonneg hm.le _) (hnn y)
  obtain ⟨p,hp⟩ := Set.mem_iUnion.mp (hA (((V₀).normalized S₀ l).supportReal hw))
  obtain ⟨hp,hpy⟩ := Set.mem_iUnion.mp hp
  exact (hpy hy s hs (hs' p hp) hm hm' hm'').trans (mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun p => B p y) (fun p _ => hn p y) hp)
    (pow_nonneg hm.le _))

theorem high_transverse_expand (hK : ActualReflection hr₁ K.J) (hL : ActualReflection hr₁ L.J)
    (p q : ℕ) (ε : ℝ) {s : ℝ} (hs : 0 < s) (hv : 3 * s ^ 2 ≤ b / 4)
    (l : b₀) {y : V} (hy : y ∈ interior hr (i₀ l)) :
    let G := K.highRise L τ hK hL q (pow_pos hs 2) hv
    K.highBend G p ε s l y =
      ∑ j : Fin (p + 1), orderWeight j.val *
        (iteratedDeriv (p - j.val) (rise s) (K.moment (i₀ l) y) *
          (iteratedDeriv (q + 2) (rise (s ^ 2)) (K.otherMoment τ u (i₀ l) y) *
            K.pairBend τ u ε j.val l y)) := by
  intro G
  rw [highBend,← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only [G, pairBend]
  rw [K.high_rise_deriv L τ hK hL q _ hv _ hy,transverse_linear]
  ring

end Drop.MeasuredCut
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
