import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinTorusDensity

/-! Extend simultaneous vanishing to the critical locus of the actual charts. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

open WP.Geometry.Cohomology Filter
open scoped _root_.Topology ContDiff

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource


open Physical Physical.Surgery
namespace Torus
open WP.V5.Local.BorderedWP
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open Holonomy.Goldman.Periods Origin Origin.Observation
open scoped UpperHalfPlane MatrixGroups
open ComplexEtale.Forget
open Collision
open Surface.Realizable ShortExit
open WP.Geometry.HyperbolicGaps.Normal.BasedPair WP.V5.Local.CoreMarking
variable {g n : ℕ} (h : 2 < 2 * g + n)
local notation "P₀" => actualWPPeripheral g n h
local notation "R₀" => actualWPReference g n h
local notation "X₀" => BorderedWP.MarkedClass (P₀) 0
local notation "I₀" => Fin (WP.dimension g n)
local notation "U₀" => BorderedWP.Moduli (P₀) 0
local notation "M₀" => actualGeometricMarkingGroup (P₀)
local notation "C₀" => actualBorderedInversePrecompositionAction (P₀) 0 M₀
local notation "B₀" => MappingClass (P₀) M₀
local notation "Raw" => BorderedWP.MarkedRepresentation (P₀) 0
local notation "V" => RealModel (WP.dimension g n)


open Holonomy

local notation "L₀" => I₀ → ℝ

local notation "d₀" => WP.dimension g n
open Boundary


variable {x : RealModel (WP.dimension g n)}
    {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass (actualWPPeripheral g n h) 0}
    {s : RealModel (WP.dimension g n) → BorderedWP.Moduli (actualWPPeripheral g n h) 0}
    {D : ReferencePants (actualWPReference g n h) (actualWPPeripheral g n h) g}
    {k : Fin (WP.dimension g n)}

variable {κ : Type} [Fintype κ] {p q : κ → Fin n}
    (A : ∀ i, TurnAtlas h (p i) (q i)) {Ω : Alt (WP.dimension g n) 2}

variable {Q : RealModel (WP.dimension g n) → Alt (WP.dimension g n) 2}

def Listens (s : V → U₀) (Q : V → Alt d₀ 2) (x : V) :=
  liouville (Q x) ≠ 0 ∧
    ∃ m, Represented m x ∧ (∀ᶠ y in 𝓝 x, s y = forgetMarking (P₀) 0 (m y)) ∧
      AllRecharts h m x (Q x)

omit [Fintype κ] in
def Bands (p q : κ → Fin n) (A : ∀ i, TurnAtlas h (p i) (q i))
    (a : κ → ℝ) (s : V → U₀) (x : V) :=
  ∀ i, BandActive (a i) (pairMoment (p i) (q i) ∘ s)
    (fun y => ((A i).forms s y).1) (fun y => ((A i).forms s y).2) x

omit [Fintype κ] in
def Tiny (a : κ → ℝ) :=
  ∀ i, a i ≤ (turnRadius / 2) ^ 2 / 2 ∧ a i ≤ (1 / 8) ^ 2 / 2

omit [Fintype κ] in
theorem small {a : κ → ℝ} (ha : Tiny a) (i : κ) : a i < turnRadius ^ 2 / 2 :=
  (ha i).1.trans_lt (by nlinarith [turnRadius_pos])

theorem continuous_shift {p q : Fin n} (B : TurnAtlas h p q) {a : ℝ}
    (ht : BandActive a (pairMoment p q ∘ s) (fun y => (B.forms s y).1)
      (fun y => (B.forms s y).2) x) (hb : pairMoment p q (s x) < a) :
    ContinuousAt (pairMoment p q ∘ s) x ∧ ContinuousAt (shift h B a s) x := by
  rcases ht with hv|⟨hm,ht,hH⟩
  · exact (hb.not_ge hv.self_of_nhds).elim
  have h₁ := (continuousAt_const (y := a)).sub hm.continuousAt
  have h₃ := (continuousAt_const (y := (-1 : ℝ))).smul (hm.continuousAt_fderiv (by simp))
  have h₄ := ((ContinuousLinearMap.smulRightL ℝ V (Alt d₀ 1)).continuous.continuousAt.comp
    h₃).clm_apply ht
  exact ⟨hm.continuousAt,(h₁.smul hH).add
    ((ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := 1) ℝ V ℝ).continuous.continuousAt.comp
      h₄)⟩

theorem vanishes [Nonempty κ] (hs : 2 < 2 * g + (n - 2))
    (hp : ∀ i, p i ≠ q i) (hd : ∀ i j, i ≠ j → p i ≠ p j ∧ p i ≠ q j)
    (hA : ∀ i, (A i).Transverse h)
    {a : κ → ℝ} (ha : Tiny a) (hc : ContinuousAt Q x)
    (ht : Bands h p q A a s x) (hm : ∃ᶠ y in 𝓝 x, Listens h s Q y)
    (hu : ∀ i, pairMoment (p i) (q i) (s x) < a i) :
    liouville (Q x + ∑ i, shift h (A i) (a i) s x) = 0 := by
  have hs' i := continuous_shift h (A i) (ht i) (hu i)
  have he : ∀ᶠ y in 𝓝 x, ∀ i, pairMoment (p i) (q i) (s y) < a i :=
    eventually_all.mpr fun i => (hs' i).1.eventually (gt_mem_nhds (hu i))
  have hf : ContinuousAt (fun y => liouville (Q y + ∑ i, shift h (A i) (a i) s y)) x :=
    (liouville_continuous _).continuousAt.comp
      (hc.add (show ContinuousAt (fun y => ∑ i, shift h (A i) (a i) s y) x from
        tendsto_finsetSum _ fun i _ => (hs' i).2.tendsto))
  refine tendsto_nhds_unique_of_frequently_eq hf.tendsto tendsto_const_nhds ?_
  refine (hm.and_eventually he).mono ?_
  rintro y ⟨⟨hn,m,hm',hy,hr⟩,hh⟩
  exact zero h A hs hp hd hA hm' hy hn hr
    (fun i => (hh i).trans (small ha i)) (fun i => (hh i).le.trans (ha i).2) a

end Torus

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
