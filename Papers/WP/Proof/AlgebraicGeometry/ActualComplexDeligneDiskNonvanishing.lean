import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneLocatedPoints

/-! Exact detection of all zeroes of a geometric cut on a chosen disk.
Isolation of the finite support therefore excludes every off-centre zero. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

open WP.AlgebraicGeometry.MarkedCurves.Deligne
open WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

local notation "ground" => Spec (CommRingCat.of ℂ)

namespace Evaluation

open Deligne.Split Deligne.Split.Vanishing ArbitraryLogarithmic

local notation:max "pt " K:max => Spec (CommRingCat.of K)

variable {g n k l d u v : ℕ} {F G : StableMarkedCurveFamily ground g n}
    {x : Triple F} {y : Triple G} {p : Data x k l} {q : Data y k l}
    {a : F ≅ G} {c w : ℂ} {P : Resolved x k l c} {Q : Resolved y k l w}

open Forget.Fibre Forget Clutch.Contract StableMarkedFamilyOver
open FibreIntegral Metric

variable {r e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}
    {hr : 2 < 2 * g + n} {V : Pieces Y r} {U : Pieces Z e}
    {π : Projection (stableSystem hr) U V}
variable {D : Cut F d u} {S : System π F}
local notation "dom" => Split.W (Split.opens F)
local notation "frame" => actualStableLogarithmicFiniteFrames_arbitraryBase F

open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus
open WP.Geometry.GroundSections TopologicalSpace

local notation "O" => Split.opens F
local notation "U₀" => Split.units F
local notation "p₀" => IsLocalRing.closedPoint ℂ
variable {T : Forget.Fibre.Disk F.prestable.projection}
    {j : Fin (actualStableLogarithmicFiniteFrames_arbitraryBase F).size} {z : ℂ}

theorem coeff_zero_iff (x : Triple F) (hr : 2 < 2 * g + n) (h : Good D)
    (hd : 0 < d) (hg : Geometric D) (hz : z ∈ closedBall (0 : ℂ) T.r)
    (hj : ⊤ ≤ T.point z ⁻¹ᵁ dom j) :
    coeff T j D z = 0 ↔ T.point z ∈ support D := by
  constructor
  · intro hc
    obtain ⟨B,hB⟩ := hg
    let _ := B.finite
    let _ := B.closed
    let _ := B.reduced
    let _ := B.lft
    let _ := F.prestable.proper
    have h₀ : (section_exists D).choose = B.sectionValue :=
      DirectSum.of_injective (β := Split.Sections F) d ((section_exists D).choose_spec.trans hB)
    have hm : T.point z p₀ ∈ Set.range B.f := by
      by_contra hn
      have hu := Split.outside O U₀ B.sectionValue (Split.unit F) (Split.frame_affine F)
        B.f (frame).covers B.equation hn
      have hv := (actualLinePowerRationalFrameEvaluation_ne_zero_iff O U₀ (T.point z)
        hj (Split.unit F) B.sectionValue).mpr hu
      rw [coeff, h₀, T.readOn_eq _ hj] at hc
      exact hv hc
    obtain ⟨b,hb⟩ := hm
    have he := ext_of_apply_closedPoint_eq F.prestable.projection (T.ground_eq hz)
      (Split.point_ground F.prestable.projection B.f b)
      (hb.symm.trans (Split.point_value F.prestable.projection B.f b p₀).symm)
    let L (i : Fin u) := Classical.choice (place hr h i)
    obtain ⟨w,hw⟩ := labels B L x hr h hd hB
    obtain ⟨i,hi⟩ := w.surjective b
    subst b
    exact ⟨i,L i,(hw i).trans he.symm⟩
  · rintro ⟨i,A,ha⟩
    have hA : ⊤ ≤ A.point ⁻¹ᵁ dom j := ha.symm ▸ hj
    rw [coeff_read A T hA ha.symm, A.eqn_zero hA hd]

theorem away_zero (x : Triple F) (h : Good D)
    (hd : 0 < d) (hg : Geometric D) (hs : S.Isolates (support D)) {i : Fin S.size}
    (hz : z ∈ closedBall (0 : ℂ) (S.disk i).r) (hne : z ≠ 0)
    (hj : ⊤ ≤ (S.disk i).point z ⁻¹ᵁ dom j) :
    coeff (S.disk i) j D z ≠ 0 :=
  fun he => hne (hs i z hz ((coeff_zero_iff x hr h hd hg hz hj).mp he))

end Evaluation

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
