import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFrameSpecialization
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneDiskNonvanishing

/-! Detect a divisor on any complex fibre directly from the pointwise frame value. -/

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

theorem support_of_read_zero (x : Triple F) (hr : 2 < 2 * g + n) (h : Good D)
    (hd : 0 < d) (hg : Geometric D) {t : Point F.prestable.curve}
    (hz : t ≫ F.prestable.projection = 𝟙 _) (hj : inFrame F t j)
    (hc : Vanishing.reading F ⟨D.eqn, D.grade⟩ j t = 0) : t ∈ support D := by
  obtain ⟨B,hB⟩ := hg
  let _ := B.finite
  let _ := B.closed
  let _ := B.reduced
  let _ := B.lft
  let _ := F.prestable.proper
  have h₀ : (section_exists D).choose = B.sectionValue :=
    DirectSum.of_injective (β := Split.Sections F) d ((section_exists D).choose_spec.trans hB)
  have hm : t p₀ ∈ Set.range B.f := by
    by_contra hn
    have hu := Split.outside O U₀ B.sectionValue (Split.unit F) (Split.frame_affine F)
      B.f (frame).covers B.equation hn
    have hv := (actualLinePowerRationalFrameEvaluation_ne_zero_iff O U₀ t
      hj.inside (Split.unit F) B.sectionValue).mpr hu
    have he : readSection F (d := d) ⟨D.eqn, D.grade⟩ = B.sectionValue :=
      (section_of F (section_exists D).choose_spec).trans h₀
    rw [Vanishing.reading,he,Patch.reading_eq _ hj.inside] at hc
    exact hv hc
  obtain ⟨b,hb⟩ := hm
  have he := ext_of_apply_closedPoint_eq F.prestable.projection hz
    (Split.point_ground F.prestable.projection B.f b)
    (hb.symm.trans (Split.point_value F.prestable.projection B.f b p₀).symm)
  let L (i : Fin u) := Classical.choice (place hr h i)
  obtain ⟨w,hw⟩ := labels B L x hr h hd hB
  obtain ⟨i,hi⟩ := w.surjective b
  subst b
  exact ⟨i,L i,(hw i).trans he.symm⟩

end Evaluation

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
