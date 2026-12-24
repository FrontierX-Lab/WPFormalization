import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistFrame

/-! Local tests for logarithms along a transverse waist orbit. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Metric
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry.Cohomology
open WP.Geometry.Prestable ComplexEtale Forget Pieces Forget.Descent
open Collision (stable_succ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)
attribute [local instance] finiteType
local notation "S₀" => arrows hr
local notation "Y₀" => realDiagram S₀
local notation "d₀" => WP.dimension g (n + 1)
local notation "J₀" => Index (families (stable_succ hr))
local notation "V" => Model d₀
local notation "c₁" => complexify d₀
local notation "c₂" => ContinuousLinearEquiv.symm c₁
local notation "Q" => source hr
local notation "D₀" i:max => LocalChart.domain (FramedChart.coordinates (Q i))
local notation "H₀" => cover hr
variable (t : Fin n)

def TransverseLift (i : J₀) (γ : ℝ → (Q).Orbits) (b : ℝ → V) : Prop :=
  Continuous b ∧ (∃ k : ℕ, 0 < k ∧ Periodic b (k : ℝ)) ∧
    ∀ a, ∃ h : b a ∈ D₀ i, (Q).orbit ⟨i, b a, h⟩ = γ a

def AtlasZero (γ : ℝ → (Q).Orbits) : Prop :=
  ∀ l (b : ℝ → V), b 0 ∈ ((H₀).piece l).support →
    TransverseLift hr ((H₀).piece l).target γ b →
      ZeroWinding (fun a => transverseCoord hr t ((H₀).piece l).target (b a))

theorem transverse_equiv {i j : J₀} {x y : V}
    (hx : x ∈ D₀ i) (hy : y ∈ D₀ j)
    (h : (Q).orbit ⟨i, x, hx⟩ = (Q).orbit ⟨j, y, hy⟩) :
    transverseCoord hr t i x = 0 → transverseCoord hr t j y = 0 := by
  obtain ⟨a⟩ := ((Q).orbit_eq _ _).mp h
  obtain ⟨w, hw, _⟩ := realizes_iso (S₀) hx hy a
  let e : Arrow S₀ := ⟨i, j, x, y, w, hx, hy, hw.1, hw.2.1⟩
  obtain ⟨R, hR⟩ := transverse_arrow hr t e
  intro hz
  have he := hR.self_of_nhds.2.2
  rw [e.branch.maps_center, show transverseCoord hr t e.i e.x = 0 from hz, mul_zero] at he
  exact he

set_option maxHeartbeats 1000000 in
-- The chart, branch and orbit equations use dependent chart indices.
theorem atlas_transfer (i : J₀) {x : V} (hx : x ∈ D₀ i)
    (hz : transverseCoord hr t i x = 0) (v : Cutoff Q) :
    ∃ U ∈ 𝓝 x, ∀ (γ : ℝ → (Q).Orbits) (b c : ℝ → V),
      TransverseLift hr i γ b →
      (∀ a, b a ∈ U ∧ Smooth ((Q).curve i (b a)).prestable.projection) →
      c 0 ∈ v.support → TransverseLift hr v.target γ c →
      ZeroWinding (fun a => transverseCoord hr t i (b a)) →
      ZeroWinding (fun a => transverseCoord hr t v.target (c a)) := by
  let J := Branches (S₀) i v x
  let _ := fibre_finite (S₀) hx v.compact v.inside
  let e := branchArrow (S₀) i v hx
  choose R hR using (fun a : J => transverse_arrow hr t (e a))
  refine ⟨_, inter_mem (inter_mem (eventually_all.mpr hR) (collision_free hr i hx t hz))
    (inter_mem (branches_cover (S₀) hx v.compact v.inside)
      (eventually_all.mpr (branchValue_germ (S₀) i v hx))), ?_⟩
  rintro γ b c ⟨hb, ⟨k, hk, hp⟩, he⟩ h h₀ ⟨hc, _, hf⟩ hw
  obtain ⟨hy, hy'⟩ := he 0
  obtain ⟨ht, ht'⟩ := hf 0
  obtain ⟨u⟩ := ((Q).orbit_eq _ _).mp (hy'.trans ht'.symm)
  obtain ⟨w, h₁, _⟩ := realizes_iso (S₀) hy ht u
  obtain ⟨a, ha⟩ := (h 0).1.2.1 (c 0, w) ⟨h₀, h₁.1, h₁.2.1⟩
  let d := fun s => (e a).branch.change (b s)
  have hd (s : ℝ) : b s ∈ (e a).branch.change.source := ((h s).1.1.1 a).2.1
  have hdc : Continuous d := continuous_iff_continuousAt.mpr fun s =>
    ((e a).branch.change.continuousAt (hd s)).comp hb.continuousAt
  have heq : d = c := by
    apply free_lift_unique hr v.target d c hdc hc
    · intro s
      obtain ⟨hv, hv'⟩ := hf s
      obtain ⟨hu, hu'⟩ := he s
      have hm : d s ∈ D₀ v.target := (e a).branch.target ((e a).branch.change.map_source (hd s))
      have ho : (Q).orbit ⟨i, b s, hu⟩ = (Q).orbit ⟨v.target, d s, hm⟩ :=
        ((Q).orbit_eq _ _).mpr ((overlap_iff (S₀) hu hm).mpr ⟨e a, rfl, rfl, hd s, rfl⟩)
      refine ⟨hm, hv, ho.symm.trans (hu'.trans hv'.symm), ?_⟩
      obtain ⟨f⟩ := ((Q).orbit_eq _ _).mp ho
      refine ⟨fun u v => ?_⟩
      apply (cancel_mono (Groupoid.inv f)).mp
      apply (cancel_epi f).mp
      exact ((h s).1.1.2 (h s).2).elim _ _
    exact congrArg Prod.fst (((h 0).1.2.2 a).trans ha.symm)
  rw [← heq]
  apply zeroWinding_mul (R := fun s => R a (b s)) hk hw
  · exact continuous_iff_continuousAt.mpr fun s => ((h s).1.1.1 a).1.comp hb.continuousAt
  · intro s
    exact congrArg (R a) (hp s)
  exact fun s => ((h s).1.1.1 a).2.2

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
