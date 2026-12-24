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

def orbitPatch (i : J₀) (U : Set V) : Set (Q).Orbits :=
  {w | ∃ y ∈ U, ∃ h : y ∈ D₀ i, (Q).orbit ⟨i, y, h⟩ = w}

theorem orbitPatch_open (i : J₀) {U : Set V} (hU : IsOpen U) : IsOpen (orbitPatch hr i U) := by
  have h : U ∩ D₀ i ⊆ D₀ i := inter_subset_right
  convert orbit_open (S₀) _ (hU.inter (Q i).coordinates.isOpen) h using 1
  ext w
  constructor
  · rintro ⟨y, hy, h, he⟩
    exact ⟨⟨y, hy, h⟩, he⟩
  rintro ⟨⟨y, hy, h⟩, he⟩
  exact ⟨y, hy, h, he⟩

theorem orbitPatch_lift (i : J₀) {U : Set V} (hU : IsOpen U)
    {Z : Type} [TopologicalSpace Z] (α : Z → (Q).Orbits) (hc : Continuous α)
    (z : Z) (hz : α z ∈ orbitPatch hr i U) (p : Z → Prop)
    (h : ∀ {T : Type} [TopologicalSpace T] (q : T → Z) (u : T → V),
      Continuous q → Continuous u →
      (∀ w, u w ∈ U ∧ ∃ hu : u w ∈ D₀ i, (Q).orbit ⟨i, u w, hu⟩ = α (q w)) →
        ∀ w, ∀ᶠ v in 𝓝 w, p (q v) ↔ p (q w)) : ∀ᶠ y in 𝓝 z, p y ↔ p z := by
  let T := {b : Z × V | b.2 ∈ U ∧ ∃ hu : b.2 ∈ D₀ i, (Q).orbit ⟨i, b.2, hu⟩ = α b.1}
  obtain ⟨x, hx, hy, he⟩ := hz
  let w : T := ⟨(z, x), hx, hy, he⟩
  have hm := h (fun b : T => b.val.1) (fun b => b.val.2)
    continuous_subtype_val.fst continuous_subtype_val.snd (fun b => b.property) w
  rw [eventually_iff, nhds_subtype, mem_comap] at hm
  obtain ⟨S, hS, hsub⟩ := hm
  change S ∈ 𝓝 (z, x) at hS
  rw [nhds_prod_eq] at hS
  obtain ⟨A, hA, B, hB, hs⟩ := mem_prod_iff.mp hS
  have ht : α z ∈ orbitPatch hr i (U ∩ _root_.interior B) :=
    ⟨x, ⟨hx, mem_interior_iff_mem_nhds.mpr hB⟩, hy, he⟩
  filter_upwards [hA, hc.continuousAt.eventually
    ((orbitPatch_open hr i (hU.inter isOpen_interior)).eventually_mem ht)] with y hy' ht'
  obtain ⟨u, ⟨hu, hb⟩, hd, hq⟩ := ht'
  exact hsub (a := (⟨(y, u), hu, hd, hq⟩ : T)) (hs ⟨hy', interior_subset hb⟩)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
