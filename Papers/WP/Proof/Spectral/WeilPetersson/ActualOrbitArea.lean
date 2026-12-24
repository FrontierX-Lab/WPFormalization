import Papers.WP.Proof.Spectral.WeilPetersson.ActualOrbitCells

/-! Geometric incidence under restriction of actual multicurve tuples. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace WP.V5.Task2.CriticalMoving.Wrappers.OrbitPhysical
open Set MeasureTheory WP.External WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry
open WP.V5.Local.WPSource WP.Critical.ShortConfiguration WP.Critical
open scoped ENNReal
universe u v w z
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : WP.V5.Local.Joint.CompleteAmbient A} {B : WP.V5.Local.Joint.SourceBundle A hc}
  {W : ClassicalWPSource B} {T : MulticurveTopology.{u, v, w, z} G H}
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T hc)
  (Ends : LabelledCutEndCompatibility W T Cuts)
  {g n r q : ℕ} (hs : WP.Stable g n) (ι : Fin q ↪ Fin r)
  {p : T.Orbit g n r} {o : T.Orbit g n q} {X : G.Moduli g n (fun _ => 0)}
  {f : Fin r → H.Primitive g n X} (hp : T.orbitMem p X f) (ho : T.orbitMem o X (f ∘ ι))

local notation "D" => T.cut p
local notation "E" => T.cut o
local notation "F" => Cuts.cut p X f hp
local notation "Q" => Cuts.cut o X (f ∘ ι) ho
local notation "S" => A.model g n X

local notation "m" => parent Cuts ι hp ho

private lemma cell_area (a : Fin (D).components) :
    (S).surface.area (cell Cuts hp a) =
      ENNReal.ofReal (2 * Real.pi * (complexity ((D).genus a) ((D).boundaryCount a) : ℝ)) := by
  rw [cell, (Cuts.region p X f hp a).area_image, ((F).piece a).model.gauss_bonnet,
    cutComponent_negativeEuler_eq_complexity F a]

private lemma complexity_le (c : Fin (E).components) :
    (∑ a ∈ Finset.univ.filter (fun a => m a = c),
      complexity ((D).genus a) ((D).boundaryCount a)) ≤
        complexity ((E).genus c) ((E).boundaryCount c) := by
  let J := Finset.univ.filter (fun a => m a = c)
  have hd : (↑J : Set _).PairwiseDisjoint (cell Cuts hp) := by
    intro a _ b _ hab
    exact Set.disjoint_left.mpr fun _ ha hb => hab (unique_cell Cuts hp ha hb)
  have hm (a) (_ : a ∈ J) : MeasurableSet (cell Cuts hp a) :=
    ((F).piece a).image_open.measurableSet
  have hsub : (⋃ a ∈ J, cell Cuts hp a) ⊆ cell Cuts ho c := by
    intro x hx
    obtain ⟨a, ha, hax⟩ := mem_iUnion₂.mp hx
    rw [← (Finset.mem_filter.mp ha).2]
    exact parent_subset Cuts ι hp ho a hax
  have h := measure_mono (μ := (S).surface.area) hsub
  rw [measure_biUnion_finset hd hm, cell_area Cuts ho] at h
  simp_rw [cell_area Cuts hp] at h
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), ← Finset.mul_sum,
    ENNReal.ofReal_le_ofReal_iff (by positivity), mul_le_mul_iff_right₀ (by positivity)] at h
  exact_mod_cast h

/-- Gauss–Bonnet gives a lower bound on each coarse block. The global Euler
identity forces simultaneous equality, including blocks that contain loops. -/
lemma complexity_eq (c : Fin (E).components) :
    (∑ a ∈ Finset.univ.filter (fun a => m a = c),
      complexity ((D).genus a) ((D).boundaryCount a)) =
        complexity ((E).genus c) ((E).boundaryCount c) := by
  apply le_antisymm (complexity_le Cuts ι hp ho c)
  by_contra! h
  have hlt := Finset.sum_lt_sum (fun d _ => complexity_le Cuts ι hp ho d)
    ⟨c, Finset.mem_univ c, h⟩
  rw [Finset.sum_fiberwise,
    CutGraphData.sum_complexity D (T.cut_stable p) (T.cut_euler p),
    CutGraphData.sum_complexity E (T.cut_stable o) (T.cut_euler o)] at hlt
  exact (lt_irrefl _) hlt

end WP.V5.Task2.CriticalMoving.Wrappers.OrbitPhysical
