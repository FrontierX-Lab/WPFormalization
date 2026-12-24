import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.ActualCleanKleinEdgeChart
import Papers.WP.Proof.Geometry.ActualExteriorArc.PhysicalLength
import Papers.WP.Proof.Geometry.CoherentPrimitiveTransport.Periodic

/-! Literal simple periodic original geodesics give based embedded
networks and clean lifted sheets along their entire native traces. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.GeodesicNeighborhood

open WP.Critical.ShortConfiguration WP.Geometry.HyperbolicModel
open WP.V5.Stage1.PrimitiveTransport WP.V5.Stage1.ExteriorArc

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem projected_periodic_trace_eq_image (a : ℝ → ℍ) (L : ℝ) (hL : 0 < L)
    (hPeriod : Function.Periodic (OrbitSurface.projection Γ ∘ a) L) :
    (OrbitSurface.projection Γ ∘ a) '' Icc 0 L = range (OrbitSurface.projection Γ ∘ a) := by
  refine (image_subset_range _ _).antisymm ?_
  rintro _ ⟨t,rfl⟩
  exact ⟨toIcoMod hL 0 t,Ico_subset_Icc_self (toIcoMod_mem_Ico' hL t),
    hPeriod.sub_zsmul_eq (toIcoDiv hL 0 t)⟩

/-- A finite family of simple closed geodesics meeting only at their
common original basepoint gives the actual based embedded network. -/
def actual_common_base_simple_geodesic_spine
    (ι : Type) [Fintype ι] [Nonempty ι] (x : OrbitSurface Γ)
    (a : ι → ℝ → ℍ) (ha : ∀ i, Isometry (a i)) (L : ι → ℝ) (hL : ∀ i, 0 < L i)
    (hStart : ∀ i, OrbitSurface.projection Γ (a i 0) = x)
    (hPeriod : ∀ i, Function.Periodic (OrbitSurface.projection Γ ∘ a i) (L i))
    (hSimple : ∀ i, InjOn (OrbitSurface.projection Γ ∘ a i) (Ico 0 (L i)))
    (hCross : ∀ i j, i ≠ j → (range (OrbitSurface.projection Γ ∘ a i) ∩
      range (OrbitSurface.projection Γ ∘ a j)).Subsingleton) :
    EmbeddedNetwork.{0,0} (OrbitSurface Γ) := by
  classical
  let f := fun i => OrbitSurface.projection Γ ∘ a i
  have hAway (i : ι) (t : ℝ) (ht : t ∈ Ioo 0 (L i)) : f i t ≠ x := by
    intro h
    have hZero : f i t = f i 0 := h.trans (hStart i).symm
    exact ht.1.ne' (hSimple i ⟨ht.1.le,ht.2⟩ ⟨le_rfl,hL i⟩ hZero)
  refine {
    vertices := {x}
    Edge := ι
    start := fun _ => 0
    finish := L
    curve := f
    interval_pos := hL
    lipschitz := fun i => projected_geodesic_lipschitz Γ (a i) (ha i)
    start_vertex := fun i => Finset.mem_singleton.mpr (hStart i)
    finish_vertex := ?_
    interval_injective := hSimple
    interior_avoids := ?_
    interiors_disjoint := ?_
    vertices_covered := ?_ }
  · intro i
    apply Finset.mem_singleton.mpr
    exact (show f i (L i) = f i 0 from by simpa only [zero_add] using hPeriod i 0).trans (hStart i)
  · intro i
    apply Set.disjoint_left.mpr
    rintro _ ⟨t,ht,rfl⟩ h
    exact hAway i t ht (Finset.mem_singleton.mp h)
  · intro i j hij
    apply Set.disjoint_left.mpr
    rintro _ ⟨s,hs,rfl⟩ ⟨t,_,ht⟩
    have hsX : f i s ∈ range (f i) ∩ range (f j) := ⟨mem_range_self s,⟨t,ht⟩⟩
    have hx : x ∈ range (f i) ∩ range (f j) := ⟨⟨0,hStart i⟩,⟨0,hStart j⟩⟩
    exact hAway i s hs (hCross i j hij hsX hx)
  · intro y hy
    obtain rfl := Finset.mem_singleton.mp hy
    exact ⟨Classical.choice (inferInstance : Nonempty ι),hStart _⟩

/-- The original native network has the exact full union of periodic
geodesic traces and retains its literal lifted geodesic on every edge. -/
theorem actual_common_base_simple_geodesic_spine_readout
    (ι : Type) [Fintype ι] [Nonempty ι] (x : OrbitSurface Γ)
    (a : ι → ℝ → ℍ) (ha : ∀ i, Isometry (a i)) (L : ι → ℝ) (hL : ∀ i, 0 < L i)
    (hStart : ∀ i, OrbitSurface.projection Γ (a i 0) = x)
    (hPeriod : ∀ i, Function.Periodic (OrbitSurface.projection Γ ∘ a i) (L i))
    (hSimple : ∀ i, InjOn (OrbitSurface.projection Γ ∘ a i) (Ico 0 (L i)))
    (hCross : ∀ i j, i ≠ j → (range (OrbitSurface.projection Γ ∘ a i) ∩
      range (OrbitSurface.projection Γ ∘ a j)).Subsingleton) :
    let N := actual_common_base_simple_geodesic_spine Γ ι x a ha L hL hStart hPeriod hSimple hCross
    ProjectedGeodesicEdges Γ N ∧ N.support = ⋃ i, range (OrbitSurface.projection Γ ∘ a i) := by
  intro N
  refine ⟨fun i => ⟨a i,ha i,fun _ => rfl⟩,?_⟩
  change (⋃ i, (OrbitSurface.projection Γ ∘ a i) '' Icc 0 (L i)) = _
  exact iUnion_congr (fun i => projected_periodic_trace_eq_image Γ _ _ (hL i) (hPeriod i))

/-- At an arbitrary original point of a simple closed geodesic, the nearby
part of the entire projected geodesic comes from its single written lift. -/
theorem exists_clean_actual_periodic_geodesic_sheet
    (a : ℝ → ℍ) (ha : Isometry a) (L : ℝ) (hL : 0 < L)
    (hPeriod : Function.Periodic (OrbitSurface.projection Γ ∘ a) L)
    (hSimple : InjOn (OrbitSurface.projection Γ ∘ a) (Ico 0 L)) (t : ℝ) :
    ∃ (U : Set (OrbitSurface Γ)) (ε : ℝ), IsOpen U ∧ OrbitSurface.projection Γ (a t) ∈ U ∧
      0 < ε ∧ InjOn (OrbitSurface.projection Γ) (ball (a t) ε) ∧
      ∀ z ∈ ball (a t) ε, OrbitSurface.projection Γ z ∈ U →
        OrbitSurface.projection Γ z ∈ range (OrbitSurface.projection Γ ∘ a) → z ∈ range a := by
  let s := t - L/2
  let b (u : ℝ) := a (u+s)
  let p := OrbitSurface.projection Γ (b 0)
  have hb : Isometry b := ha.comp (isometry_add_right s)
  have hPerB : Function.Periodic (OrbitSurface.projection Γ ∘ b) L := by
    intro u
    change OrbitSurface.projection Γ (a (u+L+s)) = OrbitSurface.projection Γ (a (u+s))
    rw [add_right_comm u L s]
    exact hPeriod (u+s)
  have hBInj : InjOn (OrbitSurface.projection Γ ∘ b) (Ico 0 L) := by
    apply FreeLoops.injOn_Ico_of_period_congruence _ L hL
    intro u v h
    obtain ⟨n,hn⟩ := period_congruence_of_injOn _ L hL hPeriod hSimple (u+s) (v+s) h
    exact ⟨n,by linarith⟩
  have hNo (i j : Unit) (h : i ≠ j) :
      (range (OrbitSurface.projection Γ ∘ b) ∩
        range (OrbitSurface.projection Γ ∘ b)).Subsingleton :=
    (h (Subsingleton.elim _ _)).elim
  let N := actual_common_base_simple_geodesic_spine Γ Unit p
    (fun _ => b) (fun _ => hb) (fun _ => L) (fun _ => hL) (fun _ => rfl)
    (fun _ => hPerB) (fun _ => hBInj) hNo
  have hSupport : N.support = range (OrbitSurface.projection Γ ∘ b) := by
    have h := (actual_common_base_simple_geodesic_spine_readout Γ Unit p
      (fun _ => b) (fun _ => hb) (fun _ => L) (fun _ => hL) (fun _ => rfl)
      (fun _ => hPerB) (fun _ => hBInj) hNo).2
    simpa only [iUnion_const] using h
  have ht : L/2 ∈ Ioo (N.start ()) (N.finish ()) := ⟨half_pos hL,half_lt_self hL⟩
  have he : b (L/2) = a t := by
    change a (L/2+s) = a t
    congr 1
    dsimp [s]
    ring
  obtain ⟨U,ε,hU,hx,hε,hInj,hClean⟩ :=
    exists_clean_actual_edge_sheet N () b hb (fun _ => rfl) _ ht
  change OrbitSurface.projection Γ (b (L/2)) ∈ U at hx
  rw [he] at hx hInj hClean
  refine ⟨U,ε,hU,hx,hε,hInj,?_⟩
  intro z hz hzU hzTrace
  have hzN : OrbitSurface.projection Γ z ∈ N.support := by
    rw [hSupport]
    obtain ⟨u,hu⟩ := hzTrace
    refine ⟨u-s,?_⟩
    change OrbitSurface.projection Γ (a (u-s+s)) = _
    rwa [sub_add_cancel]
  obtain ⟨u,_,rfl⟩ := hClean z hz hzU hzN
  exact ⟨u+s,rfl⟩

end WP.V5.Stage1.GeodesicNeighborhood
