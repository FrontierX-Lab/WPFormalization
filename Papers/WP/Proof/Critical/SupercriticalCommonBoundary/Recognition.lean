import Papers.WP.Proof.Critical.SupercriticalCompetingCuts.Actual
import Papers.WP.Proof.Critical.PantsClusterEmbedding

/-! Recognize an original common-boundary multicurve from actual connected
components and actual frontiers. Two components alone would permit a loop;
EVERY physical cut trace is required on the frontier of EACH component.
No graph-incidence, genus, area or probability conclusion is an input. -/
noncomputable section
set_option autoImplicit false
universe u v w z
open Set MeasureTheory
open scoped Classical BigOperators
namespace WP.V5.CommonBoundary
open WP WP.External WP.Critical WP.V5.CompetingCuts
open WP.Critical.PantsCluster WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry WP.External.ShortIntrinsicRegionGeometry
open WP.External.ShortActualCutRealizationGeometry
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
  (AC : AmbientCurveCompatibility A T)
  (Cuts : ActualCutRealizationData A T AC.complete_domain)

def physicalComponentRegion {g n r : ℕ} {X : G.Moduli g n (fun _ => 0)}
    (f : Fin r → H.Primitive g n X) (K : ConnectedComponents (cutComplement A f)) :
    Set (A.model g n X).surface.Point :=
  {p | ∃ hp : p ∈ cutComplement A f, ConnectedComponents.mk ⟨p, hp⟩ = K}

def PhysicalCommonBoundary {g n r : ℕ} {X : G.Moduli g n (fun _ => 0)}
    (f : Fin r → H.Primitive g n X) : Prop :=
  Nat.card (ConnectedComponents (cutComplement A f)) = 2 ∧
    ∀ e K, (A.model g n X).curves.trace (A.primitiveEquiv g n X (f e)) ⊆
      frontier (physicalComponentRegion A f K)

theorem actual_cut_component_region {g n r : ℕ} (o : T.Orbit g n r)
    (X : G.Moduli g n (fun _ => 0)) (f : Fin r → H.Primitive g n X)
    (hf : T.orbitMem o X f) (C : CutComponentRealization A T o X f hf)
    (c : Fin (T.cut o).components) :
    (C.piece c).point '' intrinsicInterior (C.piece c).model =
      physicalComponentRegion A f (C.componentEquiv.symm c) := by
  rw [C.image_eq]
  ext p
  simp only [physicalComponentRegion, mem_ofPred_eq, ←C.componentEquiv.eq_symm_apply]

include AC Cuts in
theorem actual_common_boundary_descriptor {g n r : ℕ} (o : T.Orbit g n r)
    (X : G.Moduli g n (fun _ => 0)) (f : Fin r → H.Primitive g n X)
    (hf : T.orbitMem o X f) (hphysical : PhysicalCommonBoundary A f) :
    TwoSide (T.cut o) := by
  let C := Cuts.cut o X f hf
  have hcard := Nat.card_congr C.componentEquiv
  simp only [Nat.card_fin] at hcard
  have hcomp : (T.cut o).components = 2 := hcard.symm.trans hphysical.1
  have himage (c : Fin (T.cut o).components) :
      (C.piece c).point '' intrinsicInterior (C.piece c).model =
        physicalComponentRegion A f (C.componentEquiv.symm c) := by
    exact actual_cut_component_region A T o X f hf C c
  have hhalf (e : Fin r) (c : Fin (T.cut o).components) :
      ∃ s : Fin 2, (T.cut o).edgeVertex (e, s) = c := by
    let gamma := A.primitiveEquiv g n X (f e)
    obtain ⟨p, hp⟩ := primitive_trace_nonempty (A.model g n X) gamma
    have hpfront : p ∈ frontier ((C.piece c).point '' intrinsicInterior (C.piece c).model) := by
      rw [himage]
      exact hphysical.2 e (C.componentEquiv.symm c) hp
    rw [(Cuts.region o X f hf c).frontier_image] at hpfront
    obtain ⟨j, hj⟩ := mem_iUnion.mp hpfront
    rw [C.boundary_eq c j] at hj
    let s := C.halfSideEquiv c j
    have he : s.val.1 = e := by
      by_contra hne
      have hfd : f s.val.1 ≠ f e := (T.orbit_injective o X f hf).ne hne
      have hd := (AC.disjoint_iff g n X (f s.val.1) (f e) hfd).mp
        (T.orbit_disjoint o X f hf s.val.1 e hne)
      exact Set.disjoint_left.mp hd hj hp
    exact ⟨s.val.2, by simpa only [←he] using s.property⟩
  refine ⟨hcomp, ?_⟩
  intro e heq
  have hall (c : Fin (T.cut o).components) : (T.cut o).edgeVertex (e, 0) = c := by
    obtain ⟨s, hs⟩ := hhalf e c
    fin_cases s
    · exact hs
    · exact heq.trans hs
  let c0 : Fin (T.cut o).components := ⟨0, by omega⟩
  let c1 : Fin (T.cut o).components := ⟨1, by omega⟩
  have hh : c0 = c1 := (hall c0).symm.trans (hall c1)
  have := congrArg Fin.val hh
  norm_num [c0, c1] at this

end WP.V5.CommonBoundary
