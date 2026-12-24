import Papers.WP.Proof.Spectral.WeilPetersson.SourceCutCompatibility
import Papers.WP.Proof.External.MulticurveRestrictionGeometry
import Papers.WP.Proof.Critical.ShortConfigurationRecordingRegionIdentification
import Papers.WP.Proof.Critical.CutBoundedComponentRealization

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

/-- The open subset in the original surface associated with a cut vertex. -/
def cell (a : Fin (D).components) : Set (S).surface.Point :=
  ((F).piece a).point '' intrinsicInterior ((F).piece a).model

/-- The original closed cutting geodesic. -/
def seam (A : AmbientRealization H) (f : Fin r → H.Primitive g n X) (e : Fin r) :
    Set (A.model g n X).surface.Point :=
  (A.model g n X).curves.trace (A.primitiveEquiv g n X (f e))

lemma cell_exists (a : Fin (D).components) : (cell Cuts hp a).Nonempty := by
  obtain ⟨x, hx⟩ := ConnectedComponents.surjective_coe ((F).componentEquiv.symm a)
  refine ⟨x.val, ?_⟩
  rw [cell, (F).image_eq]
  exact ⟨x.property, (congrArg (F).componentEquiv hx).trans ((F).componentEquiv.apply_symm_apply a)⟩

lemma cell_off (a : Fin (D).components) : cell Cuts hp a ⊆ cutComplement A f := by
  intro x hx
  rw [cell, (F).image_eq] at hx
  exact hx.choose

lemma unique_cell {a b : Fin (D).components} {x : (S).surface.Point}
    (ha : x ∈ cell Cuts hp a) (hb : x ∈ cell Cuts hp b) : a = b := by
  rw [cell, (F).image_eq] at ha hb
  exact ha.choose_spec.symm.trans hb.choose_spec

lemma cell_frontier {a : Fin (D).components} {x : (S).surface.Point} :
    x ∈ frontier (cell Cuts hp a) ↔
      ∃ e j, (D).edgeVertex (e, j) = a ∧ x ∈ seam A f e := by
  rw [cell, (Cuts.region p X f hp a).frontier_image]
  constructor
  · intro h
    obtain ⟨j, hj⟩ := mem_iUnion.mp h
    rw [(F).boundary_eq] at hj
    exact ⟨_, _, ((F).halfSideEquiv a j).property, hj⟩
  · rintro ⟨e, j, he, hx⟩
    obtain ⟨k, hk⟩ := ((F).halfSideEquiv a).surjective ⟨(e, j), he⟩
    apply mem_iUnion.mpr
    refine ⟨k, ?_⟩
    rw [(F).boundary_eq, hk]
    exact hx

lemma cell_closed_cover (x : (S).surface.Point) :
    ∃ a, x ∈ closure (cell Cuts hp a) := by
  by_cases h : x ∈ cutComplement A f
  · refine ⟨(F).componentEquiv (ConnectedComponents.mk ⟨x, h⟩), subset_closure ?_⟩
    rw [cell, (F).image_eq]
    exact ⟨h, rfl⟩
  · unfold cutComplement at h
    simp only [mem_ofPred_eq, not_forall, not_not] at h
    obtain ⟨e, he⟩ := h
    exact ⟨_, frontier_subset_closure ((cell_frontier Cuts hp).mpr ⟨e, 0, rfl, he⟩)⟩

lemma cell_of_closed_off {a : Fin (D).components} {x : (S).surface.Point}
    (hx : x ∈ closure (cell Cuts hp a)) (hoff : x ∈ cutComplement A f) :
    x ∈ cell Cuts hp a := by
  rw [closure_eq_self_union_frontier] at hx
  apply hx.resolve_right
  intro h
  obtain ⟨e, _, _, he⟩ := (cell_frontier Cuts hp).mp h
  exact hoff e he

include AC hp in
lemma seam_unique {x : (S).surface.Point} {e d : Fin r} (he : x ∈ seam A f e)
    (hd : x ∈ seam A f d) : e = d := by
  by_contra hne
  have hdj := (AC.disjoint_iff g n X _ _ ((T.orbit_injective p X f hp).ne hne)).mp
    (T.orbit_disjoint p X f hp e d hne)
  exact Set.disjoint_left.mp hdj he hd

lemma parent_exists (a : Fin (D).components) :
    ∃ c, cell Cuts hp a ⊆ cell Cuts ho c := by
  apply ExistsUnique.exists
  apply cut_realization_unique_piece Q _ (cell_exists Cuts hp a) ((F).piece a).image_connected
  intro x hx i
  exact cell_off Cuts hp a hx (ι i)

/-- The physical parent is computed on the open complements. -/
def parent (a : Fin (D).components) : Fin (E).components :=
  (parent_exists Cuts ι hp ho a).choose

lemma parent_subset (a : Fin (D).components) :
    cell Cuts hp a ⊆ cell Cuts ho (parent Cuts ι hp ho a) :=
  (parent_exists Cuts ι hp ho a).choose_spec

end WP.V5.Task2.CriticalMoving.Wrappers.OrbitPhysical
