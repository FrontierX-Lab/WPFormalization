import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneGraphLocalFree
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneMarkedAdjunctionBaseChange

/-! Adjunction at an arbitrary section of a smooth stable curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct TopologicalSpace
open WP.Geometry.SectionConormal WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Adjunction

local notation:max "pt " R:max => Spec (CommRingCat.of R)
local notation "P" => Scheme.Modules.pullback
local notation "K" => actualStableCanonicalModuleLine_arbitraryBase

variable {R : Type} [CommRing R] {g n : ℕ}
    (C : StableMarkedCurveFamily (pt R) g n) [Smooth C.prestable.projection]
    (s : pt R ⟶ C.prestable.curve) (hs : s ≫ C.prestable.projection = 𝟙 _)

def singleSection : PointedPrestableFamily (pt R) g 1 where
  curve := C.prestable.curve
  projection := C.prestable.projection
  proper := C.prestable.proper
  flat := C.prestable.flat
  lfp := C.prestable.lfp
  connected := C.prestable.connected
  reduced := C.prestable.reduced
  geometricFibres := C.prestable.geometricFibres
  marks _ := s
  section_eq _ := hs
  disjoint _ _ h := False.elim (h (Subsingleton.elim _ _))
  smoothMarks _ :=
    { U := C.prestable.curve
      j := 𝟙 _
      sectionLift := s
      factor := Category.comp_id _
      smooth := by rw [Category.id_comp]; infer_instance }

include hs in
theorem exists_point :
    letI := separated C
    ∃ a : conormal s ≅ (P s).obj (K C), Along (atlas C) s a.hom := by
  let _ := separated C
  let F := singleSection C s hs
  let _ : IsClosedImmersion s := Graph.mark_closed F 0
  let _ : (ideal s).IsLocallyFree := Graph.local_free F 0
  let _ : Smooth (𝟙 _ ≫ C.prestable.projection) := by rw [Category.id_comp]; infer_instance
  exact exists_iso (atlas C) s hs (Graph.local_frame F 0) (𝟙 _) fun x _ => ⟨x,rfl⟩

def pointAdjunction : conormal s ≅ (P s).obj (K C) :=
  (exists_point C s hs).choose

theorem point_along :
    letI := separated C
    Along (atlas C) s (pointAdjunction C s hs).hom :=
  (exists_point C s hs).choose_spec

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Adjunction
