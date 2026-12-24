import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneMovingAdjunction

/-! Adjunction at an arbitrary section in a smooth open of a stable curve. -/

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
    (C : StableMarkedCurveFamily (pt R) g n)
    (s : pt R ⟶ C.prestable.curve) (hs : s ≫ C.prestable.projection = 𝟙 _)
    (M : SmoothSectionNeighbourhood C.prestable.projection s)

def regularSection : PointedPrestableFamily (pt R) g 1 where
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
  smoothMarks _ := M

include hs M in
theorem exists_regular_point :
    letI := separated C
    ∃ a : conormal s ≅ (P s).obj (K C), Along (atlas C) s a.hom := by
  let _ := separated C
  let F := regularSection C s hs M
  let _ : IsClosedImmersion s := Graph.mark_closed F 0
  let _ : (ideal s).IsLocallyFree := Graph.local_free F 0
  let _ := M.open_j
  let _ := M.smooth
  apply exists_iso (atlas C) s hs (Graph.local_frame F 0) M.j
  rintro _ ⟨a, rfl⟩
  exact ⟨M.sectionLift a, congrArg (fun f : pt R ⟶ C.prestable.curve => f a) M.factor⟩

def regularPointAdjunction : conormal s ≅ (P s).obj (K C) :=
  (exists_regular_point C s hs M).choose

theorem regular_point_along :
    letI := separated C
    Along (atlas C) s (regularPointAdjunction C s hs M).hom :=
  (exists_regular_point C s hs M).choose_spec

theorem regular_point_eq [Smooth C.prestable.projection] :
    regularPointAdjunction C s hs M = pointAdjunction C s hs := rfl

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Adjunction
