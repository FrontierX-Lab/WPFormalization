import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealFourMarkedCoordinateLifts

/-! Use three copies of the same global family so that each of the prescribed
coordinate patches occurs whole among the framed charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

open WP.Geometry WP.Geometry.ProjectiveNodeComponents WP.Geometry.ThreePatchBase
open WP.Geometry.NonzeroProjectiveLine
open scoped WP.Geometry.ThreePatchBase WP.Geometry.NonzeroProjectiveLine

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.FourMarked

open ComplexEtale StableMarkedFamilyOver
local notation "K" => Spec (CommRingCat.of ℂ)
local notation "axis" => lineStructureMorphism ℂ
local notation "model" => globalFourMarkedStableFamily ℂ
local notation "X" => projectiveLine ℂ

open OriginalMarkedCartier
local notation "A" => Spec (CommRingCat.of (markedBaseRing ℂ))
local notation "X₁" => Spec (CommRingCat.of (Polynomial ℂ))
local notation "baseMap" => Spec.map (CommRingCat.ofHom
  (algebraMap (Polynomial ℂ) (markedBaseRing ℂ)))

abbrev copies (_ : Fin 3) := projective ()

theorem copies_atlas : chartAtlas copies := by
  intro F
  obtain ⟨Y, C, u, e, v⟩ := projective_atlas F
  refine ⟨fun _ => Y (), fun _ => C (), fun _ => u (), fun _ => e (), ?_⟩
  intro x
  obtain ⟨⟨⟩, w, hw⟩ := v x
  exact ⟨0, w, hw⟩

theorem factors (s : Point (X)) :
    ∃ i : Fin 3, ∃ u : Point (A), u ≫ patch ℂ i = s := by
  let z : (K) := ComponentStability.groundPoint ℂ
  obtain ⟨i, q, hq⟩ := (threePatchCover ℂ).exists_eq (s z)
  change Fin 3 at i
  change ↥(A) at q
  change patch ℂ i q = s z at hq
  have h : Set.range s ⊆ Set.range (patch ℂ i) := by
    rintro _ ⟨a,rfl⟩
    exact ⟨q,hq.trans (congrArg s (Subsingleton.elim _ _))⟩
  exact ⟨i,IsOpenImmersion.lift _ s h, IsOpenImmersion.lift_fac _ _ _⟩

def inPatch (s : Point (X)) (i : Fin 3) := ∃ u : Point (A), u ≫ patch ℂ i = s

open Classical in
def which (i : Index copies) : Fin 3 :=
  if inPatch i.2.val i.1 then i.1 else (factors i.2.val).choose

theorem selected (i : Index copies) : inPatch i.2.val (which i) := by
  unfold which
  split
  · assumption
  exact (factors i.2.val).choose_spec

def center (i : Index copies) : Point (A) := (selected i).choose

theorem center_over (i : Index copies) : center i ≫ patch ℂ (which i) = i.2.val :=
  (selected i).choose_spec

theorem center_ground (i : Index copies) : center i ≫ patch ℂ (which i) ≫ axis = 𝟙 _ := by
  rw [← Category.assoc,center_over]
  exact i.2.property

def label (i : Fin 3) : Index copies :=
  ⟨i,point 0 ≫ patch ℂ i, by
    change (point 0 ≫ patch ℂ i) ≫ axis = 𝟙 _
    rw [Category.assoc,ground,← Category.assoc,point_over 0 origin,← OneMarked.affineIso_over,
      ← Category.assoc, OneMarked.atPoint_affineIso,param_scalar]⟩

theorem which_label (i : Fin 3) : which (label i) = i := by
  unfold which
  exact ite_eq_left (show inPatch (label i).2.val (label i).1 from ⟨point 0,rfl⟩)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.FourMarked
