import Papers.WP.Proof.Local.CoreCover.CoreHull
import Papers.WP.Proof.Local.Complement.Classical
import Papers.WP.Proof.Local.CosetUnfolding.SubgroupSurface

/-! Explicit checks of the actual cut scope: primitive positive-length axes,
nonempty distinct traces, and nondegenerate actual components. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped UpperHalfPlane
namespace WP.V5.Local.CutNielsen
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CutTree
open WP.V5.Local.CoreCover WP.V5.Local.CosetUnfolding

lemma axis_deck_ne_one (Gamma : SurfaceGroup) (a : PSLAxis Gamma) : a.deck ≠ 1 := by
  intro he
  have ht := a.translates 0
  rw [he] at ht
  have hp := a.isometry.injective (by simpa using ht)
  exact a.period_pos.ne' hp.symm

lemma axis_trace_nonempty (Gamma : SurfaceGroup) (a : PSLAxis Gamma) :
    (pslAxisTrace Gamma a).Nonempty := ⟨projection Gamma (a.axis 0),a.axis 0,⟨0,rfl⟩,rfl⟩

lemma cut_trace_injective (Gamma : SurfaceGroup) {m : ℕ} (cut : Fin m → PSLAxis Gamma)
    (hs : IsSimpleCut Gamma cut) : Function.Injective (fun i => pslAxisTrace Gamma (cut i)) := by
  intro i j he
  change pslAxisTrace Gamma (cut i) = pslAxisTrace Gamma (cut j) at he
  by_contra hne
  obtain ⟨p,hp⟩ := axis_trace_nonempty Gamma (cut i)
  have hpj : p ∈ pslAxisTrace Gamma (cut j) := by rw [← he]; exact hp
  exact (Set.disjoint_left.mp (hs.2 i j hne)) hp hpj

lemma component_interior_nonempty (Gamma : SurfaceGroup) {m : ℕ} (cut : Fin m → PSLAxis Gamma)
    (hs : IsSimpleCut Gamma cut) (c : Vertex Gamma cut) :
    (interior (componentClosure Gamma cut c)).Nonempty := by
  rw [(Complement.Classical.cut_component_geometry Gamma cut hs c).2]
  exact componentRegion_nonempty Gamma cut c

def componentSurface (Gamma : SurfaceGroup) {m : ℕ} (cut : Fin m → PSLAxis Gamma) (c : Vertex Gamma cut) : SurfaceGroup :=
  subgroupSurface Gamma (componentStabilizer Gamma cut c)

def subgroupCover (Gamma : SurfaceGroup) (H : Subgroup (Deck Gamma)) :
    OrbitSurface (subgroupSurface Gamma H) → OrbitSurface Gamma :=
  Quotient.lift (projection Gamma) (by
    intro z w hzw
    obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp hzw
    apply Quotient.sound
    apply MulAction.mem_orbit_iff.mpr
    exact ⟨⟨g.val,subgroupPSL_le Gamma H g.property⟩,hg⟩)

theorem continuous_subgroupCover (Gamma : SurfaceGroup) (H : Subgroup (Deck Gamma)) :
    Continuous (subgroupCover Gamma H) := by
  apply (isOpenQuotientMap_projection (subgroupSurface Gamma H)).continuous_comp_iff.mp
  exact continuous_projection Gamma

theorem measurable_subgroupCover (Gamma : SurfaceGroup) (H : Subgroup (Deck Gamma)) :
    Measurable (subgroupCover Gamma H) := (continuous_subgroupCover Gamma H).measurable

def componentCover (Gamma : SurfaceGroup) {m : ℕ} (cut : Fin m → PSLAxis Gamma) (c : Vertex Gamma cut) :
    OrbitSurface (componentSurface Gamma cut c) → OrbitSurface Gamma :=
  subgroupCover Gamma (componentStabilizer Gamma cut c)

def componentCoreRegion (Gamma : SurfaceGroup) {m : ℕ} (cut : Fin m → PSLAxis Gamma) (c : Vertex Gamma cut) :
    Set (OrbitSurface (componentSurface Gamma cut c)) :=
  projection (componentSurface Gamma cut c) '' coreDomain (componentSurface Gamma cut c).val.group

end WP.V5.Local.CutNielsen
