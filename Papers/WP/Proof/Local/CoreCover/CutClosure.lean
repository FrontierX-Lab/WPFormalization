import Papers.WP.Proof.Local.CutTree.Regions
import Papers.WP.Proof.Local.RankTwo.ActualGroup
import Papers.WP.Proof.Local.CoreCover.BoundaryInheritance

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped UpperHalfPlane
namespace WP.V5.Local.CoreCover
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutTree WP.V5.Local.RankTwo

variable (Gamma : SurfaceGroup) {m : ℕ} (cut : Fin m → PSLAxis Gamma)

def componentClosure (c : Vertex Gamma cut) : Set ℍ := closure (componentRegion Gamma cut c)

theorem componentClosure_nonempty (c : Vertex Gamma cut) : (componentClosure Gamma cut c).Nonempty :=
  (componentRegion_nonempty Gamma cut c).mono subset_closure

theorem componentClosure_invariant (c : Vertex Gamma cut) (g : Deck Gamma)
    (hg : g ∈ componentStabilizer Gamma cut c) :
    ∀ z ∈ componentClosure Gamma cut c, (g : PSL2) • z ∈ componentClosure Gamma cut c := by
  intro z hz
  have hr := (mem_componentStabilizer_iff_region Gamma cut c g).mp hg
  have he : (fun z : ℍ => (g : PSL2) • z) '' closure (componentRegion Gamma cut c) =
      closure (componentRegion Gamma cut c) := by
    calc
      _ = closure ((fun z : ℍ => (g : PSL2) • z) '' componentRegion Gamma cut c) :=
        (Homeomorph.smul (g : PSL2)).image_closure _
      _ = _ := congrArg closure hr
  change (g : PSL2) • z ∈ closure (componentRegion Gamma cut c)
  rw [← he]
  exact ⟨z,hz,rfl⟩

theorem twoGenerator_in_componentStabilizer (c : Vertex Gamma cut) (a b : Deck Gamma)
    (ha : a ∈ componentStabilizer Gamma cut c) (hb : b ∈ componentStabilizer Gamma cut c)
    (g : Deck (twoGeneratorSurface Gamma a b)) :
    includeOriginal Gamma a b g ∈ componentStabilizer Gamma cut c := by
  let K := (componentStabilizer Gamma cut c).comap (includeOriginal Gamma a b)
  have hk : Subgroup.closure ({leftGenerator Gamma a b,rightGenerator Gamma a b} :
      Set (Deck (twoGeneratorSurface Gamma a b))) ≤ K := by
    apply (Subgroup.closure_le K).2
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact ha
    · rw [Set.mem_singleton_iff.mp hx]
      exact hb
  rw [generators_generate] at hk
  exact hk (by trivial)

/-- The literal L=<a,b> preserves the actual closure of their common
upstairs component. Individual conjugacy into a carrier is never used. -/
theorem twoGenerator_componentClosure_invariant (c : Vertex Gamma cut) (a b : Deck Gamma)
    (ha : a ∈ componentStabilizer Gamma cut c) (hb : b ∈ componentStabilizer Gamma cut c) :
    ∀ g : Deck (twoGeneratorSurface Gamma a b), ∀ z ∈ componentClosure Gamma cut c,
      (g : PSL2) • z ∈ componentClosure Gamma cut c := by
  intro g z hz
  exact componentClosure_invariant Gamma cut c (includeOriginal Gamma a b g)
    (twoGenerator_in_componentStabilizer Gamma cut c a b ha hb g) z hz

end WP.V5.Local.CoreCover
