import Papers.WP.Proof.Local.BorderedSource.RelativeWaistArea
import Papers.WP.Proof.Topology.PlanarFirstExit
import Mathlib.Topology.Order.ProjIcc

/-! Exterior points of the full marked quotient are on the inherited
root side if the physical core frontier belongs to that side. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.CoreCover
open WP.V5.Local.CoreMarking (coreDomain_smul)
open WP.V5.Local.BorderedWP (convexCoreRegion)
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap (waistOpenSide)
open WP.Geometry.HyperbolicDirichlet
open WP.Topology.PlanarFirstExit (exists_firstExit)

/-- A geodesic in the convex core cannot separate a point outside that
core from the root side containing the whole actual frontier. Follow
the actual chord up to its first contact with the closed core. -/
theorem waist_complement_away_subset_core
    (Γ : SurfaceGroup) (a : PSLAxis Γ) (x : ℍ)
    (hFrontier : ∀ z ∈ frontier (coreDomain Γ.val.group),
      projection Γ z ∈ waistOpenSide Γ (a.deck : PSL2) x) :
    (projection Γ '' axisSet (a.deck : PSL2))ᶜ \
      waistOpenSide Γ (a.deck : PSL2) x ⊆ convexCoreRegion Γ := by
  let D := coreDomain Γ.val.group
  let W := projection Γ '' axisSet (a.deck : PSL2)
  have hAx : IsAxial (a.deck : PSL2) := ⟨a.axis,a.isometry,a.period,a.period_pos,a.translates⟩
  have hAxis : axisSet (a.deck : PSL2) ⊆ D :=
    axisSet_subset_core Γ.val.group (a.deck : PSL2) a.deck.property hAx
  have hRead : ∀ z : ℍ, projection Γ z ∈ W → z ∈ D := by
    intro z hz
    obtain ⟨y,hy,hz⟩ := hz
    obtain ⟨g,hg⟩ := (projection_eq_iff Γ y z).mp hz
    change z ∈ coreDomain Γ.val.group
    rw [←hg,←coreDomain_smul Γ g]
    exact mem_image_of_mem _ (hAxis hy)
  intro q hq
  obtain ⟨z,rfl⟩ := projection_surjective Γ q
  by_contra hOut
  have hz : z ∉ D := fun hz => hOut ⟨z,hz,rfl⟩
  have hw : a.axis 0 ∈ D := hAxis (by
    rw [axisSet_eq_range _ _ a.isometry _ a.period_pos a.translates]
    exact mem_range_self 0)
  let clamp : ℝ → unitInterval := Set.projIcc 0 1 zero_le_one
  let f : ℝ → ℍ := kleinSegment z (a.axis 0) ∘ clamp
  have hf : Continuous f :=
    ((continuous_kleinSegment z).comp (continuous_const.prodMk continuous_id)).comp
      continuous_projIcc
  have hf0 : f 0 = z := by
    have hc : clamp 0 = ⟨0,by norm_num⟩ := projIcc_of_mem _ (by norm_num)
    change kleinSegment z (a.axis 0) (clamp 0) = _
    rw [hc,kleinSegment_zero]
  have hf1 : f 1 = a.axis 0 := by
    have hc : clamp 1 = ⟨1,by norm_num⟩ := projIcc_of_mem _ (by norm_num)
    change kleinSegment z (a.axis 0) (clamp 1) = _
    rw [hc,kleinSegment_one]
  have hfOut : f 0 ∈ Dᶜ := hf0.symm ▸ hz
  have hfIn : f 1 ∉ Dᶜ := by rw [hf1]; exact not_not_intro hw
  obtain ⟨r,hr,hBoundary,hBefore⟩ :=
    exists_firstExit (coreDomain_closed Γ.val.group).isOpen_compl hf zero_le_one hfOut hfIn
  have hEnd : projection Γ (f r) ∈ waistOpenSide Γ (a.deck : PSL2) x :=
    hFrontier (f r) (by simpa only [frontier_compl] using hBoundary)
  let S := (projection Γ ∘ f) '' Icc 0 r
  have hConnected : IsPreconnected S :=
    isPreconnected_Icc.image _ ((continuous_projection Γ).comp hf).continuousOn
  have hFirst : projection Γ z ∈ S := ⟨0,⟨le_rfl,hr.1.le⟩,congrArg (projection Γ) hf0⟩
  have hLast : projection Γ (f r) ∈ S := ⟨r,⟨hr.1.le,le_rfl⟩,rfl⟩
  have hSafe : S ⊆ Wᶜ := by
    rintro _ ⟨t,ht,rfl⟩
    rcases lt_or_eq_of_le ht.2 with hlt | heq
    · exact fun h => hBefore t ⟨ht.1,hlt⟩ (hRead _ h)
    · subst t
      exact connectedComponentIn_subset Wᶜ (projection Γ x) hEnd
  have hReach := hConnected.subset_connectedComponentIn hLast hSafe hFirst
  rw [←connectedComponentIn_eq hEnd] at hReach
  exact hq.2 hReach

end WP.V5.Local.BorderedSource
