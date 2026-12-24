import Papers.WP.Proof.External.ShortComplementaryRegionGeometry
import Papers.WP.Proof.Critical.PantsClusterJordan

/-! OWN topological dictionary for actual closed end collars. In particular,
an abstract open annulus is never silently promoted to a proper cusp tail. -/
noncomputable section
universe u
namespace WP.V5.Stage1.SupportFilling
open Set WP.External.ShortLoopStraighteningGeometry
open WP.External.ShortComplementaryRegionGeometry WP.Critical.ShortConfiguration WP.Critical.PantsCluster

/-- A complement closure can have no interior point in the regular-closed
subsurface that it avoids. This is the actual attachment separation used
below, not an end label or a desired filling assumption. -/
theorem interior_closure_complement_region {X : Type u} [TopologicalSpace X]
    {U V : Set X} (hU : closure (interior U) = U) (hVU : V ⊆ Uᶜ) :
    interior (closure V) ⊆ Uᶜ := by
  have h := interior_mono (closure_mono hVU)
  rwa [closure_compl, interior_compl, hU] at h

/-- Exact frontier from actual open complement and its one attaching circle.
Regular closedness excludes an attachment circle becoming an interior point
of the complement closure. -/
theorem frontier_closed_region_eq_attachment {X : Type u} [TopologicalSpace X]
    {U V A : Set X} (hU : closure (interior U) = U) (hV : IsOpen V)
    (hVU : V ⊆ Uᶜ) (hAU : A ⊆ U) (hcl : closure V = V ∪ A) :
    frontier (closure V) = A := by
  rw [isClosed_closure.frontier_eq]
  ext x
  constructor
  · rintro ⟨hx, hxi⟩
    rcases hcl ▸ hx with hv | ha
    · exact False.elim (hxi (interior_mono subset_closure (hV.interior_eq.symm ▸ hv)))
    · exact ha
  · intro ha
    refine ⟨hcl.symm ▸ Or.inr ha, ?_⟩
    intro hi
    exact interior_closure_complement_region hU hVU hi (hAU ha)

/-- A homeomorphism ONTO the actual CLOSED complementary closure yields a
true CuspEndBoundedBy, with closed embedding and the exact original circle
map. An arbitrary open-annulus homeomorphism would not prove this type. -/
def cuspEnd_of_closed_relative_collar {X : Type u} [MetricSpace X]
    (f : ClosedLoop X) (U V : Set X)
    (hU : closure (interior U) = U) (hV : IsOpen V) (hVU : V ⊆ Uᶜ)
    (hfU : f.trace ⊆ U)
    (e : (LoopCircle × Ici (0 : ℝ)) ≃ₜ closure V)
    (hepos : (fun z => (e z).val) ''
      {z : LoopCircle × Ici (0 : ℝ) | 0 < z.2.val} = V)
    (hezero : ∀ z, (e (z, ⟨0, by simp⟩)).val = f.circleMap z) :
    CuspEndBoundedBy f := by
  let m : C(LoopCircle × Ici (0 : ℝ), X) :=
    ⟨fun z => (e z).val, continuous_subtype_val.comp e.continuous⟩
  have hm : range m = closure V := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact (e z).property
    · intro hx
      exact ⟨e.symm ⟨x, hx⟩, by simp [m]⟩
  have hcl : closure V = V ∪ f.trace := by
    ext x
    constructor
    · intro hx
      obtain ⟨z, hzx⟩ := e.surjective ⟨x, hx⟩
      have hzx' : (e z).val = x := congrArg Subtype.val hzx
      rw [← hzx']
      by_cases hz : z.2.val = 0
      · right
        have hz' : z.2 = (⟨0, by simp⟩ : Ici (0 : ℝ)) := Subtype.ext hz
        have hzp : z = (z.1, ⟨0, by simp⟩) := Prod.ext rfl hz'
        rw [← loop_circleMap_range_eq_trace]
        refine ⟨z.1, ?_⟩
        calc
          f.circleMap z.1 = (e (z.1, ⟨0, by simp⟩)).val := (hezero z.1).symm
          _ = (e z).val := congrArg (fun w => (e w).val) hzp.symm
      · left
        apply hepos.subset
        exact ⟨z, lt_of_le_of_ne z.2.property (Ne.symm hz), rfl⟩
    · rintro (hx | hx)
      · exact subset_closure hx
      · rw [← loop_circleMap_range_eq_trace] at hx
        obtain ⟨z, rfl⟩ := hx
        exact (hezero z) ▸ (e (z, ⟨0, by simp⟩)).property
  exact {
    map := m
    closedEmbedding := isClosed_closure.isClosedEmbedding_subtypeVal.comp e.isClosedEmbedding
    boundary := hezero
    inner_open := hepos ▸ hV
    frontier_eq := hm ▸ frontier_closed_region_eq_attachment hU hV hVU hfU hcl }

end WP.V5.Stage1.SupportFilling
