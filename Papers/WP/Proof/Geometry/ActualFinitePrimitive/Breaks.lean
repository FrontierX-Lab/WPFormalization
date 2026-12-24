import Papers.WP.Proof.Geometry.ActualFinitePrimitive.Family
import Papers.WP.Proof.Critical.ShortConfigurationRecordingEmbedded

/-! Original period subdivisions for an arbitrary finite injective catalogue.
All self and mutual crossing parameters are real geometric crossings. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.FinitePrimitive
open Set Finset WP.V5.Local WP.V5.Local.Joint WP.Critical.ShortConfiguration
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
    (l : SL2Lift (sourceDeck B.surface)) {r : ℕ} (γ : Fin r → B.curves.Primitive)
    (hinj : Function.Injective γ)

def familyBreaks (i : Fin r) : Finset ℝ :=
  insert 0 (familyCrossingParameters_finite B.surface B.curves γ hc l hinj i).toFinset

lemma zero_mem_familyBreaks (i : Fin r) : 0 ∈ familyBreaks B hc l γ hinj i := mem_insert_self _ _

lemma familyBreaks_mem_period (i : Fin r) {s : ℝ}
    (hs : s ∈ familyBreaks B hc l γ hinj i) : s ∈ Ico 0 (B.curves.length (γ i)) := by
  rcases mem_insert.mp hs with hs | hs
  · subst s
    exact ⟨le_rfl, (B.curves.representative (γ i)).period_pos⟩
  · exact familyCrossingParameters_mem_period B.surface B.curves γ i
      ((familyCrossingParameters_finite B.surface B.curves γ hc l hinj i).mem_toFinset.mp hs)

lemma contact_mem_familyBreaks {i j : Fin r} {s t : ℝ}
    (hs : s ∈ Ico 0 (B.curves.length (γ i))) (ht : t ∈ Ico 0 (B.curves.length (γ j)))
    (hneq : i ≠ j ∨ s ≠ t) (he : curveParam B (γ i) s = curveParam B (γ j) t) :
    s ∈ familyBreaks B hc l γ hinj i :=
  mem_insert_of_mem ((familyCrossingParameters_finite B.surface B.curves γ hc l hinj i).mem_toFinset.mpr
    (contact_mem_familyCrossingParameters B.surface B.curves γ hs ht hneq he))

def FamilyEdge := Σ i : Fin r, Fin (familyBreaks B hc l γ hinj i).card

def familyStart (e : FamilyEdge B hc l γ hinj) : ℝ :=
  subdivisionStart (familyBreaks B hc l γ hinj e.1) e.2

def familyEnd (e : FamilyEdge B hc l γ hinj) : ℝ :=
  subdivisionEnd (B.curves.length (γ e.1)) (familyBreaks B hc l γ hinj e.1) e.2

lemma family_start_nonneg (e : FamilyEdge B hc l γ hinj) : 0 ≤ familyStart B hc l γ hinj e :=
  (familyBreaks_mem_period B hc l γ hinj e.1 (subdivision_start_mem _ e.2)).1

lemma family_start_lt_end (e : FamilyEdge B hc l γ hinj) :
    familyStart B hc l γ hinj e < familyEnd B hc l γ hinj e :=
  subdivision_start_lt_end _ _ (fun _ hs => (familyBreaks_mem_period B hc l γ hinj e.1 hs).2) e.2

lemma family_end_le_period (e : FamilyEdge B hc l γ hinj) :
    familyEnd B hc l γ hinj e ≤ B.curves.length (γ e.1) := by
  unfold familyEnd subdivisionEnd
  split_ifs with hn
  · exact (familyBreaks_mem_period B hc l γ hinj e.1
      ((familyBreaks B hc l γ hinj e.1).orderEmbOfFin_mem rfl _)).2.le
  · exact le_rfl

lemma family_interval_subset (e : FamilyEdge B hc l γ hinj) :
    Ico (familyStart B hc l γ hinj e) (familyEnd B hc l γ hinj e) ⊆
      Ico 0 (B.curves.length (γ e.1)) := by
  intro t ht
  exact ⟨(family_start_nonneg B hc l γ hinj e).trans ht.1,
    ht.2.trans_le (family_end_le_period B hc l γ hinj e)⟩

lemma family_interval_injective (e : FamilyEdge B hc l γ hinj) :
    InjOn (curveParam B (γ e.1)) (Ico (familyStart B hc l γ hinj e) (familyEnd B hc l γ hinj e)) := by
  intro s hs t ht he
  by_contra hne
  have hsP := family_interval_subset B hc l γ hinj e hs
  have htP := family_interval_subset B hc l γ hinj e ht
  have hsb := contact_mem_familyBreaks B hc l γ hinj hsP htP (Or.inr hne) he
  have htb := contact_mem_familyBreaks B hc l γ hinj htP hsP
    (Or.inr (fun h => hne h.symm)) he.symm
  rcases lt_or_gt_of_ne hne with hst | hts
  · exact subdivision_no_breakpoint_inside _ _ e.2 htb ⟨hs.1.trans_lt hst, ht.2⟩
  · exact subdivision_no_breakpoint_inside _ _ e.2 hsb ⟨ht.1.trans_lt hts, hs.2⟩

end WP.V5.Stage1.FinitePrimitive
