import Papers.WP.Proof.Geometry.ActualRelativeExteriorInjectivity.ModelCollars
import Papers.WP.Proof.Geometry.ActualRelativeExteriorInjectivity.Reparam
import Papers.WP.Proof.Geometry.ActualSupportFilling.CollarGluing

/-! OWN continuous injective gluing on the FULL OPEN ANNULUS. The two
half-collars alone are never asserted open; openness is proved later by the
exact plane input and actual chart adapters. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace WP.V5.Stage1.CollarInjectivity
open Set WP.V5.Stage1.SupportRelativeCandidate
open WP.External.ShortLoopStraighteningGeometry WP.External.ShortComplementaryRegionGeometry

lemma half_collar_value {X : Type} [TopologicalSpace X] (p : C(LoopCircle × Ray, X))
    {V A : Set X} (hA : range (fun z => p (z, ⟨0, by simp⟩)) = A)
    (hpos : ∀ z, 0 < z.2.val → p z ∈ V) (z : LoopCircle × Ray) : p z ∈ V ∪ A := by
  by_cases hz : z.2.val = 0
  · right
    have ht : z.2 = (⟨0, by simp⟩ : Ray) := Subtype.ext hz
    have h : p (z.1, ⟨0, by simp⟩) ∈ A := hA ▸ mem_range_self z.1
    simpa only [← ht, Prod.mk.eta] using h
  · exact Or.inl (hpos z (lt_of_le_of_ne z.2.property (Ne.symm hz)))

/-- Two disjoint actual complementary regions with the same whole
attaching circle supply a continuous injective map on LoopCircle × REAL,
including BOTH signs through the zero circle. This is an OWN construction,
not a source of an already-open collar or of target injectivity. -/
theorem two_regions_open_annulus {X : Type} [TopologicalSpace X] [T2Space X]
    {U V W A : Set X} (hU : closure (interior U) = U)
    (hVU : V ⊆ Uᶜ) (hWU : W ⊆ Uᶜ) (hAU : A ⊆ frontier U) (hd : Disjoint V W)
    {b d : ℕ} {B : Fin b → Set X} {D : Fin d → Set X}
    (hV : RelativeDisk V A ∨ (∃ j, RelativeBoundaryAnnulus V A (B j)) ∨ RelativeCusp V A)
    (hW : RelativeDisk W A ∨ (∃ j, RelativeBoundaryAnnulus W A (D j)) ∨ RelativeCusp W A) :
    ∃ f : C(LoopCircle × ℝ, X), Function.Injective f ∧
      range f ⊆ (interior U)ᶜ ∧ ∃ z, f (z, 0) ∈ U := by
  obtain ⟨p, hpi, hpA, hpV⟩ := relative_cases_half_collar hV
  obtain ⟨m, hmi, hmA, hmW⟩ := relative_cases_half_collar hW
  let p0 : C(LoopCircle, X) := ⟨fun z => p (z, ⟨0, by simp⟩), by fun_prop⟩
  let m0 : C(LoopCircle, X) := ⟨fun z => m (z, ⟨0, by simp⟩), by fun_prop⟩
  have hp0 : Function.Injective p0 := by
    intro z w h
    exact congrArg (fun t : LoopCircle × Ray => t.1) (hpi h)
  have hm0 : Function.Injective m0 := by
    intro z w h
    exact congrArg (fun t : LoopCircle × Ray => t.1) (hmi h)
  obtain ⟨e, he⟩ := same_range_circle_reparam p0 m0 hp0 hm0 (hpA.trans hmA.symm)
  let r : LoopCircle × Ray → LoopCircle × Ray := fun z => (e z.1, z.2)
  have hr : Continuous r := (e.continuous.comp continuous_fst).prodMk continuous_snd
  have hri : Function.Injective r := by
    intro z w h
    apply Prod.ext
    · exact e.injective (congrArg (fun t : LoopCircle × Ray => t.1) h)
    · have hs := congrArg (fun t : LoopCircle × Ray => t.2) h
      exact hs
  let n : C(LoopCircle × Ray, X) := m.comp ⟨r, hr⟩
  have hni : Function.Injective n := hmi.comp hri
  have hn0 (z : LoopCircle) : n (z, ⟨0, by simp⟩) = p (z, ⟨0, by simp⟩) := he z
  have hnA : range (fun z => n (z, ⟨0, by simp⟩)) = A := by
    have hf : (fun z => n (z, ⟨0, by simp⟩)) = (fun z => p (z, ⟨0, by simp⟩)) := funext hn0
    rw [hf]
    exact hpA
  have hnW (z : LoopCircle × Ray) (hz : 0 < z.2.val) : n z ∈ W := hmW (r z) hz
  have hUc : IsClosed U := hU ▸ isClosed_closure
  have hAin : A ⊆ U := hAU.trans (frontier_subset_closure.trans_eq hUc.closure_eq)
  have hcross (a b : LoopCircle × Ray) (hab : p a = n b) :
      a.1 = b.1 ∧ a.2.val = 0 ∧ b.2.val = 0 := by
    have ha0 : a.2.val = 0 := by
      by_contra h
      have hv := hpV a (lt_of_le_of_ne a.2.property (Ne.symm h))
      have hw := half_collar_value n hnA hnW b
      rw [← hab] at hw
      rcases hw with hw | ha
      · exact disjoint_left.mp hd hv hw
      · exact hVU hv (hAin ha)
    have hb0 : b.2.val = 0 := by
      by_contra h
      have hw := hnW b (lt_of_le_of_ne b.2.property (Ne.symm h))
      have hv := half_collar_value p hpA hpV a
      rw [hab] at hv
      rcases hv with hv | ha
      · exact disjoint_left.mp hd hv hw
      · exact hWU hw (hAin ha)
    have ha : a = (a.1, ⟨0, by simp⟩) := Prod.ext rfl (Subtype.ext ha0)
    have hb : b = (b.1, ⟨0, by simp⟩) := Prod.ext rfl (Subtype.ext hb0)
    have hEq : (a.1, (⟨0, by simp⟩ : Ray)) = (b.1, (⟨0, by simp⟩ : Ray)) := hpi
      ((congrArg p ha).symm.trans (hab.trans ((congrArg n hb).trans (hn0 b.1))))
    have hparam : a.1 = b.1 := by
      have h := congrArg (fun t : LoopCircle × Ray => t.1) hEq
      exact h
    exact ⟨hparam, ha0, hb0⟩
  let f : C(LoopCircle × ℝ, X) := ⟨SupportFilling.gluedCollarMap p n,
    SupportFilling.gluedCollarMap_continuous p n (fun z => (hn0 z).symm)⟩
  have hfi : Function.Injective f := SupportFilling.gluedCollarMap_injective p n hpi hni hcross
  refine ⟨f, hfi, ?_, ?_⟩
  · intro x hx hi
    have hR : range f = range p ∪ range n := SupportFilling.gluedCollarMap_range p n (fun z => (hn0 z).symm)
    rcases hR ▸ hx with ⟨z, rfl⟩ | ⟨z, rfl⟩
    · rcases half_collar_value p hpA hpV z with hv | ha
      · exact hVU hv (interior_subset hi)
      · exact (hAU ha).2 hi
    · rcases half_collar_value n hnA hnW z with hw | ha
      · exact hWU hw (interior_subset hi)
      · exact (hAU ha).2 hi
  · let z := Quot.mk loopCircleEndpoint (0 : unitInterval)
    refine ⟨z, ?_⟩
    have hzero : f (z, 0) = p (z, ⟨0, by simp⟩) :=
      SupportFilling.gluedCollarMap_positive p n (z, ⟨0, by simp⟩)
    rw [hzero]
    exact hAin (hpA ▸ mem_range_self z)

end WP.V5.Stage1.CollarInjectivity
