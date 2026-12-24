import Papers.WP.Proof.Geometry.CompactPhysicalCoreBoundary.Catalogue
import Papers.WP.Proof.Geometry.HyperbolicAxisCongruence

noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
namespace WP.V5.Stage1.CompactCoreBoundary
open Set WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open Axial Axial.PrimitiveRoots PrimitiveAxisBridge WP.External.HyperbolicPacking

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- A native primitive in the actual physical boundary has exactly the
integer-period fibers. This uses local geodesic boundary and freeness,
not compactness or an assumed simplicity predicate. -/
theorem boundary_axis_congruence (C : Set ℍ) (hi : Invariant Γ C)
    (hgeo : LocallyGeodesicBoundary C) (u : PrimitiveAxis (DeckGroup Γ) univ)
    (hu : range u.axis ⊆ frontier C) (s t : ℝ)
    (he : OrbitSurface.projection Γ (u.axis s) = OrbitSurface.projection Γ (u.axis t)) :
    ∃ n : ℤ, t = s + n * u.period := by
  let g := (deckEquiv Γ).symm u.deck
  have hd : u.deck = deckEquiv Γ g := ((deckEquiv Γ).apply_symm_apply u.deck).symm
  have hg := representedAxis_hyperbolic Γ u g hd
  let P := Axial.Classification.conjugator g hg
  have hru : range u.axis = range (conjugateAxis P) := representedAxis_range_eq Γ u g hg hd
  have hP : range (conjugateAxis P) ⊆ frontier C := hru ▸ hu
  obtain ⟨a, ha⟩ := (OrbitSurface.projection_eq_iff Γ _ _).mp he
  change (a : SL(2, ℝ)) • u.axis s = u.axis t at ha
  obtain ⟨r, hr⟩ := hru ▸ mem_range_self (f := u.axis) s
  have hmeet : (range (conjugateAxis (a * P)) ∩ range (conjugateAxis P)).Nonempty := by
    refine ⟨u.axis t, ⟨r, ?_⟩, hru ▸ mem_range_self t⟩
    simpa only [conjugateAxis, mul_smul] using
      (congrArg (fun x : ℍ => (a : SL(2, ℝ)) • x) hr).trans ha
  have hLine := boundaryLine_eq_of_meet C hgeo (a * P) P
    (smul_boundaryLine Γ C hi P hP a) hP hmeet
  have hpres (w : ℝ) : (a : SL(2, ℝ)) • u.axis w ∈ range u.axis := by
    obtain ⟨v, hv⟩ := hru ▸ mem_range_self (f := u.axis) w
    rw [hru, ← hLine]
    refine ⟨v, ?_⟩
    simpa only [conjugateAxis, mul_smul] using
      congrArg (fun x : ℍ => (a : SL(2, ℝ)) • x) hv
  obtain ⟨q, hq⟩ := shift_of_line_preserved Γ u.axis u.isometry a hpres
  have hperiod : Function.Periodic (OrbitSurface.projection Γ ∘ u.axis) q := by
    intro w
    change OrbitSurface.projection Γ (u.axis (w + q)) = OrbitSurface.projection Γ (u.axis w)
    rw [← hq]
    exact OrbitSurface.projection_smul Γ a _
  obtain ⟨n, hn⟩ := (primitiveAxis_periodic_iff Γ u q).mp hperiod
  refine ⟨n, ?_⟩
  have hparam := u.isometry.injective ((hq s).symm.trans ha)
  rw [hn] at hparam
  exact hparam.symm

/-- Actual boundary-axis simplicity on the full required half-open period. -/
theorem boundary_axis_injOn (C : Set ℍ) (hi : Invariant Γ C)
    (hgeo : LocallyGeodesicBoundary C) (u : PrimitiveAxis (DeckGroup Γ) univ)
    (hu : range u.axis ⊆ frontier C) :
    Set.InjOn (OrbitSurface.projection Γ ∘ u.axis) (Ico 0 u.period) :=
  FreeLoops.injOn_Ico_of_period_congruence _ _ u.period_pos
    (boundary_axis_congruence Γ C hi hgeo u hu)

/-- Distinct actual native boundary classes have disjoint whole traces. -/
theorem boundary_class_traces_disjoint (C : Set ℍ) (hi : Invariant Γ C)
    (hgeo : LocallyGeodesicBoundary C) (c d : BoundaryPrimitiveClass Γ C) (hne : c ≠ d) :
    Disjoint (Classes.trace Γ c.val) (Classes.trace Γ d.val) := by
  apply Set.disjoint_left.mpr
  intro p hp hq
  apply hne
  apply Subtype.ext
  rw [← Classes.class_representative Γ c.val, ← Classes.class_representative Γ d.val]
  apply boundary_axes_same_class Γ C hi hgeo
  · intro x hx
    rw [← preimage_frontier Γ C hi]
    exact c.property ⟨x, hx, rfl⟩
  · intro x hx
    rw [← preimage_frontier Γ C hi]
    exact d.property ⟨x, hx, rfl⟩
  · exact ⟨p, hp, hq⟩

end WP.V5.Stage1.CompactCoreBoundary
