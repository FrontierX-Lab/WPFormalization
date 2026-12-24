import Papers.WP.Proof.Local.WeilPetersson.ActualLabelledFrickeCoreBoundary
import Papers.WP.Proof.Geometry.ActualReflectionChamberCover
import Papers.WP.Proof.Local.FullWordCut.AxisSets
import Papers.WP.Proof.Local.SupportConjugation.Words
import Papers.WP.Proof.External.FiniteAreaFuchsianFiniteGeneration
import Papers.WP.Proof.Geometry.CofiniteDeckNoncyclic
import Papers.WP.Proof.Spectral.Funnel.QuotientConjugacy.ConjugateCoreArea

/-! Every wall of the physical Fricke core is the axis of a conjugate of an
original positive labelled peripheral word. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.BorderedWP
open WP.V5.Local.BasedCarrier WP.V5.Local.CoreCover WP.V5.Local.CoreMarking WP.V5.Local.Joint
open WP.V5.Local.WeilPetersson WP.V5.Local.FullWordCut
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift WP.V5.Stage1.CyclicMetric
open WP.V5.Spectral.QuotientConjugacyProof
open WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicModel.FiniteCut

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}

private theorem actual_core_deck_frontier_smul (Γ : SurfaceGroup) (a : Deck Γ) {z : ℍ}
    (hz : z ∈ frontier (coreDomain (Deck Γ))) :
    (a : PSL2) • z ∈ frontier (coreDomain (Deck Γ)) := by
  let e := Homeomorph.smul (α := ℍ) (a : PSL2)
  let C := coreDomain (Deck Γ)
  have he : e '' C = C := by
    apply Subset.antisymm
    · rintro _ ⟨y,hy,rfl⟩
      exact coreDomain_deck_invariant Γ a y hy
    · intro y hy
      refine ⟨(a : PSL2)⁻¹ • y,coreDomain_deck_invariant Γ a⁻¹ y hy,?_⟩
      exact smul_inv_smul (a : PSL2) y
  have hImage := e.image_frontier C
  rw [he] at hImage
  exact hImage ▸ mem_image_of_mem e hz

private theorem actual_axial_core_word_frame (g : PSL2) (hg : IsAxial g) :
    ∃ Q : SL(2, ℝ), axisSet g = range (conjugateAxis Q) := by
  obtain ⟨A,rfl⟩ := QuotientGroup.mk_surjective g
  have hA := (isAxial_mk_iff _).mp hg
  let Q := conjugator A hA
  exact ⟨Q,axisSet_eq_range _ _ (isometry_conjugateAxis Q) _ (translationLength_pos _ hA)
    (hyperbolicAxis_translates _ hA)⟩

/-- Each fixed conjugate of an original positive peripheral word is axial
and its entire axis is contained in the same actual Fricke frontier. -/
theorem actual_fricke_peripheral_conjugate_axis_frontier (ρ : MarkedRepresentation P L)
    (i : Fin n) (hi : 0 < L i) (d : Deck R.val) :
    let g := ρ.val.hom (d * P.generator i * d⁻¹)
    IsAxial g ∧ axisSet g ⊆ frontier (coreDomain ρ.val.hom.range) := by
  dsimp
  rw [map_mul,map_mul,map_inv]
  refine ⟨(WP.V5.Local.SupportConjugation.isAxial_conjugate_iff _ _).mpr
    (ρ.property.boundary_axial i hi),?_⟩
  rw [axisSet_conjugate]
  rintro w ⟨t,ht,rfl⟩
  exact actual_core_deck_frontier_smul (markedImage ρ) ⟨ρ.val.hom d,⟨d,rfl⟩⟩
    (ρ.property.boundary_frontier i hi ht)

/-- The genuine open exterior of a Fricke point is bounded by the axis of a
single fixed deck word whose peripheral label has strictly positive length. -/
theorem actual_fricke_exterior_has_peripheral_wall (ρ : MarkedRepresentation P L)
    (o : ℍ) (ho : o ∈ interior (coreDomain ρ.val.hom.range))
    (x : ℍ) (hx : x ∉ coreDomain ρ.val.hom.range) :
    ∃ (i : Fin n) (_ : 0 < L i) (d : Deck R.val)
      (wall : BoundaryWall (coreDomain ρ.val.hom.range)),
      wall.val = axisSet (ρ.val.hom (d * P.generator i * d⁻¹)) ∧
      x ∈ wallOutside (coreDomain ρ.val.hom.range) o ho wall := by
  let Γ := markedImage ρ
  let l := classicalLift (Deck Γ) Γ.property.2
  let : DiscreteTopology (Deck Γ) := Γ.property.1
  let : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree _ Γ.property.2
  let : Group.FG (Deck R.val) := (Group.fg_iff_subgroup_fg _).mpr
    (WP.V5.Local.ConformalWitness.OrdinaryFiniteAreaFG.finite_area_finitelyGenerated
      R.val R.property.2)
  let : Group.FG (Deck Γ) := Group.fg_of_surjective ρ.val.hom.rangeRestrict_surjective
  have hFG : (Deck Γ).FG := (Group.fg_iff_subgroup_fg _).mp inferInstance
  have hNC : ¬ IsCyclic (Deck Γ) := by
    intro h
    let : IsCyclic ρ.val.hom.range := h
    exact deck_not_isCyclic_of_finite_area R.val R.property.2
      (isCyclic_of_injective ρ.val.hom.rangeRestrict
        (fun _ _ he => ρ.property.faithful (congrArg Subtype.val he)))
  have hGeo := (StrongFGCore.Classical.finitelyGenerated_core_geometry (Deck Γ) l hFG hNC).2.1
  obtain ⟨wall,hxw⟩ := outside_covered_by_walls (coreDomain (Deck Γ))
    (coreDomain_closed _) hGeo o ho x hx
  let O := wallFrame (coreDomain (Deck Γ)) o ho wall
  let z := conjugateAxis O 0
  have hz : z ∈ wall.val := (wallFrame_spec _ o ho wall).1 ▸ mem_range_self 0
  have hzF : z ∈ frontier (coreDomain (Deck Γ)) := wall.property.choose_spec.2 hz
  obtain ⟨B,label,hLabel⟩ := actual_labelled_fricke_core_boundary_of_peripheral P L ρ hFG hNC l
  let p : CoreBoundary Γ := ⟨projection Γ z,z,hzF,rfl⟩
  obtain ⟨j,y,hy,he⟩ := B.trace_cover p
  have he' : projection Γ y = projection Γ z := he
  obtain ⟨a,ha⟩ := (projection_eq_iff Γ y z).mp he'
  let i := label.symm j
  obtain ⟨b,hb | hb⟩ := (hLabel i).2
  all_goals
    rw [show label i = j from label.apply_symm_apply j] at hb
    have hyAxis : y ∈ axisSet ((B.axis j).deck : PSL2) := by
      rwa [axisSet_eq_range _ _ (B.axis j).isometry _ (B.axis j).period_pos (B.axis j).translates]
    rw [hb,axisSet_conjugate] at hyAxis
    try rw [axisSet_inv] at hyAxis
    obtain ⟨v,hv,hbv⟩ := hyAxis
    change (b : PSL2) • v = y at hbv
    change (a : PSL2) • y = z at ha
    obtain ⟨d,hD⟩ := (a*b).property
    let u := d * P.generator i.val * d⁻¹
    have hu := actual_fricke_peripheral_conjugate_axis_frontier ρ i.val i.property d
    obtain ⟨Q,hQ⟩ := actual_axial_core_word_frame _ hu.1
    let w' : BoundaryWall (coreDomain ρ.val.hom.range) :=
      ⟨axisSet (ρ.val.hom u),Q,hQ.symm,hu.2⟩
    have hz' : z ∈ w'.val := by
      change z ∈ axisSet (ρ.val.hom u)
      rw [map_mul,map_mul,map_inv,axisSet_conjugate]
      refine ⟨v,hv,?_⟩
      change ρ.val.hom d • v = z
      rw [hD,Subgroup.coe_mul,mul_smul,hbv,ha]
    have hw : wall = w' := by
      by_contra hne
      exact Set.disjoint_left.mp (boundaryWall_disjoint _ hGeo _ _ hne) hz hz'
    exact ⟨i.val,i.property,d,wall,congrArg Subtype.val hw,hxw⟩

end WP.V5.Local.BorderedSource
