import Papers.WP.Proof.RandomGeometry.V5BCNative.OpeningPositiveCoreTopology
import Papers.WP.Proof.Geometry.CoherentPrimitiveTransport.Periodic

/-! The actual positive boundary is the projection of the single
primitive target axis, and is covered by its physical leaf segment. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups Classical Topology

namespace WP.V5.Brownian.BC.OpeningHead

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Brownian.BC.Geometry WP.V5.Brownian.BC.Common WP.V5.CuspOpening
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification

/-- The target geodesic exhausts the actual projected positive core
frontier. Its trace is one genuine connected boundary component, and
the same-surface rank argument proves that there is only one. -/
theorem actual_opened_boundary_eq_target_axis_projection
    (t : StrictFiniteTree 0) (R : FiniteRealization t.val) {d : ℝ} (hd : 0 < d) :
    let Γ := openingFoldSurfaceGroup R.geometry.atlas d hd.le
    let l := openingFoldCoherentLift R.geometry.atlas d hd.le
    let C := CoreCover.coreDomain (Deck Γ)
    OrbitSurface.projection l.group '' frontier C =
      OrbitSurface.projection l.group '' axisSet (QuotientGroup.mk (openingMatrix d)) := by
  let Γ := openingFoldSurfaceGroup R.geometry.atlas d hd.le
  let l := openingFoldCoherentLift R.geometry.atlas d hd.le
  let : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree _ Γ.property.2
  let : DiscreteTopology l.group := lift_discrete (Deck Γ) l
  let : IsCancelSMul l.group ℍ := lift_free (Deck Γ) l
  let C := CoreCover.coreDomain (Deck Γ)
  let hInv := FGCore.core_invariant (Deck Γ) l
  let hClosed := CoreCover.coreDomain_closed (Deck Γ)
  let hfg := openingFoldSurfaceGroup_fg R d hd.le
  let hnc := openingFoldSurfaceGroup_noncyclic R d hd.le
  let hCore := StrongFGCore.Classical.finitelyGenerated_core_geometry (Deck Γ) l hfg hnc
  have hCounts := actual_positive_opening_core_topology t R hd
  dsimp only at hCounts
  have hOne : Nat.card (ConnectedComponents (boundary l.group C)) = 1 := hCounts.1
  let : Subsingleton (ConnectedComponents (boundary l.group C)) :=
    (Nat.card_eq_one_iff_unique.mp hOne).1
  let A := openingMatrix d
  let hA := openingMatrix_hyperbolic hd
  let P := conjugator A hA
  let a := hyperbolicAxis A hA
  have hAxis : axisSet (QuotientGroup.mk A) = range (conjugateAxis P) :=
    axisSet_eq_range _ a (isometry_hyperbolicAxis A hA) _
      (translationLength_pos A hA) (hyperbolicAxis_translates A hA)
  have hFront := actual_opened_target_axis_on_convex_core_frontier R.geometry.atlas hd
  change axisSet (QuotientGroup.mk A) ⊆ frontier C at hFront
  rw [hAxis] at hFront
  change OrbitSurface.projection l.group '' frontier C =
    OrbitSurface.projection l.group '' axisSet (QuotientGroup.mk A)
  rw [hAxis]
  refine subset_antisymm ?_ (image_mono hFront)
  rintro _ ⟨z,hz,rfl⟩
  let q₀ := boundaryProjection l.group C hInv hClosed ⟨conjugateAxis P 0,hFront (mem_range_self _)⟩
  let q := boundaryProjection l.group C hInv hClosed ⟨z,hz⟩
  have h₀ : q₀ ∈ boundaryLineTrace l.group C hInv hClosed P :=
    (boundaryLineTrace_mem_iff l.group C hInv hClosed P hFront q₀).mpr ⟨0,rfl⟩
  have hIn : q ∈ connectedComponent q₀ :=
    ConnectedComponents.coe_eq_coe'.mp (Subsingleton.elim _ _)
  rw [←boundaryLineTrace_eq_component l.group C hInv hClosed hCore.2.1 P hFront q₀ h₀] at hIn
  obtain ⟨s,hs⟩ := (boundaryLineTrace_mem_iff l.group C hInv hClosed P hFront q).mp hIn
  exact ⟨conjugateAxis P s,mem_range_self s,hs⟩

theorem opening_axis_real_coordinate_injective {d : ℝ} (hd : 0 < d) :
    Function.Injective (fun s => (hyperbolicAxis (openingMatrix d) (openingMatrix_hyperbolic hd) s).re) := by
  let A := openingMatrix d
  let hA := openingMatrix_hyperbolic hd
  let a := hyperbolicAxis A hA
  intro s t hRe
  apply (isometry_hyperbolicAxis A hA).injective
  apply UpperHalfPlane.ext
  apply Complex.ext
  · exact hRe
  · have hs := (openingMatrix_axis_iff hd (a s)).mp (mem_range_self s)
    have ht := (openingMatrix_axis_iff hd (a t)).mp (mem_range_self t)
    change (a s).re = (a t).re at hRe
    rw [hRe] at hs
    have hSq : (a s).im^2 = (a t).im^2 := by linarith only [hs,ht]
    exact le_antisymm
      ((sq_le_sq₀ (a s).im_pos.le (a t).im_pos.le).mp hSq.le)
      ((sq_le_sq₀ (a t).im_pos.le (a s).im_pos.le).mp hSq.ge)

private theorem real_coordinate_mem_interval {f : ℝ → ℝ} (hf : Continuous f) (hi : Function.Injective f)
    {a b u : ℝ} (hu : u ∈ Icc a b) (hab : f a ≤ f b) :
    f u ∈ Icc (f a) (f b) := by
  constructor
  · by_contra! hLower
    obtain ⟨s,hs,hEq⟩ := intermediate_value_Icc hu.2 hf.continuousOn ⟨hLower.le,hab⟩
    have ha : s = a := hi hEq
    have he : u = a := (ha ▸ hs.1).antisymm hu.1
    exact (lt_irrefl _) (he ▸ hLower)
  · by_contra! hUpper
    obtain ⟨s,hs,hEq⟩ := intermediate_value_Icc hu.1 hf.continuousOn ⟨hab,hUpper.le⟩
    have hb : s = b := hi hEq
    have he : u = b := hu.2.antisymm (hb ▸ hs.2)
    exact (lt_irrefl _) (he ▸ hUpper)

/-- Every point of the actual new waist has a representative on the
same physical leaf segment, above the old cutoff height. This covers
the whole projected boundary, including the curved seam. -/
theorem actual_opened_boundary_projected_above_cutoff_on_axis
    (t : StrictFiniteTree 0) (R : FiniteRealization t.val) {d Y : ℝ} (hd : 0 < d)
    (hY : Y < openingRibHeight d) :
    let Γ := openingFoldSurfaceGroup R.geometry.atlas d hd.le
    let l := openingFoldCoherentLift R.geometry.atlas d hd.le
    let C := CoreCover.coreDomain (Deck Γ)
    OrbitSurface.projection l.group '' frontier C ⊆
      OrbitSurface.projection l.group '' {z : ℍ |
        z ∈ axisSet (QuotientGroup.mk (openingMatrix d)) ∧
        Y < z.im ∧ z.re ∈ Icc (-1/(1+d)) 1} := by
  let D := R.geometry.atlas
  let Γ := openingFoldSurfaceGroup D d hd.le
  let l := openingFoldCoherentLift D d hd.le
  let : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree _ Γ.property.2
  let : DiscreteTopology l.group := lift_discrete (Deck Γ) l
  let : IsCancelSMul l.group ℍ := lift_free (Deck Γ) l
  let A := openingMatrix d
  let hA := openingMatrix_hyperbolic hd
  let a := hyperbolicAxis A hA
  let P := translationLength A
  let π := OrbitSurface.projection l.group
  have hp : 0 < P := translationLength_pos A hA
  let z := openingRailPoint (-1/(1+d)) (openingRibHeight d) (openingRibHeight_pos hd)
  have hz := (opening_axis_curved_rib hd z).mpr ⟨rfl,rfl⟩
  obtain ⟨t₀,ht₀⟩ := hz.1
  change a t₀ = z at ht₀
  let γ : l.group := ⟨A,opened_target_generator_in_coherent_lift D d hd.le⟩
  have hTranslate (s : ℝ) : A • a s = a (s+P) := hyperbolicAxis_translates A hA s
  have hPeriod : Function.Periodic (π ∘ a) P := by
    intro s
    change π (a (s+P)) = π (a s)
    rw [←hTranslate]
    exact OrbitSurface.projection_smul l.group γ _
  have hLeft : (a t₀).re = -1/(1+d) := congrArg UpperHalfPlane.re ht₀
  have hRight : (a (t₀+P)).re = 1 := by
    rw [←hTranslate,ht₀]
    apply sub_eq_zero.mp
    rw [opening_matrix_relative_real, hz.2]
    have hZero : d*(-z.re/d)+z.re = 0 := by
      field_simp [hd.ne']
      ring
    rw [hZero,zero_div]
  have hIncreasingEnds : (a t₀).re ≤ (a (t₀+P)).re := by
    rw [hLeft,hRight]
    rw [neg_div]
    exact (neg_nonpos.mpr (by positivity)).trans zero_le_one
  have hAxis : axisSet (QuotientGroup.mk A) = range a :=
    axisSet_eq_range _ a (isometry_hyperbolicAxis A hA) P hp (hyperbolicAxis_translates A hA)
  dsimp only
  have hFull := actual_opened_boundary_eq_target_axis_projection t R hd
  dsimp only at hFull
  rw [hFull]
  change π '' axisSet (QuotientGroup.mk A) ⊆ _
  rw [hAxis]
  rintro _ ⟨_,⟨s,rfl⟩,rfl⟩
  let u := toIcoMod hp t₀ s
  have hu := toIcoMod_mem_Ico hp t₀ s
  have hx := real_coordinate_mem_interval
    (UpperHalfPlane.continuous_re.comp (isometry_hyperbolicAxis A hA).continuous)
    (opening_axis_real_coordinate_injective hd) ⟨hu.1,hu.2.le⟩ hIncreasingEnds
  change (a u).re ∈ Icc (a t₀).re (a (t₀+P)).re at hx
  rw [hLeft,hRight] at hx
  have hAbove := opening_axis_segment_above_rib hd (a u) (mem_range_self u) hx
  exact ⟨a u,⟨mem_range_self u,hY.trans_le hAbove,hx⟩,
    hPeriod.sub_zsmul_eq (toIcoDiv hp t₀ s)⟩

/-- In the actual positive quotient, the physical waist is contained
in the projected strip and wedge elevations above the cutoff. -/
theorem actual_opened_boundary_projected_above_cutoff
    (t : StrictFiniteTree 0) (R : FiniteRealization t.val) {d Y : ℝ} (hd : 0 < d)
    (hY : Y < openingRibHeight d) :
    let Γ := openingFoldSurfaceGroup R.geometry.atlas d hd.le
    let l := openingFoldCoherentLift R.geometry.atlas d hd.le
    let C := CoreCover.coreDomain (Deck Γ)
    OrbitSurface.projection l.group '' frontier C ⊆
      OrbitSurface.projection l.group '' {z : ℍ | Y < z.im ∧ z.re ∈ Icc (-1/(1+d)) 1} := by
  dsimp only
  exact (actual_opened_boundary_projected_above_cutoff_on_axis t R hd hY).trans
    (image_mono fun _ hz => hz.2)

end WP.V5.Brownian.BC.OpeningHead
