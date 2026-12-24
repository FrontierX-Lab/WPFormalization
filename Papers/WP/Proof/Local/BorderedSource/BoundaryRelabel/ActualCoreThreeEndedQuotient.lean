import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualFourEndedInterior
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.CoreFunnelCompression
import Papers.WP.Proof.Geometry.ActualCoreDoubleSeam.Factories

/-! The entire quotient of an actual three-ended genus-zero convex
core has its twice-punctured plane topology, for every mix of ends. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology LeanEval.Topology.ClassificationOfSurfaces
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local.FN (PantsInterior)
open WP.Topology.StandardOrientable WP.Topology.CanonicalOrientableBoundary
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open WP.V5.Stage1.CorePI1
open WP.V5.Local.ConformalWitness.AnchoredHull

private def pantsMarks : Fin 2 → ℂ := ![0, 1]

private theorem pantsMarks_injective : Injective pantsMarks := by
  intro i j h
  fin_cases i <;> fin_cases j
  all_goals first | rfl | norm_num [pantsMarks] at h

private theorem pantsInterior_eq_compl_marks :
    {z : ℂ | z ≠ 0 ∧ z ≠ 1} = (range pantsMarks)ᶜ := by
  ext z
  constructor
  · rintro ⟨h₀,h₁⟩ ⟨i,hi⟩
    fin_cases i
    · exact h₀ hi.symm
    · exact h₁ hi.symm
  · intro h
    exact ⟨fun hz => h ⟨0,hz.symm⟩,fun hz => h ⟨1,hz.symm⟩⟩

/-- Any three actual different points of the sphere removed together
give the exact original twice-punctured plane. -/
theorem sphere_three_punctures_plane (a : Fin 3 → SphereRepresentative) (ha : Injective a) :
    Nonempty (((range a)ᶜ : Set SphereRepresentative) ≃ₜ PantsInterior) := by
  let T : Set SphereRepresentative := {a (Fin.last 2)}ᶜ
  let E := sphereComplementPlane (a (Fin.last 2))
  let p (i : Fin 2) : T := ⟨a i.castSucc,fun h => Fin.castSucc_ne_last i (ha h)⟩
  let q (i : Fin 2) := E (p i)
  have hq : Injective q := fun i j he => Fin.castSucc_injective 2
    (ha (congrArg Subtype.val (E.injective he)))
  let : ChartedSpace ℂ ℂ := chartedSpaceSelf ℂ
  obtain ⟨G,_,_,_,_,hG⟩ := WP.Topology.SurfaceMarkedPointMotion.exists_homeomorph_matching_marks
    (univ : Set ℂ) isOpen_univ isPreconnected_univ ∅ finite_empty q pantsMarks
    hq pantsMarks_injective (fun _ => ⟨mem_univ _,notMem_empty _⟩)
    (fun _ => ⟨mem_univ _,notMem_empty _⟩)
  let H := E.trans G
  have hH (i : Fin 2) : H (p i) = pantsMarks i := hG i
  let U : Set T := Subtype.val ⁻¹' (range a)ᶜ
  let J : U ≃ₜ ((range a)ᶜ : Set SphereRepresentative) :=
    { toFun := fun x => ⟨x.val.val,x.property⟩
      invFun := fun x => ⟨⟨x.val,fun h => x.property ⟨Fin.last 2,h.symm⟩⟩,x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  have hU (x : T) : x ∈ U ↔ H x ∈ {z : ℂ | z ≠ 0 ∧ z ≠ 1} := by
    rw [pantsInterior_eq_compl_marks]
    change x.val ∉ range a ↔ H x ∉ range pantsMarks
    apply not_congr
    constructor
    · rintro ⟨i,hi⟩
      revert hi
      refine Fin.lastCases ?_ (fun j => ?_) i
      · intro hi
        exact (x.property hi.symm).elim
      · intro hj
        have he : p j = x := Subtype.ext hj
        exact ⟨j,(hH j).symm.trans (congrArg H he)⟩
    · rintro ⟨j,hj⟩
      exact ⟨j.castSucc,congrArg Subtype.val (H.injective ((hH j).trans hj))⟩
  exact ⟨J.symm.trans (H.subtype hU)⟩

/-- For an actual finite-area geodesic core, its full original quotient
has the genus-zero three-ended topology counted by its actual seams. -/
theorem actual_three_ended_convex_core_complete_quotient
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Set ℍ) (hi : Invariant Γ C) (hc : IsClosed C) (hconv : GeodesicallyConvex C)
    (hgeo : LocallyGeodesicBoundary C) (o : ℍ) (ho : o ∈ interior C)
    (hB : IsCompact (boundary Γ C)) (hf : OrbitSurface.area Γ (imageDomain Γ C) ≠ ⊤)
    (hType : let B := WP.V5.Stage1.CoreDoubleSeam.borderedGeometry Γ C hi hc hconv hgeo o ho hB hf
      B.genus = 0 ∧ B.cusps + B.boundaries = 3) :
    Nonempty (OrbitSurface Γ ≃ₜ PantsInterior) := by
  let Δ := wallEvenSL Γ C o ho
  let : DiscreteTopology Δ := wallEvenSL_discrete Γ C hi hc hconv hgeo o ho
  let : IsCancelSMul Δ ℍ := wallEvenSL_free Γ C hi hc hconv hgeo o ho
  let F := WP.V5.Stage1.CoreDoubleSeam.seamClasses Γ C hi hc hconv hgeo o ho hB
  let hO := WP.V5.Stage1.CoreDoubleSeam.interior_subset_cutOpen Γ C hi hc hconv hgeo o ho hB ho
  let hS := WP.V5.Stage1.CoreDoubleSeam.seamClasses_simple Γ C hi hc hconv hgeo o ho hB
  let hD := WP.V5.Stage1.CoreDoubleSeam.seamClasses_disjoint Γ C hi hc hconv hgeo o ho hB
  let hE := WP.V5.Stage1.CoreCatalogue.even_finite_area Γ C hi hc hconv hgeo o ho hf
  obtain ⟨e⟩ := actual_cut_genus_zero_interior Δ F o hO hE hS hD (by decide : 0 < 3)
    hType.1 hType.2
  let c := planarCapCenter 3 (by decide)
  have hInjective : Injective c := planarCapCenter_injective 3 (by decide)
  obtain ⟨p⟩ := sphere_three_punctures_plane c hInjective
  let e₁ := (finiteCutInteriorOrbitHomeomorph Δ hE F hS hD o hO).symm.trans
    (e.trans ((stockPlanarInteriorSphere 3 (by decide)).trans p))
  have hCore : componentOrbitImage Δ F o =
      interior (imageDomain (pieceGroup Δ F o) (pieceDomain Δ F o)) := by
    change OrbitSurface.projection (pieceGroup Δ F o) '' cutComponent Δ F o = _
    rw [←pieceDomain_interior_eq_component Δ F o hO]
    rw [←preimage_interior (pieceGroup Δ F o) (pieceDomain Δ F o)
      (pieceDomain_invariant Δ F o), (OrbitSurface.projection_surjective _).image_preimage]
  have hInterior :
      Nonempty (interior (imageDomain (pieceGroup Δ F o) (pieceDomain Δ F o)) ≃ₜ PantsInterior) :=
    ⟨(Homeomorph.setCongr hCore.symm).trans e₁⟩
  rw [WP.V5.Stage1.CoreDoubleSeam.pieceGroup_eq Γ C hi hc hconv hgeo o ho hB,
    WP.V5.Stage1.CoreDoubleSeam.pieceDomain_eq Γ C hi hc hconv hgeo o ho hB] at hInterior
  obtain ⟨m,_⟩ := exists_actual_core_funnel_compression Γ C hi hc hconv hgeo hB o ho
  obtain ⟨n⟩ := hInterior
  exact ⟨m.trans n⟩

end WP.V5.BoundaryRelabelProposal
