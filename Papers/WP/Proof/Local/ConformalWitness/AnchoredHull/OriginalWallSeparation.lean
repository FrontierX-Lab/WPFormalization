import Papers.WP.Proof.Geometry.ActualNativeCyclicMetric.ComponentGroup
import Papers.WP.Proof.Geometry.HyperbolicSimpleAxisIntersection
import Papers.WP.Proof.Geometry.ActualConvexBoundaryPrimitiveClasses
import Papers.WP.Proof.Geometry.HyperbolicAxisOrientation
import Papers.WP.Proof.Geometry.HyperbolicAxisCongruence
import Papers.WP.Proof.Geometry.ActualCoreAmbientCut.AxisClass
import Papers.WP.Proof.Topology.Crosscut.UnitDiskContinuousCrossing

noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Filter WP.Geometry.HyperbolicModel
open Axial Axial.Classification WP.Geometry.HyperbolicBoundary

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.V5.Stage1.CyclicMetric WP.Topology.PeriodicPathLift
open WP.Topology.LineDiskCompactification WP.Topology.DiskCrosscut

/-- An actual element of the old domain's monodromy is carried by a periodic
continuous path wholly in the chosen lift of the old domain. -/
theorem original_component_carries_periodic_path (K : Subgroup SL(2, ℝ))
    (Ω : Set (OrbitSurface K)) (x : ℍ) (hΩ : IsOpen Ω)
    (hx : OrbitSurface.projection K x ∈ Ω) (a : componentGroup K Ω x) :
    ∃ G : C(ℝ, ℍ),
      (∀ t : ℝ, G (t + 1) = (a : SL(2, ℝ)) • G t) ∧
      range G ⊆ connectedComponentIn (OrbitSurface.projection K ⁻¹' Ω) x := by
  let H := componentGroup K Ω x
  let W := connectedComponentIn (OrbitSurface.projection K ⁻¹' Ω) x
  have hw : x ∈ W := mem_connectedComponentIn hx
  have hW : IsOpen W := (hΩ.preimage (OrbitSurface.continuous_projection K)).connectedComponentIn
  have hpath := hW.isConnected_iff_isPathConnected.mp (isConnected_connectedComponentIn_iff.mpr hx)
  have hjoin := hpath.joinedIn x hw ((a : SL(2, ℝ)) • x) (componentGroup_invariant K Ω x a x hw)
  let F := hjoin.somePath.toContinuousMap
  have hend : F 1 = (a : SL(2, ℝ)) • F 0 := by
    change hjoin.somePath 1 = (a : SL(2, ℝ)) • hjoin.somePath 0
    rw [Path.source, Path.target]
  refine ⟨FreeLoops.wholeLift H F a hend, FreeLoops.wholeLift_add_one H F a hend, ?_⟩
  rintro z ⟨t, rfl⟩
  change ((FreeLoops.deckHomeomorph H a) ^ Int.floor t) (F (fractionParameter t)) ∈ W
  rw [← map_zpow]
  exact componentGroup_invariant K Ω x (a ^ Int.floor t) (F (fractionParameter t)) (hjoin.somePath_mem _)

/-- Alternating ideal endpoints force two equivariant continuous paths in the
upper half plane to meet. The paths may have self-intersections. -/
private theorem periodic_continuous_curves_cross (A B : SL(2, ℝ))
    (hA : 2 < |Matrix.trace A.val|) (hB : 2 < |Matrix.trace B.val|)
    (G H : C(ℝ, ℍ)) (hG : ∀ t, G (t + 1) = A • G t)
    (hH : ∀ t, H (t + 1) = B • H t)
    (P : SL(2, ℝ)) (halt : (axisCurve P 0).im * (axisCurve P 1).im < 0) :
    ∃ s t : ℝ, normalizedCurve A hA G s = P • normalizedCurve B hB H t := by
  let g := periodicDiskCurve A hA G 1
  let h := periodicDiskCurve B hB H P
  have gbot : Tendsto g atBot (𝓝 (-1 : ℂ)) := by
    simpa only [axisCurve_identity, show ((0 : unitInterval) : ℝ) = 0 from rfl,
      mul_zero, Complex.ofReal_zero, zero_sub] using periodicDiskCurve_atBot A hA G 1 hG
  have gtop : Tendsto g atTop (𝓝 (1 : ℂ)) := by
    have h := periodicDiskCurve_atTop A hA G 1 hG
    norm_num [axisCurve_identity] at h
    exact h
  let hb := periodicDiskCurve_atBot B hB H P hH
  let ht := periodicDiskCurve_atTop B hB H P hH
  let a := intervalCurveBetween g (-1) 1 gbot gtop
  let b := intervalCurveBetween h (axisCurve P 0) (axisCurve P 1) hb ht
  have haint (t : unitInterval) (ht : t ∈ Ioo (0 : unitInterval) 1) : ‖a t‖ < 1 := by
    rw [intervalCurveBetween_on_interior _ _ _ _ _ t ht]
    exact periodicDiskCurve_norm_lt_one A hA G 1 _
  have hbint (t : unitInterval) (ht : t ∈ Ioo (0 : unitInterval) 1) : ‖b t‖ < 1 := by
    rw [intervalCurveBetween_on_interior _ _ _ _ _ t ht]
    exact periodicDiskCurve_norm_lt_one B hB H P _
  obtain ⟨s, hs, t, ht', he⟩ := unitDisk_continuous_crossing a b
    (by simp [a]) (by simp [a]) haint hbint
    (by simpa only [b, intervalCurveBetween_zero] using
      axisCurve_norm_eq_one_of_endpoint P 0 (Or.inl rfl))
    (by simpa only [b, intervalCurveBetween_one] using
      axisCurve_norm_eq_one_of_endpoint P 1 (Or.inr rfl))
    (by simpa only [b, intervalCurveBetween_zero, intervalCurveBetween_one] using halt)
  refine ⟨lineParameter s.val, lineParameter t.val, ?_⟩
  apply cayleyHomeomorph.injective
  apply Subtype.ext
  change cayley (normalizedCurve A hA G _) = cayley (P • normalizedCurve B hB H _)
  have hgh : g (lineParameter s.val) = h (lineParameter t.val) :=
    (intervalCurveBetween_on_interior _ _ _ _ _ s hs).symm.trans
      (he.trans (intervalCurveBetween_on_interior _ _ _ _ _ t ht'))
  simpa only [g, h, periodicDiskCurve, ContinuousMap.coe_mk, one_smul] using hgh

/-- An ambient translation giving alternating endpoints of two axes carried
by the original domain must preserve the original upstairs component. -/
theorem deck_mem_of_alternating_component_axes (K : Subgroup SL(2, ℝ))
    (Ω : Set (OrbitSurface K)) (x : ℍ) (hΩ : IsOpen Ω)
    (hx : OrbitSurface.projection K x ∈ Ω) (a d : componentGroup K Ω x)
    (ha : 2 < |Matrix.trace (a : SL(2, ℝ)).val|)
    (hd : 2 < |Matrix.trace (d : SL(2, ℝ)).val|)
    (b : K)
    (halt : let Q := (conjugator a ha)⁻¹ * (b : SL(2, ℝ)) * conjugator d hd
      (axisCurve Q 0).im * (axisCurve Q 1).im < 0) :
    (b : SL(2, ℝ)) ∈ componentGroup K Ω x := by
  let P := conjugator a ha
  let R := conjugator d hd
  let Q := P⁻¹ * (b : SL(2, ℝ)) * R
  obtain ⟨G, hG, hGW⟩ := original_component_carries_periodic_path K Ω x hΩ hx a
  obtain ⟨J, hJ, hJW⟩ := original_component_carries_periodic_path K Ω x hΩ hx d
  obtain ⟨s, t, he⟩ := periodic_continuous_curves_cross a d ha hd G J hG hJ Q halt
  have he' : G s = (b : SL(2, ℝ)) • J t := by
    have h := congrArg (fun p : ℍ => P • p) he
    simpa only [normalizedCurve, P, R, Q, mul_smul, smul_inv_smul] using h
  have hb := mem_component_stabilizer_of_point K Ω x b (J t)
    (hJW (mem_range_self t)) (he' ▸ hGW (mem_range_self s))
  exact Subgroup.mem_map.mpr ⟨b, hb, rfl⟩

open ConvexDomain

/-- Any two actual component-core walls that meet after an ambient deck
translation coincide after that translation. The ambient deck element is
allowed to lie outside the component group, so the native periods need
not be the ambient primitive periods. -/
theorem original_wall_lines_eq_of_contact (K : Subgroup SL(2, ℝ))
    (Ω : Set (OrbitSurface K)) (x : ℍ) (hΩ : IsOpen Ω)
    (hx : OrbitSurface.projection K x ∈ Ω)
    (C : Set ℍ) (hInv : Invariant (componentGroup K Ω x) C)
    (hgeo : LocallyGeodesicBoundary C) (a d : componentGroup K Ω x)
    (ha : 2 < |Matrix.trace (a : SL(2, ℝ)).val|)
    (hd : 2 < |Matrix.trace (d : SL(2, ℝ)).val|)
    (hP : range (hyperbolicAxis a ha) ⊆ frontier C)
    (hR : range (hyperbolicAxis d hd) ⊆ frontier C)
    (b : K) (s t : ℝ)
    (he : hyperbolicAxis a ha s = (b : SL(2, ℝ)) • hyperbolicAxis d hd t) :
    range (conjugateAxis ((b : SL(2, ℝ)) * conjugator d hd)) =
      range (hyperbolicAxis a ha) := by
  let P := conjugator a ha
  let R := conjugator d hd
  let Q := P⁻¹ * (b : SL(2, ℝ)) * R
  have hmeet : conjugateAxis ((b : SL(2, ℝ)) * R) t = conjugateAxis P s := by
    simpa only [hyperbolicAxis, conjugateAxis, P, R, mul_smul] using he.symm
  by_cases hb : (b : SL(2, ℝ)) ∈ componentGroup K Ω x
  · let v : componentGroup K Ω x := ⟨b, hb⟩
    exact boundaryLine_eq_of_meet C hgeo _ P
      (smul_boundaryLine _ C hInv R hR v) hP
      ⟨conjugateAxis P s, ⟨t, hmeet⟩, mem_range_self s⟩
  have he' : axis s = Q • axis t := by
    have h := congrArg (fun p : ℍ => P⁻¹ • p) he
    simpa only [hyperbolicAxis, conjugateAxis, P, R, Q, mul_smul, inv_smul_smul] using h
  obtain ⟨v, hv, hvaxis⟩ := exists_verticalParameter t
  have hz : (axisCurve Q v).im = 0 := by
    rw [axisCurve_eq_cayley Q v hv, hvaxis, ← he']
    exact cayley_axis_im_zero s
  rcases alternate_or_diameter_of_axisCurve_im_zero Q v hv hz with halt | hdiam
  · exact (hb (deck_mem_of_alternating_component_axes K Ω x hΩ hx a d ha hd b halt)).elim
  · apply geodesicLine_eq_of_subset _ P
    obtain ⟨r, hr | hr⟩ := exists_shift_or_reverse_of_diameter Q hdiam
    · rintro p ⟨u, rfl⟩
      refine ⟨u + r, ?_⟩
      simpa only [Q, conjugateAxis, mul_smul, smul_inv_smul] using
        congrArg (fun y : ℍ => P • y) (hr u).symm
    · rintro p ⟨u, rfl⟩
      refine ⟨-u + r, ?_⟩
      simpa only [Q, conjugateAxis, mul_smul, smul_inv_smul] using
        congrArg (fun y : ℍ => P • y) (hr u).symm

open PrimitiveAxisBridge Axial.PrimitiveRoots WP.External.HyperbolicPacking

/-- When promoted ambient primitives have lines carried by native boundary
axes, an actual ambient deck contact identifies their whole axes. -/
theorem original_ambient_wall_axes_of_contact (K : Subgroup SL(2, ℝ))
    (Ω : Set (OrbitSurface K)) (x : ℍ) (hΩ : IsOpen Ω)
    (hx : OrbitSurface.projection K x ∈ Ω)
    (C : Set ℍ) (hInv : Invariant (componentGroup K Ω x) C)
    (hgeo : LocallyGeodesicBoundary C)
    [IsCancelSMul (componentGroup K Ω x) ℍ]
    (u v : PrimitiveAxis (DeckGroup (componentGroup K Ω x)) univ)
    (hu : range u.axis ⊆ frontier C) (hv : range v.axis ⊆ frontier C) (b : K)
    {p q : ℍ} (hp : p ∈ range u.axis) (hq : q ∈ range v.axis)
    (he : p = (b : SL(2, ℝ)) • q) :
    ∀ y ∈ range v.axis, (b : SL(2, ℝ)) • y ∈ range u.axis := by
  let H := componentGroup K Ω x
  let a := (deckEquiv H).symm u.deck
  let d := (deckEquiv H).symm v.deck
  have haDeck := ((deckEquiv H).apply_symm_apply u.deck).symm
  have hdDeck := ((deckEquiv H).apply_symm_apply v.deck).symm
  have ha := representedAxis_hyperbolic H u a haDeck
  have hd := representedAxis_hyperbolic H v d hdDeck
  have hu' := representedAxis_range_eq H u a ha haDeck
  have hv' := representedAxis_range_eq H v d hd hdDeck
  obtain ⟨s, hs⟩ := hu' ▸ hp
  obtain ⟨t, ht⟩ := hv' ▸ hq
  have hmeet : hyperbolicAxis a ha s = (b : SL(2, ℝ)) • hyperbolicAxis d hd t := by
    rw [show hyperbolicAxis a ha s = p from hs, show hyperbolicAxis d hd t = q from ht]
    exact he
  have hline := original_wall_lines_eq_of_contact K Ω x hΩ hx C hInv hgeo a d ha hd
    (hu' ▸ hu) (hv' ▸ hv) b s t hmeet
  intro y hy
  obtain ⟨r, hr⟩ := hv' ▸ hy
  rw [hu', ← hline]
  refine ⟨r, ?_⟩
  rw [conjugateAxis, mul_smul]
  exact congrArg (fun z : ℍ => (b : SL(2, ℝ)) • z) hr

/-- The ambient primitive period of an original wall is simple. The proof
tracks the least ambient period and does not presume that the native
period is already primitive in the ambient surface. -/
theorem original_ambient_wall_primitive_congruence (K : Subgroup SL(2, ℝ))
    [DiscreteTopology K] [IsCancelSMul K ℍ]
    (Ω : Set (OrbitSurface K)) (x : ℍ) (hΩ : IsOpen Ω)
    (hx : OrbitSurface.projection K x ∈ Ω)
    (C : Set ℍ) (hInv : Invariant (componentGroup K Ω x) C)
    (hgeo : LocallyGeodesicBoundary C)
    [IsCancelSMul (componentGroup K Ω x) ℍ]
    (u : PrimitiveAxis (DeckGroup (componentGroup K Ω x)) univ)
    (hu : range u.axis ⊆ frontier C) (v : PrimitiveAxis (DeckGroup K) univ)
    (hv : range v.axis = range u.axis) (s t : ℝ)
    (he : OrbitSurface.projection K (v.axis s) = OrbitSurface.projection K (v.axis t)) :
    ∃ n : ℤ, t = s + n * v.period := by
  obtain ⟨b, hb⟩ := (OrbitSurface.projection_eq_iff K _ _).mp he
  change (b : SL(2, ℝ)) • v.axis s = v.axis t at hb
  have hpres := original_ambient_wall_axes_of_contact K Ω x hΩ hx C hInv hgeo u u hu hu b
    (hv ▸ mem_range_self t) (hv ▸ mem_range_self s) hb.symm
  rw [← hv] at hpres
  obtain ⟨q, hq⟩ := shift_of_line_preserved K v.axis v.isometry b (fun w => hpres _ (mem_range_self w))
  have hperiod : Function.Periodic (OrbitSurface.projection K ∘ v.axis) q := by
    intro w
    change OrbitSurface.projection K (v.axis (w + q)) = OrbitSurface.projection K (v.axis w)
    rw [← hq]
    exact OrbitSurface.projection_smul K b _
  obtain ⟨n, hn⟩ := (primitiveAxis_periodic_iff K v q).mp hperiod
  exact ⟨n, (v.isometry.injective ((hq s).symm.trans hb)).symm.trans (by rw [hn])⟩

/-- Distinct promoted ambient primitive classes of original walls have
disjoint entire projected traces. -/
theorem original_ambient_wall_classes_disjoint (K : Subgroup SL(2, ℝ))
    [DiscreteTopology K] [IsCancelSMul K ℍ]
    (Ω : Set (OrbitSurface K)) (x : ℍ) (hΩ : IsOpen Ω)
    (hx : OrbitSurface.projection K x ∈ Ω)
    (C : Set ℍ) (hInv : Invariant (componentGroup K Ω x) C)
    (hgeo : LocallyGeodesicBoundary C)
    [IsCancelSMul (componentGroup K Ω x) ℍ]
    (u v : PrimitiveAxis (DeckGroup (componentGroup K Ω x)) univ)
    (hu : range u.axis ⊆ frontier C) (hv : range v.axis ⊆ frontier C)
    (U V : PrimitiveAxis (DeckGroup K) univ)
    (hU : range U.axis = range u.axis) (hV : range V.axis = range v.axis)
    (hne : Classes.classOf K U ≠ Classes.classOf K V) :
    Disjoint (Classes.trace K (Classes.classOf K U)) (Classes.trace K (Classes.classOf K V)) := by
  rw [Classes.trace_classOf, Classes.trace_classOf, disjoint_left]
  rintro p ⟨q, hq, rfl⟩ ⟨r, hr, hqr⟩
  obtain ⟨b, hb⟩ := (OrbitSurface.projection_eq_iff K r q).mp hqr
  apply hne
  apply WP.V5.Stage1.CoreAmbientCut.class_eq_of_translated_axis K U V b
  rw [hU, hV]
  exact original_ambient_wall_axes_of_contact K Ω x hΩ hx C hInv hgeo u v hu hv b
    (hU ▸ hq) (hV ▸ hr) hb.symm

end WP.V5.Local.ConformalWitness.AnchoredHull
