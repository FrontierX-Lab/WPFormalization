import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.ShortCapWindow
import Papers.WP.Proof.Local.ConformalWitness.ShortNetwork.NativeMetric

/-! A genuine attached waist has a representative in the required short
window from the literal retained-cap diameter. Changing the representative
keeps the same complete side and all original cusp truncations. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

open Set Metric
open scoped UpperHalfPlane MatrixGroups Pointwise

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier
open WP.V5.Local.WordGraphBorel WP.V5.Local.AxisIntersection WP.V5.Local.WindowGroup
open WP.V5.Local.ConformalWitness.ShortNetwork
open WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates

private theorem translatedAxis_eq_of_deck_conjugate (Γ : SurfaceGroup) (a : PSL2) (b : Deck Γ)
    (hA : axisSet ((b : PSL2) * a * (b : PSL2)⁻¹) = (fun z : ℍ => (b : PSL2) • z) '' axisSet a) :
    translatedAxis Γ ((b : PSL2) * a * (b : PSL2)⁻¹) = translatedAxis Γ a := by
  ext z
  constructor
  · intro hz
    obtain ⟨g, u, hu, rfl⟩ := mem_iUnion.mp hz
    obtain ⟨v, hv, rfl⟩ := hA ▸ hu
    exact mem_iUnion.mpr ⟨g * b, v, hv, by simp only [Subgroup.coe_mul, mul_smul]⟩
  · intro hz
    obtain ⟨g, u, hu, rfl⟩ := mem_iUnion.mp hz
    refine mem_iUnion.mpr ⟨g * b⁻¹, (b : PSL2) • u, ?_, ?_⟩
    · rw [hA]
      exact mem_image_of_mem _ hu
    · simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, inv_smul_smul]

/-- A point of the attached geodesic is retained at every nonnegative
cusp depth, so the bounded retained diameter controls its distance. -/
theorem waist_attached_axis_mem_retained (p : WaistSideRoot) (l : SL2Lift (Deck p.val.1.1))
    (hs : hasSimpleWaistTrace p.val.1.1 p.val.1.2)
    (t : ℝ) (ht : 0 ≤ t) (u : ℍ) (hAxis : u ∈ axisSet p.val.1.2)
    (hAttach : u ∈ frontier (closure (waistLiftSide p))) : u ∈ waistRetainedLift p t := by
  refine ⟨?_, ?_⟩
  · have h := frontier_subset_closure hAttach
    rwa [closure_closure] at h
  · intro hDeep
    have hU : u ∈ translatedAxis p.val.1.1 p.val.1.2 :=
      mem_iUnion.mpr ⟨1, u, hAxis, by simp only [Subgroup.coe_one, one_smul]⟩
    have h := standard_cusp_waist_distance_lower p p.val.1.1 le_rfl l hs t ht u u hU hDeep
    rw [dist_self] at h
    exact (not_le_of_gt (Real.log_pos (by norm_num))) h

private theorem primitive_deck_conjugate (Γ : SurfaceGroup) (a : PSL2)
    (ha : IsPrimitiveIn Γ.val.group a) (b : Deck Γ) :
    IsPrimitiveIn Γ.val.group ((b : PSL2) * a * (b : PSL2)⁻¹) := by
  let c := MulAut.conj (b : PSL2)
  have hc (a' : PSL2) (ha' : a' ∈ Γ.val.group) : c a' ∈ Γ.val.group :=
    Γ.val.group.mul_mem (Γ.val.group.mul_mem b.property ha') (Γ.val.group.inv_mem b.property)
  refine ⟨hc a ha.1, ?_, ?_⟩
  · intro h
    have he : c a = c 1 := h.trans (map_one c).symm
    exact ha.2.1 (c.injective he)
  · intro s hs m hm h
    have hs' : c.symm s ∈ Γ.val.group := by
      change ((b : PSL2)⁻¹ * s * (b : PSL2)) ∈ Γ.val.group
      exact Γ.val.group.mul_mem (Γ.val.group.mul_mem (Γ.val.group.inv_mem b.property) hs) b.property
    apply ha.2.2 (c.symm s) hs' m hm
    change s ^ m = c a at h
    have hh := congrArg c.symm h
    rw [map_pow, c.symm_apply_apply] at hh
    exact hh

private theorem point_has_minimizing_side_translate
    (p : WaistSideRoot) (D : ℝ) (y : ℍ)
    (hDist : quotientDistance (waistSideGroup p) (projection (waistSideGroup p) y)
      (projection (waistSideGroup p) p.val.2) ≤ D) :
    ∃ a : Deck (waistSideGroup p),
      dist UpperHalfPlane.I ((a : PSL2) • y) ≤ dist UpperHalfPlane.I p.val.2 + D := by
  let H := waistSideGroup p
  let x := p.val.2
  obtain ⟨g, hg⟩ := orbit_minimum H y x
  have hD : dist y ((g : PSL2) • x) ≤ D := by
    change orbitDistance H y x = dist y ((g : PSL2) • x) at hg
    rw [← hg]
    exact hDist
  refine ⟨g⁻¹, ?_⟩
  have hb : dist x ((g : PSL2)⁻¹ • y) ≤ D := by
    rw [← (isometry_smul ℍ (g : PSL2)).dist_eq, smul_inv_smul, dist_comm]
    exact hD
  change dist UpperHalfPlane.I ((g : PSL2)⁻¹ • y) ≤ dist UpperHalfPlane.I x + D
  linarith only [dist_triangle UpperHalfPlane.I x ((g : PSL2)⁻¹ • y), hb]

/-- A side-deck conjugate of an actual attached primitive waist has the
same cap and a real axis point within the exact retained diameter bound
when ε is zero. -/
theorem attached_waist_has_bounded_representative
    (p : WaistSideRoot) (l : SL2Lift (Deck p.val.1.1))
    (hp : IsPrimitiveIn p.val.1.1.val.group p.val.1.2)
    (hs : hasSimpleWaistTrace p.val.1.1 p.val.1.2)
    (hAttach : axisSet p.val.1.2 ⊆ frontier (closure (waistLiftSide p)))
    (t D ε : ℝ) (ht : 0 ≤ t) (hε : 0 ≤ ε)
    (hDist : ∀ z ∈ waistRetainedLift p t, quotientDistance (waistSideGroup p)
      (projection (waistSideGroup p) z) (projection (waistSideGroup p) p.val.2) ≤ D) :
    ∃ (q : WaistSideRoot) (b : Deck (waistSideGroup p)),
      q.val = ((p.val.1.1, (b : PSL2) * p.val.1.2 * (b : PSL2)⁻¹), p.val.2) ∧
      IsPrimitiveIn p.val.1.1.val.group q.val.1.2 ∧
      hasSimpleWaistTrace p.val.1.1 q.val.1.2 ∧
      pslWaistLength q.val.1.2 = pslWaistLength p.val.1.2 ∧
      translatedAxis p.val.1.1 q.val.1.2 = translatedAxis p.val.1.1 p.val.1.2 ∧
      waistLiftSide q = waistLiftSide p ∧ waistSideGroup q = waistSideGroup p ∧
      (∀ u : ℝ, waistRetainedLift q u = waistRetainedLift p u) ∧
      ∃ (f : ℝ → ℍ) (P : ℝ), Isometry f ∧ 0 < P ∧ P = pslWaistLength p.val.1.2 ∧
        (∀ s, q.val.1.2 • f s = f (s + P)) ∧
        f 0 ∈ frontier (closure (waistLiftSide q)) ∧
        dist UpperHalfPlane.I (f 0) ≤ dist UpperHalfPlane.I p.val.2 + (D + ε) := by
  let Γ := p.val.1.1
  let a := p.val.1.2
  obtain ⟨g, hg, P, hP, hTrans⟩ := p.property.2.1
  have hgAxis := axisSet_eq_range a g hg P hP hTrans
  have hg₀ : g 0 ∈ axisSet a := hgAxis ▸ mem_range_self _
  have hRet := waist_attached_axis_mem_retained p l hs t ht (g 0) hg₀ (hAttach hg₀)
  obtain ⟨b, hbD⟩ := point_has_minimizing_side_translate p D (g 0) (hDist (g 0) hRet)
  let B : Deck Γ := ⟨b.val, waistSideStabilizer_le p b.property⟩
  let c := (b : PSL2) * a * (b : PSL2)⁻¹
  let f (s : ℝ) := (b : PSL2) • g s
  have hf : Isometry f := (isometry_smul ℍ (b : PSL2)).comp hg
  have hcF (s : ℝ) : c • f s = f (s + P) := by
    simp only [c, f, mul_smul, inv_smul_smul, a, hTrans]
  have hcAx : IsAxial c := ⟨f, hf, P, hP, hcF⟩
  have hcPrim : IsPrimitiveIn Γ.val.group c := primitive_deck_conjugate Γ a hp B
  have hAxis : translatedAxis Γ c = translatedAxis Γ a := by
    apply translatedAxis_eq_of_deck_conjugate Γ a B
    change axisSet c = (fun z : ℍ => (b : PSL2) • z) '' axisSet a
    rw [axisSet_eq_range c f hf P hP hcF, hgAxis, ← Set.range_comp]
    rfl
  let q : WaistSideRoot := ⟨((Γ, c), p.val.2), hcPrim.1, hcAx, hAxis.symm ▸ p.property.2.2⟩
  have hSide : waistLiftSide q = waistLiftSide p := by
    change connectedComponentIn (translatedAxis Γ c)ᶜ p.val.2 =
      connectedComponentIn (translatedAxis Γ a)ᶜ p.val.2
    rw [hAxis]
  have hGroup : waistSideGroup q = waistSideGroup p := by
    apply Subtype.ext
    apply states_eq_of_groups_eq
    change (MulAction.stabilizer (Deck Γ) (waistLiftSide q)).map Γ.val.group.subtype =
      (MulAction.stabilizer (Deck Γ) (waistLiftSide p)).map Γ.val.group.subtype
    rw [hSide]
  have hLen := pslWaistLength_eq_period a g hg P hP hTrans
  have hLc := pslWaistLength_eq_period c f hf P hP hcF
  have hFsimple : hasSimpleWaistTrace Γ c := by
    apply (hasSimpleWaistTrace_iff_proj_injective Γ c hcPrim.1 f hf P hP hcF).mpr
    have hProj : projection Γ ∘ f = projection Γ ∘ g := by
      funext s
      exact projection_smul Γ B (g s)
    rw [hProj]
    exact (hasSimpleWaistTrace_iff_proj_injective Γ a hp.1 g hg P hP hTrans).mp hs
  have hFront : f 0 ∈ frontier (closure (waistLiftSide q)) := by
    rw [hSide]
    obtain ⟨w, hw, he⟩ : (b : PSL2) ∈ waistSideStabilizer p := b.property
    let e : ℍ ≃ₜ ℍ := Homeomorph.smul (w : PSL2)
    have heP : e '' waistLiftSide p = waistLiftSide p := hw
    have heF : e '' frontier (closure (waistLiftSide p)) = frontier (closure (waistLiftSide p)) := by
      rw [e.image_frontier, e.image_closure, heP]
    change (b : PSL2) • g 0 ∈ _
    rw [← he, ← heF]
    exact mem_image_of_mem _ (hAttach hg₀)
  refine ⟨q, b, rfl, hcPrim, hFsimple, hLc.trans hLen.symm, hAxis, hSide, hGroup, ?_, ?_⟩
  · intro u
    simp only [waistRetainedLift, hSide, hGroup]
  · refine ⟨f, P, hf, hP, hLen.symm, hcF, hFront, ?_⟩
    change dist UpperHalfPlane.I ((b : PSL2) • g 0) ≤ dist UpperHalfPlane.I p.val.2 + (D + ε)
    linarith only [hbD, hε]

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
