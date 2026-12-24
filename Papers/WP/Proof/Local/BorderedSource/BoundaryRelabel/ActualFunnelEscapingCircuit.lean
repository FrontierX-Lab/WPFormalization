import Papers.WP.Proof.Geometry.ActualCoreClosedFunnel
import Papers.WP.Proof.Geometry.ActualCoreFunnelImages
import Papers.WP.Proof.Local.ConformalWitness.CuspEscape.CompactHeight

/-! The primitive boundary of an actual complete funnel has a true
full-period circuit outside every compact set of the complete quotient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace WP.Geometry.HyperbolicModel.ConvexDomain

open Axial Classification CyclicCoordinates PrimitiveAxisBridge
open WP.V5.Stage1.MarkedQuotientTransport
open WP.V5.Local.ConformalWitness.CuspEscape

set_option maxHeartbeats 900000 in
-- The two successive quotients retain the literal cylindrical coordinates.
/-- A circuit of the full outward cylinder has the actual primitive
boundary element as its upstairs endpoint and avoids the supplied compact set. -/
theorem actual_primitive_funnel_escaping_circuit
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C) (hconv : GeodesicallyConvex C)
    (hgeo : LocallyGeodesicBoundary C) (o : ℍ) (ho : o ∈ interior C)
    (d : Γ) (hd : 2 < |Matrix.trace (d : SL(2, ℝ)).val|)
    (hp : ∀ e : Γ, ∀ m : ℕ, 2 ≤ m → e ^ m ≠ d)
    (i : BoundaryWall C) (hi : range (hyperbolicAxis (d : SL(2, ℝ)) hd) = i.val)
    (K : Set (OrbitSurface Γ)) (hK : IsCompact K) :
    ∃ (x : ℍ) (p : Path x (d • x)), ∀ t, OrbitSurface.projection Γ (p t) ∉ K := by
  let A : SL(2, ℝ) := d
  let L := translationLength A
  let E := coordinates A hd
  let U := closure (wallOutside C o ho i)
  let u := primitiveAxis Γ d hd hp
  have hu : range u.axis = i.val := hi
  obtain ⟨s, hs, hOpen⟩ := wallOutside_coordinateSign C o ho i A hd hi
  have hZero (x : ℍ) : x ∈ i.val ↔ s * (E x).1 = 0 := by
    rw [← hi]
    change x ∈ range (conjugateAxis (conjugator A hd)) ↔ s * (E x).1 = 0
    rw [frame_axis_iff]
    change ((conjugator A hd)⁻¹ • x).re = 0 ↔
      s * (((conjugator A hd)⁻¹ • x).re / ((conjugator A hd)⁻¹ • x).im) = 0
    rw [mul_eq_zero, or_iff_right hs, div_eq_zero_iff,
      or_iff_left ((conjugator A hd)⁻¹ • x).im_ne_zero]
  have hClosed (x : ℍ) : x ∈ U ↔ s * (E x).1 ∈ Ici 0 := by
    change x ∈ closure (wallOutside C o ho i) ↔ 0 ≤ s * (E x).1
    rw [closure_wallOutside C o ho i, mem_union, hOpen x, hZero x, le_iff_lt_or_eq]
    rw [eq_comm (a := (0 : ℝ))]
  let G := Subgroup.zpowers A
  obtain ⟨N, hN⟩ := cyclicRadialCylinderHomeomorph A hd s hs (Ici 0) U hClosed
  have hQuot : ∃ F : (OrbitSurface.projection G '' U) ≃ₜ (OrbitSurface.projection Γ '' U),
      ∀ x : U, (F (imageProjection (OrbitSurface.projection G) U x)).val =
        OrbitSurface.projection Γ x.val := by
    have hQ := actual_closed_wallOutside_quotient_homeomorph C o ho Γ hInv hc hconv hgeo i u hu
    dsimp only [u, primitiveAxis] at hQ
    rw [(deckEquiv Γ).symm_apply_apply d] at hQ
    exact hQ
  obtain ⟨F, hF⟩ := hQuot
  let B : AddCircle L × Ici (0 : ℝ) ≃ₜ (OrbitSurface.projection Γ '' U) :=
    (Homeomorph.prodComm _ _).trans (N.symm.trans F)
  let f (p : AddCircle L × Ici (0 : ℝ)) := (B p).val
  have hClosedImage := projected_closed_wallOutside_isClosed Γ C hInv hconv o ho hc hgeo i
  have hEmb : IsClosedEmbedding f :=
    hClosedImage.isClosedEmbedding_subtypeVal.comp B.isClosedEmbedding
  obtain ⟨r, hr, hEsc⟩ := closed_strip_escapes_compact 0 f hEmb K hK
  let g : C(unitInterval, ℍ) :=
    ⟨fun t => E.symm (r / s, t.val * L), E.symm.continuous.comp
      (continuous_const.prodMk (continuous_subtype_val.mul continuous_const))⟩
  have hOne : g 1 = d • g 0 := by
    apply E.injective
    change E (E.symm (r / s, (1 : ℝ) * L)) =
      E (A • E.symm (r / s, (0 : ℝ) * L))
    rw [coordinates_smul, E.apply_symm_apply, E.apply_symm_apply]
    simp [L]
  let p : Path (g 0) (d • g 0) := ⟨g, rfl, hOne⟩
  refine ⟨g 0, p, fun t => ?_⟩
  have hRad : s * (E (g t)).1 = r := by
    change s * (E (E.symm (r / s, t.val * L))).1 = r
    rw [E.apply_symm_apply, mul_div_cancel₀ _ hs]
  have hgU : g t ∈ U := (hClosed (g t)).mpr (hRad.symm ▸ hr.le)
  let z : U := ⟨g t, hgU⟩
  let w := N (imageProjection (OrbitSurface.projection G) U z)
  have he : f (w.2, w.1) = OrbitSurface.projection Γ (g t) := by
    change (F (N.symm (N (imageProjection (OrbitSurface.projection G) U z)))).val = _
    rw [N.symm_apply_apply]
    exact hF z
  have hw : w.1.val = r := (hN z).1.trans hRad
  exact he ▸ hEsc (w.2, w.1) hw.ge

end WP.Geometry.HyperbolicModel.ConvexDomain
