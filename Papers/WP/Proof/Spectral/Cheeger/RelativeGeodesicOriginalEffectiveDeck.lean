import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualRailChambers
import Papers.WP.Proof.Geometry.ActualParabolicRoot
import Papers.WP.Proof.Local.T0.PSLActionGeometry

/-! The actual effective image of the original discrete free SL deck
has the original matrices as a coherent lift. -/

noncomputable section
set_option autoImplicit false
open Function Set Topology
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel.Axial.PrimitiveRoots
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.RootedHolonomy

namespace WP.Spectral.RelativeGeodesic

private theorem original_discrete_free_matrix_deck_pow_eq_one
    (D : Subgroup SL(2, ℝ)) [DiscreteTopology D] [IsCancelSMul D ℍ]
    (a : D) (n : ℕ) (hn : 0 < n) (hp : a ^ n = 1) : a = 1 := by
  by_contra ha
  have hPrimitive : ∃ (b : D) (m : ℕ), 0 < m ∧ a = b ^ m ∧
      ∀ c : D, ∀ k : ℕ, 2 ≤ k → c ^ k ≠ b := by
    rcases lt_or_eq_of_le (FreeLoops.abs_trace_ge_two D a) with h | h
    · obtain ⟨b,m,hm,hb,_,he,_⟩ := exists_primitive_root D a h
      exact ⟨b,m,hm,he,hb⟩
    · obtain ⟨b,m,hm,he,_,hb,_⟩ := exists_actual_parabolic_root D a ha h.symm
      exact ⟨b,m,hm,he,hb⟩
  obtain ⟨b,m,hm,he,hb⟩ := hPrimitive
  have hPower : b ^ (m*n) = 1 := by rwa [pow_mul,← he]
  have hTwo : 2 ≤ m*n + 1 := by have hPos := Nat.mul_pos hm hn; omega
  apply hb b (m*n + 1) hTwo
  rw [pow_succ,hPower,one_mul]

/-- The original free discrete matrix subgroup is itself the coherent
lift of a native effective surface group. Its deck is the literal image
under the projective quotient, and the lift keeps the original matrices. -/
theorem exists_surface_group_with_original_free_matrix_deck
    (D : Subgroup SL(2, ℝ)) [DiscreteTopology D] [IsCancelSMul D ℍ] :
    ∃ (Γ : SurfaceGroup) (L : SL2Lift (Deck Γ)),
      L.group = D ∧ Deck Γ = D.map (QuotientGroup.mk' (Subgroup.center SL(2, ℝ))) := by
  let q : SL(2, ℝ) →* PSL2 := QuotientGroup.mk' (Subgroup.center SL(2, ℝ))
  let p : D →* PSL2 := q.comp D.subtype
  have hAction (a : D) (z : ℍ) : p a • z = a • z := psl_mk_smul a z
  have hP : Injective p := by
    intro a b he
    apply IsCancelSMul.right_cancel a b UpperHalfPlane.I
    rw [← hAction,← hAction,he]
  let H := p.range
  let e : D ≃* H := MonoidHom.ofInjective hP
  let eval (a : H) := (a : PSL2) • UpperHalfPlane.I
  have hCont : Continuous eval := continuous_subtype_val.smul continuous_const
  obtain ⟨U,hOpen,hU,hInj⟩ := (OrbitSurface.projection_isCoveringMap D).isLocalHomeomorph.isLocallyInjective
    UpperHalfPlane.I
  have hEval : eval ⁻¹' U = ({1} : Set H) := by
    ext a
    constructor
    · intro ha
      obtain ⟨b,hb⟩ := a.property
      have hBU : b • UpperHalfPlane.I ∈ U := by
        change (a : PSL2) • UpperHalfPlane.I ∈ U at ha
        rwa [← hAction, hb]
      have hB : b = 1 := IsCancelSMul.eq_one_of_smul
        (hInj hBU hU (OrbitSurface.projection_smul D b UpperHalfPlane.I))
      apply Set.mem_singleton_iff.mpr
      apply Subtype.ext
      exact hb.symm.trans (by rw [hB,map_one]; rfl)
    · rintro rfl
      change (1 : PSL2) • UpperHalfPlane.I ∈ U
      rwa [one_smul]
  have hDisc : DiscreteTopology H := discreteTopology_of_isOpen_singleton_one
    (hEval ▸ hOpen.preimage hCont)
  have hT : TorsionFree H := by
    intro a n hn hp
    have hPow : (e.symm a) ^ n = 1 := by rw [← map_pow,hp,map_one]
    exact e.symm.injective ((original_discrete_free_matrix_deck_pow_eq_one D (e.symm a) n hn hPow).trans
      e.symm.map_one.symm)
  let Γ : SurfaceGroup := ⟨⟨⟨H,Subgroup.isClosed_of_discreteTopology⟩⟩,hDisc,hT⟩
  let L : SL2Lift (Deck Γ) := ⟨D,e,fun _ => rfl⟩
  refine ⟨Γ,L,rfl,?_⟩
  ext x
  change x ∈ H ↔ x ∈ D.map q
  constructor
  · rintro ⟨a,rfl⟩
    exact Subgroup.mem_map.mpr ⟨a,a.property,rfl⟩
  · intro hx
    obtain ⟨a,ha,rfl⟩ := Subgroup.mem_map.mp hx
    exact ⟨⟨a,ha⟩,rfl⟩

end WP.Spectral.RelativeGeodesic
