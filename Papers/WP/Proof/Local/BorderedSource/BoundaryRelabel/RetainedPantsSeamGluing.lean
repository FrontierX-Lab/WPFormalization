import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.PuncturedDiskTwoShores
import Papers.WP.Proof.Topology.PlanarRelativeJordanChange

/-! Two given retained pants charts glue through their common physical
circle, with exactly that circle as the normalized old waist. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

open Set Function Metric _root_.Topology
open WP.External.PantsCluster

namespace WP.V5.BoundaryRelabelProposal

private abbrev UnitCircle := sphere (0 : ℂ) 1

private def twiceDiskBoundaryCircle : {p : TwicePuncturedDisk // ‖p.val‖ = 1} ≃ₜ UnitCircle where
  toFun p := ⟨p.val.val,mem_sphere_zero_iff_norm.mpr p.property⟩
  invFun p := by
    have hn := mem_sphere_zero_iff_norm.mp p.property
    refine ⟨⟨p.val,hn.le,?_,?_⟩,hn⟩
    · intro h
      rw [h] at hn
      norm_num at hn
    · intro h
      rw [h,norm_neg] at hn
      norm_num at hn
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

private def commonSeam {X : Type*} [TopologicalSpace X] (U V : Set X) :
    (Subtype.val ⁻¹' V : Set U) ≃ₜ (Subtype.val ⁻¹' U : Set V) where
  toFun x := ⟨⟨x.val.val,x.property⟩,x.val.property⟩
  invFun x := ⟨⟨x.val.val,x.property⟩,x.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  continuous_invFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _

/-- The two actual closed shores of a retained cuff glue to the
four-ended plane. The entire old seam maps to the unit circle. -/
theorem retained_pants_seam_gluing_with_marked_readout
    {X : Type*} [TopologicalSpace X] (U V : Set X)
    (hU : IsClosed U) (hV : IsClosed V) (hUV : U ∪ V = univ)
    (e₀ : U ≃ₜ TwicePuncturedDisk) (e₁ : V ≃ₜ TwicePuncturedDisk)
    (h₀ : ∀ x : U, x.val ∈ V ↔ ‖(e₀ x).val‖ = 1)
    (h₁ : ∀ x : V, x.val ∈ U ↔ ‖(e₁ x).val‖ = 1) :
    ∃ (e : X ≃ₜ fourEndedUnitPlane) (J₀ J₁ : ℂ ≃ₜ ℂ),
      (∀ x : X, x ∈ U ∩ V ↔ ‖(e x).val‖ = 1) ∧
      J₀ (1/2) = 2/3 ∧ J₀ (-(1/2)) = -2/3 ∧
      J₁ (1/2) = 0 ∧ J₁ (-(1/2)) = 1/2 ∧
      (∀ x : U, (e x.val).val = J₀ (e₀ x).val) ∧
      ∀ x : V, (e x.val).val = (‖J₁ (e₁ x).val‖⁻¹)^2 • J₁ (e₁ x).val := by
  let A := (e₀.subtype h₀).trans twiceDiskBoundaryCircle
  let B := (e₁.subtype h₁).trans twiceDiskBoundaryCircle
  let K := commonSeam U V
  let θ := (B.symm.trans K.symm).trans A
  obtain ⟨inward,J₀,hIn,hI0,hI1,hReadI⟩ := four_ended_inner_disk_coordinates_with_marked_extension
  obtain ⟨outward,J₁,hOut,hO0,hO1,hReadO⟩ := four_ended_outer_disk_coordinates_with_marked_extension θ
  let F := e₀.trans inward
  let G := e₁.trans outward
  have hAgree (x : U) (hx : x.val ∈ V) : (F x).val = (G ⟨x.val,hx⟩).val := by
    let y : V := ⟨x.val,hx⟩
    let x' : (Subtype.val ⁻¹' V : Set U) := ⟨x,hx⟩
    let y' : (Subtype.val ⁻¹' U : Set V) := K x'
    have hxn := (h₀ x).mp hx
    have hyn := (h₁ y).mp x.property
    apply Subtype.ext
    change (inward (e₀ x)).val.val = (outward (e₁ y)).val.val
    rw [hIn _ hxn,hOut _ hyn]
    change (A x').val = (θ (B y')).val
    change (A x').val = (A (K.symm (B.symm (B (K x'))))).val
    rw [B.symm_apply_apply,K.symm_apply_apply]
  have hNormInner (x : U) : ‖(F x).val.val‖=1 → ‖(e₀ x).val‖=1 := by
    intro hF
    let p : UnitCircle := ⟨(F x).val.val,mem_sphere_zero_iff_norm.mpr hF⟩
    let c := twiceDiskBoundaryCircle.symm p
    have hc : c.val.val = (F x).val.val := congrArg Subtype.val (twiceDiskBoundaryCircle.apply_symm_apply p)
    have hSame : inward c.val = F x := by
      apply Subtype.ext
      apply Subtype.ext
      exact (hIn c.val c.property).trans hc
    have hEq : c.val = e₀ x := inward.injective hSame
    exact hEq ▸ c.property
  have hInvAgree (y : fourEndedUnitPlane) (hYi : y ∈ fourEndedInner) (hYo : y ∈ fourEndedOuter) :
      (F.symm ⟨y,hYi⟩).val = (G.symm ⟨y,hYo⟩).val := by
    let x := F.symm ⟨y,hYi⟩
    have hFix : F x = ⟨y,hYi⟩ := F.apply_symm_apply _
    have hYN : ‖y.val‖ = 1 := le_antisymm hYi hYo
    have hxN : ‖(F x).val.val‖ = 1 := by rw [hFix]; exact hYN
    have hxV : x.val ∈ V := (h₀ x).mpr (hNormInner x hxN)
    have hY : G ⟨x.val,hxV⟩ = ⟨y,hYo⟩ :=
      Subtype.ext ((hAgree x hxV).symm.trans (congrArg Subtype.val hFix))
    exact congrArg Subtype.val (G.symm_apply_eq.mpr hY.symm).symm
  let S : Bool → Set X
    | false => U
    | true => V
  let T : Bool → Set fourEndedUnitPlane
    | false => fourEndedInner
    | true => fourEndedOuter
  let j : (b : Bool) → S b ≃ₜ T b
    | false => F
    | true => G
  have hS (b : Bool) : IsClosed (S b) := by cases b; exact hU; exact hV
  have hT (b : Bool) : IsClosed (T b) := by
    cases b
    · exact isClosed_le (continuous_norm.comp continuous_subtype_val) continuous_const
    · exact isClosed_le continuous_const (continuous_norm.comp continuous_subtype_val)
  have hSCover : (⋃ b,S b) = univ := by
    apply eq_univ_of_forall
    intro x
    rcases (hUV.symm ▸ mem_univ x : x ∈ U ∪ V) with hx | hx
    · exact mem_iUnion.mpr ⟨false,hx⟩
    · exact mem_iUnion.mpr ⟨true,hx⟩
  have hTCover : (⋃ b,T b) = univ := by
    apply eq_univ_of_forall
    intro y
    rcases le_total ‖y.val‖ 1 with h | h
    · exact mem_iUnion.mpr ⟨false,h⟩
    · exact mem_iUnion.mpr ⟨true,h⟩
  have hForward (i j₀ : Bool) (x : X) (hi : x ∈ S i) (hj : x ∈ S j₀) :
      (j i ⟨x,hi⟩).val = (j j₀ ⟨x,hj⟩).val := by
    cases i <;> cases j₀
    · rfl
    · exact hAgree ⟨x,hi⟩ hj
    · exact (hAgree ⟨x,hj⟩ hi).symm
    · rfl
  have hReverse (i j₀ : Bool) (y : fourEndedUnitPlane) (hi : y ∈ T i) (hj : y ∈ T j₀) :
      ((j i).symm ⟨y,hi⟩).val = ((j j₀).symm ⟨y,hj⟩).val := by
    cases i <;> cases j₀
    · rfl
    · exact hInvAgree y hi hj
    · exact (hInvAgree y hj hi).symm
    · rfl
  obtain ⟨e,he⟩ := WP.Topology.PlanarRelativeJordanChange.glue_closed_homeomorphs S T
    hS hT hSCover hTCover j hForward hReverse
  have hImage (i : Bool) : e '' S i = T i := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      rw [he i ⟨x,hx⟩]
      exact (j i ⟨x,hx⟩).property
    · intro hy
      let x := (j i).symm ⟨y,hy⟩
      exact ⟨x.val,x.property,(he i x).trans (congrArg Subtype.val ((j i).apply_symm_apply _))⟩
  have hMem (i : Bool) (x : X) : x ∈ S i ↔ e x ∈ T i := by
    rw [← hImage]
    exact e.injective.mem_set_image.symm
  refine ⟨e,J₀,J₁,fun x => ?_,hI0,hI1,hO0,hO1,fun x => ?_,fun x => ?_⟩
  · change (x ∈ S false ∧ x ∈ S true) ↔ _
    rw [hMem false,hMem true]
    exact ⟨fun ⟨h0,h1⟩ => le_antisymm h0 h1,fun h => ⟨h.le,h.ge⟩⟩
  · exact (congrArg Subtype.val (he false x)).trans (hReadI (e₀ x))
  · exact (congrArg Subtype.val (he true x)).trans (hReadO (e₁ x))

theorem retained_pants_seam_gluing
    {X : Type*} [TopologicalSpace X] (U V : Set X)
    (hU : IsClosed U) (hV : IsClosed V) (hUV : U ∪ V = univ)
    (e₀ : U ≃ₜ TwicePuncturedDisk) (e₁ : V ≃ₜ TwicePuncturedDisk)
    (h₀ : ∀ x : U, x.val ∈ V ↔ ‖(e₀ x).val‖ = 1)
    (h₁ : ∀ x : V, x.val ∈ U ↔ ‖(e₁ x).val‖ = 1) :
    ∃ e : X ≃ₜ fourEndedUnitPlane,
      ∀ x : X, x ∈ U ∩ V ↔ ‖(e x).val‖ = 1 := by
  obtain ⟨e,_,_,he,_,_,_,_,_,_⟩ :=
    retained_pants_seam_gluing_with_marked_readout U V hU hV hUV e₀ e₁ h₀ h₁
  exact ⟨e,he⟩

#print axioms retained_pants_seam_gluing_with_marked_readout
#print axioms retained_pants_seam_gluing

end WP.V5.BoundaryRelabelProposal
