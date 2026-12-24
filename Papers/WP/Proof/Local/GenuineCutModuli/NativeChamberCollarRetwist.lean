import Papers.WP.Proof.Local.GenuineCutModuli.NativeChamberInwardCollar
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.CoincidentAxisParameters
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.RelativeCollarRetwist
import Papers.WP.Proof.Geometry.ActualFiniteCutCuspSeparation
import Papers.WP.Proof.Geometry.ActualFiniteNeckDirichlet.DisjointSimpleNecks

/-! Independent rotations of actual physical cuffs act continuously on every
native closed cut chamber. The interior germ and the complete exterior of
the finite genuine Fermi collars stay fixed through the isotopy. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000

open Set Metric Function _root_.Topology
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace WP.V5.Local.MarkedReference

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open Axial PhysicalCuspLabels
open WP.V5.Stage1.FermiCollar WP.V5.BoundaryRelabelProposal

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (F : Finset (Classes.Primitive Γ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis)
    (Ico 0 (Classes.length Γ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Γ c) (Classes.trace Γ d))
  (z : ℍ) (hz : z ∈ cutOpen Γ F)

local notation "D" => pieceGroup Γ F z
local notation "C" => pieceDomain Γ F z
local notation "X" => Space D C
local notation "K" => ConnectedComponents (ConvexDomain.boundary D C)
local notation "I" => boundaryComponentLift Γ F hs hd z hz
local notation "ell" => physicalPeriod Γ F hs hd z hz

private theorem fermiPoint_zero_axis (t : ℝ) : fermiPoint 0 t = Axial.axis t := by
  apply UpperHalfPlane.ext_re_im <;> simp [fermiPoint,Axial.axis]

omit [DiscreteTopology Γ] in
/-- Only the actual angular origin of the chosen original boundary axis
can differ from the actual Fermi frame. Its positive arclength is unchanged. -/
theorem nativeFermi_axis_phase (i : BoundaryCutLift Γ F z) :
    ∃ v : ℝ, ∀ t : ℝ, cutLiftAxis Γ i.val.1.val i.val.2 t =
      (actualCutLiftFermiChart Γ i.val.1.val i.val.2).symm
        (0,(v+t) / Classes.length Γ i.val.1.val) := by
  let a := i.val.1.val
  let δ := i.val.2
  let ℓ := Classes.length Γ a
  let e := actualCutLiftFermiChart Γ a δ
  let f (t : ℝ) : ℍ := e.symm (0,t / ℓ)
  have hℓ : 0 < ℓ := Classes.length_pos Γ a
  have hf (t : ℝ) : f t = actualCutLiftFrame Γ a δ • Axial.axis t := by
    change e.symm (0,t / ℓ) = _
    rw [actualCutLiftFermiChart_symm_frame, ← mul_div_assoc,mul_div_cancel_left₀ _ hℓ.ne',fermiPoint_zero_axis]
  have hIso : Isometry f := by
    rw [funext hf]
    exact (isometry_smul ℍ _).comp isometry_axis
  have hRange : range (cutLiftAxis Γ a δ) = range f := by
    rw [cutLiftAxis_range]
    ext x
    rw [← actualCutLiftFermiChart_zero_iff Γ a δ x]
    constructor
    · intro hx
      refine ⟨(e x).2 * ℓ,e.injective ?_⟩
      change e (e.symm (0,(e x).2 * ℓ / ℓ)) = e x
      rw [mul_div_cancel_right₀ _ hℓ.ne',e.apply_symm_apply]
      exact Prod.ext hx.symm rfl
    · rintro ⟨t,rfl⟩
      change (e (e.symm (0,t / ℓ))).1 = 0
      rw [e.apply_symm_apply]
  obtain ⟨v,ε,hε,hParam⟩ := coincident_axes_signed_parameters
    (cutLiftAxis Γ a δ) f (cutLiftAxis_isometry Γ a δ) hIso hRange
  have he (t : ℝ) : e (f t) = (0,t / ℓ) := e.apply_symm_apply _
  have hShift (t : ℝ) : (cutLiftGenerator Γ a δ : SL(2, ℝ)) • f t = f (t + ℓ) := by
    have h := actualCutLiftFermiChart_zpow Γ a δ 1 (f t)
    rw [zpow_one,Int.cast_one] at h
    change e ((cutLiftGenerator Γ a δ : SL(2, ℝ)) • f t) =
      ((e (f t)).1,(e (f t)).2 + 1) at h
    apply e.injective
    rw [h,he t,he (t + ℓ),add_div,div_self hℓ.ne']

  have hDeck := cutLiftGenerator_translates Γ a δ 0
  rw [zero_add,hParam 0,hParam ℓ,mul_zero,add_zero,hShift] at hDeck
  have he := hIso.injective hDeck
  have hε' : ε = 1 := by
    rcases hε with heq | heq
    · exact heq
    · rw [heq] at he
      linarith
  refine ⟨v,fun t => ?_⟩
  rw [hParam,hε',one_mul]

include hs hd hz


/-- Simultaneous actual disjoint inward collars on the original native
closed chamber, with their exact physical angular parameters. The
chosen original interior point has an open neighborhood outside them. -/
theorem exists_native_chamber_physical_collars
    (x₀ : ℍ) (hx₀ : x₀ ∈ cutComponent Γ F z) :
    ∃ (A U : K → Set X) (b : ∀ k, AddCircle (ell k) × unitInterval ≃ₜ A k)
      (V : Set X),
      (∀ k, IsClosed (A k)) ∧
      (∀ k, IsOpen (U k)) ∧
      (∀ k, U k ⊆ A k) ∧
      (∀ k (p : AddCircle (ell k) × unitInterval), (b k p).val ∈ U k ↔ p.2.val < 1) ∧
      Pairwise (fun k l => Disjoint (A k) (A l)) ∧
      IsOpen V ∧ (⟨OrbitSurface.projection D x₀,⟨x₀,subset_closure hx₀,rfl⟩⟩ : X) ∈ V ∧
      V ⊆ (⋃ k, A k)ᶜ ∧
      ∀ (k : K) (t : AddCircle (ell k)),
        (b k (t,0)).val = (physicalCircle Γ F hs hd z hz k t).val.val := by
  classical
  let : Finite K := finite_cut_boundary_components Γ F hs hd z hz
  let q : X := ⟨OrbitSurface.projection D x₀,⟨x₀,subset_closure hx₀,rfl⟩⟩
  let δ := infDist (OrbitSurface.projection Γ x₀) (cutTrace Γ F)
  let w (k : K) := Real.arsinh (1 / Real.sinh (ell k / 2))
  let r (k : K) := min (w k) δ / 2
  have hδ (k : K) : 0 < δ := by
    have hP : OrbitSurface.projection Γ x₀ ∉ cutTrace Γ F := cutComponent_subset Γ F z hx₀
    have hNonempty : (cutTrace Γ F).Nonempty :=
      ⟨OrbitSurface.projection Γ ((Classes.representative Γ (I k).val.1.val).axis 0),
        (I k).val.1.val,(I k).val.1.property,_,mem_range_self 0,rfl⟩
    exact ((cutTrace_compact Γ F).isClosed.notMem_iff_infDist_pos hNonempty).mp hP
  have hw (k : K) : 0 < w k := Real.arsinh_pos_iff.mpr
    (one_div_pos.mpr (Real.sinh_pos_iff.mpr (by linarith [physicalPeriod_pos Γ F hs hd z hz k])))
  have hr (k : K) : 0 < r k := half_pos (lt_min (hw k) (hδ k))
  have hrw (k : K) : r k < w k := ((half_lt_self (lt_min (hw k) (hδ k))).trans_le (min_le_left _ _))
  have hrδ (k : K) : r k < δ := ((half_lt_self (lt_min (hw k) (hδ k))).trans_le (min_le_right _ _))
  choose A U b hA hU hSub hOuter hAxis hClosed using fun k : K =>
    nativeChamber_exists_inward_collar Γ F hs hd z hz (I k) (r k) (hr k) (hrw k)
  let V := (⋃ k, A k)ᶜ
  have hAW : Pairwise (fun k l => Disjoint (A k) (A l)) := by
    intro k l hkl
    have hSep := actual_all_native_standard_collar_images_pairwise Γ F hs hd z hz hkl
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨_,⟨p,hp,rfl⟩,hxp⟩ := hClosed k x hx
    obtain ⟨_,⟨p',hp',rfl⟩,hyp⟩ := hClosed l x hy
    exact Set.disjoint_left.mp hSep
      ⟨_,⟨p,(show |p.1| ≤ r k from hp).trans_lt (hrw k),rfl⟩,hxp⟩
      ⟨_,⟨p',(show |p'.1| ≤ r l from hp').trans_lt (hrw l),rfl⟩,hyp⟩
  have hV : IsOpen V := (isClosed_iUnion_of_finite hA).isOpen_compl
  have hVq : q ∈ V := by
    intro hq
    obtain ⟨k,hq⟩ := mem_iUnion.mp hq
    obtain ⟨_,⟨p,hp,rfl⟩,hQ⟩ := hClosed k q hq
    let x := (actualCutLiftFermiChart Γ (I k).val.1.val (I k).val.2).symm p
    have hx : OrbitSurface.projection Γ x = OrbitSurface.projection Γ x₀ := by
      simpa only [ambientMap_project,q,x] using congrArg (ambientMap Γ F z) hQ
    let S := axisLift Γ (I k).val.1.val (I k).val.2
    have hS : S.Nonempty := by
      change (axisLift Γ (I k).val.1.val (I k).val.2).Nonempty
      rw [← cutLiftAxis_range]
      exact range_nonempty _
    have hsub : OrbitSurface.projection Γ '' S ⊆ cutTrace Γ F := by
      rw [projection_axisLift]
      intro y hy
      exact ⟨(I k).val.1.val,(I k).val.1.property,hy⟩
    have h1 := infDist_le_infDist_of_subset (x := OrbitSurface.projection Γ x) hsub
      (hS.image (OrbitSurface.projection Γ))
    have h2 := infDist_projection_image_le Γ x S hS
    rw [show S = axisLift Γ (I k).val.1.val (I k).val.2 from rfl,
      actual_lift_distance_Fermi,show x = _ from rfl,Homeomorph.apply_symm_apply] at h2
    have hle : δ ≤ r k := by
      have hb := h1.trans (h2.trans hp)
      rwa [hx] at hb
    exact (hrδ k).not_ge hle
  choose θ hθ using fun k : K => nativeFermi_axis_phase Γ F z (I k)
  let E (k : K) : AddCircle (ell k) × unitInterval ≃ₜ AddCircle (ell k) × unitInterval :=
    (Homeomorph.addRight (θ k : AddCircle (ell k))).prodCongr (Homeomorph.refl unitInterval)
  let B (k : K) := (E k).trans (b k)
  have hRad (k : K) (p : AddCircle (ell k) × unitInterval) :
      (B k p).val ∈ U k ↔ p.2.val < 1 := hOuter k (E k p)
  refine ⟨A,U,B,V,hA,hU,hSub,hRad,hAW,hV,hVq,Subset.rfl,fun k u => ?_⟩
  obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective u
  apply Subtype.ext
  have hEq : (E k ((t : AddCircle (ell k)),0)) =
      (((θ k + t : ℝ) : AddCircle (ell k)),0) := by
    change ((t : AddCircle (ell k)) + (θ k : AddCircle (ell k)),0) = _
    rw [add_comm ((t : AddCircle (ell k))),← AddCircle.coe_add]
  change (b k (E k ((t : AddCircle (ell k)),0))).val.val = _
  rw [hEq,hAxis k,physicalCircle_parameter Γ F hs hd z hz k t,hθ]

/-- The original native chamber of any stable type supports the prescribed
signed physical phase along every genuine cuff independently. -/
theorem exists_native_chamber_physical_collar_retwist :
    ∃ V : Set X, IsOpen V ∧ V.Nonempty ∧
      ∀ u : K → ℝ, ∃ H : unitInterval → X ≃ₜ X,
        Continuous (fun p : unitInterval × X => H p.1 p.2) ∧
        (∀ x, H 0 x = x) ∧
        (∀ t x, x ∈ V → H t x = x) ∧
        ∀ (t : unitInterval) (k : K) (s : AddCircle (ell k)),
          H t (physicalCircle Γ F hs hd z hz k s).val.val =
            (physicalCircle Γ F hs hd z hz k
              (s + ((t.val * u k : ℝ) : AddCircle (ell k)))).val.val := by
  obtain ⟨A,U,b,V,hA,hU,hSub,hOuter,hAW,hV,hVq,hVSub,hAxis⟩ :=
    exists_native_chamber_physical_collars Γ F hs hd z hz z (mem_cutComponent Γ F z hz)
  let : Finite K := finite_cut_boundary_components Γ F hs hd z hz
  let W := (⋃ k, U k)ᶜ
  have hW : IsClosed W := (isOpen_iUnion hU).isClosed_compl
  have hVW : V ⊆ W := hVSub.trans (compl_subset_compl.mpr (iUnion_mono hSub))
  have hCover : W ∪ (⋃ k, A k) = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ ⋃ k, U k
    · exact Or.inr ((iUnion_mono hSub) hx)
    · exact Or.inl hx
  have hFixed (k : K) (p : A k) (hp : p.val ∈ W) : ((b k).symm p).2 = 1 := by
    by_contra h
    have hd : ((b k).symm p).2.val < 1 :=
      lt_of_le_of_ne ((b k).symm p).2.property.2 (fun he => h (Subtype.ext he))
    have hu := (hOuter k ((b k).symm p)).mpr hd
    rw [(b k).apply_symm_apply] at hu
    exact hp (mem_iUnion.mpr ⟨k,hu⟩)
  refine ⟨V,hV,⟨_,hVq⟩,fun u => ?_⟩
  obtain ⟨H,hCont,hZero,hFix,hChange⟩ := WP.Topology.exists_relativeCollarRetwist_isotopy
    ell u A W hA hW hAW hCover b hFixed
  refine ⟨H,hCont,hZero,fun t x hx => hFix t x (hVW hx),fun t k s => ?_⟩
  have he := hChange t k (s,0)
  rwa [WP.Topology.relativeCollarRetwist_inner,hAxis,hAxis] at he

end WP.V5.Local.MarkedReference
