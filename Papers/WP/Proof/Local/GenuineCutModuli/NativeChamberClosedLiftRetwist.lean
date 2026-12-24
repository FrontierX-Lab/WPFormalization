import Papers.WP.Proof.Local.GenuineCutModuli.NativeChamberCollarRetwist
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualPantsNamedAxisRetwist

/-! The physical retwist on any original native chamber lifts equivariantly
to the original closed convex component, with real named arclength shifts. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

open Set Function _root_.Topology
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace WP.V5.Local.MarkedReference

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet
open PrimitiveAxisBridge ConvexDomain FiniteCut
open PhysicalCuspLabels
open WP.V5.Stage1.CorePI1 WP.V5.BoundaryRelabelProposal

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (F : Finset (Classes.Primitive Γ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis)
    (Ico 0 (Classes.length Γ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Γ c) (Classes.trace Γ d))
  (z : ℍ) (hz : z ∈ cutOpen Γ F)

local notation "D" => pieceGroup Γ F z
local notation "C" => pieceDomain Γ F z
local notation "K" => ConnectedComponents (ConvexDomain.boundary D C)
local notation "p" => restrictedProjection D C
local notation "liftAt" i:max => boundaryComponentLift Γ F hs hd z hz i

/-- The real simultaneous phase changes lift to the same actual closed
convex domain and commute with every original vertex deck map. -/
theorem exists_native_chamber_closed_lift_retwist :
    ∃ V : Set C, IsOpen V ∧ V.Nonempty ∧
      ∀ u : K → ℝ, ∃ H : unitInterval → C ≃ₜ C,
        Continuous (fun b : unitInterval × C => H b.1 b.2) ∧
        (∀ x, H 0 x = x) ∧ (∀ b x, x ∈ V → H b x = x) ∧
        (∀ (b : unitInterval) (a : D) (x : C),
          H b ⟨(a : SL(2,ℝ)) • x.val,pieceDomain_invariant Γ F z a _ x.property⟩ =
            ⟨(a : SL(2,ℝ)) • (H b x).val,pieceDomain_invariant Γ F z a _ (H b x).property⟩) ∧
        ∀ (b : unitInterval) (i : K) (t : ℝ), H b (retainedPantsPhysicalAxis Γ F z hz hs hd i t) =
          retainedPantsPhysicalAxis Γ F z hz hs hd i (t + b.val * u i) := by
  let hI := pieceDomain_invariant Γ F z
  have hNonempty : (C).Nonempty := ⟨z,subset_closure (mem_cutComponent Γ F z hz)⟩
  let _ := domain_contractible C (pieceDomain_geodesicallyConvex Γ F z) hNonempty
  let _ : LocallyPathConnectedSpace (klein '' C) :=
    (convex_klein_image C (pieceDomain_geodesicallyConvex Γ F z)).locallyPathConnectedSpace
  let _ : LocallyPathConnectedSpace C :=
    (klein_chart_openEmbedding.isEmbedding.homeomorphImage C).symm.locallyPathConnectedSpace
  have hCov : IsCoveringMap p := restrictedProjection_covering D C hI
  obtain ⟨W,hO,hW,hFamily⟩ := exists_native_chamber_physical_collar_retwist Γ F hs hd z hz
  let V := p ⁻¹' W
  obtain ⟨q,hq⟩ := hW
  obtain ⟨x,hx⟩ := restrictedProjection_surjective D C q
  have hxV : x ∈ V := by change p x ∈ W; rwa [hx]
  refine ⟨V,hO.preimage hCov.continuous,⟨x,hxV⟩,?_⟩
  intro u
  obtain ⟨G,hCont,hZero,hFix,hPhase⟩ := hFamily u
  obtain ⟨H,hH,hH₀,hP,hDeck⟩ := lift_fixed_cover_isotopy p hCov G hCont hZero x
    (fun b => hFix b (p x) hxV)
  refine ⟨H,hH,hH₀,?_,?_,?_⟩
  · intro b y hy
    have hEq : p ∘ (fun t => H t y) = p ∘ (fun _ : unitInterval => y) :=
      funext fun t => (hP t y).trans (hFix t (p y) hy)
    exact congrFun (hCov.eq_of_comp_eq (hH.comp (continuous_id.prodMk continuous_const))
      continuous_const hEq 0 (hH₀ y)) b
  · intro b a y
    let d : C(C,C) :=
      ⟨fun y => ⟨(a : SL(2,ℝ)) • y.val,hI a _ y.property⟩,
        ((continuous_const_smul (a : SL(2,ℝ))).comp continuous_subtype_val).subtype_mk _⟩
    have hd : p ∘ d = p := by
      funext y
      apply Subtype.ext
      exact OrbitSurface.projection_smul D a y.val
    exact hDeck d hd b y
  · intro b i t
    let a (s : ℝ) := retainedPantsPhysicalAxis Γ F z hz hs hd i s
    have ha : Continuous a := ((cutLiftAxis_isometry Γ (liftAt i).val.1.val
      (liftAt i).val.2).continuous).subtype_mk _
    have hEq : p ∘ (fun v : unitInterval => H v (a t)) =
        p ∘ (fun v : unitInterval => a (t+v.val*u i)) := by
      funext v
      change p (H v (a t)) = p (a (t+v.val*u i))
      rw [hP,retainedPantsPhysicalAxis_project,retainedPantsPhysicalAxis_project,hPhase]
      rw [AddCircle.coe_add]
    exact congrFun (hCov.eq_of_comp_eq (hH.comp (continuous_id.prodMk continuous_const))
      (ha.comp (continuous_const.add (continuous_subtype_val.mul continuous_const)))
      hEq 0 (by simp [hH₀]; rfl)) b

include hs hd hz in
/-- Arbitrarily named true chamber sides retain their own unit arclength
after independent simultaneous phase changes on the actual closed lift. -/
theorem exists_native_chamber_named_axis_retwist
    {J : Type*} (ι : J → BoundaryCutLift Γ F z)
    (hInj : Injective fun i => boundaryCutLiftComponent Γ F z (ι i))
    (α : J → ℝ → C) (hIso : ∀ i, Isometry (α i))
    (hRange : ∀ i, range (α i) = range (namedPantsPhysicalAxis Γ F z (ι i))) :
    ∃ V : Set C, IsOpen V ∧ V.Nonempty ∧
      ∀ u : J → ℝ, ∃ H : unitInterval → C ≃ₜ C,
        Continuous (fun b : unitInterval × C => H b.1 b.2) ∧
        (∀ x, H 0 x = x) ∧ (∀ b x, x ∈ V → H b x = x) ∧
        (∀ (b : unitInterval) (a : D) (x : C),
          H b ⟨(a : SL(2,ℝ)) • x.val,pieceDomain_invariant Γ F z a _ x.property⟩ =
            ⟨(a : SL(2,ℝ)) • (H b x).val,pieceDomain_invariant Γ F z a _ (H b x).property⟩) ∧
        ∀ (b : unitInterval) (i : J) (t : ℝ), H b (α i t) = α i (t + b.val * u i) := by
  classical
  let label (i : J) := boundaryCutLiftComponent Γ F z (ι i)
  let β (i : J) := namedPantsPhysicalAxis Γ F z (ι i)
  have hPar (i : J) := coincident_axes_transport_translation (β i) (α i)
    (namedPantsPhysicalAxis_isometry Γ F z (ι i)) (hIso i) (hRange i).symm
  choose sign hSign hPar using hPar
  have hSq (i : J) : sign i * sign i = 1 := by rcases hSign i with h | h <;> simp [h]
  obtain ⟨V,hV,hNonempty,hFamily⟩ := exists_native_chamber_closed_lift_retwist Γ F hs hd z hz
  refine ⟨V,hV,hNonempty,fun u => ?_⟩
  let phase : K → ℝ := fun k => if h : ∃ i, label i = k then sign h.choose * u h.choose else 0
  have hPhase (i : J) : phase (label i) = sign i * u i := by
    let h : ∃ j, label j = label i := ⟨i,rfl⟩
    rw [show phase (label i) = sign h.choose * u h.choose by exact dite_eq_left h]
    rw [hInj h.choose_spec]
  obtain ⟨H,hCont,hZero,hFix,hDeck,hNamed⟩ := hFamily phase
  refine ⟨H,hCont,hZero,hFix,hDeck,fun b i t => ?_⟩
  have hβ (s : ℝ) : H b (β i s) = β i (s + b.val * phase (label i)) := by
    obtain ⟨a,ha⟩ := named_pants_axis_eq_deck_canonical Γ F z hz hs hd (ι i)
    let E : C → C := fun y => ⟨(a : SL(2,ℝ)) • y.val,pieceDomain_invariant Γ F z a _ y.property⟩
    let W := retainedPantsPhysicalAxis Γ F z hz hs hd (label i)
    have hE (s : ℝ) : E (W s) = β i s := Subtype.ext (ha s)
    rw [← hE s,← hE (s + b.val * phase (label i))]
    change H b (E (W s)) = E (W (s + b.val * phase (label i)))
    exact (hDeck b a (W s)).trans (congrArg E (hNamed b (label i) s))
  rw [hPar i (H b) _ hβ t,hPhase]
  have he : sign i * (b.val * (sign i * u i)) = b.val * u i := by
    calc
      _ = (sign i * sign i) * (b.val * u i) := by ring
      _ = _ := by rw [hSq,one_mul]
  rw [he]

end WP.V5.Local.MarkedReference
