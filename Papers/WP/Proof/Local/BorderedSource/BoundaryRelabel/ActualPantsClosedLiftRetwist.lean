import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualPantsCollarRetwist
import Papers.WP.Proof.Geometry.ActualCorePI1.Topology
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-! The original closed core covers the actual retained pants, and the
whole physical retwist lifts with its prescribed real boundary phases. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace WP.V5.BoundaryRelabelProposal

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet
open PrimitiveAxisBridge FiniteCut ConvexDomain FiniteCut.OriginalBD FiniteCut.PhysicalCuspLabels
open WP.V5.Stage1.CorePI1

theorem lift_fixed_cover_isotopy {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    [ContractibleSpace Y] [LocallyPathConnectedSpace Y]
    (p : Y → X) (hP : IsCoveringMap p)
    (H : unitInterval → X ≃ₜ X)
    (hCont : Continuous fun b : unitInterval × X => H b.1 b.2)
    (hZero : ∀ x, H 0 x = x) (y : Y) (hFix : ∀ b, H b (p y) = p y) :
    ∃ F : unitInterval → Y ≃ₜ Y,
      Continuous (fun b : unitInterval × Y => F b.1 b.2) ∧
      (∀ z, F 0 z = z) ∧ (∀ b z, p (F b z) = H b (p z)) ∧
      ∀ (d : C(Y,Y)), p ∘ d = p → ∀ b z, F b (d z) = d (F b z) := by
  let _ : ContractibleSpace unitInterval := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0,by simp⟩
  let _ : LocallyPathConnectedSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  let A : C(unitInterval × Y,X) :=
    ⟨fun b => H b.1 (p b.2),hCont.comp (continuous_fst.prodMk (hP.continuous.comp continuous_snd))⟩
  obtain ⟨U,⟨hU₀,hComp⟩,_⟩ := hP.existsUnique_continuousMap_lifts A
    (0,y) y (hZero (p y)).symm
  have hπ (b : unitInterval) (z : Y) : p (U (b,z)) = H b (p z) :=
    congrFun hComp (b,z)
  have hB : (fun z : Y => U (0,z)) = id := by
    have hC : p ∘ (fun z : Y => U (0,z)) = p ∘ id :=
      funext fun z => (hπ 0 z).trans (hZero (p z))
    exact hP.eq_of_comp_eq (U.continuous.comp (continuous_const.prodMk continuous_id))
      continuous_id hC y hU₀
  have hY : (fun b : unitInterval => U (b,y)) = fun _ => y := by
    have hC : p ∘ (fun b : unitInterval => U (b,y)) = p ∘ (fun _ => y) :=
      funext fun b => (hπ b y).trans (hFix b)
    exact hP.eq_of_comp_eq (U.continuous.comp (continuous_id.prodMk continuous_const))
      continuous_const hC 0 hU₀
  have hDeck (d : C(Y,Y)) (hd : p ∘ d = p) :
      (fun w : unitInterval × Y => U (w.1,d w.2)) = fun w => d (U w) := by
    have hC : p ∘ (fun w : unitInterval × Y => U (w.1,d w.2)) =
        p ∘ (fun w : unitInterval × Y => d (U w)) := by
      funext w
      change p (U (w.1,d w.2)) = p (d (U w))
      have hD (z : Y) : p (d z) = p z := congrFun hd z
      rw [hπ,hD,hD,hπ]
    have hAt : U (0,d y) = d (U (0,y)) := by
      rw [congrFun hB (d y),hU₀]
      rfl
    exact hP.eq_of_comp_eq
      (U.continuous.comp (continuous_fst.prodMk (d.continuous.comp continuous_snd)))
      (d.continuous.comp U.continuous) hC (0,y) hAt
  have hL (b : unitInterval) : ∃ f : Y ≃ₜ Y, ∀ z, f z = U (b,z) := by
    let V : C(Y,X) := ⟨fun z => (H b).symm (p z),(H b).symm.continuous.comp hP.continuous⟩
    have hAt : p y = V y := by
      change p y = (H b).symm (p y)
      exact ((H b).symm_apply_apply (p y)).symm.trans (congrArg (H b).symm (hFix b))
    obtain ⟨G,⟨hG₀,hG⟩,_⟩ := hP.existsUnique_continuousMap_lifts V y y hAt
    have hGπ (z : Y) : p (G z) = (H b).symm (p z) := congrFun hG z
    let F (z : Y) := U (b,z)
    have hF : Continuous F := U.continuous.comp (continuous_const.prodMk continuous_id)
    have hFG : F ∘ G = id := by
      have hC : p ∘ (F ∘ G) = p ∘ id := by
        funext z
        change p (U (b,G z)) = p z
        rw [hπ,hGπ]
        exact (H b).apply_symm_apply (p z)
      exact hP.eq_of_comp_eq (hF.comp G.continuous) continuous_id hC y
        ((congrArg F hG₀).trans (congrFun hY b))
    have hGF : G ∘ F = id := by
      have hC : p ∘ (G ∘ F) = p ∘ id := by
        funext z
        change p (G (U (b,z))) = p z
        rw [hGπ]
        rw [hπ,(H b).symm_apply_apply]
      exact hP.eq_of_comp_eq (G.continuous.comp hF) continuous_id hC y
        ((congrArg G (congrFun hY b)).trans hG₀)
    exact ⟨⟨⟨F,G,congrFun hGF,congrFun hFG⟩,hF,G.continuous⟩,fun _ => rfl⟩
  choose F hF using hL
  refine ⟨F,?_,fun z => (hF 0 z).trans (congrFun hB z),fun b z => ?_,fun d hd b z => ?_⟩
  · have he : (fun b : unitInterval × Y => F b.1 b.2) = U := funext fun b => hF b.1 b.2
    exact he.symm ▸ U.continuous
  · rw [hF,hπ]
  · rw [hF,hF]
    exact congrFun (hDeck d hd) (b,z)

variable (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)
  (hf : OrbitSurface.area Δ univ ≠ ⊤)
  (hs : ∀ i ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ i).axis)
    (Ico 0 (Classes.length Δ i)))
  (hd : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint (Classes.trace Δ i) (Classes.trace Δ j))

local notation "D" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "B" => borderedGeometry Δ F z hz hf hs hd
local notation "K" => ConnectedComponents (ConvexDomain.boundary D C)
local notation "p" => restrictedProjection D C
local notation "cutLiftAt" i:max => boundaryComponentLift Δ F hs hd z hz i

/-- The normalized original primitive physical boundary lift in the
literal closed core. -/
def retainedPantsPhysicalAxis (i : K) (t : ℝ) : C :=
  ⟨cutLiftAxis Δ (cutLiftAt i).val.1.val (cutLiftAt i).val.2 t,
    (pieceDomain_closed Δ F z).frontier_subset
      ((cutLiftAt i).property ((mem_axisLift Δ _ _ _).mpr ⟨t,rfl⟩))⟩

theorem retainedPantsPhysicalAxis_project (i : K) (t : ℝ) :
    p (retainedPantsPhysicalAxis Δ F z hz hs hd i t) =
      (physicalCircle Δ F hs hd z hz i (t : AddCircle (physicalPeriod Δ F hs hd z hz i))).val.val := by
  apply Subtype.ext
  exact (physicalCircle_parameter Δ F hs hd z hz i t).symm

/-- A closed native pants lift admits the whole real collar isotopy,
commuting with its actual deck action and with exactly the assigned real
phase on every chosen primitive cuff axis. -/
theorem exists_actual_pants_closed_lift_retwist
    (hG : (B).genus = 0) (hB : (B).cusps + (B).boundaries = 3) :
    ∃ V : Set C, IsOpen V ∧ V.Nonempty ∧
      ∀ u : K → ℝ, ∃ H : unitInterval → C ≃ₜ C,
        Continuous (fun b : unitInterval × C => H b.1 b.2) ∧
        (∀ x, H 0 x = x) ∧ (∀ b x, x ∈ V → H b x = x) ∧
        (∀ (b : unitInterval) (a : D) (x : C),
          H b ⟨(a : SL(2,ℝ)) • x.val,pieceDomain_invariant Δ F z a _ x.property⟩ =
            ⟨(a : SL(2,ℝ)) • (H b x).val,pieceDomain_invariant Δ F z a _ (H b x).property⟩) ∧
        ∀ (b : unitInterval) (i : K) (t : ℝ), H b (retainedPantsPhysicalAxis Δ F z hz hs hd i t) =
          retainedPantsPhysicalAxis Δ F z hz hs hd i (t + b.val * u i) := by
  let hI := pieceDomain_invariant Δ F z
  have hNonempty : (C).Nonempty := ⟨z,subset_closure (mem_cutComponent Δ F z hz)⟩
  let _ := domain_contractible C (pieceDomain_geodesicallyConvex Δ F z) hNonempty
  let _ : LocallyPathConnectedSpace (klein '' C) :=
    (convex_klein_image C (pieceDomain_geodesicallyConvex Δ F z)).locallyPathConnectedSpace
  let _ : LocallyPathConnectedSpace C :=
    (klein_chart_openEmbedding.isEmbedding.homeomorphImage C).symm.locallyPathConnectedSpace
  have hCov : IsCoveringMap p := restrictedProjection_covering D C hI
  obtain ⟨W,hO,hW,hFamily⟩ := exists_actual_pants_collar_retwist_isotopy Δ F z hz hf hs hd hG hB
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
    have he := hCov.eq_of_comp_eq (hH.comp (continuous_id.prodMk continuous_const))
      continuous_const hEq 0 (hH₀ y)
    exact congrFun he b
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
    let a (s : ℝ) := retainedPantsPhysicalAxis Δ F z hz hs hd i s
    have ha : Continuous a := ((cutLiftAxis_isometry Δ (cutLiftAt i).val.1.val
      (cutLiftAt i).val.2).continuous).subtype_mk _
    have hEq : p ∘ (fun v : unitInterval => H v (a t)) =
        p ∘ (fun v : unitInterval => a (t+v.val*u i)) := by
      funext v
      change p (H v (a t)) = p (a (t+v.val*u i))
      rw [hP,retainedPantsPhysicalAxis_project,retainedPantsPhysicalAxis_project,hPhase]
      rw [AddCircle.coe_add]
    have he := hCov.eq_of_comp_eq (hH.comp (continuous_id.prodMk continuous_const))
      (ha.comp (continuous_const.add (continuous_subtype_val.mul continuous_const)))
      hEq 0 (by simp [hH₀]; rfl)
    exact congrFun he b

#print axioms retainedPantsPhysicalAxis_project
#print axioms exists_actual_pants_closed_lift_retwist

end WP.V5.BoundaryRelabelProposal
