import Papers.WP.Proof.Geometry.ActualCutCoarsenedSides
import Papers.WP.Proof.Geometry.ActualOrderedCoarseGenus
import Papers.WP.Proof.Geometry.ActualFiniteCutInteriorSimpleCatalogue
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.OrderedNativeMixedBoundary
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalNativeReferenceAxes

/-! The inherited fine geodesics of a coarse child lift to a simultaneous
simple disjoint cut on that very original chamber. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut

open WP.Geometry.HyperbolicCusps PrimitiveAxisBridge GlobalFactory ConvexDomain
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutTree WP.V5.BoundaryRelabelProposal WP.V5.ActualCutFibre
open WP.V5.Task2.CriticalMoving.Joint (liftHomeomorph)

variable (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  {r : ℕ} (κ : Fin r → Classes.Primitive Δ) (hi : Injective κ)
  (hs : ∀ e, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ e)).axis)
    (Ico 0 (Classes.length Δ (κ e))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)))

local notation "F" => orderedCut Δ κ

/-- Every point of the entire removed physical cuff lies in its exact
coarse chamber determined by either original incident half-side. -/
theorem original_removed_fine_trace_subset_coarse_chamber (E : Finset (Classes.Primitive Δ))
    (hE : E ⊆ F) (i : Fin r) (hiE : κ i ∉ E) (b : Fin 2) :
    Classes.trace Δ (κ i) ⊆
      componentImage Δ E (nativeCoarsenVertex Δ F E hE (sideVertex Δ κ hi hs hd (i,b))) := by
  classical
  intro x hx
  have hxE : x ∈ complement Δ E := by
    rintro ⟨c,hc,hxC⟩
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (hE hc)
    have hne : i ≠ j := fun he => hiE (he ▸ hc)
    exact Set.disjoint_left.mp (hd i j hne) hx hxC
  exact mem_coarse_chamber_of_closure Δ F E hE _ (frontier_subset_closure
    (trace_subset_frontier_side_vertex Δ κ hi hs hd (i,b) hx)) hxE

/-- The original deck lift selected by the coarse gluing label contains
the whole physical trace of each removed fine cuff. -/
theorem original_removed_fine_trace_subset_labelled_coarse_chamber {n k : ℕ}
    (hf : OrbitSurface.area Δ univ ≠ ⊤) (β : Fin n ≃ ParabolicCuspClass Δ)
    (j : Fin k ↪ Fin r) (i : Fin r) (hiJ : i ∉ range j) (b : Fin 2) :
    let E := orderedCut Δ (κ ∘ j)
    let η := componentEquiv Δ (κ ∘ j) (hi.comp j.injective) (fun d => hs (j d))
      (fun d e h => hd (j d) (j e) (j.injective.ne h)) hf β
    let G := nativeOrderedCutGluing Δ κ hi hs hd hf β j
    let C := cutData Δ κ hi hs hd hf β
    let v := η.symm (G.vertexMap (C.edgeVertex (i,b)))
    Classes.trace Δ (κ i) ⊆ ambientComponentImage Δ E (GlobalFactory.lift Δ E v) := by
  classical
  intro E η G C v
  have hE : E ⊆ F := by
    intro α hα
    obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hα
    exact Finset.mem_image.mpr ⟨j d,Finset.mem_univ _,rfl⟩
  have hNot : κ i ∉ E := by
    intro h
    obtain ⟨d,_,hd⟩ := Finset.mem_image.mp h
    exact hiJ ⟨d,hi hd⟩
  have hParent : v = nativeCoarsenVertex Δ F E hE (sideVertex Δ κ hi hs hd (i,b)) := by
    change (η).symm ((η) (nativeCoarsenVertex Δ F E hE
      ((componentEquiv Δ κ hi hs hd hf β).symm ((componentEquiv Δ κ hi hs hd hf β)
        (sideVertex Δ κ hi hs hd (i,b)))))) = _
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  let z := GlobalFactory.lift Δ E v
  let hz := GlobalFactory.lift_mem Δ E v
  have hFactory : factoryVertex Δ E z hz = v := by
    unfold factoryVertex
    have hPoint : (⟨OrbitSurface.projection Δ z,hz⟩ : complement Δ E) =
        GlobalFactory.representative Δ E v := Subtype.ext (GlobalFactory.lift_project Δ E v)
    rw [hPoint,GlobalFactory.representative_spec]
  rw [factory_image_eq Δ E z hz,hFactory,hParent]
  exact original_removed_fine_trace_subset_coarse_chamber Δ κ hi hs hd E hE i hNot b

end WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut

namespace WP.V5.GenuineChildCut

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut MarkedCut GlobalFactory
open WP.Geometry.HyperbolicCusps
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutTree WP.V5.BoundaryRelabelProposal WP.V5.ActualCutFibre
open WP.V5.Task2.CriticalMoving.Joint (liftHomeomorph)

variable (R : CofiniteSurfaceGroup) (l : SL2Lift (Deck R.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  {n k r s : ℕ} (κ : Fin r → Classes.Primitive l.group)
  (hs : ∀ i, InjOn (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group ∘
    (Classes.representative l.group (κ i)).axis) (Ico 0 (Classes.length l.group (κ i))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))
  (η : Fin k → Classes.Primitive l.group) (hi : Injective η)
  (hηS : ∀ i, InjOn (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group ∘
    (Classes.representative l.group (η i)).axis) (Ico 0 (Classes.length l.group (η i))))
  (hηD : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (η i)) (Classes.trace l.group (η j)))
  (hf : WP.Geometry.HyperbolicModel.OrbitSurface.area l.group univ ≠ ⊤)
  (β : Fin n ≃ ParabolicCuspClass l.group)

local notation "Δ" => l.group
local notation "E" => orderedCut Δ η
local notation "D" => cutData Δ η hi hηS hηD hf β
local notation "z" c:max => GlobalFactory.lift Δ E ((componentEquiv Δ η hi hηS hηD hf β).symm c)
local notation "hz" c:max => lift_mem Δ E ((componentEquiv Δ η hi hηS hηD hf β).symm c)
local notation "Γ" c:max => cutSurface R.val l E (z c)
local notation "Ω" c:max => pieceGroup Δ E (z c)
local notation "m" c:max => orderedNativeMixedLift R l η hi hηS hηD hf β c
local notation "π" => WP.Geometry.HyperbolicModel.OrbitSurface.projection Δ

include hs hd in
/-- The exact inherited marked geodesics in an original coarse chamber
are a simultaneous simple cut of its literal complete child group. -/
theorem exists_original_inherited_fine_chamber_cut
    (c : Fin (D).components) (slot : Fin s ↪ Fin r)
    (hTrace : ∀ i, Classes.trace Δ (κ (slot i)) ⊆ ambientComponentImage Δ E (z c)) :
    ∃ (b : Fin s → PSLAxis (Γ c)) (d : Fin s → Δ), IsSimpleCut (Γ c) b ∧
      (∀ i, range (b i).axis ⊆ cutComponent Δ E (z c)) ∧
      (∀ i t, (b i).axis t = d i • (Classes.representative Δ (κ (slot i))).axis t) ∧
      (∀ i, (b i).period = Classes.length Δ (κ (slot i))) ∧
      ∀ i, ((b i).deck : PSL2) = (l.equivalence
        (d i * (deckEquiv Δ).symm (Classes.representative Δ (κ (slot i))).deck * (d i)⁻¹) : PSL2) := by
  classical
  choose d v hv hLen hInside hWord using fun i =>
    exists_interior_cut_axis_of_ambient_trace Δ E (z c) (κ (slot i)) (hTrace i)
  let : IsCancelSMul (m c).group ℍ := pieceGroup_free Δ E (z c)
  let b : Fin s → PSLAxis (Γ c) := fun i => WP.V5.Local.CoreSL.axisToPSL (Γ c) (m c) (v i)
  have hProj (x : ℍ) :
      liftHomeomorph (Γ c) (m c) (WP.Geometry.HyperbolicModel.OrbitSurface.projection (Ω c) x) =
        projection (Γ c) x := rfl
  have hProjectEq (x y : ℍ) (he : projection (Γ c) x = projection (Γ c) y) : π x = π y := by
    have hEq : WP.Geometry.HyperbolicModel.OrbitSurface.projection (Ω c) x =
        WP.Geometry.HyperbolicModel.OrbitSurface.projection (Ω c) y := by
      apply (liftHomeomorph (Γ c) (m c)).injective
      simpa only [hProj] using he
    simpa only [ambientMap_project] using congrArg (ambientMap Δ E (z c)) hEq
  refine ⟨b,d,⟨?_,?_⟩,hInside,hv,hLen,?_⟩
  · intro i t ht u hu he
    change t ∈ Ico 0 (v i).period at ht
    change u ∈ Ico 0 (v i).period at hu
    rw [hLen i] at ht hu
    have he' := hProjectEq ((v i).axis t) ((v i).axis u) he
    simp only [hv,OrbitSurface.projection_smul] at he'
    exact hs (slot i) ht hu he'
  · intro i j hij
    apply Set.disjoint_left.mpr
    rintro _ ⟨_,⟨t,rfl⟩,rfl⟩ ⟨_,⟨u,rfl⟩,he⟩
    have hEq := hProjectEq ((v j).axis u) ((v i).axis t) he
    simp only [hv,OrbitSurface.projection_smul] at hEq
    have hMem (k : Fin s) (t : ℝ) :
        π ((Classes.representative Δ (κ (slot k))).axis t) ∈ Classes.trace Δ (κ (slot k)) :=
      mem_image_of_mem _ (mem_range_self t)
    exact Set.disjoint_left.mp (hd (slot i) (slot j) (slot.injective.ne hij))
      (hMem i t) (hEq ▸ hMem j u)
  · intro i
    change ((m c).equivalence ((deckEquiv (Ω c)).symm (v i).deck) : PSL2) =
      (l.equivalence (d i * (deckEquiv Δ).symm (Classes.representative Δ (κ (slot i))).deck * (d i)⁻¹) : PSL2)
    rw [←(m c).projects,←l.projects,hWord i]

end WP.V5.GenuineChildCut
