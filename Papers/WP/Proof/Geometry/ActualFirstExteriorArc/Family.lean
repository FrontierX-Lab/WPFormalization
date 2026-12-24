import Papers.WP.Proof.Geometry.ActualCutNeighborhood.Components
import Papers.WP.Proof.Geometry.ActualFiniteCutLocalChambers

/-! The selected lift family consists of actual components of the SAME cut.
Deck labels that give the same component are identified by their actual set.
No component, support, or collision property is an interface field. -/
noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.FirstExteriorArc
open Set Metric WP.Geometry.HyperbolicModel PrimitiveAxisBridge
open FiniteCut
variable (Δ : Subgroup SL(2,ℝ)) (F : Finset (Classes.Primitive Δ))

/-- Actual chamber closure, with no replacement model or chosen completion. -/
def componentClosure (D : ActualCutComponent Δ F) : Set ℍ := closure D.val

/-- All ambient translates of the selected original actual chambers. -/
def selectedComponents {k : ℕ} (z : Fin k → ℍ) : Set (ActualCutComponent Δ F) :=
  {D | ∃ i : Fin k, ∃ δ : Δ,
    D.val=(fun x : ℍ => δ • x) '' cutComponent Δ F (z i)}

/-- Transport the literal chamber by the actual ambient deck action. -/
def translateComponent (δ : Δ) (D : ActualCutComponent Δ F) : ActualCutComponent Δ F :=
  ⟨(fun x : ℍ => δ • x) '' D.val,by
    obtain ⟨w,hw,he⟩ := D.property
    exact ⟨δ • w,(cutOpen_invariant Δ F δ w).mpr hw,
      by rw [he]; exact image_cutComponent Δ F δ w hw⟩⟩

lemma translateComponent_val (δ : Δ) (D : ActualCutComponent Δ F) :
    (translateComponent Δ F δ D).val=(fun x : ℍ => δ • x) '' D.val := rfl

lemma componentClosure_translate (δ : Δ) (D : ActualCutComponent Δ F) :
    componentClosure Δ F (translateComponent Δ F δ D)=
      (fun x : ℍ => δ • x) '' componentClosure Δ F D := by
  exact ((Homeomorph.smul (δ:SL(2,ℝ))).image_closure D.val).symm

lemma translateComponent_injective (δ : Δ) :
    Function.Injective (translateComponent Δ F δ) := by
  intro C D he
  apply Subtype.ext
  exact (Set.image_injective.mpr (isometry_smul ℍ (δ:SL(2,ℝ))).injective)
    (congrArg Subtype.val he)

lemma selectedComponents_translate {k : ℕ} (z : Fin k → ℍ)
    (D : ActualCutComponent Δ F) (hD : D∈selectedComponents Δ F z) (δ : Δ) :
    translateComponent Δ F δ D∈selectedComponents Δ F z := by
  obtain ⟨i,γ,he⟩ := hD
  refine ⟨i,δ*γ,?_⟩
  rw [translateComponent_val,he,Set.image_image]
  congr 1
  funext x
  exact (mul_smul δ γ x).symm

lemma componentClosure_closed (D : ActualCutComponent Δ F) :
    IsClosed (componentClosure Δ F D) := isClosed_closure

lemma componentClosure_nonempty (D : ActualCutComponent Δ F) :
    (componentClosure Δ F D).Nonempty := by
  obtain ⟨w,hw,he⟩ := D.property
  refine ⟨w,subset_closure ?_⟩
  rw [he]
  exact mem_cutComponent Δ F w hw

variable [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

lemma componentClosure_interior (D : ActualCutComponent Δ F) :
    interior (componentClosure Δ F D)=D.val := by
  obtain ⟨w,hw,he⟩ := D.property
  rw [componentClosure,he]
  exact pieceDomain_interior_eq_component Δ F w hw

lemma componentClosure_injective : Function.Injective (componentClosure Δ F) := by
  intro C D he
  apply Subtype.ext
  have hi := congrArg interior he
  rwa [componentClosure_interior,componentClosure_interior] at hi

lemma componentClosure_frontier_projects_to_cut (D : ActualCutComponent Δ F)
    (x : ℍ) (hx : x∈frontier (componentClosure Δ F D)) :
    OrbitSurface.projection Δ x∈cutTrace Δ F := by
  obtain ⟨w,hw,he⟩ := D.property
  change x∈frontier (closure D.val) at hx
  rw [he] at hx
  exact pieceDomain_frontier_subset_cut Δ F w hw hx

lemma selected_component_closures_locallyFinite {k : ℕ} (z : Fin k → ℍ)
    (hs : ∀ c∈F,InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hd : ∀ c∈F,∀ d∈F,c≠d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d)) :
    LocallyFinite (fun D : selectedComponents Δ F z => componentClosure Δ F D.val) :=
  (closedCutComponents_locallyFinite Δ F hs hd).comp_injective Subtype.val_injective

lemma finite_selected_closures_meeting_compact {k : ℕ} (z : Fin k → ℍ)
    (hs : ∀ c∈F,InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hd : ∀ c∈F,∀ d∈F,c≠d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    (K : Set ℍ) (hK : IsCompact K) :
    {D : selectedComponents Δ F z | (componentClosure Δ F D.val ∩ K).Nonempty}.Finite :=
  (selected_component_closures_locallyFinite Δ F z hs hd).finite_nonempty_inter_compact hK

end WP.V5.Stage1.FirstExteriorArc
