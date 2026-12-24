import Papers.WP.Proof.Critical.SupercriticalCompetingCuts.Permutation
import Papers.WP.Proof.Geometry.ActualOrderedCoarseGenus
import Papers.WP.Proof.Geometry.OriginalMarkedCut.Complement
import Papers.WP.Proof.Geometry.CoherentSL.Area

/-! The common-boundary condition in (L.1) on the actual open chambers. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical

namespace WP.V5.CompetingCuts
open WP.External
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
open GlobalFactory MarkedCut

variable (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  {r : ℕ} (γ : Fin r → Classes.Primitive Δ) (hi : Function.Injective γ)
  (hs : ∀ i, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (γ i)).axis)
    (Ico 0 (Classes.length Δ (γ i))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (γ i)) (Classes.trace Δ (γ j)))
  (hf : OrbitSurface.area Δ univ ≠ ⊤) {n : ℕ} (β : Fin n ≃ ParabolicCuspClass Δ)

local notation "F" => orderedCut Δ γ
local notation "D" => cutData Δ γ hi hs hd hf β
local notation "α" => componentEquiv Δ γ hi hs hd hf β
local notation "sideAt" i:max b:max => sideVertex Δ γ hi hs hd (i,b)

/-- An actual common boundary has exactly two open chambers and each
entire physical waist lies in the frontier of both. These two topological
conditions are equivalent to the descriptor condition used in (L.1). -/
theorem native_two_side_iff_original_common_frontier :
    TwoSide D ↔ Nat.card (Components Δ F) = 2 ∧
      ∀ i : Fin r, ∀ c : Components Δ F, Classes.trace Δ (γ i) ⊆ frontier (componentImage Δ F c) := by
  have hNum : Nat.card (Components Δ F) = (D).components := by
    simpa only [Nat.card_fin] using Nat.card_congr (α)
  constructor
  · rintro ⟨hTwo,hSides⟩
    refine ⟨hNum.trans hTwo,?_⟩
    intro i c
    have hInj : Function.Injective (fun b : Fin 2 => (D).edgeVertex (i,b)) := by
      intro b b' h
      fin_cases b
      · fin_cases b'
        · rfl
        · exact (hSides i h).elim
      · fin_cases b'
        · exact (hSides i h.symm).elim
        · rfl
    have hCard : Fintype.card (Fin 2) = Fintype.card (Fin (D).components) := by
      simp [hTwo]
    have hSurj : Function.Surjective (fun b : Fin 2 => (D).edgeVertex (i,b)) :=
      ((Fintype.bijective_iff_injective_and_card _).2 ⟨hInj,hCard⟩).2
    obtain ⟨b,hb⟩ := hSurj ((α) c)
    have he : sideAt i b = c := (α).injective hb
    rw [←he]
    exact trace_subset_frontier_side_vertex Δ γ hi hs hd (i,b)
  · rintro ⟨hCard,hFront⟩
    have hTwo : (D).components = 2 := hNum.symm.trans hCard
    refine ⟨hTwo,?_⟩
    intro i hLoop
    have hAll (c : Fin (D).components) : (D).edgeVertex (i,0) = c := by
      let x : OrbitSurface Δ := OrbitSurface.projection Δ ((Classes.representative Δ (γ i)).axis 0)
      have hx : x ∈ Classes.trace Δ (γ i) := mem_image_of_mem _ (mem_range_self 0)
      have hb := hFront i ((α).symm c) hx
      obtain ⟨⟨j,b⟩,hv,hj⟩ :=
        mem_frontier_componentImage_exists_side_vertex Δ γ hi hs hd ((α).symm c) hb
      have hij : i = j := by
        by_contra hne
        exact Set.disjoint_left.mp (hd i j hne) hx hj
      subst j
      have hEdge : (D).edgeVertex (i,b) = c := by
        change (α) (sideAt i b) = c
        rw [hv,Equiv.apply_symm_apply]
      fin_cases b
      · exact hEdge
      · exact hLoop.trans hEdge
    let c₀ : Fin (D).components := ⟨0,by rw [hTwo]; decide⟩
    let c₁ : Fin (D).components := ⟨1,by rw [hTwo]; decide⟩
    have h : c₀ = c₁ := (hAll c₀).symm.trans (hAll c₁)
    have hv := congrArg Fin.val h
    norm_num [c₀,c₁] at hv

section SourceSurface
open WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Stage1.CoherentLift

universe u v
variable (B : BorderedGeometry.{u,v}) (hB : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface))
local instance : DiscreteTopology l.group := source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ := source_lift_free B.surface l
variable {k : ℕ} (κ : Fin k → Classes.Primitive l.group)

local notation "E" => sourceIsometry B.surface hB l
local notation "F₀" => orderedCut l.group κ
local notation "e" => WP.V5.Stage1.OriginalMarkedCut.componentEquiv B hB l κ

/-- The open chamber as a subset of the original surface itself. -/
def originalSourceChamber (c : ConnectedComponents (WP.V5.Stage1.OriginalMarkedCut.sourceComplement B hB l κ)) :
    Set B.surface.Point :=
  {x | ∃ hx : x ∈ WP.V5.Stage1.OriginalMarkedCut.sourceComplement B hB l κ, ConnectedComponents.mk ⟨x,hx⟩ = c}

theorem original_source_chamber_eq_image (c : Components l.group F₀) :
    originalSourceChamber B hB l κ ((e) c) = (E) '' componentImage l.group F₀ c := by
  ext x
  constructor
  · rintro ⟨hx,hClass⟩
    let p : WP.V5.Stage1.OriginalMarkedCut.sourceComplement B hB l κ := ⟨x,hx⟩
    let q := (WP.V5.Stage1.OriginalMarkedCut.complementHomeomorph B hB l κ).symm p
    have hq : WP.V5.Stage1.OriginalMarkedCut.complementHomeomorph B hB l κ q = p := Homeomorph.apply_symm_apply _ _
    refine ⟨q.val,(componentImage_iff l.group F₀ c q).2 ?_,congrArg Subtype.val hq⟩
    apply (e).injective
    rw [WP.V5.Stage1.OriginalMarkedCut.componentEquiv_mk,hq]
    exact hClass
  · rintro ⟨q,hq,rfl⟩
    have hMem : q ∈ complement l.group F₀ := ambient_image_subset l.group F₀ _ hq
    let p : complement l.group F₀ := ⟨q,hMem⟩
    let x := WP.V5.Stage1.OriginalMarkedCut.complementHomeomorph B hB l κ p
    refine ⟨x.property,?_⟩
    change ConnectedComponents.mk x = _
    rw [←WP.V5.Stage1.OriginalMarkedCut.componentEquiv_mk]
    exact congrArg (e) ((componentImage_iff l.group F₀ c p).1 hq)

theorem original_source_chamber_area (c : Components l.group F₀) :
    B.surface.area (originalSourceChamber B hB l κ ((e) c)) =
      OrbitSurface.area l.group (componentImage l.group F₀ c) := by
  rw [original_source_chamber_eq_image]
  have hMeas : MeasurableSet ((E) '' componentImage l.group F₀ c) :=
    ((E).toHomeomorph.isOpenMap _ (componentImage_open l.group F₀ c)).measurableSet
  have h := (sourceIsometry_area B.surface hB l).measure_preimage hMeas.nullMeasurableSet
  rw [preimage_image_eq _ (E).injective] at h
  exact h.symm

variable (hi₀ : Function.Injective κ)
  (hs₀ : ∀ i, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (κ i)).axis)
    (Ico 0 (Classes.length l.group (κ i))))
  (hd₀ : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))
  {m : ℕ} (β₀ : Fin m ≃ ParabolicCuspClass l.group)

local notation "D₀" => MarkedCut.cutData l.group κ hi₀ hs₀ hd₀ (source_lift_finite_area B.surface hB l) β₀

/-- The native descriptor exactly records the common boundaries of the
actual original surface. In particular the open component count and every
point of each full geodesic waist concern the same sampled surface. -/
theorem original_source_two_side_iff_actual_frontier :
    TwoSide D₀ ↔ Nat.card (ConnectedComponents (WP.V5.Stage1.OriginalMarkedCut.sourceComplement B hB l κ)) = 2 ∧
      ∀ i : Fin k, ∀ c : ConnectedComponents (WP.V5.Stage1.OriginalMarkedCut.sourceComplement B hB l κ),
        B.curves.trace (WP.V5.Stage1.OriginalMarkedCut.sourceCurve B hB l κ i) ⊆
          frontier (originalSourceChamber B hB l κ c) := by
  rw [native_two_side_iff_original_common_frontier]
  have hN := Nat.card_congr (e)
  rw [hN]
  apply and_congr_right
  intro _
  have hTransport (i : Fin k) (c : Components l.group F₀) :
      Classes.trace l.group (κ i) ⊆ frontier (componentImage l.group F₀ c) ↔
        B.curves.trace (WP.V5.Stage1.OriginalMarkedCut.sourceCurve B hB l κ i) ⊆
          frontier (originalSourceChamber B hB l κ ((e) c)) := by
    have hFront := (E).toHomeomorph.image_frontier (componentImage l.group F₀ c)
    change (E) '' frontier (componentImage l.group F₀ c) =
      frontier ((E) '' componentImage l.group F₀ c) at hFront
    rw [←WP.V5.Stage1.OriginalMarkedCut.sourceCurve_trace,original_source_chamber_eq_image,←hFront]
    constructor
    · exact image_mono
    · intro h x hx
      obtain ⟨y,hy,heq⟩ := h (mem_image_of_mem (E) hx)
      exact (E).injective heq ▸ hy
  exact ⟨fun h i c => by
    obtain ⟨v,rfl⟩ := (e).surjective c
    exact (hTransport i v).1 (h i v),fun h i c => (hTransport i c).2 (h i ((e) c))⟩

end SourceSurface

end WP.V5.CompetingCuts
