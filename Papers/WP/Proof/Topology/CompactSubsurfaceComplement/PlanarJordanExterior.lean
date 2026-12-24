import Papers.WP.Proof.Topology.CompactSubsurfaceComplement.ConnectedRegionSides
import Papers.WP.Proof.Topology.CompactSubsurfaceComplement.PlanarRadialSides
import Papers.WP.Proof.Topology.CompactSubsurfaceComplement.RelativeExterior
import Papers.WP.Proof.Topology.PlanarJordan

/-! A compact Jordan component isolated in the actual frontier of a
connected noncompact regular planar region cuts off its actual bounded
disk. The entire relative closure and the literal attaching curve are
retained. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric Topology

namespace WP.V5.Stage1.SupportRelativeCandidate

open WP.External.ShortComplementaryRegionGeometry

private theorem mem_homeomorph_image_iff {X : Type} [TopologicalSpace X]
    (e : ℂ ≃ₜ X) (S : Set ℂ) (z : X) :
    z ∈ e '' S ↔ e.symm z ∈ S := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    simpa only [e.symm_apply_apply] using hx
  · intro hz
    exact ⟨e.symm z,hz,e.apply_symm_apply z⟩

/-- Every isolated compact frontier circle in a connected noncompact
regular planar region produces an actual complementary disk component. -/
theorem exists_actual_relative_jordan_disk_with_local_side {X : Type} [TopologicalSpace X] [T2Space X]
    (chart : ℂ ≃ₜ X) {W : Set X} (hReg : closure (interior W) = W) (hConn : IsPreconnected W) (hNon : ¬ IsCompact W)
    (f : C(sphere (0 : ℂ) 1, X)) (hf : Function.Injective f)
    (hFront : range f ⊆ frontier W)
    (hIsol : ∀ p ∈ range f, ∃ U : Set X, IsOpen U ∧ p ∈ U ∧ U ∩ frontier W ⊆ range f) :
    ∃ P : Set X, P.Nonempty ∧ P ⊆ Wᶜ ∧
      (∀ p ∈ P, RelativeDisk (connectedComponentIn Wᶜ p) (range f) ∧
        IsCompact (closure (connectedComponentIn Wᶜ p)) ∧
        frontier (closure (connectedComponentIn Wᶜ p)) = range f) ∧
      (∀ p ∈ P, connectedComponentIn Wᶜ p = P) ∧
      ∀ p ∈ range f, ∃ O : Set X, IsOpen O ∧ p ∈ O ∧ O \ W ⊆ P := by
  let f₀ : C(sphere (0 : ℂ) 1, ℂ) := ⟨chart.symm ∘ f,chart.symm.continuous.comp f.continuous⟩
  obtain ⟨e₀,he₀⟩ := WP.Topology.PlanarJordan.extend_circle f₀ (chart.symm.injective.comp hf)
  let e := e₀.trans chart
  have he (z : sphere (0 : ℂ) 1) : e z.val = f z := by
    change chart (e₀ z.val) = f z
    rw [he₀]
    exact chart.apply_symm_apply (f z)
  let L := range f
  let A := e '' ball (0 : ℂ) 1
  let B := e '' (closedBall (0 : ℂ) 1)ᶜ
  have hSL : e '' sphere (0 : ℂ) 1 = L := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨⟨z,hz⟩,(he ⟨z,hz⟩).symm⟩
    · rintro ⟨z,rfl⟩
      exact ⟨z.val,z.property,he z⟩
  have hA : IsOpen A := e.isOpenMap _ isOpen_ball
  have hB : IsOpen B := e.isOpenMap _ isClosed_closedBall.isOpen_compl
  have hAB : Disjoint A B := by
    apply disjoint_left.mpr
    intro z hzA hzB
    exact (mem_homeomorph_image_iff e _ z).mp hzB
      (ball_subset_closedBall ((mem_homeomorph_image_iff e _ z).mp hzA))
  have hPart : A ∪ B = Lᶜ := by
    change e '' ball (0 : ℂ) 1 ∪ e '' (closedBall (0 : ℂ) 1)ᶜ = Lᶜ
    rw [← image_union, ← hSL, ← e.image_compl]
    congr 1
    ext z
    change dist z 0 < 1 ∨ ¬dist z 0 ≤ 1 ↔ ¬dist z 0 = 1
    exact ⟨fun h => h.elim ne_of_lt (fun hn he => hn he.le),
      fun hn => (lt_or_gt_of_ne hn).imp id not_le_of_gt⟩
  have hCl : closure A = e '' closedBall (0 : ℂ) 1 := by
    rw [←closure_ball (0 : ℂ) (by norm_num),e.image_closure]
  have hAA : closure A = A ∪ L := by
    rw [hCl,←hSL,←image_union]
    congr 1
    ext z
    simp only [mem_closedBall_zero_iff,mem_union,mem_ball_zero_iff,mem_sphere_zero_iff_norm]
    exact le_iff_lt_or_eq
  let : ContractibleSpace unitInterval := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0,by simp⟩
  let : PathConnectedSpace WP.External.ShortLoopStraighteningGeometry.LoopCircle :=
    (show Function.Surjective (Quot.mk WP.External.ShortLoopStraighteningGeometry.loopCircleEndpoint)
      from Quot.exists_rep).pathConnectedSpace continuous_quot_mk
  let : PathConnectedSpace (sphere (0 : ℂ) 1) :=
    WP.Topology.SimpleLoopPrimitive.circleDomain.pathConnectedSpace
  have hLConn : IsConnected L := isConnected_range f.continuous
  have hW : IsClosed W := hReg ▸ isClosed_closure
  have hLW : L ⊆ W := fun _ h => hW.closure_eq ▸ (hFront h).1
  have hCover : W ⊆ (A ∪ L) ∪ B := by
    intro z hz
    by_cases h : z ∈ L
    · exact Or.inl (Or.inr h)
    · have h' : z ∈ A ∪ B := hPart.symm ▸ (show z ∈ Lᶜ from h)
      exact h'.imp Or.inl id
  have hLocal : ∀ p ∈ L, ∃ V : Set X, IsOpen V ∧ p ∈ V ∧
      ((V ∩ A ⊆ W ∧ Disjoint (V ∩ B) W) ∨ (V ∩ B ⊆ W ∧ Disjoint (V ∩ A) W)) := by
    intro p hp
    obtain ⟨U,hU,hpU,hUF⟩ := hIsol p hp
    have hp₀ : e.symm p ∈ sphere (0 : ℂ) 1 :=
      (mem_homeomorph_image_iff e _ p).mp (hSL.symm ▸ hp)
    obtain ⟨V,hV,hpV,hVU,hV₁,hV₂⟩ := exists_open_connected_radial_sides (e.symm p) hp₀
      (e ⁻¹' U) (hU.preimage e.continuous) (by simpa only [mem_preimage,e.apply_symm_apply] using hpU)
    let O := e '' V
    have hO : IsOpen O := e.isOpenMap _ hV
    have hpO : p ∈ O := ⟨e.symm p,hpV,e.apply_symm_apply p⟩
    have hOF : O ∩ frontier W ⊆ L := inter_subset_inter_left _ (image_subset_iff.mpr hVU)
      |>.trans hUF
    have h₁ : IsPreconnected (O ∩ A) := by
      change IsPreconnected (e '' V ∩ e '' ball (0 : ℂ) 1)
      rw [←image_inter e.injective]
      exact hV₁.image e e.continuous.continuousOn
    have h₂ : IsPreconnected (O ∩ B) := by
      change IsPreconnected (e '' V ∩ e '' (closedBall (0 : ℂ) 1)ᶜ)
      rw [←image_inter e.injective]
      exact hV₂.image e e.continuous.continuousOn
    exact ⟨O,hO,hpO,regular_region_local_one_side hReg hFront hPart hO hpO hp hOF h₁ h₂⟩
  have hD := connected_region_occupies_one_side hConn hLConn hLW hA hB hAB
    (by rw [hAA]; exact subset_union_right) hCover hLocal
  have hFree : Disjoint A W := hD.resolve_right fun hBW => by
    have hSub : W ⊆ e '' closedBall (0 : ℂ) 1 := by
      intro p hp
      apply (mem_homeomorph_image_iff e _ p).mpr
      by_contra hn
      exact disjoint_left.mp hBW ((mem_homeomorph_image_iff e _ p).mpr hn) hp
    exact hNon ((isCompact_closedBall _ _).image e.continuous |>.of_isClosed_subset hW hSub)
  have hAConn : IsPreconnected A := (convex_ball _ _).isPreconnected.image e e.continuous.continuousOn
  refine ⟨A,⟨e 0,mem_image_of_mem _ (mem_ball_self (by norm_num))⟩,
    (fun _ hpA => disjoint_left.mp hFree hpA),?_,?_,?_⟩
  · intro p hp
    have hPart' : B ∪ A = Lᶜ := (union_comm _ _).trans hPart
    have hAComp := connectedComponentIn_compl_eq_unoccupied_side hLW hB hA hAB.symm
      hPart' hAConn hp hFree hAA
    rw [hAComp.1]
    let E : ClosedDisk ≃ₜ closure A := (e.image (closedBall (0 : ℂ) 1)).trans
      (Homeomorph.setCongr hCl.symm)
    have hE (q : ClosedDisk) : (E q).val = e q.val := rfl
    have hCompact : IsCompact (closure A) := hCl.symm ▸ (isCompact_closedBall _ _).image e.continuous
    have hActualFrontier : frontier (closure A) = L := by
      rw [hCl,←e.image_frontier,frontier_closedBall _ one_ne_zero,hSL]
    refine ⟨⟨E,?_,?_⟩,hCompact,hActualFrontier⟩
    · ext z
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact ⟨x.val,hx,(hE x).symm⟩
      · rintro ⟨x,hx,rfl⟩
        let q : ClosedDisk := ⟨x,ball_subset_closedBall hx⟩
        exact ⟨q,hx,hE q⟩
    · change (fun x : ClosedDisk => (E x).val) '' {x | dist x.val 0 = 1} = L
      rw [←hSL]
      ext z
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact ⟨x.val,hx,(hE x).symm⟩
      · rintro ⟨x,hx,rfl⟩
        let q : ClosedDisk := ⟨x,sphere_subset_closedBall hx⟩
        exact ⟨q,hx,hE q⟩
  · intro p hp
    exact (connectedComponentIn_compl_eq_unoccupied_side hLW hB hA hAB.symm
      ((union_comm _ _).trans hPart) hAConn hp hFree hAA).1
  · intro p hp
    obtain ⟨O,hO,hpO,hLoc⟩ := hLocal p hp
    have hpCl : p ∈ closure A := hAA.symm ▸ (Or.inr hp : p ∈ A ∪ L)
    have hOcc : O ∩ B ⊆ W := (hLoc.resolve_left fun h => by
      obtain ⟨q,hqO,hqA⟩ := mem_closure_iff.mp hpCl O hO hpO
      exact disjoint_left.mp hFree hqA (h.1 ⟨hqO,hqA⟩)).1
    refine ⟨O,hO,hpO,?_⟩
    intro q hq
    have hqL : q ∈ Lᶜ := fun h => hq.2 (hLW h)
    have hqAB : q ∈ A ∪ B := hPart.symm ▸ hqL
    exact hqAB.resolve_right fun h => hq.2 (hOcc ⟨hq.1,h⟩)

/-- The original compact exterior model follows from the same compact
Jordan component and its local outside side. -/
theorem exists_actual_relative_jordan_disk {X : Type} [TopologicalSpace X] [T2Space X]
    (chart : ℂ ≃ₜ X) {W : Set X} (hReg : closure (interior W) = W) (hConn : IsPreconnected W) (hNon : ¬ IsCompact W)
    (f : C(sphere (0 : ℂ) 1, X)) (hf : Function.Injective f)
    (hFront : range f ⊆ frontier W)
    (hIsol : ∀ p ∈ range f, ∃ U : Set X, IsOpen U ∧ p ∈ U ∧ U ∩ frontier W ⊆ range f) :
    ∃ P : Set X, P.Nonempty ∧ P ⊆ Wᶜ ∧
      ∀ p ∈ P, RelativeDisk (connectedComponentIn Wᶜ p) (range f) ∧
        IsCompact (closure (connectedComponentIn Wᶜ p)) ∧
        frontier (closure (connectedComponentIn Wᶜ p)) = range f := by
  obtain ⟨P,hP,hPW,hDisk,_,_⟩ := exists_actual_relative_jordan_disk_with_local_side
    chart hReg hConn hNon f hf hFront hIsol
  exact ⟨P,hP,hPW,hDisk⟩

end WP.V5.Stage1.SupportRelativeCandidate
