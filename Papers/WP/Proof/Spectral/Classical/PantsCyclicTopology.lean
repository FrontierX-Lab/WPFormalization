import Papers.WP.Proof.Spectral.Classical.PantsCompactCyclicRegions
import Papers.WP.Proof.Spectral.Classical.PantsSmallSpectrumCyclicReduction
import Papers.WP.Proof.Spectral.Classical.ActualCyclicDeckWitness
import Papers.WP.Proof.Spectral.Classical.ConnectedComplementSeparation

/-! Disjoint actual regions in pants cannot both have noncyclic ambient deck image. -/

noncomputable section

open Function Metric Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.Classical

open WP.Geometry.HyperbolicModel WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Stage1.CyclicFaces WP.V5.Stage1.CyclicMetric

private theorem same_component_symm {X : Type*} [TopologicalSpace X] {U : Set X} {x y : X}
    (h : y ∈ connectedComponentIn U x) : x ∈ connectedComponentIn U y := by
  rw [← connectedComponentIn_eq h]
  exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨y,h⟩)

/-- A disjoint pair of compact connected regions in the punctured plane has
at least one cyclic ambient fundamental-group image. -/
theorem pants_compact_regions_cyclic_image_or
    (S T : Set PantsInterior) (hS : IsCompact S) (hT : IsCompact T)
    (hSC : IsConnected S) (hTC : IsConnected T) (hDisj : Disjoint S T) (x : S) (y : T) :
    IsCyclic (ambientFundamentalGroupImage S x) ∨ IsCyclic (ambientFundamentalGroupImage T y) := by
  let K : Set ℂ := Subtype.val '' S
  let L : Set ℂ := Subtype.val '' T
  have hK : IsCompact K := hS.image continuous_subtype_val
  have hL : IsCompact L := hT.image continuous_subtype_val
  have hKC : IsConnected K := hSC.image Subtype.val continuous_subtype_val.continuousOn
  have hLC : IsConnected L := hTC.image Subtype.val continuous_subtype_val.continuousOn
  have hD : Disjoint K L := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨a,ha,rfl⟩ ⟨b,hb,he⟩
    exact Set.disjoint_left.mp hDisj ha ((Subtype.ext he) ▸ hb)
  obtain ⟨B,hB⟩ := (hK.union hL).exists_bound_of_continuousOn
    (f := fun z => z) continuous_id.continuousOn
  let R : ℝ := max B 0 + 2
  have hR : 0 < R := by dsimp [R]; positivity
  let far : ℂ := ((R + 2 : ℝ) : ℂ)
  have hFar₀ : R < dist far 0 := by
    change R < dist (((R + 2 : ℝ) : ℂ)) 0
    rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    linarith
  have hFar₁ : R < dist far 1 := by
    change R < dist (((R + 2 : ℝ) : ℂ)) 1
    rw [dist_eq_norm, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith
  have hFar (b : ℂ) (hb : b = 0 ∨ b = 1) : R < dist far b := by
    rcases hb with rfl | rfl
    · exact hFar₀
    · exact hFar₁
  have hIn (z : ℂ) (hz : z ∈ K ∪ L) {b : ℂ} (hb : b = 0 ∨ b = 1) : dist z b < R := by
    have hNorm : ‖b‖ ≤ 1 := by rcases hb with rfl | rfl <;> simp
    have hzNorm : ‖z‖ ≤ B := hB z hz
    have hTri : dist z b ≤ ‖z‖ + ‖b‖ := by rw [dist_eq_norm]; exact norm_sub_le _ _
    dsimp [R]
    linarith only [hNorm,hzNorm,hTri,le_max_left B 0]
  let p : Fin 3 → ℂ := ![0,1,far]
  have hCyclic (Q : Set PantsInterior) (q : Q) (hQ : IsCompact (Subtype.val '' Q : Set ℂ))
      (hSub : Subtype.val '' Q ⊆ K ∪ L) (i j : Fin 3) (hij : i ≠ j)
      (hPair : p j ∈ connectedComponentIn ((Subtype.val '' Q : Set ℂ)ᶜ) (p i)) :
      IsCyclic (ambientFundamentalGroupImage Q q) := by
    have hInterior (b : ℂ) (hb : b = 0 ∨ b = 1) (z : PantsInterior) (hz : z ∈ Q) :
        dist z.val b < R := hIn z.val (hSub (mem_image_of_mem Subtype.val hz)) hb
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact pants_ambientImage_isCyclic_of_shared_finite_puncture_component Q q hQ
        (same_component_symm hPair)
    · exact pants_ambientImage_isCyclic_of_shared_exterior_component Q q hQ 0 1 far
        (Or.inl ⟨rfl,rfl⟩) R hR (hInterior 1 (Or.inr rfl)) (hFar 1 (Or.inr rfl))
        (same_component_symm hPair)
    · exact pants_ambientImage_isCyclic_of_shared_finite_puncture_component Q q hQ hPair
    · exact (hij rfl).elim
    · exact pants_ambientImage_isCyclic_of_shared_exterior_component Q q hQ 1 0 far
        (Or.inr ⟨rfl,rfl⟩) R hR (hInterior 0 (Or.inl rfl)) (hFar 0 (Or.inl rfl))
        (same_component_symm hPair)
    · exact pants_ambientImage_isCyclic_of_shared_exterior_component Q q hQ 0 1 far
        (Or.inl ⟨rfl,rfl⟩) R hR (hInterior 1 (Or.inr rfl)) (hFar 1 (Or.inr rfl)) hPair
    · exact pants_ambientImage_isCyclic_of_shared_exterior_component Q q hQ 1 0 far
        (Or.inr ⟨rfl,rfl⟩) R hR (hInterior 0 (Or.inl rfl)) (hFar 0 (Or.inl rfl)) hPair
    · exact (hij rfl).elim
  obtain ⟨i,j,hij,hPair | hPair⟩ :=
    disjoint_connected_sets_cannot_both_separate_three_marks hK.isClosed hKC hLC hD p
  · exact Or.inl (hCyclic S x hK subset_union_left i j hij hPair)
  · exact Or.inr (hCyclic T y hL subset_union_right i j hij hPair)

private theorem actual_componentGroup_eq_zpowers_of_cyclic_deck_group
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (U : Set (OrbitSurface Γ)) [LocallyPathConnectedSpace U]
    (x : ℍ) (hx : OrbitSurface.projection Γ x ∈ U)
    (h : IsCyclic (subregionDeckGroup Γ U x hx)) :
    ∃ g : SL(2, ℝ), componentGroup Γ U x = Subgroup.zpowers g := by
  obtain ⟨g,hg⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq_top _).mp h
  refine ⟨g,?_⟩
  unfold componentGroup
  rw [← subregionDeckGroup_eq_connected_stabilizer Γ U x hx, ← hg, MonoidHom.map_zpowers]
  rfl

/-- The actual pants quotient has cyclic separation of disjoint connected
open regions, with the literal ambient deck groups. -/
theorem actual_pants_cyclicDeckSeparation
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (e : OrbitSurface Γ ≃ₜ PantsInterior) : CyclicDeckSeparation Γ := by
  classical
  intro U V hU hV _ _ hDisj x y hx hy
  let : LocallyPathConnectedSpace (OrbitSurface Γ) :=
    (OrbitSurface.isOpenQuotientMap_projection Γ).isQuotientMap.locallyPathConnectedSpace
  let : LocallyPathConnectedSpace U := hU.locallyPathConnectedSpace
  let : LocallyPathConnectedSpace V := hV.locallyPathConnectedSpace
  by_cases hCycU : IsCyclic (subregionDeckGroup Γ U x hx)
  · exact Or.inl (actual_componentGroup_eq_zpowers_of_cyclic_deck_group Γ U x hx hCycU)
  by_cases hCycV : IsCyclic (subregionDeckGroup Γ V y hy)
  · exact Or.inr (actual_componentGroup_eq_zpowers_of_cyclic_deck_group Γ V y hy hCycV)
  obtain ⟨K,hxK,hK,hKC,hKU,hKNot⟩ :=
    actual_noncyclic_region_has_compact_noncyclic_subset Γ U x hx hCycU
  obtain ⟨L,hyL,hL,hLC,hLV,hLNot⟩ :=
    actual_noncyclic_region_has_compact_noncyclic_subset Γ V y hy hCycV
  have hD : Disjoint (e '' K) (e '' L) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨a,ha,rfl⟩ ⟨b,hb,he⟩
    exact Set.disjoint_left.mp hDisj (hKU ha) (hLV (e.injective he ▸ hb))
  rcases pants_compact_regions_cyclic_image_or (e '' K) (e '' L)
      (hK.image e.continuous) (hL.image e.continuous)
      (hKC.image e e.continuous.continuousOn) (hLC.image e e.continuous.continuousOn) hD
      ⟨e (OrbitSurface.projection Γ x), mem_image_of_mem e hxK⟩
      ⟨e (OrbitSurface.projection Γ y), mem_image_of_mem e hyL⟩ with hS | hT
  · have hImage := cyclicAmbientImage_of_homeomorph_image e K ⟨_,hxK⟩ hS
    obtain ⟨g,hg⟩ := actual_subregionDeckGroup_eq_zpowers_of_cyclic_ambient_image Γ K x hxK hImage
    exact False.elim (hKNot (hg.symm ▸ inferInstanceAs (IsCyclic (Subgroup.zpowers g))))
  · have hImage := cyclicAmbientImage_of_homeomorph_image e L ⟨_,hyL⟩ hT
    obtain ⟨g,hg⟩ := actual_subregionDeckGroup_eq_zpowers_of_cyclic_ambient_image Γ L y hyL hImage
    exact False.elim (hLNot (hg.symm ▸ inferInstanceAs (IsCyclic (Subgroup.zpowers g))))

end WP.V5.Spectral.Classical
