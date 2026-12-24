import Papers.WP.Proof.Geometry.MarkedParabolicPants.RelativeMarkedCuspAnchor
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.Compactness.LocallyCompact

/-! Actual compactly supported smooth weights for relative marked transport.
The ordinary weight is identically zero on all translates of the prescribed
band, and the relative weight stays inside the precisely invariant cusp. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Set Topology Function Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.MarkedPantsFamilyProposal

/-- All actual translates of a set upstairs by the same represented free words. -/
def markedSaturation (ρ : FreeGroup Bool →* SL(2,ℝ)) (K : Set ℍ) : Set ℍ :=
  ⋃ g : FreeGroup Bool, (fun z : ℍ => ρ g • z) '' K

theorem mem_markedSaturation_iff (ρ : FreeGroup Bool →* SL(2,ℝ)) (K : Set ℍ) (z : ℍ) :
    z ∈ markedSaturation ρ K ↔ ∃ g : FreeGroup Bool, (ρ g)⁻¹ • z ∈ K := by
  constructor
  · intro hz
    obtain ⟨g,ω,hω,hzω⟩ := mem_iUnion.mp hz
    refine ⟨g,?_⟩
    rw [← hzω,inv_smul_smul]
    exact hω
  · rintro ⟨g,hg⟩
    exact mem_iUnion.mpr ⟨g,(ρ g)⁻¹ • z,hg,smul_inv_smul _ _⟩

theorem subset_markedSaturation (ρ : FreeGroup Bool →* SL(2,ℝ)) (K : Set ℍ) :
    K ⊆ markedSaturation ρ K := by
  intro z hz
  exact (mem_markedSaturation_iff ρ K z).mpr ⟨1,by simpa using hz⟩

theorem isOpen_markedSaturation (ρ : FreeGroup Bool →* SL(2,ℝ)) {K : Set ℍ} (hK : IsOpen K) :
    IsOpen (markedSaturation ρ K) :=
  isOpen_iUnion fun g => (Homeomorph.smul (ρ g)).isOpenMap K hK

/-- The translated compact carrier family is locally finite by actual
compact-mover finiteness. -/
theorem locallyFinite_marked_compact_translates (ρ : FreeGroup Bool →* SL(2,ℝ))
    (hF : ∀ C : Set ℍ, IsCompact C →
      ({g : FreeGroup Bool | ∃ z ∈ C, ρ g • z ∈ C} : Set (FreeGroup Bool)).Finite)
    {K : Set ℍ} (hK : IsCompact K) :
    LocallyFinite (fun g : FreeGroup Bool => (fun z : ℍ => ρ g • z) '' K) := by
  intro z
  refine ⟨ball z 1,ball_mem_nhds z (by norm_num),?_⟩
  apply (hF (K ∪ closedBall z 1) (hK.union (isCompact_closedBall _ _))).subset
  intro g hg
  obtain ⟨x,⟨ω,hω,hx⟩,hball⟩ := hg
  refine ⟨ω,Or.inl hω,Or.inr ?_⟩
  change ρ g • ω = x at hx
  exact ball_subset_closedBall (hx.symm ▸ hball)

theorem isClosed_markedSaturation (ρ : FreeGroup Bool →* SL(2,ℝ))
    (hF : ∀ C : Set ℍ, IsCompact C →
      ({g : FreeGroup Bool | ∃ z ∈ C, ρ g • z ∈ C} : Set (FreeGroup Bool)).Finite)
    {K : Set ℍ} (hK : IsCompact K) :
    IsClosed (markedSaturation ρ K) :=
  (locallyFinite_marked_compact_translates ρ hF hK).isClosed_iUnion
    fun g => (hK.image (continuous_const_smul (ρ g))).isClosed

private theorem exists_compact_plane_weight {K V : Set ℍ} (hK : IsCompact K)
    (hV : IsOpen V) (hKV : K ⊆ V) :
    ∃ (f : ℂ → ℝ) (C : Set ℍ), ContDiff ℝ (⊤ : ℕ∞) f ∧ (∀ z, 0 ≤ f z) ∧
      IsCompact C ∧ C ⊆ V ∧ (∀ z ∈ K, f z = 1) ∧
      ∀ z : ℍ, f z ≠ 0 → z ∈ C := by
  obtain ⟨C,hC,hKC,hCV⟩ := exists_compact_between hK hV hKV
  let U := ((↑) : ℍ → ℂ) '' interior C
  let T := ((↑) : ℍ → ℂ) '' K
  have hU : IsOpen U := UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _ isOpen_interior
  have hT : IsClosed T := (hK.image UpperHalfPlane.continuous_coe).isClosed
  have hTU : T ⊆ U := image_mono hKC
  obtain ⟨f,hf,hRange,hSupport,hEq⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hU hT hTU
  refine ⟨f,C,hf,fun z => (hRange (mem_range_self z)).1,hC,hCV,?_,?_⟩
  · exact fun z hz => (hEq z).mp (mem_image_of_mem _ hz)
  · intro z hz
    have hIn : (z : ℂ) ∈ support f := hz
    rw [hSupport] at hIn
    exact interior_subset (UpperHalfPlane.coe_injective.mem_set_image.mp hIn)

/-- Genuine compactly supported smooth pieces. All fields refer to the
original action and actual upstairs points. -/
structure RelativeMarkedWeights (ρ : FreeGroup Bool →* SL(2,ℝ))
    (K B H : Set ℍ) where
  ordinary : ℂ → ℝ
  relative : ℂ → ℝ
  ordinarySmooth : ContDiff ℝ (⊤ : ℕ∞) ordinary
  relativeSmooth : ContDiff ℝ (⊤ : ℕ∞) relative
  ordinaryNonneg : ∀ z, 0 ≤ ordinary z
  relativeNonneg : ∀ z, 0 ≤ relative z
  ordinaryCarrier : Set ℍ
  relativeCarrier : Set ℍ
  ordinaryCompact : IsCompact ordinaryCarrier
  relativeCompact : IsCompact relativeCarrier
  ordinarySupported : ∀ z : ℍ, ordinary z ≠ 0 → z ∈ ordinaryCarrier
  relativeSupported : ∀ z : ℍ, relative z ≠ 0 → z ∈ relativeCarrier
  ordinaryAvoids : Disjoint ordinaryCarrier (markedSaturation ρ B)
  relativeInside : relativeCarrier ⊆ H
  relativeOnBand : ∀ z ∈ B, relative z = 1
  covers : K ∪ B ⊆ markedSaturation ρ {z : ℍ | ordinary z ≠ 0 ∨ relative z ≠ 0}

theorem exists_relative_marked_weights (ρ : FreeGroup Bool →* SL(2,ℝ))
    (hF : ∀ C : Set ℍ, IsCompact C →
      ({g : FreeGroup Bool | ∃ z ∈ C, ρ g • z ∈ C} : Set (FreeGroup Bool)).Finite)
    (K B H : Set ℍ) (hK : IsCompact K) (hB : IsCompact B)
    (hH : IsOpen H) (hBH : B ⊆ H) :
    Nonempty (RelativeMarkedWeights ρ K B H) := by
  obtain ⟨v,D,hv,hV,hD,hDH,hVB,hVsup⟩ := exists_compact_plane_weight hB hH hBH
  let U := markedSaturation ρ {z : ℍ | v z ≠ 0}
  have hU : IsOpen U := isOpen_markedSaturation ρ
    ((isClosed_eq (hv.continuous.comp UpperHalfPlane.continuous_coe) continuous_const).isOpen_compl)
  have hBU : markedSaturation ρ B ⊆ U := by
    intro z hz
    obtain ⟨g,ω,hω,he⟩ := mem_iUnion.mp hz
    exact mem_iUnion.mpr ⟨g,ω,by change v ω ≠ 0; rw [hVB ω hω]; norm_num,he⟩
  have hC : IsCompact (K \ U) := hK.diff hU
  have hOpen : IsOpen (markedSaturation ρ B)ᶜ :=
    (isClosed_markedSaturation ρ hF hB).isOpen_compl
  obtain ⟨u,C,hu,hU',hC',hCV,huK,huSup⟩ := exists_compact_plane_weight hC hOpen
    (fun _ hz hB' => hz.2 (hBU hB'))
  refine ⟨⟨u,v,hu,hv,hU',hV,C,D,hC',hD,huSup,hVsup,
    Set.disjoint_left.mpr (fun _ hz => hCV hz),hDH,hVB,?_⟩⟩
  intro z hz
  by_cases h : z ∈ U
  · obtain ⟨g,ω,hω,he⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨g,ω,Or.inr hω,he⟩
  · have hKz : z ∈ K := hz.elim id fun he => False.elim (h (hBU (subset_markedSaturation ρ B he)))
    apply subset_markedSaturation ρ
    exact Or.inl (by rw [huK z ⟨hKz,h⟩]; norm_num)

#print axioms exists_relative_marked_weights

end WP.V5.Stage1.MarkedPantsFamilyProposal
