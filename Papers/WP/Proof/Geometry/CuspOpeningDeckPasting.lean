import Papers.WP.Proof.Geometry.CuspOpeningQuotientPasting
import Papers.WP.Proof.Geometry.ActualFramedCyclicWeak.ActualMoebiusWeakCoordinates

/-! Lift a literal finite collection of leaf polygons through all actual
deck translates. The descended values are automatically equivariant,
and compact-set Lipschitz bounds follow from local finiteness of the
polygons and the genuine Möbius frames. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
open Set Filter Metric
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.CuspOpening
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets

variable (Γ : Subgroup SL(2,ℝ))
variable {I : Type*}

/-- The points of an actual deck translate of the reference polygon. -/
def openingDeckTile (C : I → Set Plane) (i : Γ × I) : Set Plane :=
  upperPlane ∩ moebiusPlane ((i.1 : SL(2,ℝ))⁻¹) ⁻¹' C i.2

def openingDeckValue (f : I → Plane → ℝ) (i : Γ × I) (p : Plane) : ℝ :=
  f i.2 (moebiusPlane ((i.1 : SL(2,ℝ))⁻¹) p)

theorem opening_deck_tile_translate (C : I → Set Plane) (f : I → Plane → ℝ)
    (γ : Γ) (i : Γ × I) :
    ∃ j : Γ × I, ∀ z : ℍ, (z.re,z.im) ∈ openingDeckTile Γ C i →
      ((γ • z).re,(γ • z).im) ∈ openingDeckTile Γ C j ∧
      openingDeckValue Γ f j ((γ • z).re,(γ • z).im) =
        openingDeckValue Γ f i (z.re,z.im) := by
  refine ⟨(γ*i.1,i.2),?_⟩
  intro z hz
  have h : (↑(γ*i.1) : SL(2,ℝ))⁻¹ • (γ • z) = (i.1 : SL(2,ℝ))⁻¹ • z := by
    change (↑(γ*i.1) : SL(2,ℝ))⁻¹ • ((γ : SL(2,ℝ)) • z) = _
    rw [Subgroup.coe_mul,mul_inv_rev,mul_smul,inv_smul_smul]
  have hxy : moebiusPlane (↑(γ*i.1) : SL(2,ℝ))⁻¹ ((γ • z).re,(γ • z).im) =
      moebiusPlane (i.1 : SL(2,ℝ))⁻¹ (z.re,z.im) := by
    rw [moebiusPlane_actual,moebiusPlane_actual,h]
  have hz' : moebiusPlane (i.1 : SL(2,ℝ))⁻¹ (z.re,z.im) ∈ C i.2 := hz.2
  exact ⟨⟨(γ • z).im_pos,by simpa only [Set.mem_preimage,hxy] using hz'⟩,
    congrArg (f i.2) hxy⟩

theorem opening_deck_value_range (C : I → Set Plane) (f : I → Plane → ℝ)
    (hRange : ∀ i, ∀ p ∈ upperPlane ∩ C i, f i p ∈ Icc (0:ℝ) 1) :
    ∀ p ∈ upperPlane, ∀ i, p ∈ openingDeckTile Γ C i →
      openingDeckValue Γ f i p ∈ Icc (0:ℝ) 1 := by
  intro p hp i hi
  exact hRange i.2 _ ⟨moebiusPlane_maps_upper _ hp,hi.2⟩

private theorem opening_deck_tile_closed_on_compact
    (C : I → Set Plane) (hC : ∀ i, IsClosed (C i))
    (K : Set Plane) (hK : IsCompact K) (hUp : K ⊆ upperPlane) (i : Γ × I) :
    IsClosed (K ∩ openingDeckTile Γ C i) := by
  let g := moebiusPlane (i.1 : SL(2,ℝ))⁻¹
  let V := upperPlane ∩ g ⁻¹' (C i.2)ᶜ
  have hg : ContinuousOn g upperPlane := (contDiffOn_moebiusPlane _).continuousOn
  have hV : IsOpen V := hg.isOpen_inter_preimage
    (isOpen_lt continuous_const continuous_snd) (hC i.2).isOpen_compl
  have hEq : K ∩ openingDeckTile Γ C i = K ∩ Vᶜ := by
    ext p
    constructor
    · rintro ⟨hp,hp',hq⟩
      exact ⟨hp,fun hv => hv.2 hq⟩
    · rintro ⟨hp,hv⟩
      refine ⟨hp,hUp hp,?_⟩
      exact not_not.mp (fun hn => hv ⟨hUp hp,hn⟩)
  rw [hEq]
  exact hK.isClosed.inter hV.isClosed_compl

/-- Arbitrary coordinate tests see finitely many actual closed translates.
The uniform Lipschitz constant here is compact-local and follows from
the original piece functions, before any global weak estimate. -/
theorem opening_deck_tiles_compact_local (C : I → Set Plane) (f : I → Plane → ℝ)
    (hC : ∀ i, IsClosed (C i))
    (hCov : ∀ p ∈ upperPlane, ∃ i, p ∈ openingDeckTile Γ C i)
    (hFinite : ∀ K : Set Plane, IsCompact K → K ⊆ upperPlane →
      {i : Γ × I | (K ∩ openingDeckTile Γ C i).Nonempty}.Finite)
    (hBase : ∀ i (K : Set Plane), IsCompact K → K ⊆ upperPlane →
      ∃ M : NNReal, LipschitzOnWith M (f i) (K ∩ C i)) :
    ∀ K : Set Plane, IsCompact K → Convex ℝ K → K ⊆ upperPlane →
      ∃ (S : Finset (Γ × I)) (M : NNReal),
        (∀ p ∈ K, ∃ i ∈ S, p ∈ openingDeckTile Γ C i) ∧
        (∀ i ∈ S, IsClosed (K ∩ openingDeckTile Γ C i)) ∧
        (∀ i ∈ S, LipschitzOnWith M (openingDeckValue Γ f i) (K ∩ openingDeckTile Γ C i)) := by
  classical
  intro K hK hConv hUp
  let S := (hFinite K hK hUp).toFinset
  have hL (i : Γ × I) :
      ∃ M : NNReal, LipschitzOnWith M (openingDeckValue Γ f i) (K ∩ openingDeckTile Γ C i) := by
    let g := moebiusPlane (i.1 : SL(2,ℝ))⁻¹
    have hg : ContDiffOn ℝ 1 g K := (contDiffOn_moebiusPlane _).mono hUp
    have hK' : IsCompact (g '' K) := hK.image_of_continuousOn hg.continuousOn
    have hu : g '' K ⊆ upperPlane := by
      rintro _ ⟨p,hp,rfl⟩
      exact moebiusPlane_maps_upper _ (hUp hp)
    obtain ⟨M,hM⟩ := hBase i.2 (g '' K) hK' hu
    obtain ⟨A,hA⟩ := hg.exists_lipschitzOnWith one_ne_zero hConv hK
    refine ⟨M*A,hM.comp (hA.mono inter_subset_left) ?_⟩
    intro p hp
    exact ⟨⟨p,hp.1,rfl⟩,hp.2.2⟩
  choose M hM using hL
  refine ⟨S,S.sup M,?_,?_,?_⟩
  · intro p hp
    obtain ⟨i,hi⟩ := hCov p (hUp hp)
    refine ⟨i,?_,hi⟩
    exact (hFinite K hK hUp).mem_toFinset.mpr ⟨p,hp,hi⟩
  · intro i _
    exact opening_deck_tile_closed_on_compact Γ C hC K hK hUp i
  · intro i hi
    exact (hM i).weaken (Finset.le_sup hi)

end WP.V5.CuspOpening
