import Papers.WP.Proof.Local.DisjointCarriers.ActualOpenAnchoredPeripheralFrame
import Papers.WP.Proof.Geometry.ActualCorePrimitivity.AxisOverlap
import Papers.WP.Proof.Geometry.OrientedBoundaryReflectionLift

/-! The signed original inward cuff word cannot reverse on a connected
family with positive physical cuff lengths. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers

open WP.V5.Local WP.V5.Local.BasedCarrier WP.V5.Local.CoreCover
open WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.BorderedWP
open WP.V5.Local.BorderedSource WP.V5.Stage1.BoundaryPrimitive
open WP.V5.Local.FullWordCut (axisSet_inv)
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicCollar WP.Geometry.HyperbolicBoundary
open WP.Geometry.HyperbolicModel.ConvexDomain

private theorem positive_re_same_normalized_axial_translation
    (P Q : SL(2, ℝ)) (L : ℝ) (hL : 0 < L)
    (h : physicalAxisTranslation P L = physicalAxisTranslation Q L) (z : ℍ) :
    0 < (P⁻¹ • z).re ↔ 0 < (Q⁻¹ • z).re := by
  let D := P⁻¹ * Q
  let π : SL(2, ℝ) →* PSL2 := QuotientGroup.mk' _
  have hDiag : (diagonal L : PSL2) = (D * diagonal L * D⁻¹ : SL(2, ℝ)) := by
    change π (diagonal L) = π (D * diagonal L * D⁻¹)
    change π (P * diagonal L * P⁻¹) = π (Q * diagonal L * Q⁻¹) at h
    simp only [map_mul,map_inv] at h
    calc
      _ = (π P)⁻¹ * (π P * π (diagonal L) * (π P)⁻¹) * π P := by group
      _ = _ := by rw [h]; simp only [D,map_mul,map_inv]; group
  obtain ⟨_,h01,h10⟩ := projective_axial_frame_diagonal L L hL hL D hDiag
  have hAct : D • (Q⁻¹ • z) = P⁻¹ • z := by simp only [D,mul_smul,smul_inv_smul]
  have hSame := diagonal_positive_re_iff D h01 h10 (Q⁻¹ • z)
  rwa [hAct] at hSame

private theorem quarterTurn_inv_re_nonpositive (z : ℍ) (hz : 0 ≤ z.re) :
    (quarterTurn⁻¹ • z).re ≤ 0 := by
  have h00 : quarterTurn⁻¹ 0 0 = 0 := by rw [quarterTurn_inv_val]; rfl
  have h11 : quarterTurn⁻¹ 1 1 = 0 := by rw [quarterTurn_inv_val]; rfl
  obtain ⟨h,hp⟩ := antidiagonal_re quarterTurn⁻¹ h00 h11 z
  rw [h]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) hp.le

private theorem inward_normalized_translations_not_inverse
    (P Q : SL(2, ℝ)) (L : ℝ) (hL : 0 < L) (z : ℍ)
    (hP : 0 < (P⁻¹ • z).re) (hQ : 0 < (Q⁻¹ • z).re) :
    physicalAxisTranslation P L ≠ (physicalAxisTranslation Q L)⁻¹ := by
  intro h
  have hTurn : physicalAxisTranslation (Q * quarterTurn) L = (physicalAxisTranslation Q L)⁻¹ := by
    let π : SL(2, ℝ) →* PSL2 := QuotientGroup.mk' _
    change π ((Q * quarterTurn) * diagonal L * (Q * quarterTurn)⁻¹) =
      (π (Q * diagonal L * Q⁻¹))⁻¹
    rw [quarterTurn_frameTranslation,map_inv]
  have hp := (positive_re_same_normalized_axial_translation P (Q * quarterTurn) L hL
    (h.trans hTurn.symm) z).mp hP
  rw [mul_inv_rev,mul_smul] at hp
  exact hp.not_ge (quarterTurn_inv_re_nonpositive _ hQ.le)

/-- Two true inward normalizations of one positive marked peripheral
have the same sign, regardless of their axial origins. -/
theorem actual_marked_peripheral_inward_sign_unique {R : CofiniteSurfaceGroup} {n : ℕ}
    {B : PeripheralSystem R.val n} {L : Fin n → ℝ}
    (ρ : MarkedRepresentation B L) (i : Fin n) (hL : 0 < L i)
    (P Q : SL(2, ℝ)) (ε δ : ℤ) (hε : ε = 1 ∨ ε = -1) (hδ : δ = 1 ∨ δ = -1)
    (hP : (ρ.val.hom (B.generator i)) ^ ε = physicalAxisTranslation P (L i))
    (hQ : (ρ.val.hom (B.generator i)) ^ δ = physicalAxisTranslation Q (L i))
    (hPin : ∀ z ∈ coreDomain ρ.val.hom.range, 0 ≤ (P⁻¹ • z).re)
    (hQin : ∀ z ∈ coreDomain ρ.val.hom.range, 0 ≤ (Q⁻¹ • z).re) : ε = δ := by
  let g := ρ.val.hom (B.generator i)
  obtain ⟨o,ho⟩ := ρ.property.core_interior_nonempty
  have hPos (U : SL(2, ℝ)) (η : ℤ) (hη : η = 1 ∨ η = -1)
      (hU : g ^ η = physicalAxisTranslation U (L i))
      (hIn : ∀ z ∈ coreDomain ρ.val.hom.range, 0 ≤ (U⁻¹ • z).re) : 0 < (U⁻¹ • o).re := by
    have hSet : axisSet (g ^ η) = axisSet g := by
      rcases hη with hη | hη
      · simp only [hη,zpow_one]
      · simp only [hη,zpow_neg_one,axisSet_inv]
    rw [hU,actual_normalized_fricke_axis_eq_range U hL] at hSet
    apply lt_of_le_of_ne (hIn o (interior_subset ho))
    intro hz
    have hMem : o ∈ axisSet g := hSet ▸ (frame_axis_iff U o).mpr hz.symm
    exact disjoint_interior_frontier.le_bot ⟨ho,ρ.property.boundary_frontier i hL hMem⟩
  have hPpos := hPos P ε hε hP hPin
  have hQpos := hPos Q δ hδ hQ hQin
  change g ^ ε = physicalAxisTranslation P (L i) at hP
  change g ^ δ = physicalAxisTranslation Q (L i) at hQ
  rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl
  · rfl
  · exfalso
    simp only [zpow_one,zpow_neg_one] at hP hQ
    apply inward_normalized_translations_not_inverse P Q (L i) hL o hPpos hQpos
    rw [← hP,← hQ,inv_inv]
  · exfalso
    simp only [zpow_one,zpow_neg_one] at hP hQ
    apply inward_normalized_translations_not_inverse Q P (L i) hL o hQpos hPpos
    rw [← hP,← hQ,inv_inv]
  · rfl

/-- The sign of an original inward positive cuff at one parameter remains
available at every parameter in the same connected actual marked family. -/
theorem exists_inward_peripheral_frame_with_base_sign_of_preconnected {R : CofiniteSurfaceGroup}
    {n : ℕ} {B : PeripheralSystem R.val n} {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (L : X → Fin n → ℝ) (ρ : ∀ x, MarkedRepresentation B (L x))
    (hρ : Continuous fun x => (ρ x).val) (i : Fin n) (hL : ∀ x, 0 < L x i)
    (s : X) (P : SL(2, ℝ)) (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (hP : ((ρ s).val.hom (B.generator i)) ^ ε = physicalAxisTranslation P (L s i))
    (hIn : ∀ z ∈ coreDomain (ρ s).val.hom.range, 0 ≤ (P⁻¹ • z).re) :
    ∀ t, ∃ Q : SL(2, ℝ),
      (∀ z ∈ coreDomain (ρ t).val.hom.range, 0 ≤ (Q⁻¹ • z).re) ∧
        ((ρ t).val.hom (B.generator i)) ^ ε = physicalAxisTranslation Q (L t i) := by
  let S (η : ℤ) : Set X := {t | ∃ Q : SL(2, ℝ),
    (∀ z ∈ coreDomain (ρ t).val.hom.range, 0 ≤ (Q⁻¹ • z).re) ∧
      ((ρ t).val.hom (B.generator i)) ^ η = physicalAxisTranslation Q (L t i)}
  have hOpen (η : ℤ) (hη : η = 1 ∨ η = -1) : IsOpen (S η) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro t ⟨Q,hQin,hQ⟩
    obtain ⟨U,W,hU,ht,_,_,hRead⟩ :=
      actual_moving_marked_peripheral_inward_frame_on_open_through L ρ hρ i hL t Q η hη hQ hQin
    exact mem_of_superset (hU.mem_nhds ht) fun t' ht' => ⟨W t',(hRead t' ht').2⟩
  have hOpp : -ε = 1 ∨ -ε = -1 := by rcases hε with rfl | rfl <;> norm_num
  have hNe : ε ≠ -ε := by rcases hε with rfl | rfl <;> norm_num
  have hCover (t : X) : t ∈ S ε ∨ t ∈ S (-ε) := by
    obtain ⟨U,Q,η,hU,ht,hQ,hη,hRead⟩ :=
      actual_moving_marked_peripheral_inward_frame_on_open L ρ hρ i hL t
    have h : t ∈ S η := ⟨Q t,(hRead t ht).2⟩
    rcases hε with rfl | rfl <;> rcases hη with rfl | rfl
    · exact Or.inl h
    · exact Or.inr h
    · exact Or.inr (by simpa only [neg_neg] using h)
    · exact Or.inl h
  have hDis (t : X) (ht : t ∈ S ε) (ho : t ∈ S (-ε)) : False := by
    obtain ⟨A,hAi,hA⟩ := ht
    obtain ⟨Q,hQi,hQ⟩ := ho
    exact hNe (actual_marked_peripheral_inward_sign_unique (ρ t) i (hL t)
      A Q ε (-ε) hε hOpp hA hQ hAi hQi)
  have hCompl : (S ε)ᶜ = S (-ε) := by
    ext t
    exact ⟨fun ht => (hCover t).resolve_left ht,fun ht h => hDis t h ht⟩
  have hClosed : IsClosed (S ε) := isOpen_compl_iff.mp (hCompl.symm ▸ hOpen (-ε) hOpp)
  have hTotal : S ε = univ := IsClopen.eq_univ ⟨hClosed,hOpen ε hε⟩ ⟨s,P,hIn,hP⟩
  intro t
  change t ∈ S ε
  rw [hTotal]
  exact mem_univ t

end WP.V5.Stage1.DisjointCarriers
