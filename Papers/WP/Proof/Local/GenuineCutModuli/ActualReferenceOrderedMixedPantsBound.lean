import Papers.WP.Proof.Local.GenuineCutModuli.ActualNativeBoundedChamberCut
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMixedBoundedCutPullback
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalReferenceZeroPantsBound
import Papers.WP.Proof.Local.BorderedSource.TwoRelativeCutLifts
import Papers.WP.Proof.Local.BorderedSource.FiniteAreaCutModel
import Papers.WP.Proof.Geometry.ActualCoreDoubleSeam.Surface
import Papers.WP.Proof.Geometry.ActualNativeTwoCutSideGenus

/-! The physical convex-core double gives a uniform full pants bound
for a fixed ordered mixed boundary vector on the original marked group. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups BigOperators ENNReal

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.BoundaryRelabelProposal WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation
open WP.V5.Local.Joint WP.V5.Local.BorderedSource WP.V5.Local.Statements WP.V5.Local.CutTree
open WP.V5.Local.MarkedReference WP.V5.Local.WeilPetersson WP.V5.SignedWPPointGap
open WP.V5.Local.CoreSL WP.V5.Local.CoreEndsDictionary WP.V5.Local.CoreMarking
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift WP.V5.Stage1.CoreDoubleSeam
open WP.V5.Stage1.CompactCoreBoundary
open WP.V5.Stage1.DisjointCarriers (original_convexCoreArea_eq_lift_canonicalArea)
open WP.V5.Local.ConformalWitness.OrdinaryFiniteAreaFG
open WP.V5.Task2.CriticalMoving.Joint (liftHomeomorph)
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain CompleteFiniteType
open FiniteCut MarkedCut GlobalFactory
open WP.Geometry.HyperbolicCusps WP.V5.Spectral.ActualCuspCountProof

private theorem euler_pants_rank_le_two
    (B : BorderedGeometry.{0, 0}) (hBoundary : B.boundaries = 0) :
    pantsDimension B.genus B.cusps ≤ 2*B.negativeEuler := by
  have he := B.euler_eq
  have hSt := B.euler_negative
  rw [hBoundary,add_zero] at he hSt
  unfold pantsDimension
  omega

private theorem native_imageDomain_area_congr
    (G H : Subgroup SL(2, ℝ)) [DiscreteTopology G] [DiscreteTopology H]
    [IsCancelSMul G ℍ] [IsCancelSMul H ℍ] (C D : Set ℍ) (hGroup : G = H) (hDomain : C = D) :
    OrbitSurface.area G (imageDomain G C) = OrbitSurface.area H (imageDomain H D) := by
  subst H
  subst D
  rfl

set_option maxHeartbeats 2400000 in
-- The true even double and its native parent fine cut remain linked to one original core.
/-- An original positively bordered fixed vector has one uniform bound
for all actual reference marked pants cuts, using only its actual simple
reference and the specified positive lengths. -/
theorem actual_reference_ordered_mixed_uniform_pants_cut
    {R : CofiniteSurfaceGroup} {g a k : ℕ} {P : PeripheralSystem R.val (a + k)}
    (D : ReferencePants R P g) (hk : 0 < k) (L : PositiveLengths k)
    (ρ : BorderedWP.MarkedRepresentation P (Fin.append (fun _ : Fin a => 0) L.val)) :
    let χ := 2*g+(a+k)-2
    let A := 2 * Real.pi * (2 * (g : ℝ) + ((a+k : ℕ) : ℝ) - 2)
    ∃ b : Fin (pantsDimension g (a + k)) → PSLAxis R.val, IsSimpleCut R.val b ∧
      ∀ i, physicalLength (ρ.val.hom (b i).deck) ≤
        (8 : ℝ)^(4*χ) * (2*A + ∑ j, L.val j) := by
  classical
  intro χ A
  let G := BorderedWP.markedImage ρ
  let m := surfaceLift G
  let : DiscreteTopology m.group := lift_discrete (Deck G) m
  let : IsCancelSMul (Deck G) ℍ := native_free_of_torsionFree (Deck G) G.property.2
  let : IsCancelSMul m.group ℍ := lift_free (Deck G) m
  let C := CoreCover.coreDomain (Deck G)
  let V := Fin.append (fun _ : Fin a => 0) L.val
  have hFG := markedImage_fg_of_reference P V ρ
    (finite_area_finitelyGenerated R.val R.property.2)
  have hNC := markedImage_noncyclic_of_reference P V ρ
    (deck_not_isCyclic_of_finite_area R.val R.property.2)
  have hGeo := StrongFGCore.Classical.finitelyGenerated_core_geometry (Deck G) m hFG hNC
  let hI := FGCore.core_invariant (Deck G) m
  let hC := CoreCover.coreDomain_closed (Deck G)
  let hK := CoreCover.coreDomain_convex (Deck G)
  let hWall := hGeo.2.1
  let o := hGeo.1.choose
  let hO := hGeo.1.choose_spec
  let hB := CompactCoreBoundary.core_boundary_compact (Deck G) m hFG hNC
  let hf := hGeo.2.2.1
  obtain ⟨B,_,_,hLengths⟩ :=
    original_mixed_representation_has_literal_core_marking_of_peripheral P L ρ m
  let MC := originalMixedCoreCusps P L ρ
  have hScalar : (OrbitSurface.area m.group (imageDomain m.group C)).toReal = A := by
    have hArea := actual_reference_pants_marked_convex_core_area D D.stable V ρ m
    rw [original_convexCoreArea_eq_lift_canonicalArea G m,
      canonicalArea_univ m.group C hI hC] at hArea
    exact hArea
  have hχCast : (χ : ℝ) = 2*(g : ℝ) + ((a+k : ℕ) : ℝ) - 2 := by
    have h : 2 ≤ 2*g+(a+k) := by
      have hSt := D.stable
      unfold WP.Stable at hSt
      omega
    dsimp only [χ]
    rw [Nat.cast_sub h]
    norm_num
  have hA : A = 2 * Real.pi * (χ : ℝ) := by rw [hχCast]
  let E := wallEvenSL m.group C o hO
  let : DiscreteTopology E := wallEvenSL_discrete m.group C hI hC hK hWall o hO
  let : IsCancelSMul E ℍ := wallEvenSL_free m.group C hI hC hK hWall o hO
  let hED := WP.V5.Stage1.CoreCatalogue.even_finite_area m.group C hI hC hK hWall o hO hf
  let : Finite (ParabolicCuspClass E) := finite_parabolicCuspClass E hED
  let : Fintype (ParabolicCuspClass E) := Fintype.ofFinite _
  let n := Fintype.card (ParabolicCuspClass E)
  let β : Fin n ≃ ParabolicCuspClass E := (Fintype.equivFin (ParabolicCuspClass E)).symm
  let B₁ := completeBorderedGeometry E hED
  let r := pantsDimension B₁.genus n
  have h₁Cusp : B₁.cusps = n := (Nat.card_congr β).symm.trans (Nat.card_fin n)
  have hDouble : (OrbitSurface.area E univ).toReal ≤ 2*A := by
    have h₂ : 2 * canonicalArea m.group C univ ≠ ⊤ := by
      rw [two_mul,canonicalArea_univ m.group C hI hC]
      exact ENNReal.add_ne_top.mpr ⟨hf,hf⟩
    have h := ENNReal.toReal_mono h₂
      (WP.V5.Stage1.CoreCatalogue.even_area_le m.group C hI hC hK hWall o hO)
    rw [canonicalArea_univ m.group C hI hC,two_mul,ENNReal.toReal_add hf hf,hScalar] at h
    simpa only [two_mul] using h
  have hDoubleEuler : B₁.negativeEuler ≤ 2*χ := by
    have hGauss := congrArg ENNReal.toReal B₁.gauss_bonnet
    change (OrbitSurface.area E univ).toReal =
      (ENNReal.ofReal (2*Real.pi*(B₁.negativeEuler : ℝ))).toReal at hGauss
    rw [ENNReal.toReal_ofReal (by positivity)] at hGauss
    rw [hA,hGauss] at hDouble
    have hMul : (2*Real.pi) * (B₁.negativeEuler : ℝ) ≤ (2*Real.pi) * (2*(χ : ℝ)) := by
      nlinarith only [hDouble]
    have h : (B₁.negativeEuler : ℝ) ≤ 2*(χ : ℝ) :=
      (mul_le_mul_iff_right₀ (show 0 < 2*Real.pi by positivity)).mp hMul
    exact_mod_cast h
  have hRank : r ≤ 4*χ := by
    have hh := euler_pants_rank_le_two B₁ (completeBorderedGeometry_boundaries_zero E hED)
    rw [h₁Cusp] at hh
    dsimp only [r]
    omega
  let K := seamClasses m.group C hI hC hK hWall o hO hB
  let P₀ := nativeBoundaryPrimitiveEquiv G m B hWall
  let δ : Fin k → Classes.Primitive E := fun j =>
    promotePrimitiveClass m.group C hI hC hK hWall o hO (P₀ j).val
  have hδi : Injective δ := by
    intro i j hij
    apply P₀.injective
    apply Subtype.ext
    exact promotePrimitiveClass_injective m.group C hI hC hK hWall o hO hij
  have hMem (j : Fin k) : (P₀ j).val ∈ boundaryClasses m.group C hI hC hWall hB :=
    (mem_boundaryClasses m.group C hI hC hWall hB (P₀ j).val).mpr (P₀ j).property
  have hδK : orderedCut E δ = K := by
    ext c
    constructor
    · rintro hc
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hc
      exact (mem_seamClasses m.group C hI hC hK hWall o hO hB _).mpr
        ⟨(P₀ i).val,hMem i,rfl⟩
    · intro hc
      obtain ⟨p,hp,hEq⟩ := (mem_seamClasses m.group C hI hC hK hWall o hO hB c).mp hc
      let q : BoundaryPrimitiveClass m.group C :=
        ⟨p,(mem_boundaryClasses m.group C hI hC hWall hB p).mp hp⟩
      obtain ⟨i,hi⟩ := P₀.surjective q
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,(congrArg
        (fun t : BoundaryPrimitiveClass m.group C =>
          promotePrimitiveClass m.group C hI hC hK hWall o hO t.val) hi).trans hEq⟩
  have hδs (i : Fin k) : InjOn (OrbitSurface.projection E ∘
      (Classes.representative E (δ i)).axis) (Ico 0 (Classes.length E (δ i))) :=
    promoted_boundary_class_injOn m.group C hI hC hK hWall o hO (P₀ i)
  have hOnSeam (i : Fin k) : δ i ∈ K := by
    rw [← hδK]
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have hδd (i j : Fin k) (hij : i ≠ j) :
      Disjoint (Classes.trace E (δ i)) (Classes.trace E (δ j)) :=
    seamClasses_disjoint m.group C hI hC hK hWall o hO hB
      (δ i) (hOnSeam i) (δ j) (hOnSeam j) (hδi.ne hij)
  let ℓ := ∑ j, L.val j
  have hℓ : 0 ≤ ℓ := Finset.sum_nonneg (fun i _ => (L.property i).le)
  have hδL (i : Fin k) : Classes.length E (δ i) ≤ ℓ := by
    have hLength : Classes.length E (δ i) = L.val i := by
      change Classes.length E (promotePrimitiveClass m.group C hI hC hK hWall o hO (P₀ i).val) = _
      rw [promotePrimitiveClass_length]
      exact (nativeBoundaryPrimitive_length G m B i).trans (congrFun hLengths i)
    rw [hLength]
    exact Finset.single_le_sum (fun i _ => (L.property i).le) (Finset.mem_univ i)
  let K₀ := orderedCut E δ
  have hz : o ∈ cutOpen E K₀ := by
    change o ∈ cutOpen E (orderedCut E δ)
    rw [hδK]
    exact interior_subset_cutOpen m.group C hI hC hK hWall o hO hB hO
  let Ω := pieceGroup E K₀ o
  let C₀ := pieceDomain E K₀ o
  have hΩ : Ω = m.group := (congrArg (fun J => pieceGroup E J o) hδK).trans
    (pieceGroup_eq m.group C hI hC hK hWall o hO hB)
  have hC₀ : C₀ = C := (congrArg (fun J => pieceDomain E J o) hδK).trans
    (pieceDomain_eq m.group C hI hC hK hWall o hO hB)
  let Q := cutData E δ hδi hδs hδd hED β
  let j := componentEquiv E δ hδi hδs hδd hED β (factoryVertex E K₀ o hz)
  let S := OriginalBD.borderedGeometry E K₀ o hz hED (orderedCut_simple E δ hδs)
    (orderedCut_disjoint E δ hδd)
  have hNativeArea := congrArg ENNReal.toReal
    (native_imageDomain_area_congr Ω m.group C₀ C hΩ hC₀)
  have hAreaS : (S.surface.area univ).toReal = A := by
    change (canonicalArea Ω C₀ univ).toReal = _
    rw [canonicalArea_univ Ω C₀ (pieceDomain_invariant E K₀ o) (pieceDomain_closed E K₀ o)]
    exact hNativeArea.trans hScalar
  have hCuspS : S.cusps = a := by
    change Nat.card (ParabolicCuspClass Ω) = a
    rw [hΩ]
    exact actual_cuspClass_card G m MC
  have hBoundaryS : S.boundaries = k := by
    change Nat.card (ConnectedComponents (boundary Ω C₀)) = k
    rw [hΩ,hC₀]
    exact (Nat.card_congr (nativeBoundaryComponentEquiv G m B)).trans (Nat.card_fin k)
  have hSGenus : S.genus = g := by
    have hGauss := congrArg ENNReal.toReal S.gauss_bonnet
    rw [hAreaS,ENNReal.toReal_ofReal (by positivity)] at hGauss
    have hEuler := S.euler_eq
    rw [hCuspS,hBoundaryS] at hEuler
    have hEuler' : (S.negativeEuler : ℝ) + 2 = 2*(S.genus : ℝ) + a + k := by exact_mod_cast hEuler
    dsimp only [A] at hGauss
    have hg := mul_left_cancel₀ (show (2 : ℝ)*Real.pi ≠ 0 by positivity) hGauss
    push_cast at hg
    have h : (S.genus : ℝ) = g := by linarith only [hg,hEuler']
    exact_mod_cast h
  have hQGenus : Q.genus j = g := (orderedCut_genus_model_at_root E δ hδi hδs hδd hED β o hz).trans
    hSGenus
  have hQAll : Q.boundaryCount j = a+k := by
    have hArea := native_cut_component_area_real E δ hδi hδs hδd hED β j
    have hRead : componentImage E K₀ ((componentEquiv E δ hδi hδs hδd hED β).symm j) =
        ambientComponentImage E K₀ o := by
      dsimp only [j]
      rw [Equiv.symm_apply_apply]
      exact (factory_image_eq E K₀ o hz).symm
    rw [hRead,MeasureTheory.Measure.real_def,← pieceDomain_area_eq_ambientComponentImage E K₀ o hz,
      hQGenus] at hArea
    have hLeft : (OrbitSurface.area Ω (imageDomain Ω C₀)).toReal = A :=
      hNativeArea.trans hScalar
    rw [hLeft] at hArea
    dsimp only [A] at hArea
    have h' := mul_left_cancel₀ (show (2 : ℝ)*Real.pi ≠ 0 by positivity) hArea
    have h : (Q.boundaryCount j : ℝ) = (a+k : ℕ) := by linarith only [h']
    exact_mod_cast h
  have hDimEq : pantsDimension (Q.genus j) (Q.boundaryCount j) = pantsDimension g (a+k) := by
    rw [hQGenus,hQAll]
  obtain ⟨v,hvS,hvD,hvInside,hvLen⟩ :=
    exists_actual_bounded_native_pants_in_seed_chamber E hED β δ hδi hδs hδd hk ℓ hδL o hz
  let N := (8 : ℝ)^r * ((OrbitSurface.area E univ).toReal + max 0 ℓ)
  have hTransfer : ∃ w : Fin (pantsDimension g (a+k)) → PrimitiveAxis (DeckGroup m.group) univ,
      (∀ i, InjOn (OrbitSurface.projection m.group ∘ (w i).axis) (Ico 0 (w i).period)) ∧
      (∀ i j, i ≠ j → Disjoint (OrbitSurface.projection m.group '' range (w i).axis)
        (OrbitSurface.projection m.group '' range (w j).axis)) ∧
      (∀ i, range (w i).axis ⊆ interior C) ∧ ∀ i, (w i).period ≤ N := by
    have hvC (i) : range (v i).axis ⊆ interior C := by
      rw [← hC₀,pieceDomain_interior_eq_component E K₀ o hz]
      exact hvInside i
    have hPack : ∃ w : Fin (pantsDimension (Q.genus j) (Q.boundaryCount j)) →
        PrimitiveAxis (DeckGroup Ω) univ,
        (∀ i, InjOn (OrbitSurface.projection Ω ∘ (w i).axis) (Ico 0 (w i).period)) ∧
        (∀ i j, i ≠ j → Disjoint (OrbitSurface.projection Ω '' range (w i).axis)
          (OrbitSurface.projection Ω '' range (w j).axis)) ∧
        (∀ i, range (w i).axis ⊆ interior C) ∧ ∀ i, (w i).period ≤ N :=
      ⟨v,hvS,hvD,hvC,hvLen⟩
    exact hΩ ▸ (hDimEq ▸ hPack)
  obtain ⟨w,hwS,hwD,hwIn,hwBound⟩ := hTransfer
  let b : Fin (pantsDimension g (a+k)) → PSLAxis G := fun i => axisToPSL G m (w i)
  let e := liftHomeomorph G m
  have hb : IsSimpleCut G b := by
    refine ⟨fun i t ht u hu h => hwS i ht hu (e.injective h),?_⟩
    intro i j hij
    have hRead (i) : pslAxisTrace G (b i) =
        e '' (OrbitSurface.projection m.group '' range (w i).axis) := by rw [image_image]; rfl
    rw [hRead,hRead]
    exact Set.disjoint_image_of_injective e.injective (hwD i j hij)
  obtain ⟨p,hp,hPeriod⟩ := original_mixed_bounded_cut_pulls_back_of_peripheral P L ρ m b hb hwIn
  refine ⟨p,hp,fun i => (hPeriod i).trans_le ((hwBound i).trans ?_)⟩
  have hMul : (8 : ℝ)^r ≤ (8 : ℝ)^(4*χ) := pow_le_pow_right₀ (by norm_num) hRank
  change N ≤ _
  dsimp only [N]
  rw [max_eq_right hℓ]
  exact mul_le_mul hMul (add_le_add hDouble (le_refl ℓ)) (by positivity) (by positivity)

end WP.V5.GenuineChildCut
