import Papers.WP.Proof.Geometry.MarkedParabolicPants.SmoothMarkedMatrixAction
import Papers.WP.Proof.Geometry.MarkedParabolicPants.RelativeMarkedEquivariantAverage

/-! Smoothness of the actual average, by genuine locally finite translated
supports and the finite-dimensional positive matrix chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

open Set Function Filter Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.MarkedPantsFamilyProposal

variable {ρ : FreeGroup Bool →* SL(2,ℝ)} {K B H : Set ℍ}

private def complexMarkedWeight (W : RelativeMarkedWeights ρ K B H)
    (i : MarkedWeightIndex) (z : ℂ) : ℝ :=
  let q := mobiusExpression (ρ i.2)⁻¹ z
  if i.1 then W.relative q else W.ordinary q

private theorem complexMarkedWeight_eq (W : RelativeMarkedWeights ρ K B H)
    (i : MarkedWeightIndex) (z : ℍ) : complexMarkedWeight W i z = markedWeight W i z := by
  simp only [complexMarkedWeight,markedWeight,mobiusExpression_on_upper]

private def complexMarkedAnchor (ρ : FreeGroup Bool →* SL(2,ℝ))
    (moving : ℝ → FreeGroup Bool →* SL(2,ℝ)) (C : ℝ → SL(2,ℝ))
    (i : MarkedWeightIndex) (p : ℝ × ℂ) : ℂ :=
  let w := mobiusExpression (ρ i.2)⁻¹ p.2
  mobiusExpression (moving p.1 i.2) (if i.1 then mobiusExpression (C p.1) w else w)

private theorem complexMarkedAnchor_eq (moving : ℝ → FreeGroup Bool →* SL(2,ℝ))
    (C : ℝ → SL(2,ℝ)) (i : MarkedWeightIndex) (s : ℝ) (z : ℍ) :
    complexMarkedAnchor ρ moving C i (s,z) =
      ↑(markedAnchor (ρ := ρ) moving (fun t w => C t • w) s i z) := by
  rcases i with ⟨x,g⟩
  cases x <;> simp only [complexMarkedAnchor,markedAnchor,mobiusExpression_on_upper,↓reduceIte,
    Bool.false_eq_true]

private theorem contDiffOn_complexMarkedWeight (W : RelativeMarkedWeights ρ K B H)
    {D : Set (ℝ × ℂ)} (hD : ∀ p ∈ D, 0 < p.2.im) (i : MarkedWeightIndex) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p => complexMarkedWeight W i p.2) D := by
  have hw : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℂ => mobiusExpression (ρ i.2)⁻¹ p.2) D :=
    contDiffOn_mobiusExpression (fun _ _ => contDiffOn_const) contDiff_snd.contDiffOn hD
  rcases i with ⟨x,g⟩
  cases x
  · exact W.ordinarySmooth.contDiffOn.comp hw (mapsTo_univ _ _)
  · exact W.relativeSmooth.contDiffOn.comp hw (mapsTo_univ _ _)

private theorem contDiffOn_complexMarkedAnchor {I : Set ℝ}
    {moving : ℝ → FreeGroup Bool →* SL(2,ℝ)} (hMove : ∀ g, SmoothMatrixEntries I (fun s => moving s g))
    {C : ℝ → SL(2,ℝ)} (hC : SmoothMatrixEntries I C)
    {D : Set (ℝ × ℂ)} (hI : MapsTo Prod.fst D I) (hD : ∀ p ∈ D, 0 < p.2.im)
    (i : MarkedWeightIndex) :
    ContDiffOn ℝ (⊤ : ℕ∞) (complexMarkedAnchor ρ moving C i) D := by
  let w (p : ℝ × ℂ) := mobiusExpression (ρ i.2)⁻¹ p.2
  have hw : ContDiffOn ℝ (⊤ : ℕ∞) w D :=
    contDiffOn_mobiusExpression (fun _ _ => contDiffOn_const) contDiff_snd.contDiffOn hD
  have hW (p : ℝ × ℂ) (hp : p ∈ D) : 0 < (w p).im :=
    mobiusExpression_im_pos _ (hD p hp)
  have hC' (i j : Fin 2) : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℂ => C p.1 i j) D :=
    (hC i j).comp contDiff_fst.contDiffOn hI
  have hA (j k : Fin 2) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℂ => moving p.1 i.2 j k) D :=
    (hMove i.2 j k).comp contDiff_fst.contDiffOn hI
  let u (p : ℝ × ℂ) := if i.1 then mobiusExpression (C p.1) (w p) else w p
  have hu : ContDiffOn ℝ (⊤ : ℕ∞) u D := by
    unfold u
    split_ifs
    · exact contDiffOn_mobiusExpression hC' hw hW
    · exact hw
  have hU (p : ℝ × ℂ) (hp : p ∈ D) : 0 < (u p).im := by
    unfold u
    split_ifs
    · exact mobiusExpression_im_pos _ (hW p hp)
    · exact hW p hp
  exact contDiffOn_mobiusExpression hA hu hU

/-- The averaged map is jointly smooth on its exact original open-point
domain, in the prescribed Euclidean coordinate expression. -/
theorem markedAveragePoint_smooth (W : RelativeMarkedWeights ρ K B H)
    (hF : LocallyFinite (fun i : MarkedWeightIndex => support (markedWeight W i)))
    {I : Set ℝ} {moving : ℝ → FreeGroup Bool →* SL(2,ℝ)}
    (hMove : ∀ g, SmoothMatrixEntries I (fun s => moving s g))
    {C : ℝ → SL(2,ℝ)} (hC : SmoothMatrixEntries I C) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℂ => planeExpression
        (markedAveragePoint W moving (fun t z => C t • z) hF p.1) p.2)
      (I ×ˢ (((↑) : ℍ → ℂ) '' markedAverageDomain W)) := by
  classical
  let motion (t : ℝ) (z : ℍ) := C t • z
  let Q : Set (ℝ × ℂ) := I ×ˢ (((↑) : ℍ → ℂ) '' markedAverageDomain W)
  intro p hp
  obtain ⟨z,hz,he⟩ := hp.2
  obtain ⟨V,hV,hFV⟩ := hF z
  obtain ⟨V',hVV,hOpen,hzV⟩ := mem_nhds_iff.mp hV
  let Q' := Q ∩ Prod.snd ⁻¹' (((↑) : ℍ → ℂ) '' V')
  have hVopen : IsOpen (((↑) : ℍ → ℂ) '' V') :=
    UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _ hOpen
  have hQ' : Q' ∈ 𝓝[Q] p := inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds ((hVopen.preimage continuous_snd).mem_nhds ⟨z,hzV,he⟩))
  have hp' : p ∈ Q' := ⟨hp,⟨z,hzV,he⟩⟩
  let S := hFV.toFinset
  let G (q : ℝ × ℂ) : RealMatrixTwo :=
    ∑ i ∈ S, complexMarkedWeight W i q.2 • complexHyperbolicShape (complexMarkedAnchor ρ moving C i q)
  have hIm (q : ℝ × ℂ) (hq : q ∈ Q') : 0 < q.2.im := by
    obtain ⟨w,_,hw⟩ := hq.1.2
    rw [← hw]
    exact w.im_pos
  have hI : MapsTo Prod.fst Q' I := fun _ h => h.1.1
  have hSum (i j : Fin 2) : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => G q i j) Q' := by
    simp only [G,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    apply ContDiffOn.sum
    intro a _
    have hA := contDiffOn_complexMarkedAnchor (ρ := ρ) hMove hC hI hIm a
    have hAI (q : ℝ × ℂ) (hq : q ∈ Q') :
        0 < (complexMarkedAnchor ρ moving C a q).im := by
      obtain ⟨w,_,hw⟩ := hq.1.2
      change (w : ℂ) = q.2 at hw
      have he' : q = (q.1,(w : ℂ)) := Prod.ext rfl hw.symm
      rw [he',complexMarkedAnchor_eq]
      exact (markedAnchor (ρ := ρ) moving motion q.1 a w).im_pos
    exact (contDiffOn_complexMarkedWeight W hIm a).mul
      (contDiffOn_complexHyperbolicShape_entries hA hAI i j)
  have hEq (q : ℝ × ℂ) (w : ℍ) (hQ : (w : ℂ) = q.2) (hw : w ∈ V') :
      G q = markedShapeSum W moving motion q.1 w := by
    change (∑ i ∈ S, complexMarkedWeight W i q.2 •
      complexHyperbolicShape (complexMarkedAnchor ρ moving C i q)) = _
    have hv : q = (q.1,(w : ℂ)) := Prod.ext rfl hQ.symm
    conv_lhs => rw [hv]
    simp only [complexMarkedWeight_eq,complexMarkedAnchor_eq,complexHyperbolicShape_eq]
    unfold markedShapeSum
    rw [finsum_eq_sum_of_support_subset _]
    intro i hi
    have hWeight : markedWeight W i w ≠ 0 := by
      intro hzero
      apply hi
      change markedWeight W i w • hyperbolicShape (markedAnchor (ρ := ρ) moving motion q.1 i w) = 0
      rw [hzero,zero_smul]
    exact hFV.mem_toFinset.mpr ⟨w,hWeight,hVV hw⟩
  have hG (q : ℝ × ℂ) (hq : q ∈ Q') : (G q).PosDef := by
    obtain ⟨w,hW,hqW⟩ := hq.1.2
    obtain ⟨v,hV,hqV⟩ := hq.2
    have hWV : w = v := UpperHalfPlane.coe_injective (hqW.trans hqV.symm)
    rw [hEq q w hqW (hWV.symm ▸ hV)]
    exact markedShapeSum_posDef W moving motion hF q.1 hW
  have hSmooth := contDiffOn_complexPointOfMatrix hSum hG
  have hE (q : ℝ × ℂ) (hq : q ∈ Q') :
      planeExpression (markedAveragePoint W moving motion hF q.1) q.2 = complexPointOfMatrix (G q) := by
    obtain ⟨w,hW,hqW⟩ := hq.1.2
    obtain ⟨v,hV,hqV⟩ := hq.2
    have hWV : w = v := UpperHalfPlane.coe_injective (hqW.trans hqV.symm)
    rw [hEq q w hqW (hWV.symm ▸ hV),complexPointOfMatrix_eq _ (markedShapeSum_posDef W moving motion hF q.1 hW)]
    rw [← hqW]
    unfold planeExpression
    have hwp : 0 < (w : ℂ).im := w.im_pos
    rw [dite_eq_left hwp]
    change (markedAveragePoint W moving motion hF q.1 w : ℂ) = _
    simp only [markedAveragePoint,dite_eq_left hW]
  exact ((hSmooth p hp').congr (fun q hq => hE q hq) (hE p hp')).mono_of_mem_nhdsWithin hQ'

#print axioms markedAveragePoint_smooth

end WP.V5.Stage1.MarkedPantsFamilyProposal
