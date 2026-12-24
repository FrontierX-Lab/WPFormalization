import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualSingleCuffSeamChart
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualRetainedCuspRayLimit

/-! Specify which actual outer end of each retained shore is read by
the positive puncture before sewing the four-ended chart. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

open Set Function _root_.Topology
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.BoundaryRelabelProposal

open WP.External.PantsCluster
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain
open FiniteCut.MarkedCut FiniteCut.GlobalFactory FiniteCut.RegionCompletion
open FiniteCut.OriginalBD FiniteCut.PhysicalCuspLabels FiniteCut.CuspPush
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicCusps.PushIn WP.Topology.CanonicalOrientableBoundary WP.Topology.RetainedPantsChart

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable {n r k : ℕ} (κ : Fin r → Classes.Primitive Δ) (hi : Injective κ)
variable (hs : ∀ i, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ i)).axis)
  (Ico 0 (Classes.length Δ (κ i))))
variable (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)))
variable (hf : OrbitSurface.area Δ univ ≠ ⊤) (β : Fin n ≃ ParabolicCuspClass Δ) (ι : Fin k ↪ Fin r)

local notation "F" => orderedCut Δ κ
local notation "hS" => orderedCut_simple Δ κ hs
local notation "hD" => orderedCut_disjoint Δ κ hd
local notation "D" => cutData Δ κ hi hs hd hf β
local notation "α" => componentEquiv Δ κ hi hs hd hf β
local notation "K" => orderedCut Δ (κ ∘ ι)
local notation "η" => componentEquiv Δ (κ ∘ ι) (hi.comp ι.injective) (fun i => hs (ι i))
  (fun i j h => hd (ι i) (ι j) (ι.injective.ne h)) hf β
local notation "Slabel" => markedSideEquiv Δ κ hi hs hd
local notation "parent" => nativeOrderedParentLabel Δ κ hi hs hd hf β ι
local notation "V" j:max => sideVertex Δ κ hi hs hd j
local notation "zAt" j:max => lift Δ F (V j)
local notation "hzAt" j:max => lift_mem Δ F (V j)
local notation "child" j:max => (Slabel).symm j
local notation "cutCuff" j:max => (child j).2
local notation "vAt" j:max => (D).edgeVertex j
local notation "cuffLoop" e:max => Classes.trace Δ (κ e)
local notation "W" e:max => componentImage Δ K ((η).symm (parent (vAt (e,0))))
local notation "Ω" j:max => ambientComponentImage Δ F (zAt j)
local notation "shore" j:max => (Subtype.val ⁻¹' closure (Ω j) : Set (W (j).1))

private def reverseRetainedPantsDisk : TwicePuncturedDisk ≃ₜ TwicePuncturedDisk :=
  (Homeomorph.neg ℂ).subtype (fun z => by
    change (‖z‖ ≤ 1 ∧ z ≠ (1/2 : ℂ) ∧ z ≠ -(1/2 : ℂ)) ↔
      (‖-z‖ ≤ 1 ∧ -z ≠ (1/2 : ℂ) ∧ -z ≠ -(1/2 : ℂ))
    simp only [norm_neg,ne_eq,neg_eq_iff_eq_neg,neg_neg]
    tauto)

private theorem reverseRetainedPantsDisk_val (z : TwicePuncturedDisk) :
    (reverseRetainedPantsDisk z).val = -z.val := rfl

local notation "M" j:max => markedIndex Δ F (zAt j)
local notation "Ke" j:max => finiteCutCompactCore Δ F (zAt j) (hzAt j)
local notation "m" j:max => markedCircleMap Δ F hS hD (zAt j) (hzAt j) hf

/-- The two specific native puncture necks are retained as the literal
complete inverse fibres of the two deleted model points. -/
def orderedPantsShoreChosenEndReadoutWithRays (e : Fin r) (b : Fin 2)
    (positive negative : M (e,b))
    (E : (shore (e,b)) ≃ₜ TwicePuncturedDisk) : Prop :=
    ∃ (J : actualRetainedPantsSet Δ F (zAt (e,b)) (cutCuff (e,b)) ≃ₜ (shore (e,b)))
      (f : C(Ke (e,b),ℂ))
      (P : Space (pieceGroup Δ F (zAt (e,b))) (pieceDomain Δ F (zAt (e,b))) ≃ₜ
        ↥((neckSet Δ F (zAt (e,b)) (hzAt (e,b)) hf hS hD)ᶜ)),
      (∀ p, (J p).val.val = closedPieceAmbientMap Δ F (zAt (e,b)) p.val) ∧
      (∀ p, (E (J p)).val = f (P p.val).val) ∧
      (∀ p, f p = (1/2 : ℂ) ↔ p ∈ range (fun u => (m (e,b)) ⟨positive,u⟩)) ∧
      (∀ p, f p = -(1/2 : ℂ) ↔ p ∈ range (fun u => (m (e,b)) ⟨negative,u⟩)) ∧
      (∀ p ∈ boundary (pieceGroup Δ F (zAt (e,b))) (pieceDomain Δ F (zAt (e,b))), (P p).val.val = p) ∧
      ∀ c, ∀ r : AddCircle (cuspClassShift (pieceGroup Δ F (zAt (e,b))) c) ×
          Ici (cuspCutHeight (cuspClassShift (pieceGroup Δ F (zAt (e,b))) c)
            (outerDepth Δ F (zAt (e,b)) (hzAt (e,b)))),
        (P (outerTailPoint Δ F (zAt (e,b)) (hzAt (e,b)) c r)).val.val.val =
          actualCylinderInclusion (pieceGroup Δ F (zAt (e,b)))
            (cuspClassPrimitive (pieceGroup Δ F (zAt (e,b))) c).val
            (cuspClassFrame (pieceGroup Δ F (zAt (e,b))) c)
            (cuspClassShift (pieceGroup Δ F (zAt (e,b))) c)
            (cuspClassFrame_form (pieceGroup Δ F (zAt (e,b))) c)
            (r.1, heightCompress
              (cuspCutHeight (cuspClassShift (pieceGroup Δ F (zAt (e,b))) c)
                (outerDepth Δ F (zAt (e,b)) (hzAt (e,b))))
              (cuspCutHeight (cuspClassShift (pieceGroup Δ F (zAt (e,b))) c)
                (finiteCutCoreDepth Δ F (zAt (e,b)) (hzAt (e,b)))) r.2.val)

/-- Either of the two original ends outside the retained seam may be
specified as the positive deleted point in the actual disk chart. -/
theorem actual_ordered_pants_shore_chart_with_chosen_end_limits
    (e : Fin r) (hOmit : ∀ j : Fin r, j ∉ range ι ↔ j = e)
    (hNe : (vAt (e,0)) ≠ (vAt (e,1)))
    (hPants : ∀ a : Fin (D).components, (D).genus a = 0 ∧ (D).boundaryCount a = 3)
    (b : Fin 2) (positive : M (e,b)) (hPositive : positive ≠ Sum.inl (cutCuff (e,b))) :
    ∃ (E : (shore (e,b)) ≃ₜ TwicePuncturedDisk) (negative : M (e,b)),
      negative ≠ positive ∧ negative ≠ Sum.inl (cutCuff (e,b)) ∧
      (∀ p, p.val.val ∈ cuffLoop e ↔ ‖(E p).val‖ = 1) ∧
      orderedPantsShoreChosenEndReadoutWithRays Δ κ hi hs hd hf β ι e b positive negative E := by
  obtain ⟨E,hE,L,j,J,f,P,hJ,hJP,hF,hPlus,hMinus,hFixed,hTail⟩ :=
    actual_ordered_pants_shore_chart_with_end_limits Δ κ hi hs hd hf β ι e hOmit hNe hPants b
  have hOther : L.symm positive ≠ j := fun h => hPositive ((L.apply_symm_apply positive).symm.trans ((congrArg L h).trans hJ))
  rcases (ne_iff_otherBoundary j (L.symm positive)).mp hOther with hp | hp
  · have h := (L.apply_symm_apply positive).symm.trans (congrArg L hp)
    subst positive
    refine ⟨E,L (lastBoundary j),?_,?_,hE,J,f,P,hJP,hF,hPlus,hMinus,hFixed,hTail⟩
    · exact L.injective.ne (otherBoundaries_ne j).symm
    · rw [←hJ]
      exact L.injective.ne (lastBoundary_ne j)
  · have h := (L.apply_symm_apply positive).symm.trans (congrArg L hp)
    subst positive
    let E' := E.trans reverseRetainedPantsDisk
    let f' : C(Ke (e,b),ℂ) := ⟨fun p => -f p,f.continuous.neg⟩
    refine ⟨E',L (nextBoundary j),?_,?_,?_,J,f',P,hJP,?_,?_,?_,hFixed,hTail⟩
    · exact L.injective.ne (otherBoundaries_ne j)
    · rw [←hJ]
      exact L.injective.ne (nextBoundary_ne j)
    · intro p
      change p.val.val ∈ cuffLoop e ↔ ‖(reverseRetainedPantsDisk (E p)).val‖ = 1
      rw [reverseRetainedPantsDisk_val,norm_neg]
      exact hE p
    · intro p
      change (reverseRetainedPantsDisk (E (J p))).val = -f (P p.val).val
      rw [reverseRetainedPantsDisk_val,hF]
    · intro p
      change -f p = (1/2 : ℂ) ↔ _
      rw [neg_eq_iff_eq_neg]
      exact hMinus p
    · intro p
      change -f p = -(1/2 : ℂ) ↔ _
      rw [neg_inj]
      exact hPlus p

/-- The exact ordered four-ended chart reads any selected end of each
original shore at the two positive model punctures. -/
theorem actual_ordered_cuff_normalized_seam_chart_with_chosen_end_limits
    (e : Fin r) (hOmit : ∀ j : Fin r, j ∉ range ι ↔ j = e)
    (hNe : (vAt (e,0)) ≠ (vAt (e,1)))
    (hPants : ∀ a : Fin (D).components, (D).genus a = 0 ∧ (D).boundaryCount a = 3)
    (p₀ : M (e,0)) (p₁ : M (e,1))
    (hp₀ : p₀ ≠ Sum.inl (cutCuff (e,0))) (hp₁ : p₁ ≠ Sum.inl (cutCuff (e,1))) :
    ∃ (E : (W e) ≃ₜ fourEndedUnitPlane) (E₀ : (shore (e,0)) ≃ₜ TwicePuncturedDisk)
      (E₁ : (shore (e,1)) ≃ₜ TwicePuncturedDisk) (J₀ J₁ : ℂ ≃ₜ ℂ)
      (n₀ : M (e,0)) (n₁ : M (e,1)),
      (∀ p : W e, p.val ∈ cuffLoop e ↔ ‖(E p).val‖ = 1) ∧
      orderedPantsShoreChosenEndReadoutWithRays Δ κ hi hs hd hf β ι e 0 p₀ n₀ E₀ ∧
      orderedPantsShoreChosenEndReadoutWithRays Δ κ hi hs hd hf β ι e 1 p₁ n₁ E₁ ∧
      J₀ (1/2) = 2/3 ∧ J₀ (-(1/2)) = -2/3 ∧
      J₁ (1/2) = 0 ∧ J₁ (-(1/2)) = 1/2 ∧
      (∀ p : (shore (e,0)), (E p.val).val = J₀ (E₀ p).val) ∧
      ∀ p : (shore (e,1)), (E p.val).val = (‖J₁ (E₁ p).val‖⁻¹)^2 • J₁ (E₁ p).val := by
  obtain ⟨E₀,n₀,_,_,hE₀,hM₀⟩ := actual_ordered_pants_shore_chart_with_chosen_end_limits Δ κ hi hs hd hf β ι
    e hOmit hNe hPants 0 p₀ hp₀
  obtain ⟨E₁,n₁,_,_,hE₁,hM₁⟩ := actual_ordered_pants_shore_chart_with_chosen_end_limits Δ κ hi hs hd hf β ι
    e hOmit hNe hPants 1 p₁ hp₁
  obtain ⟨E,J₀,J₁,hE,hI₀,hI₁,hO₀,hO₁,hRead₀,hRead₁⟩ :=
    actual_ordered_cuff_normalized_seam_chart_from_shores Δ κ hi hs hd hf β ι e hOmit hNe E₀ E₁ hE₀ hE₁
  exact ⟨E,E₀,E₁,J₀,J₁,n₀,n₁,hE,hM₀,hM₁,hI₀,hI₁,hO₀,hO₁,hRead₀,hRead₁⟩

#print axioms actual_ordered_pants_shore_chart_with_chosen_end_limits
#print axioms actual_ordered_cuff_normalized_seam_chart_with_chosen_end_limits

end WP.V5.BoundaryRelabelProposal
