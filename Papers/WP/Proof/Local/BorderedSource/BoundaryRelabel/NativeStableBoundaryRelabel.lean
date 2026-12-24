import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.NativeGeometricFourEndedSwapMeasure
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.NativeCuspSlideFrameConversion
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.MeasuredCuspSlideIncidenceFrames
import Papers.WP.Proof.Geometry.NativeQuotientGeometry.Complete

/-! Relative native four-ended changes and the actual same-pants exchange
give all original stable boundary permutations with their WP measure. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

open Set Function _root_.Topology MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.Statements WP.V5.Local.MarkedReference
open WP.V5.Spectral.ActualCuspCountProof WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut FiniteCut.GlobalFactory
open WP.Geometry.HyperbolicCusps

private theorem exists_fin_embedding_omitting_one {r : ℕ} (e : Fin r) :
    ∃ (k : ℕ) (ι : Fin k ↪ Fin r), ∀ j : Fin r, j ∉ range ι ↔ j = e := by
  have h : (r-1)+1 = r := Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.zero_lt_of_lt e.isLt))
  let E := finCongr h
  let a := E.symm e
  let ι := a.succAboveEmb.trans E.toEmbedding
  refine ⟨r-1,ι,fun j => ⟨?_,?_⟩⟩
  · intro hj
    by_contra hne
    obtain ⟨i,hi⟩ := Fin.exists_succAbove_eq (E.symm.injective.ne hne)
    exact hj ⟨i,(congrArg E hi).trans (E.apply_symm_apply j)⟩
  · intro he
    rintro ⟨i,hi⟩
    have hh : E (a.succAbove i) = e := hi.trans he
    exact Fin.succAbove_ne a i (E.injective (hh.trans (E.apply_symm_apply e).symm))

private theorem cutData_eq_of_classes (Δ : Subgroup SL(2,ℝ))
    [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] {r n : ℕ}
    (κ κ' : Fin r → Classes.Primitive Δ) (h : κ = κ')
    (hi : Injective κ) (hi' : Injective κ')
    (hs : ∀ i, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ i)).axis)
      (Ico 0 (Classes.length Δ (κ i))))
    (hs' : ∀ i, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ' i)).axis)
      (Ico 0 (Classes.length Δ (κ' i))))
    (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)))
    (hd' : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ' i)) (Classes.trace Δ (κ' j)))
    (hf : OrbitSurface.area Δ univ ≠ ⊤) (β : Fin n ≃ ParabolicCuspClass Δ) :
    cutData Δ κ hi hs hd hf β = cutData Δ κ' hi' hs' hd' hf β := by
  subst κ'
  rfl

private theorem multicurveIncidence_cast {n r : ℕ} {D E : MulticurveCutData n r}
    (h : D = E) (x : Slot n r) :
    (finCongr (congrArg MulticurveCutData.components h)) (multicurveIncidence D x) =
      multicurveIncidence E x := by
  subst E
  rfl

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W : ClassicalWPSource SB) (J : ClassicalBorderedSlices W)
  {g n : ℕ} (st : Stable g n)

local notation "R" => (W.typeData g n st).reference
local notation "P" => (W.typeData g n st).referencePeripheral
local notation "r" => pantsDimension g n
local notation "D₀" => (W.typeData g n st).pants
local notation "native" l:max D:max => originalReferencePantsNativeDescriptor l D

include J in
/-- Exchange two specified exterior physical slots and retain the exact
whole original incidence and every original marked boundary-length measure. -/
theorem original_native_measured_slot_exchange_with_frames
    (l : SL2Lift (Deck (W.typeData g n st).reference.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (D : ReferencePants R P g)
    (u : Fin (native l D).components ≃ Fin (native l D₀).components)
    (s : Fin r → Bool) (b : Incidence n r (Fin (native l D₀).components))
    (e : Fin r) (p q : Slot n r)
    (hp : ∀ j : Fin 2, p ≠ .inr (e,j)) (hq : ∀ j : Fin 2, q ≠ .inr (e,j))
    (hNe : u ((native l D).edgeVertex (e,0)) ≠ u ((native l D).edgeVertex (e,1)))
    (hP : u (multicurveIncidence (native l D) p) = u ((native l D).edgeVertex (e,0)))
    (hQ : u (multicurveIncidence (native l D) q) = u ((native l D).edgeVertex (e,1)))
    (hInc : ∀ x, b x = (u ∘ multicurveIncidence (native l D))
      (Equiv.swap p q (pantsSlotFrame s x))) :
    ∃ (E : ReferencePants R P g) (v : Fin (native l E).components ≃ Fin (native l D₀).components)
      (t : Fin r → Bool),
      reorientPantsIncidence (v ∘ multicurveIncidence (native l E)) t = b ∧
      ∀ (L : Fin n → ℝ) (C₀ : MeasurablePhysicalFNCoordinates D L),
        ∃ C₁ : MeasurablePhysicalFNCoordinates E L, C₀.measure = C₁.measure := by
  classical
  let C := actualReferencePantsCut R l P D
  let hf := actual_reference_native_finite_area R l
  let β := peripheralCuspClassEquiv (R).val l P
  obtain ⟨k,ι,hOmit⟩ := exists_fin_embedding_omitting_one e
  have hNe' : (native l D).edgeVertex (e,0) ≠ (native l D).edgeVertex (e,1) :=
    fun he => hNe (congrArg u he)
  have hP' : multicurveIncidence (native l D) p = (native l D).edgeVertex (e,0) :=
    u.injective hP
  have hQ' : multicurveIncidence (native l D) q = (native l D).edgeVertex (e,1) :=
    u.injective hQ
  have hPants (v : Fin (native l D).components) :
      (native l D).genus v = 0 ∧ (native l D).boundaryCount v = 3 := by
    have h := actual_pants_cut_boundaryCount_eq_three l.group C.classes C.injective C.simple C.disjoint
      hf β st rfl C.component_count C.component_topology v
    exact ⟨h.2,h.1⟩
  obtain ⟨S⟩ := nonempty_original_native_geometric_four_ended_swap l.group C.classes
    C.injective C.simple C.disjoint hf β ι e hOmit hNe' hPants p q hp hq hP' hQ'
  obtain ⟨E,hE,hMeasure⟩ := original_measured_reference_of_native_geometric_swap W st J l D ι
    e hOmit hNe' hPants p q S
  let C' := actualReferencePantsCut R l P E
  let D' := cutData l.group S.classes S.injective S.simple S.disjoint hf β
  have hCut : native l E = D' := cutData_eq_of_classes l.group C'.classes S.classes hE
    C'.injective S.injective C'.simple S.simple C'.disjoint S.disjoint hf β
  let T : Fin (native l E).components ≃ Fin D'.components :=
    finCongr (congrArg MulticurveCutData.components hCut)
  let t' : Fin r → Bool := fun j => if j = e then S.reverseWaist else false
  let t : Fin r → Bool := fun i => s i != t' i
  let v := T.trans (S.vertexEquiv.symm.trans u)
  refine ⟨E,v,t,?_,hMeasure⟩
  funext x
  rw [reorientPantsIncidence_eq_comp]
  change u (S.vertexEquiv.symm (T (multicurveIncidence (native l E) (pantsSlotFrame t x)))) = b x
  rw [multicurveIncidence_cast hCut]
  have hS := S.incidence (pantsSlotFrame s x)
  rw [reorientPantsIncidence_eq_comp,pantsSlotFrame_comp] at hS
  change S.vertexEquiv (multicurveIncidence (native l D) (Equiv.swap p q (pantsSlotFrame s x))) =
    multicurveIncidence D' (pantsSlotFrame t x) at hS
  rw [←hS,S.vertexEquiv.symm_apply_apply]
  exact (hInc x).symm

include J in
/-- One specified native cusp slide preserves every original marked
length-face measure and carries the exact whole ordered incidence. -/
theorem original_native_measured_cusp_slide_with_frames
    (l : SL2Lift (Deck (W.typeData g n st).reference.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (D : ReferencePants R P g)
    (u : Fin (native l D).components ≃ Fin (native l D₀).components)
    (s : Fin r → Bool) (b : Incidence n r (Fin (native l D₀).components))
    (h : cuspSlide (reorientPantsIncidence (u ∘ multicurveIncidence (native l D)) s) b) :
    ∃ (E : ReferencePants R P g) (v : Fin (native l E).components ≃ Fin (native l D₀).components)
      (t : Fin r → Bool),
      reorientPantsIncidence (v ∘ multicurveIncidence (native l E)) t = b ∧
      ∀ (L : Fin n → ℝ) (C₀ : MeasurablePhysicalFNCoordinates D L),
        ∃ C₁ : MeasurablePhysicalFNCoordinates E L, C₀.measure = C₁.measure := by
  obtain ⟨e,p,q,hp,hq,hNe,hP,hQ,hInc⟩ :=
    cuspSlide_in_original_physical_slots (u ∘ multicurveIncidence (native l D)) s b h
  exact original_native_measured_slot_exchange_with_frames W J st l D u s b
    e p q hp hq hNe hP hQ hInc

/-- All stable permutations preserve the original marked quotient
measure and the represented group on the frozen mixed WP slice. -/
theorem native_stable_boundary_relabel : StableBoundaryRelabelTarget W J g n st := by
  classical
  obtain ⟨m,hm⟩ := WP.V5.Stage1.CoherentLift.Classical.exists_real_lifting_hom
    (Deck (R).val) (R).val.property.2
  let l := liftFromHom (Deck (R).val) m hm
  let : IsCancelSMul (Deck (R).val) ℍ :=
    native_free_of_torsionFree (Deck (R).val) (R).val.property.2
  let : DiscreteTopology l.group := lift_discrete (Deck (R).val) l
  let : IsCancelSMul l.group ℍ := lift_free (Deck (R).val) l
  exact original_stable_boundary_relabel_of_measured_cusp_slides_with_frames W J st l
    (original_native_measured_cusp_slide_with_frames W J st l)

#print axioms original_native_measured_cusp_slide_with_frames
#print axioms native_stable_boundary_relabel

end WP.V5.BoundaryRelabelProposal
