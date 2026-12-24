import Papers.WP.Proof.Local.MarkedReference.Classical
import Papers.WP.Proof.Local.CoreMarking.Admissible
import Papers.WP.Proof.Geometry.ActualFiniteCutOriginalBordered

/-! The already registered ordinary marked-reference theorem applies
to the actual complete parent by taking the empty physical cut. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
open Set
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.DisjointCarriers

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Local.CoreCover WP.V5.Local.CoreMarking
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.FiniteCut
open WP.Geometry.HyperbolicModel.ConvexDomain (boundary imageDomain imageDomain_univ)
open WP.Geometry.HyperbolicCusps

private theorem emptyCut_open (Δ : Subgroup SL(2, ℝ)) [IsCancelSMul Δ ℍ] (z : ℍ) : z ∈ cutOpen Δ ∅ := by
  simp [cutOpen,upstairsCut,cutTrace]

private theorem emptyCut_simple (Δ : Subgroup SL(2, ℝ)) [IsCancelSMul Δ ℍ] :
    ∀ c ∈ (∅ : Finset (Classes.Primitive Δ)), Set.InjOn
      (WP.Geometry.HyperbolicModel.OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)) := by simp

private theorem emptyCut_disjoint (Δ : Subgroup SL(2, ℝ)) [IsCancelSMul Δ ℍ] :
    ∀ c ∈ (∅ : Finset (Classes.Primitive Δ)), ∀ d ∈ (∅ : Finset (Classes.Primitive Δ)),
      c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d) := by simp

/-- The genuine empty cut has the genus fixed by the original complete
area and actual number of cusps. The Euler characteristic is the
established topological finite-cut invariant. -/
theorem empty_cut_geometricGenus_of_area
    (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (hf : WP.Geometry.HyperbolicModel.OrbitSurface.area Δ univ ≠ ⊤)
    {g n : ℕ} (hCusp : Nat.card (ParabolicCuspClass Δ) = n)
    (hArea : (WP.Geometry.HyperbolicModel.OrbitSurface.area Δ univ).toReal =
      2 * Real.pi * (2 * (g : ℝ) + (n : ℝ) - 2)) (z : ℍ) :
    OriginalBD.geometricGenus Δ ∅ z (emptyCut_open Δ z) hf (emptyCut_simple Δ) (emptyCut_disjoint Δ) = g := by
  let Γ := pieceGroup Δ ∅ z
  let C := pieceDomain Δ ∅ z
  let hz := emptyCut_open Δ z
  let hs := emptyCut_simple Δ
  let hd := emptyCut_disjoint Δ
  let Y := OriginalBD.geometricGenus Δ ∅ z hz hf hs hd
  let χ := finiteCutBettiEuler Δ hf ∅ hs hd z hz
  have hB : boundary Γ C = ∅ := by
    have hE : C = univ := pieceDomain_empty Δ z
    rw [hE]
    simp [boundary,imageDomain_univ]
  have hEmpty : IsEmpty (boundary Γ C) := Set.isEmpty_coe_sort.mpr hB
  have : IsEmpty (ConnectedComponents (boundary Γ C)) :=
    ⟨fun c => by
      obtain ⟨p,_⟩ := ConnectedComponents.surjective_coe c
      exact isEmptyElim p⟩
  have hBcard : Nat.card (ConnectedComponents (boundary Γ C)) = 0 := Nat.card_of_isEmpty
  have hN : Nat.card (ParabolicCuspClass Γ) = n :=
    (empty_cut_cusp_count Δ z).trans hCusp
  have hEuler := OriginalBD.geometricGenus_euler Δ ∅ z hz hf hs hd
  change χ = (2 : ℤ) - 2 * (Y : ℤ) - Nat.card (ParabolicCuspClass Γ) -
    Nat.card (ConnectedComponents (boundary Γ C)) at hEuler
  rw [hN,hBcard] at hEuler
  simp only [Nat.cast_zero,sub_zero] at hEuler
  have hExact := congrArg ENNReal.toReal (empty_cut_canonical_area Δ z)
  have hGB : (WP.Geometry.HyperbolicModel.OrbitSurface.area Δ univ).toReal =
      (-2 * Real.pi) * (χ : ℝ) :=
    hExact.symm.trans (finiteCut_gauss_bonnet Δ hf ∅ hs hd z hz)
  rw [hArea] at hGB
  have hMul : (-2 * Real.pi) * (χ : ℝ) = (-2 * Real.pi) * (2 - 2 * (g : ℝ) - n) := by
    rw [← hGB]
    ring
  have hEq := mul_left_cancel₀ (mul_ne_zero (by norm_num : (-2 : ℝ) ≠ 0) Real.pi_ne_zero) hMul
  have hEu : (χ : ℝ) = 2 - 2 * (Y : ℝ) - n := by exact_mod_cast hEuler
  have hY : (Y : ℝ) = g := by linarith
  exact_mod_cast hY

private def emptyCoreBoundarySystem (Γ : SurfaceGroup) (hCore : coreDomain (Deck Γ) = univ) :
    BoundarySystem Γ 0 where
  axis i := Fin.elim0 i
  frontier i := Fin.elim0 i
  components := by
    constructor
    · intro i
      exact Fin.elim0 i
    · intro c
      obtain ⟨p,_⟩ := ConnectedComponents.surjective_coe c
      have hp := p.property
      change p.val ∈ projection Γ '' frontier (coreDomain (Deck Γ)) at hp
      simp only [hCore,frontier_univ,image_empty,mem_empty_iff_false] at hp
  trace_component i := Fin.elim0 i

/-- For the actual complete finite-area group, reuse the ordinary
oriented marking on the empty cut and transport its actual cusp labels.
The constructed representation has exactly the same full PSL subgroup. -/
theorem exists_original_complete_marked_representation
    (Γ R : CofiniteSurfaceGroup) (l : SL2Lift (Deck Γ.val))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (hf : WP.Geometry.HyperbolicModel.OrbitSurface.area l.group univ ≠ ⊤)
    {g n : ℕ} (P : PeripheralSystem R.val n) (Q : PeripheralSystem Γ.val n)
    (pants : ReferencePants R P g)
    (hCore : coreDomain (Deck Γ.val) = univ)
    (hCusp : Nat.card (ParabolicCuspClass l.group) = n)
    (hArea : (WP.Geometry.HyperbolicModel.OrbitSurface.area l.group univ).toReal =
      2 * Real.pi * (2 * (g : ℝ) + (n : ℝ) - 2)) :
    ∃ ρ : FN.MarkedRepresentation P, FN.markedImage ρ = Γ.val ∧
      ∀ i : Fin n, ∃ b : Deck Γ.val,
        ρ.val.hom (P.generator i) = (b : PSL2) * (Q.generator i : PSL2) * (b : PSL2)⁻¹ ∨
        ρ.val.hom (P.generator i) = (b : PSL2) * (Q.generator i : PSL2)⁻¹ * (b : PSL2)⁻¹ := by
  let z := UpperHalfPlane.I
  let B := emptyCoreBoundarySystem Γ.val hCore
  have hGroup : pieceGroup l.group ∅ z = l.group := pieceGroup_empty l.group z
  have hDomain : pieceDomain l.group ∅ z = coreDomain Γ.val.val.group :=
    (pieceDomain_empty l.group z).trans hCore.symm
  have hg := empty_cut_geometricGenus_of_area l.group hf hCusp hArea z
  obtain ⟨M⟩ := WP.V5.Local.MarkedReference.Classical.fixed_reference_marking Γ.val l l.group
    hf ∅ (emptyCut_simple l.group) (emptyCut_disjoint l.group) z (emptyCut_open l.group z)
    hGroup hDomain Q B R P pants hg
  have hCast (i : Fin n) : Fin.castAdd 0 i = i := Fin.ext rfl
  have hType (b : Deck R.val) : IsParabolicPSL (M.representation.hom b) ↔ IsParabolicPSL (b : PSL2) := by
    rw [M.cusp_classification,P.complete b]
    simp only [hCast,PowerClass]
  have hCofinite : IsCofinite
      (representationImage R M.representation M.representation_discrete
      M.representation_torsionFree) := M.represented_surface_eq.symm ▸ Γ.property
  let ρ : FN.MarkedRepresentation P :=
    ⟨M.representation,⟨M.representation_faithful,M.representation_discrete,
      M.representation_torsionFree,hCofinite,hType,M.hasGeometricMarking⟩⟩
  refine ⟨ρ,M.represented_surface_eq,fun i => ?_⟩
  have h := M.cusp_labels i
  rw [hCast] at h
  obtain ⟨b,hb | hb⟩ := h
  · refine ⟨b⁻¹,Or.inl ?_⟩
    have heq : (M.equivalence (P.generator i) : PSL2) =
        (b : PSL2)⁻¹ * (Q.generator i : PSL2) * (b : PSL2) := by
      rw [hb]
      push_cast
      group
    simpa only [ρ,CoreMarking.representation_apply,Subgroup.coe_inv,inv_inv] using heq
  · refine ⟨b⁻¹,Or.inr ?_⟩
    have heq : (M.equivalence (P.generator i) : PSL2) =
        (b : PSL2)⁻¹ * (Q.generator i : PSL2)⁻¹ * (b : PSL2) := by
      rw [hb]
      push_cast
      group
    simpa only [ρ,CoreMarking.representation_apply,Subgroup.coe_inv,inv_inv] using heq

/-- The exact raw homomorphism of a geometrically marked cofinite parent
is admissible once its actual based action retains the named cusp words. -/
theorem actual_cofinite_representation_admissible_of_marking_and_cusps
    (Γ R : CofiniteSurfaceGroup) {n : ℕ} (P : PeripheralSystem R.val n)
    (Q : PeripheralSystem Γ.val n) (hCore : coreDomain (Deck Γ.val) = univ)
    (ρ : FN.Representation R) (hInjective : Function.Injective ρ.hom)
    (hRange : ρ.hom.range = Deck Γ.val) (hMarking : HasGeometricMarking R ρ)
    (hCusp : ∀ i : Fin n, ∃ b : Deck Γ.val,
      ρ.hom (P.generator i) = (b : PSL2) * (Q.generator i : PSL2) * (b : PSL2)⁻¹ ∨
      ρ.hom (P.generator i) = (b : PSL2) * (Q.generator i : PSL2)⁻¹ * (b : PSL2)⁻¹) :
    FN.Admissible P ρ := by
  let f : Deck R.val →* Deck Γ.val := ρ.hom.codRestrict (Deck Γ.val) fun x =>
    hRange ▸ (show ρ.hom x ∈ ρ.hom.range from ⟨x,rfl⟩)
  have hInj : Function.Injective f := fun x y he => hInjective (congrArg Subtype.val he)
  have hSurj : Function.Surjective f := by
    intro b
    obtain ⟨x,hx⟩ := (hRange.symm ▸ b.property : b.val ∈ ρ.hom.range)
    exact ⟨x,Subtype.ext hx⟩
  let E : Deck R.val ≃* Deck Γ.val := MulEquiv.ofBijective f ⟨hInj,hSurj⟩
  obtain ⟨H,hH,hDeck⟩ := hMarking
  let M : CoreMarking R Γ.val (a := n) (k := 0) P Q (emptyCoreBoundarySystem Γ.val hCore) := {
    equivalence := E
    plane := H
    oriented := hH
    equivariant := hDeck
    cusp_labels := fun i => by
      have hi : Fin.castAdd 0 i = i := Fin.ext rfl
      rw [hi]
      obtain ⟨b,hb | hb⟩ := hCusp i
      · refine ⟨b⁻¹,Or.inl (Subtype.ext ?_)⟩
        change (Q.generator i : PSL2) =
          (b : PSL2)⁻¹ * ρ.hom (P.generator i) * ((b : PSL2)⁻¹)⁻¹
        rw [hb]
        group
      · refine ⟨b⁻¹,Or.inr (Subtype.ext ?_)⟩
        change (Q.generator i : PSL2) =
          (b : PSL2)⁻¹ * (ρ.hom (P.generator i))⁻¹ * ((b : PSL2)⁻¹)⁻¹
        rw [hb]
        group
    boundary_labels := fun i => Fin.elim0 i }
  have hRep : M.representation = ρ := by
    cases ρ
    congr
  have hType (b : Deck R.val) :
      IsParabolicPSL (M.representation.hom b) ↔ IsParabolicPSL (b : PSL2) := by
    rw [M.cusp_classification,P.complete b]
    have hi (i : Fin n) : Fin.castAdd 0 i = i := Fin.ext rfl
    simp only [hi,PowerClass]
  have hCofinite : IsCofinite
      (representationImage R M.representation M.representation_discrete
      M.representation_torsionFree) := M.represented_surface_eq.symm ▸ Γ.property
  rw [← hRep]
  exact ⟨M.representation_faithful,M.representation_discrete,M.representation_torsionFree,
    hCofinite,hType,M.hasGeometricMarking⟩

end WP.V5.Stage1.DisjointCarriers
