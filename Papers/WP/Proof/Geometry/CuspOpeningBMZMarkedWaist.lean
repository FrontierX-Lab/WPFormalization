import Papers.WP.Proof.Geometry.CuspOpeningBMZRegions
import Papers.WP.Proof.Geometry.CuspOpeningBoundaryPeriod
import Papers.WP.Proof.Local.BorderedWP.Representations

/-! The physical positive marked boundary has the axis appearing in
the local BMZ formula, in its normalized length frame. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000

open Set
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.CuspOpening

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Local.BasedCarrier WP.V5.Local.BorderedWP
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicModel.Axial.Uniqueness

set_option maxHeartbeats 150000 in
/-- The real marked generator of an opened geodesic boundary can be
normalized to the same matrix action as the BMZ local boundary model.
The coherent SL sign does not change the resulting action. -/
private theorem bmz_boundary_frame_of_physical_length (A : SL(2,ℝ)) (L : ℝ)
    (hA : 2 < |Matrix.trace A.val|) (hL : 0 < L) (hLength : translationLength A = L) :
    ∃ C : SL(2,ℝ), ∀ z : ℍ,
      C • (A • (C⁻¹ • z)) = openingMatrix (openingStrength L) • z := by
  let B := openingMatrix (openingStrength L)
  have hB : 2 < |Matrix.trace B.val| := openingMatrix_hyperbolic (openingStrength_pos hL)
  have hLA : traceLength A = L := (translationLength_eq_traceLength A hA).symm.trans hLength
  have hLB : traceLength B = L :=
    (translationLength_eq_traceLength B hB).symm.trans (openingMatrix_translationLength hL)
  let P := conjugator A hA
  let Q := conjugator B hB
  have hAS (z : ℍ) : A • z = (P*diagonal L*P⁻¹) • z := by
    have hDA := congrArg (fun t : ℝ => P*diagonal t*P⁻¹) hLA
    rcases conjugator_spec A hA with h|h
    · exact congrArg (fun M : SL(2,ℝ) => M • z) (h.trans hDA)
    · have h' : A = -(P*diagonal L*P⁻¹) := h.trans (congrArg Neg.neg hDA)
      exact (congrArg (fun M : SL(2,ℝ) => M • z) h').trans (UpperHalfPlane.neg_smul (P*diagonal L*P⁻¹) z)
  have hBS (z : ℍ) : B • z = (Q*diagonal L*Q⁻¹) • z := by
    have hDB := congrArg (fun t : ℝ => Q*diagonal t*Q⁻¹) hLB
    rcases conjugator_spec B hB with h|h
    · exact congrArg (fun M : SL(2,ℝ) => M • z) (h.trans hDB)
    · have h' : B = -(Q*diagonal L*Q⁻¹) := h.trans (congrArg Neg.neg hDB)
      exact (congrArg (fun M : SL(2,ℝ) => M • z) h').trans (UpperHalfPlane.neg_smul (Q*diagonal L*Q⁻¹) z)
  let C := Q*P⁻¹
  have hConj : C*(P*diagonal L*P⁻¹)*C⁻¹ = Q*diagonal L*Q⁻¹ := by
    dsimp only [C]
    group
  refine ⟨C,fun z => ?_⟩
  change C • (A • (C⁻¹ • z)) = B • z
  calc
    _ = (C*(P*diagonal L*P⁻¹)*C⁻¹) • z := by
      simp only [mul_smul]
      exact congrArg (fun w : ℍ => C • w) (by simpa only [mul_smul] using hAS (C⁻¹ • z))
    _ = (Q*diagonal L*Q⁻¹) • z := congrArg (fun M : SL(2,ℝ) => M • z) hConj
    _ = B • z := (hBS z).symm

/-- Normalize a chosen physical labelled boundary of an actual positive
WP representation. Its complete original axis and normalized closed
waist are identified by a single isometry of the universal cover. -/
theorem bmz_frame_of_original_marked_waist {R : CofiniteSurfaceGroup} {n : ℕ}
    {P : PeripheralSystem R.val n} {L : Fin n → ℝ} (ρ : MarkedRepresentation P L)
    (i : Fin n) (hi : 0 < L i) :
    let d := openingStrength (L i)
    let a := ρ.val.hom (P.generator i)
    let B := openingMatrix d
    ∃ F : SL(2,ℝ),
      (∀ z : ℍ, F • (a • (F⁻¹ • z)) = B • z) ∧
      (fun z : ℍ => F • z) '' axisSet a =
        range (hyperbolicAxis B (openingMatrix_hyperbolic (openingStrength_pos hi))) ∧
      (fun z : ℍ => F • z) '' axisSet a ⊆
        (fun z : ℍ => F • z) '' frontier (CoreCover.coreDomain ρ.val.hom.range) := by
  intro d a B
  obtain ⟨A,hA⟩ := QuotientGroup.mk_surjective a
  have hAx : 2 < |Matrix.trace A.val| :=
    (isAxial_mk_iff A).mp (hA.symm ▸ ρ.property.boundary_axial i hi)
  have hLength : translationLength A = L i := by
    change physicalLength (QuotientGroup.mk A : PSL2) = L i
    rw [hA]
    exact ρ.property.boundary_length i hi
  obtain ⟨F,hF⟩ := bmz_boundary_frame_of_physical_length A (L i) hAx hi hLength
  have hAct (z : ℍ) : F • (a • (F⁻¹ • z)) = B • z := by
    rw [←hA]
    exact hF z
  refine ⟨F,hAct,?_,image_mono (ρ.property.boundary_frontier i hi)⟩
  have hB : 2 < |Matrix.trace B.val| := openingMatrix_hyperbolic (openingStrength_pos hi)
  have hLengthB : translationLength B = L i := openingMatrix_translationLength hi
  have hTransport (z : ℍ) : z ∈ axisSet a ↔
      F • z ∈ range (hyperbolicAxis B hB) := by
    have hZ := hAct (F • z)
    rw [inv_smul_smul] at hZ
    rw [←hyperbolic_minimum_iff B hB]
    change dist z (a • z) = physicalLength a ↔ _
    rw [ρ.property.boundary_length i hi,hLengthB,←hZ,(isometry_smul ℍ F).dist_eq]
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact (hTransport w).mp hw
  · intro hz
    let w := F⁻¹ • z
    have he : F • w = z := smul_inv_smul _ _
    exact ⟨w,(hTransport w).mpr (he.symm ▸ hz),he⟩


/-- In the same coherently lifted actual marked quotient, the full
specified boundary curve has representatives in the open normalized
height region of the local cutoff. The physical boundary period
comes from the representation's own labelled peripheral class. -/
theorem bmz_marked_waist_projection_in_cutoff_height {R : CofiniteSurfaceGroup} {n : ℕ}
    {P : PeripheralSystem R.val n} {L : Fin n → ℝ} (ρ : MarkedRepresentation P L)
    (i : Fin n) (hi : 0 < L i) (l : SL2Lift (Deck (markedImage ρ))) (Y : ℝ)
    (h1 : openingStrength (L i) ≤ 1)
    (hDR : openingStrength (L i)*openingAxisRadius (openingStrength (L i)) ≤ 1/4)
    (hY : Y < openingRibHeight (openingStrength (L i))) :
    ∃ F : SL(2,ℝ),
      let Δ := l.group.map (MulAut.conj F).toMonoidHom
      let U : Set ℍ := {z | Y < z.im}
      IsOpen U ∧
      WP.Geometry.HyperbolicModel.OrbitSurface.projection Δ ''
          ((fun z : ℍ => F • z) '' axisSet (ρ.val.hom (P.generator i))) ⊆
        WP.Geometry.HyperbolicModel.OrbitSurface.projection Δ '' U := by
  let d := openingStrength (L i)
  have hd : 0 < d := openingStrength_pos hi
  let a := ρ.val.hom (P.generator i)
  obtain ⟨F,hAct,hAxis,_⟩ := bmz_frame_of_original_marked_waist ρ i hi
  let Δ := l.group.map (MulAut.conj F).toMonoidHom
  let π := WP.Geometry.HyperbolicModel.OrbitSurface.projection Δ
  let k : Deck (markedImage ρ) := ⟨a,⟨P.generator i,rfl⟩⟩
  let δ := l.equivalence.symm k
  have hLift : (QuotientGroup.mk (δ : SL(2,ℝ)) : PSL2) = a :=
    (l.projects δ).trans (congrArg Subtype.val (l.equivalence.apply_symm_apply k))
  have hGroup : F*(δ : SL(2,ℝ))*F⁻¹ ∈ Δ := ⟨δ.val,δ.property,rfl⟩
  have hPeriod (z : ℍ) : π (openingMatrix d • z) = π z := by
    have hMove : (F*(δ : SL(2,ℝ))*F⁻¹) • z = openingMatrix d • z := by
      simp only [mul_smul]
      change F • ((QuotientGroup.mk (δ : SL(2,ℝ)) : PSL2) • (F⁻¹ • z)) = _
      rw [hLift]
      exact hAct z
    rw [←hMove]
    exact WP.Geometry.HyperbolicModel.OrbitSurface.projection_smul Δ ⟨_,hGroup⟩ z
  refine ⟨F,isOpen_lt continuous_const UpperHalfPlane.continuous_im,?_⟩
  change π '' ((fun z : ℍ => F • z) '' axisSet a) ⊆ π '' {z : ℍ | Y < z.im}
  have hAxis' : (fun z : ℍ => F • z) '' axisSet a =
      range (hyperbolicAxis (openingMatrix d) (openingMatrix_hyperbolic hd)) := hAxis
  rw [hAxis',←opening_axis_cropped_segment_projects_full_of_period Δ hd h1 hDR hPeriod]
  exact image_mono (fun z hz => hY.trans_le (opening_axis_segment_above_rib hd z hz.1 hz.2))

end WP.V5.CuspOpening
