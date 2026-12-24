import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OpeningFinitePeripheralSigns
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.TotalOpeningTrial

/-! Continuous reparametrization by the finitely many peripheral signs
that appear in physical cut equivalences. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency.types false

open Set MeasureTheory Topology Function
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.CuspOpening

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.BorderedWP
open WP.V5.Local.CoreMarking WP.V5.Local.BasedCarrier WP.V5.Local.CuspLabels
open WP.V5.Local.FullWordCut WP.V5.Local.BorderedSource WP.V5.ActualCutFibres

attribute [local instance] totalRepresentationMeasurable totalRepresentationBorel

variable {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n)
  (Z : Set (Fin n))

private def openingPrecompose (ρ : Representation R) (a : MulAut (Deck R.val)) :
    Representation R := ⟨ρ.hom.comp a.toMonoidHom⟩

private theorem opening_precompose_range (ρ : Representation R) (a : MulAut (Deck R.val)) :
    (openingPrecompose ρ a).hom.range = ρ.hom.range := by
  ext x
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨a w,rfl⟩
  · rintro ⟨w,rfl⟩
    exact ⟨a.symm w,by change ρ.hom (a (a.symm w)) = _; rw [a.apply_symm_apply]⟩

private theorem power_class_of_peripheral_sign {G : Type*} [Group G] (p d b : G) (s : Bool) :
    PowerClass (d*peripheralWithSign p s*d⁻¹) b ↔ PowerClass p b := by
  rw [powerClass_conjugate]
  cases s
  · rfl
  · exact powerClass_inv p b

private theorem opening_precompose_mixed {L : Fin n → ℝ}
    (ρ : MarkedRepresentation P L) (a : MulAut (Deck R.val)) (s : Fin n → Bool)
    (hA : PhysicalPeripheralSigns P a s) : MixedAdmissible P L (openingPrecompose ρ.val a) := by
  let f := openingPrecompose ρ.val a
  have hr : f.hom.range = ρ.val.hom.range := opening_precompose_range ρ.val a
  have hd : DiscreteTopology f.hom.range := hr.symm ▸ ρ.property.discrete
  have ht : TorsionFree f.hom.range := hr.symm ▸ ρ.property.torsionFree
  have hImage : representationImage R f hd ht = markedImage ρ := by
    apply Subtype.ext
    change SubgroupState.mk _ = SubgroupState.mk _
    congr 1
    exact SetLike.coe_injective (congrArg (fun S : Subgroup PSL2 => (S : Set PSL2)) hr)
  have hPower (j : Fin n) (b : Deck R.val) :
      PowerClass (P.generator j) (a b) ↔ PowerClass (P.generator j) b := by
    obtain ⟨w,hw⟩ := hA.2 j
    exact ((by rw [hw]; exact power_class_of_peripheral_sign (P.generator j) w (a b) (s j)
      : PowerClass (a (P.generator j)) (a b) ↔ PowerClass (P.generator j) (a b))).symm.trans
        (powerClass_equiv a (P.generator j) b)
  have hHolonomySign (j : Fin n) :
      ∃ d : Deck (markedImage ρ), f.hom (P.generator j) =
        (d:PSL2)*peripheralWithSign (ρ.val.hom (P.generator j)) (s j)*(d:PSL2)⁻¹ := by
    obtain ⟨d,hd⟩ := hA.2 j
    refine ⟨⟨ρ.val.hom d,⟨d,rfl⟩⟩,?_⟩
    change ρ.val.hom (a (P.generator j)) = _
    rw [hd,map_mul,map_mul,map_inv]
    cases s j <;> simp only [peripheral_true,peripheral_false,map_inv]
  refine ⟨ρ.property.nonnegative,ρ.property.faithful.comp a.injective,hd,ht,?_,?_,?_,?_,?_,?_,?_⟩
  · obtain ⟨h,hh,hEq⟩ := hA.1
    obtain ⟨k,hk,hK⟩ := ρ.property.marking
    refine ⟨h.trans k,opening_isotopy_trans hh hk,?_⟩
    intro w z
    change k (h ((w:PSL2) • z)) = ρ.val.hom (a w) • k (h z)
    rw [hEq,hK]
  · intro b
    change IsParabolicPSL (ρ.val.hom (a b)) ↔
      ∃ i, ∃ c : Deck R.val, ∃ m : ℤ, L i = 0 ∧ m ≠ 0 ∧ b = c*(P.generator i)^m*c⁻¹
    rw [ρ.property.cusps]
    constructor
    · rintro ⟨i,c,m,hL,hm,he⟩
      obtain ⟨d,j,hj,hd'⟩ := (hPower i b).mp ⟨c,m,hm,he⟩
      exact ⟨i,d,j,hL,hj,hd'⟩
    · rintro ⟨i,c,m,hL,hm,he⟩
      obtain ⟨d,j,hj,hd'⟩ := (hPower i b).mpr ⟨c,m,hm,he⟩
      exact ⟨i,d,j,hL,hj,hd'⟩
  · intro i hi
    obtain ⟨d,hEq⟩ := hHolonomySign i
    change IsAxial (f.hom (P.generator i))
    rw [hEq]
    have ha := ρ.property.boundary_axial i hi
    cases h : s i
    · exact isAxial_conjugate ha (d:PSL2)
    · exact isAxial_conjugate (isAxial_inv ha) (d:PSL2)
  · intro i hi
    obtain ⟨d,hEq⟩ := hHolonomySign i
    change physicalLength (f.hom (P.generator i)) = L i
    rw [hEq,physicalLength_conjugate]
    have ha := ρ.property.boundary_length i hi
    cases h : s i
    · exact ha
    · exact (physicalLength_inv _).trans ha
  · intro i hi
    obtain ⟨d,hEq⟩ := hHolonomySign i
    change axisSet (f.hom (P.generator i)) ⊆ frontier (CoreCover.coreDomain f.hom.range)
    rw [hEq,hr,axisSet_conjugate]
    have hOrig : axisSet (peripheralWithSign (ρ.val.hom (P.generator i)) (s i)) ⊆
        frontier (CoreCover.coreDomain ρ.val.hom.range) := by
      cases h : s i
      · exact ρ.property.boundary_frontier i hi
      · rw [peripheral_true,axisSet_inv]
        exact ρ.property.boundary_frontier i hi
    rintro _ ⟨z,hz,rfl⟩
    exact coreFrontier_invariant (markedImage ρ) d (hOrig hz)
  · change (interior (CoreCover.coreDomain f.hom.range)).Nonempty
    rw [hr]
    exact ρ.property.core_interior_nonempty
  · rw [hImage]
    exact ρ.property.core_finite

private def totalPeripheralPrecompose (a : MulAut (Deck R.val)) (s : Fin n → Bool)
    (h : PhysicalPeripheralSigns P a s) (ρ : TotalRepresentation P Z) : TotalRepresentation P Z :=
  ⟨(ρ.val.1,openingPrecompose ρ.val.2 a),opening_precompose_mixed P
    (⟨ρ.val.2,ρ.property⟩ : MarkedRepresentation P ρ.val.1.val) a s h⟩

private theorem continuous_total_peripheral_precompose (a : MulAut (Deck R.val)) (s : Fin n → Bool)
    (h : PhysicalPeripheralSigns P a s) : Continuous (totalPeripheralPrecompose P Z a s h) := by
  apply Continuous.subtype_mk
  apply (continuous_fst.comp continuous_subtype_val).prodMk
  apply continuous_induced_rng.mpr
  exact continuous_pi (fun w => continuous_total_holonomy_eval P Z (a w))

/-- The point remains on the same real external-length face. Orientation
of reference peripheral words is the only extra finite ambiguity. -/
def moduliPeripheralPrecompose (a : MulAut (Deck R.val)) (s : Fin n → Bool)
    (h : PhysicalPeripheralSigns P a s) :
    TotalModuli P Z → TotalModuli P Z :=
  Quot.map (totalPeripheralPrecompose P Z a s h) (by
    intro ρ σ hb
    obtain ⟨hL,b,hb,c,hc⟩ := hb
    have hb' := (physical_peripheral_signs_pos_iff P).mpr hb
    have hh := physical_peripheral_signs_mul P (physical_peripheral_signs_inv P h)
      (physical_peripheral_signs_mul P hb' h)
    have hp : GeometricMarkingChange P (a⁻¹*(b*a)) :=
      (physical_peripheral_signs_pos_iff P).mp (by simpa only [Bool.false_xor,Bool.xor_self] using hh)
    refine ⟨hL,a⁻¹*(b*a),hp,c,?_⟩
    intro w
    change σ.val.2.hom (a w) = c⁻¹*ρ.val.2.hom (a (a.symm (b (a w))))*c
    rw [a.apply_symm_apply]
    exact hc (a w))

theorem continuous_moduli_peripheral_precompose (a : MulAut (Deck R.val)) (s : Fin n → Bool)
    (h : PhysicalPeripheralSigns P a s) : Continuous (moduliPeripheralPrecompose P Z a s h) :=
  continuous_quot_map _ (continuous_total_peripheral_precompose P Z a s h)


theorem moduli_peripheral_precompose_comp {a b : MulAut (Deck R.val)} {s t : Fin n → Bool}
    (ha : PhysicalPeripheralSigns P a s) (hb : PhysicalPeripheralSigns P b t)
    (x : TotalModuli P Z) :
    moduliPeripheralPrecompose P Z a s ha (moduliPeripheralPrecompose P Z b t hb x) =
      moduliPeripheralPrecompose P Z (b*a) (fun j => t j ^^ s j)
        (physical_peripheral_signs_mul P hb ha) x := by
  induction x using Quot.inductionOn with
  | h ρ => rfl

theorem moduli_peripheral_precompose_one (x : TotalModuli P Z) :
    moduliPeripheralPrecompose P Z 1 (fun _ => false) (physical_peripheral_signs_one P) x = x := by
  induction x using Quot.inductionOn with
  | h ρ => rfl

theorem moduli_peripheral_precompose_same_sign {a b : MulAut (Deck R.val)} {s : Fin n → Bool}
    (ha : PhysicalPeripheralSigns P a s) (hb : PhysicalPeripheralSigns P b s)
    (x : TotalModuli P Z) :
    moduliPeripheralPrecompose P Z a s ha x = moduliPeripheralPrecompose P Z b s hb x := by
  have hS := physical_peripheral_signs_mul P (physical_peripheral_signs_inv P ha) hb
  have hMark : GeometricMarkingChange P (a⁻¹*b) :=
    (physical_peripheral_signs_pos_iff P).mp (by simpa only [Bool.xor_self] using hS)
  induction x using Quot.inductionOn with
  | h ρ =>
    apply Quot.sound
    refine ⟨rfl,a⁻¹*b,hMark,1,?_⟩
    intro w
    change ρ.val.2.hom (b w) = 1⁻¹*ρ.val.2.hom (a (a.symm (b w)))*1
    rw [a.apply_symm_apply,inv_one,one_mul,mul_one]

/-- Exact transport of the intrinsic cutoff within the same external
length. The lift and the physical subgroup are unchanged by a reference
precomposition. -/
theorem total_moduli_opening_cutoff_precompose {a : MulAut (Deck R.val)} {s : Fin n → Bool}
    (ha : PhysicalPeripheralSigns P a s) (x : TotalModuli P Z) (A E : ℝ≥0∞) :
    totalModuliHasOpeningCutoff P Z A E (moduliPeripheralPrecompose P Z a s ha x) ↔
      totalModuliHasOpeningCutoff P Z A E x := by
  induction x using Quot.inductionOn with
  | h ρ =>
    change HasActualCoreOpeningCutoff (totalRepresentedCoreGroup P (totalPeripheralPrecompose P Z a s ha ρ)).val A E ↔
      HasActualCoreOpeningCutoff (totalRepresentedCoreGroup P ρ).val A E
    have hGroup : (totalRepresentedCoreGroup P (totalPeripheralPrecompose P Z a s ha ρ)).val =
        (totalRepresentedCoreGroup P ρ).val := by
      apply Subtype.ext
      change SubgroupState.mk _ = SubgroupState.mk _
      congr 1
      exact SetLike.coe_injective (congrArg (fun S : Subgroup PSL2 => (S : Set PSL2))
        (opening_precompose_range ρ.val.2 a))
    rw [hGroup]

open WP.V5.DecoratedCutCandidate (PeripheralDeckConjugate)

/-- Actual oriented ambient isometry with unsigned peripheral matching
is one of the finite reparametrizations after the original marking quotient. -/
theorem moduli_slice_equal_after_physical_peripheral_precompose {L : LengthFace n Z}
    (ρ σ : MarkedRepresentation P L.val) (q : PSL2)
    (hG : (markedImage ρ).val.group.map (MulAut.conj q).toMonoidHom = (markedImage σ).val.group)
    (hP : ∀ j, PeripheralDeckConjugate (markedImage σ)
      (q*ρ.val.hom (P.generator j)*q⁻¹) (σ.val.hom (P.generator j))) :
    ∃ (s : Fin n → Bool) (a : MulAut (Deck R.val)) (ha : PhysicalPeripheralSigns P a s),
      moduliPeripheralPrecompose P Z a s ha (moduliSlice P L (toModuli σ)) =
        moduliSlice P L (toModuli ρ) := by
  obtain ⟨s,a,ha,hA⟩ := exists_reference_peripheral_signs_of_physical_conjugacy P ρ σ q hG hP
  refine ⟨s,a,ha,?_⟩
  apply Quot.sound
  refine ⟨rfl,1,WP.V5.Local.WPSource.geometricMarkingChange_one P,q,?_⟩
  intro b
  change ρ.val.hom b = q⁻¹*σ.val.hom (a b)*q
  rw [hA]
  group

end WP.V5.CuspOpening
