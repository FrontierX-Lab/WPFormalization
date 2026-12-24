import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPLabelledCoverage
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPSourceMarking

/-! Each original strict labelled code is realized in the fixed WP source
using an actual cofinite marking with its literal positive cusp labels. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Local.Joint
open WP.V5.Local.FN WP.V5.Brownian.BC.Geometry WP.V5.Brownian.BC.Common
open WP.V5.Brownian.BC.OpeningHead WP.V5.Brownian.BC.FiniteForestGeometry
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Stage1.CuspFourier

namespace WP.V5.Brownian.BC

private theorem original_labelMap_last (N : ℕ) (p : Equiv.Perm (Fin N)) :
    labelMap N p (Fin.last (N+1)) = Fin.last (N+1) := by
  apply Fin.ext
  simp [labelMap,Fin.val_last]

private theorem original_labelMap_leftInverse (N : ℕ) (p : Equiv.Perm (Fin N)) :
    Function.LeftInverse (labelMap N p.symm) (labelMap N p) := by
  intro j
  by_cases h0 : j.val = 0
  · have hJ : j = 0 := Fin.ext h0
    simp [hJ,labelMap]
  by_cases hlast : j.val = N+1
  · have hJ : j = Fin.last (N+1) := Fin.ext hlast
    simp only [hJ,original_labelMap_last]
  let k : Fin N := ⟨j.val-1,by have := j.isLt; omega⟩
  have hk : k.val+1 = j.val := by dsimp [k]; omega
  have h : (p k).val < N := (p k).isLt
  have hFirst : labelMap N p j = ⟨(p k).val+1,by omega⟩ := by
    simp only [labelMap,h0,hlast,dite_false]
    rfl
  rw [hFirst]
  have hBack : (⟨(p k).val+1-1,by omega⟩ : Fin N) = p k := Fin.ext (Nat.add_sub_cancel _ _)
  simp only [labelMap,Nat.succ_ne_zero,dite_false,
    show (p k).val+1 ≠ N+1 by omega,hBack,Equiv.symm_apply_apply]
  exact Fin.ext hk

/-- The actual permutation of the finite cusp palette, fixing origin
and root and restricting to the prescribed nonroot leaf permutation. -/
def actualFiniteCuspLabelEquiv (N : ℕ) (p : Equiv.Perm (Fin N)) : Equiv.Perm (Fin (N+2)) :=
  Equiv.ofBijective (labelMap N p)
    (Finite.injective_iff_bijective.mp (original_labelMap_leftInverse N p).injective)

private def reindexFinitePeripheral {Λ : SurfaceGroup} {n : ℕ}
    (P : PeripheralSystem Λ n) (e : Equiv.Perm (Fin n)) : PeripheralSystem Λ n where
  generator j := P.generator (e j)
  parabolic j := P.parabolic (e j)
  primitive j := P.primitive (e j)
  distinct i j h := P.distinct (e i) (e j) (fun he => h (e.injective he))
  complete a := by
    rw [P.complete a]
    constructor
    · rintro ⟨j,b,k,hk,he⟩
      exact ⟨e.symm j,b,k,hk,by rwa [Equiv.apply_symm_apply]⟩
    · rintro ⟨j,b,k,hk,he⟩
      exact ⟨e j,b,k,hk,he⟩

private def reindexFiniteCusps {Λ : SurfaceGroup} {n : ℕ}
    (S : LabelledCuspGeometry Λ n) (e : Equiv.Perm (Fin n)) : LabelledCuspGeometry Λ n :=
  ⟨S.lift,S.discrete,S.free,S.atlas,e.trans S.labels,reindexFinitePeripheral S.peripheral e,
    fun j => S.generator_eq (e j)⟩

private theorem original_labelled_cusp_positive {Λ : SurfaceGroup} {n : ℕ}
    (S : LabelledCuspGeometry Λ n) (j : Fin n) :
    PositiveParabolicPSL (S.peripheral.generator j : PSL2) := by
  rw [S.generator_eq,←S.lift.projects]
  exact positiveParabolicPSL_of_unit_frame _ _
    (atlas_generator_signed_frame S.lift.group S.atlas (S.labels j))

private theorem original_inverse_not_positive (a : PSL2) (ha : PositiveParabolicPSL a) :
    ¬ PositiveParabolicPSL a⁻¹ := by
  intro hi
  obtain ⟨M,rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨P,hP⟩ := positiveParabolicPSL_unit_frame M ha
  have hI : PositiveParabolicPSL (QuotientGroup.mk M⁻¹ : PSL2) := by
    rw [QuotientGroup.mk_inv]
    exact hi
  obtain ⟨Q,hQ⟩ := positiveParabolicPSL_unit_frame M⁻¹ hI
  have h := signed_parabolic_frames_conjugate_same_sign P Q M⁻¹ M⁻¹ 1 (-1) 1
    (by norm_num) (signed_parabolic_frame_inverse P M 1 hP) hQ (by simp)
  norm_num at h

universe u v w
variable {Ψ : WP.PsiTheory} {G : WP.External.WeilPeterssonGeometry.{u, v} Ψ}
  {H : WP.External.HyperbolicCurveGeometry.{u, v, w} G}
  {A : WP.External.HyperbolicPacking.AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc} {N : ℕ} {hs : WP.Stable 0 (N + 2)}

/-- The fixed WP reference can use any literal label order on the
same original finite physical cusps, preserving their positive generators. -/
theorem exists_actual_finite_wp_reference_marking_reindexed {t : FiniteTree}
    (R : FiniteRealization t) {hs : WP.Stable 0 (t.1.numLeaves + 2)}
    (W : ClassicalWPTypeSource B 0 (t.1.numLeaves + 2) hs)
    (e : Equiv.Perm (Fin (t.1.numLeaves + 2))) :
    ∃ (E : Deck W.reference.val ≃* Deck (openingOldReference R).val)
      (ρ : MarkedRepresentation W.referencePeripheral),
      (∀ a, ρ.val.hom a = (E a : PSL2)) ∧
      ∀ j, IsConj (E (W.referencePeripheral.generator j)) (R.cusps.peripheral.generator (e j)) := by
  let C := reindexFiniteCusps R.cusps e
  obtain ⟨E,ρ,hE,hLabels⟩ := exists_bc_labelled_cofinite_marking W.reference (openingOldReference R)
    W.referencePeripheral C (actualFiniteWPReferenceHomeomorph R W)
  obtain ⟨a,_,hSource⟩ := W.sameSource ρ
  refine ⟨E,ρ,hE,fun j => ?_⟩
  obtain ⟨d,hd⟩ := hSource j
  obtain ⟨c,hc | hc⟩ := hLabels j
  · exact isConj_iff.mpr ⟨c,hc.symm⟩
  exfalso
  have hPos : PositiveParabolicPSL (ρ.val.hom (W.referencePeripheral.generator j)) := by
    apply (positiveParabolicPSL_iff_of_conj (a := ρ.val.hom (W.referencePeripheral.generator j))
      (b := ((W.sourceCusps (W.moduli (toUnmarkedClass ρ))).peripheral.generator j : PSL2)) ?_).mpr
      (original_labelled_cusp_positive _ j)
    apply isConj_iff.mpr
    refine ⟨a⁻¹ * ρ.val.hom d,?_⟩
    rw [hd]
    group
  apply original_inverse_not_positive _ hPos
  apply (positiveParabolicPSL_iff_of_conj (a := (ρ.val.hom (W.referencePeripheral.generator j))⁻¹)
    (b := (R.cusps.peripheral.generator (e j) : PSL2)) ?_).mpr
      (original_labelled_cusp_positive R.cusps (e j))
  apply isConj_iff.mpr
  refine ⟨c,?_⟩
  rw [hE]
  exact (congrArg (Subtype.val : Deck (openingOldReference R).val → PSL2) hc).symm

set_option maxHeartbeats 1350000 in
-- The given code size is used to identify the exact original labelled WP type.
/-- Each exact labelled finite BC code is attained by an original WP
source point, without a global choice of a common geometric marking. -/
theorem exists_actual_finite_wp_point_of_original_labelled_code
    (W : ClassicalWPTypeSource B 0 (N + 2) hs)
    (F : ClassicalFiniteGeometrySource)
    (t : {t : StrictFiniteTree 0 // t.val.1.numLeaves = N}) (p : Equiv.Perm (Fin N)) :
    ∃ X : G.Moduli 0 (N+2) (fun _ => 0), ActualFiniteWPLabelledCodeGeometry W F X t p := by
  rcases t with ⟨t,hSize⟩
  subst N
  let n := t.val.1.numLeaves
  let R := F.realize t
  let Λ := openingOldReference R
  let L := actualFiniteCuspLabelEquiv n p
  let S := reindexFiniteCusps R.cusps L
  obtain ⟨E,ρ,hE,hLabels⟩ := exists_bc_labelled_cofinite_marking W.reference Λ
    W.referencePeripheral S (actualFiniteWPReferenceHomeomorph R W)
  let X := W.moduli (toUnmarkedClass ρ)
  obtain ⟨a,hA,hSource⟩ := W.sameSource ρ
  have hRange : ρ.val.hom.range = Deck Λ.val := by
    ext z
    constructor
    · rintro ⟨r,rfl⟩
      rw [hE]
      exact (E r).property
    · intro hz
      let y : Deck Λ.val := ⟨z,hz⟩
      refine ⟨E.symm y,?_⟩
      rw [hE,E.apply_symm_apply]
  refine ⟨X,a,?_,fun j => ?_⟩
  · ext z
    constructor
    · rintro ⟨g,hg,rfl⟩
      change a*g*a⁻¹ ∈ Deck Λ.val
      rw [←hRange]
      exact (hA g).mp hg
    · intro hz
      change z ∈ Deck Λ.val at hz
      let g := a⁻¹*z*a
      have he : a*g*a⁻¹ = z := by dsimp only [g]; group
      exact ⟨g,(hA g).mpr (by rw [he,hRange]; exact hz),he⟩
  · obtain ⟨d,hd⟩ := hSource j
    obtain ⟨b,hb | hb⟩ := hLabels j
    · let y : Deck Λ.val := E d * b⁻¹
      refine ⟨y,?_⟩
      change a * ((W.sourceCusps X).peripheral.generator j : PSL2) * a⁻¹ =
        (y : PSL2) * (S.peripheral.generator j : PSL2) * (y : PSL2)⁻¹
      have hB : (S.peripheral.generator j : PSL2) =
          (b : PSL2) * (E (W.referencePeripheral.generator j) : PSL2) * (b : PSL2)⁻¹ :=
        congrArg (Subtype.val : Deck Λ.val → PSL2) hb
      rw [hd,hB,hE,hE]
      simp only [y,Subgroup.coe_mul,Subgroup.coe_inv]
      group
    · have hPos : PositiveParabolicPSL (ρ.val.hom (W.referencePeripheral.generator j)) := by
        apply (positiveParabolicPSL_iff_of_conj
          (a := ρ.val.hom (W.referencePeripheral.generator j))
          (b := ((W.sourceCusps X).peripheral.generator j : PSL2)) ?_).mpr
           (original_labelled_cusp_positive _ j)
        apply isConj_iff.mpr
        refine ⟨a⁻¹ * ρ.val.hom d,?_⟩
        rw [hd]
        group
      exfalso
      apply original_inverse_not_positive _ hPos
      apply (positiveParabolicPSL_iff_of_conj
        (a := (ρ.val.hom (W.referencePeripheral.generator j))⁻¹)
        (b := (S.peripheral.generator j : PSL2)) ?_).mpr
        (original_labelled_cusp_positive S j)
      apply isConj_iff.mpr
      refine ⟨b,?_⟩
      rw [hE]
      exact (congrArg (Subtype.val : Deck Λ.val → PSL2) hb).symm

/-- The exact finite labelled geometric predicate determines one
original WP point for each prescribed strict code. -/
theorem existsUnique_actual_finite_wp_point_of_original_labelled_code
    (W : ClassicalWPTypeSource B 0 (N + 2) hs)
    (F : ClassicalFiniteGeometrySource)
    (t : {t : StrictFiniteTree 0 // t.val.1.numLeaves = N}) (p : Equiv.Perm (Fin N)) :
    ∃! X : G.Moduli 0 (N+2) (fun _ => 0), ActualFiniteWPLabelledCodeGeometry W F X t p := by
  obtain ⟨X,hX⟩ := exists_actual_finite_wp_point_of_original_labelled_code W F t p
  exact ⟨X,hX,fun Y hY => actual_finite_wp_points_eq_of_shared_labelled_code W F Y X t p hY hX⟩

/-- The original WP point corresponding to a specified labelled code. -/
def actualOriginalFiniteWPPoint
    (W : ClassicalWPTypeSource B 0 (N + 2) hs)
    (c : {t : StrictFiniteTree 0 // t.val.1.numLeaves = N} × Equiv.Perm (Fin N)) :
    G.Moduli 0 (N+2) (fun _ => 0) :=
  (exists_actual_finite_wp_point_of_original_labelled_code W actualClassicalFiniteGeometrySource
    c.1 c.2).choose

/-- The full actual labelled code family covers almost every original
WP point. No measure comparison is used to prove this coverage. -/
theorem actual_wp_ae_range_of_actual_original_finite_WP_point
    (W : ClassicalWPTypeSource B 0 (N + 2) hs) (hN : 1 ≤ N) :
    ∀ᵐ X ∂G.wpMeasure 0 (N+2) (fun _ => 0), X ∈ range (actualOriginalFiniteWPPoint W) :=
  actual_wp_ae_range_of_original_labelled_code_family W hN (actualOriginalFiniteWPPoint W)
    (fun t p => (exists_actual_finite_wp_point_of_original_labelled_code W
      actualClassicalFiniteGeometrySource t p).choose_spec)

end WP.V5.Brownian.BC
