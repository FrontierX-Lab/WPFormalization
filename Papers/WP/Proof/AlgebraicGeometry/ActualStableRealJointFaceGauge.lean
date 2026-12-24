import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFaceProbe

/-! The signed twist reading is the displacement between two probe frames. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter Topology
open scoped MatrixGroups Pointwise

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Face

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.BorderedWP.TraceCoordinates
open WP.V5.Local.BasedCarrier
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicCollar (diagonal_val)

local notation "q" => (QuotientGroup.mk' _ : SL(2, ℝ) →* PSL2)
local notation "D" => WP.Geometry.HyperbolicModel.Axial.diagonal

open Holonomy Holonomy.Goldman Holonomy.Goldman.Periods
open WP.V5.Local.Joint WP.V5.Local.Statements WP.V5.BoundaryRelabelProposal
open WP.V5.Local.CutTree
open scoped UpperHalfPlane

local notation "up" => ((0,1,0,1) : Slot)
open WP.V5.Local.CoreMarking WP.V5.RootedHolonomy.PositiveFrame
open WP.V5.Spectral.PantsConjugacyProof

variable {G : CofiniteSurfaceGroup} {n g : ℕ} {P : PeripheralSystem G.val n}
    {L : Fin n → ℝ} (Q R : Pair P L) (ρ : BorderedWP.MarkedRepresentation P L)


def gauge : PSL2 :=
  (conjugate_of_marked_class_eq ρ (Q.normalizedRep (BorderedWP.toMarkedClass ρ))
    (Q.normalized _).choose_spec.1.symm).choose

theorem gauge_spec (u : Deck G.val) :
    (Q.normalizedRep (BorderedWP.toMarkedClass ρ)).val.hom u =
      (gauge Q ρ)⁻¹ * ρ.val.hom u * gauge Q ρ :=
  (conjugate_of_marked_class_eq ρ (Q.normalizedRep (BorderedWP.toMarkedClass ρ))
    (Q.normalized _).choose_spec.1.symm).choose_spec _

theorem gauge_unit : UnitProbe (ρ.val.hom Q.a) (ρ.val.hom Q.b) (gauge Q ρ) := by
  obtain ⟨l,M,hl,hM,ha,hb⟩ := (Q.normalized (BorderedWP.toMarkedClass ρ)).choose_spec.2
  refine ⟨l,M,hl,hM,?_,?_⟩
  · change (Q.normalizedRep (BorderedWP.toMarkedClass ρ)).val.hom Q.a = q (D l) at ha
    rw [gauge_spec] at ha
    rw [← ha]
    group
  change (Q.normalizedRep (BorderedWP.toMarkedClass ρ)).val.hom Q.b = q M at hb
  rw [gauge_spec] at hb
  rw [← hb]
  group

theorem UnitProbe.conj {A B C : PSL2} (h : UnitProbe A B C) (g : PSL2) :
    UnitProbe (g * A * g⁻¹) (g * B * g⁻¹) (g * C) := by
  obtain ⟨l,M,hl,hM,ha,hb⟩ := h
  exact ⟨l,M,hl,hM,by rw [ha]; group,by rw [hb]; group⟩

theorem gauge_read (h : R.a = Q.a) :
    gauge R ρ = gauge Q ρ * q (D (axialDistance Q R (BorderedWP.toMarkedClass ρ))) := by
  let c := gauge Q ρ
  let d := gauge R ρ
  obtain ⟨l,M,hl,_,ha,_⟩ := gauge_unit Q ρ
  obtain ⟨s,N,hs,hn,hb,hw⟩ := gauge_unit R ρ
  have hg : l = s := by
    have he : physicalLength (q (D l)) = physicalLength (q (D s)) := by
      rw [← physicalLength_conjugate _ c,← physicalLength_conjugate (q (D s)) d]
      exact congrArg physicalLength (ha.symm.trans ((congrArg _ h.symm).trans hb))
    change translationLength (D l) = translationLength (D s) at he
    rwa [translationLength_diagonal,translationLength_diagonal,abs_of_pos hl,abs_of_pos hs] at he
  subst s
  have he : q (D l) = (c⁻¹ * d) * q (D l) * (c⁻¹ * d)⁻¹ := by
    calc
      _ = c⁻¹ * ρ.val.hom Q.a * c := by rw [ha]; unfold c; group
      _ = _ := by rw [← h,hb]; unfold d; group
  obtain ⟨t,ht⟩ := exists_projective_axial_frame_translation l hl (c⁻¹ * d) he
  change c⁻¹ * d = q (D t) at ht
  have he' : (Q.normalizedRep (BorderedWP.toMarkedClass ρ)).val.hom R.b =
      proj (D t) * proj N * (proj (D t))⁻¹ := by
    rw [gauge_spec,hw]
    change c⁻¹ * (d * q N * d⁻¹) * c = q (D t) * q N * (q (D t))⁻¹
    rw [← ht]
    group
  have hn' : Holonomy.test up (proj N) = 1 := by
    rw [test_proj]
    change N 0 1 * N 0 1 = 1
    rw [← sq,← sq_abs,hn,one_pow]
  have hf : upperSquare Q R (BorderedWP.toMarkedClass ρ) = Real.exp (2 * t) := by
    rw [upperSquare,Pair.read,he',diagonal_upper,hn',mul_one]
  rw [axialDistance,hf,Real.log_exp,mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  exact (inv_mul_eq_iff_eq_mul.mp ht)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Face
