import Papers.WP.Proof.Local.WeilPetersson.FNCoordinates
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.PhysicalTwistWordVariation
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! The existing actual separating FN twist supplies analytic SL lifts of every fixed marked
word. The proof uses the original adjacent chamber groups and their amalgam property. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicCollar (diagonal_val)
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Statements
open WP.V5.BoundaryRelabelProposal

namespace WP.V5.Brownian.BC

/-- Real analyticity of every entry of a signed physical matrix path. -/
def ActualSLWordAnalytic (L : ℝ → SL(2, ℝ)) : Prop :=
  ∀ (i j : Fin 2) (t : ℝ), AnalyticAt ℝ (fun s => (L s) i j) t

private theorem actual_sl_word_analytic_const (A : SL(2, ℝ)) :
    ActualSLWordAnalytic (fun _ => A) := fun _ _ _ => analyticAt_const

private theorem actual_sl_word_analytic_mul (L M : ℝ → SL(2, ℝ))
    (hL : ActualSLWordAnalytic L) (hM : ActualSLWordAnalytic M) :
    ActualSLWordAnalytic (fun t => L t * M t) := by
  intro i j t
  simp only [Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two]
  exact ((hL i 0 t).mul (hM 0 j t)).add ((hL i 1 t).mul (hM 1 j t))

private theorem actual_sl_word_analytic_inv (L : ℝ → SL(2, ℝ))
    (hL : ActualSLWordAnalytic L) : ActualSLWordAnalytic (fun t => (L t)⁻¹) := by
  intro i j t
  simp only [Matrix.SpecialLinearGroup.SL2_inv_expl]
  fin_cases i <;> fin_cases j
  · change AnalyticAt ℝ (fun s => (L s) 1 1) t
    exact hL 1 1 t
  · change AnalyticAt ℝ (fun s => -(L s) 0 1) t
    exact (hL 0 1 t).neg
  · change AnalyticAt ℝ (fun s => -(L s) 1 0) t
    exact (hL 1 0 t).neg
  · change AnalyticAt ℝ (fun s => (L s) 0 0) t
    exact hL 0 0 t

private theorem actual_sl_word_analytic_diagonal : ActualSLWordAnalytic diagonal := by
  intro i j t
  fin_cases i <;> fin_cases j
  · change AnalyticAt ℝ (fun s => Real.exp (s / 2)) t
    fun_prop
  · change AnalyticAt ℝ (fun _ : ℝ => (0 : ℝ)) t
    exact analyticAt_const
  · change AnalyticAt ℝ (fun _ : ℝ => (0 : ℝ)) t
    exact analyticAt_const
  · have he : (fun s : ℝ => diagonal s 1 1) = (fun s => Real.exp (-(s / 2))) := by
      funext s
      simp [diagonal_val,Real.exp_neg]
    change AnalyticAt ℝ (fun s => diagonal s 1 1) t
    rw [he]
    fun_prop

set_option maxHeartbeats 2200000 in
-- The analytic subgroup extension uses the exact amalgam of the actual cut components.
/-- Every marked word has an analytic SL representative along the original separating twist,
with the other FN coordinates fixed by the actual marked chart. -/
theorem actual_separating_fn_twist_word_analytic_lift_with_frame {R : CofiniteSurfaceGroup}
    {n g : ℕ} {P : PeripheralSystem R.val n} {D : ReferencePants R P g}
    (F : ClassicalFNCoordinates D) (i : Fin (pantsDimension g n))
    (hSep : SeparatingPresentation.{0} (D.sides i))
    (ρ : MarkedRepresentation P) :
    ∃ (σ : ℝ → MarkedRepresentation P) (Q : SL(2, ℝ)),
      (∀ t, (F.chart (toMarkedClass (σ t))).val =
        ((F.chart (toMarkedClass ρ)).val.1,
          fun j => (F.chart (toMarkedClass ρ)).val.2 j + if j = i then t else 0)) ∧
      (∀ t, SeparatingTwistRelation (D.sides i) ρ.val (σ t).val Q t) ∧
      ∀ b : Deck R.val, ∃ L : ℝ → SL(2, ℝ),
        (∀ t, (QuotientGroup.mk (L t) : PSL2) = (σ t).val.hom b) ∧ ActualSLWordAnalytic L := by
  classical
  let D₀ := D.sides i
  have hTw (t : ℝ) : ∃ σ : MarkedRepresentation P, PhysicalTwistRelation D i ρ σ t :=
    (F.physicalTwists ρ i t).exists
  choose σ hσ using hTw
  have hSepTw (t : ℝ) : ∃ A : SL(2, ℝ), SeparatingTwistRelation D₀ ρ.val (σ t).val A t := by
    obtain ⟨A,hA | ⟨S,_⟩⟩ := hσ t
    · exact ⟨A,hA.2⟩
    · exact (hSep.1 S.stableLetter S.sideImage).elim
  obtain ⟨C,hC⟩ := hSepTw 0
  have hFixed (t : ℝ) : SeparatingTwistRelation D₀ ρ.val (σ t).val C t := by
    obtain ⟨A,hA⟩ := hSepTw t
    have he := actual_twist_translation_eq_of_normalizations A C _ hC.1.1
      (hA.1.2.symm.trans hC.1.2) t
    refine ⟨hC.1,hA.2.1,fun v => ?_⟩
    rw [←he]
    exact hA.2.2 v
  let T (t : ℝ) := C * diagonal t * C⁻¹
  have hT : ActualSLWordAnalytic T := actual_sl_word_analytic_mul _ _
    (actual_sl_word_analytic_mul _ _ (actual_sl_word_analytic_const C)
      actual_sl_word_analytic_diagonal)
    (actual_sl_word_analytic_const C⁻¹)
  let H : Subgroup (Deck R.val) := {
    carrier := {a | ∃ L : ℝ → SL(2, ℝ),
      (∀ t, (QuotientGroup.mk (L t) : PSL2) = (σ t).val.hom a) ∧ ActualSLWordAnalytic L}
    one_mem' := ⟨fun _ => 1,fun t => by rw [QuotientGroup.mk_one,map_one],
      actual_sl_word_analytic_const 1⟩
    mul_mem' := by
      rintro a b ⟨L,hL,hLa⟩ ⟨M,hM,hMa⟩
      refine ⟨fun t => L t * M t,fun t => ?_,actual_sl_word_analytic_mul L M hLa hMa⟩
      rw [QuotientGroup.mk_mul,hL,hM,map_mul]
    inv_mem' := by
      rintro a ⟨L,hL,hLa⟩
      refine ⟨fun t => (L t)⁻¹,fun t => ?_,actual_sl_word_analytic_inv L hLa⟩
      rw [QuotientGroup.mk_inv,hL,map_inv] }
  have hL (x : componentStabilizer (D.axis i) D₀.left) : x.val ∈ H := by
    obtain ⟨A,hA⟩ := QuotientGroup.mk_surjective (ρ.val.hom x.val)
    exact ⟨fun _ => A,fun t => hA.trans ((hFixed t).2.1 x).symm,actual_sl_word_analytic_const A⟩
  have hR (x : componentStabilizer (D.axis i) D₀.right) : x.val ∈ H := by
    obtain ⟨A,hA⟩ := QuotientGroup.mk_surjective (ρ.val.hom x.val)
    refine ⟨fun t => T t * A * (T t)⁻¹,fun t => ?_,actual_sl_word_analytic_mul _ _
      (actual_sl_word_analytic_mul _ _ hT (actual_sl_word_analytic_const A))
      (actual_sl_word_analytic_inv T hT)⟩
    rw [QuotientGroup.mk_mul,QuotientGroup.mk_mul,QuotientGroup.mk_inv,hA,(hFixed t).2.2 x]
    rfl
  let left := Subgroup.inclusion (show componentStabilizer (D.axis i) D₀.left ≤ H from
    fun x hx => hL ⟨x,hx⟩)
  let right := Subgroup.inclusion (show componentStabilizer (D.axis i) D₀.right ≤ H from
    fun x hx => hR ⟨x,hx⟩)
  obtain ⟨lift,hLift,_⟩ := hSep.2 H left right (fun _ => Subtype.ext rfl)
  obtain ⟨idLift,_,hUnique⟩ := hSep.2 (Deck R.val)
    (componentStabilizer (D.axis i) D₀.left).subtype
    (componentStabilizer (D.axis i) D₀.right).subtype (fun _ => rfl)
  have hEq : H.subtype.comp lift = MonoidHom.id _ :=
    (hUnique _ ⟨fun x => congrArg Subtype.val (hLift.1 x),
      fun x => congrArg Subtype.val (hLift.2 x)⟩).trans (hUnique _ ⟨fun _ => rfl,fun _ => rfl⟩).symm
  refine ⟨σ,C,fun t => F.actualTwist ρ (σ t) i t (hσ t),hFixed,?_⟩
  intro b
  have hb : b ∈ H := by
    have h := congrFun (congrArg DFunLike.coe hEq) b
    change (lift b).val = b at h
    rw [←h]
    exact (lift b).property
  obtain ⟨L,hL,hA⟩ := hb
  exact ⟨L,hL,hA⟩

/-- Every marked word has an analytic SL representative along the original separating twist,
with the other FN coordinates fixed by the actual marked chart. -/
theorem actual_separating_fn_twist_word_analytic_lift {R : CofiniteSurfaceGroup}
    {n g : ℕ} {P : PeripheralSystem R.val n} {D : ReferencePants R P g}
    (F : ClassicalFNCoordinates D) (i : Fin (pantsDimension g n))
    (hSep : SeparatingPresentation.{0} (D.sides i))
    (ρ : MarkedRepresentation P) :
    ∃ σ : ℝ → MarkedRepresentation P,
      (∀ t, (F.chart (toMarkedClass (σ t))).val =
        ((F.chart (toMarkedClass ρ)).val.1,
          fun j => (F.chart (toMarkedClass ρ)).val.2 j + if j = i then t else 0)) ∧
      (∀ t (a : componentStabilizer (D.axis i) (D.sides i).left),
        (σ t).val.hom a.val = ρ.val.hom a.val) ∧
      ∀ b : Deck R.val, ∃ L : ℝ → SL(2, ℝ),
        (∀ t, (QuotientGroup.mk (L t) : PSL2) = (σ t).val.hom b) ∧ ActualSLWordAnalytic L := by
  obtain ⟨σ,Q,hCoordinates,hSepTw,hWords⟩ :=
    actual_separating_fn_twist_word_analytic_lift_with_frame F i hSep ρ
  exact ⟨σ,hCoordinates,fun t => (hSepTw t).2.1,hWords⟩

end WP.V5.Brownian.BC
