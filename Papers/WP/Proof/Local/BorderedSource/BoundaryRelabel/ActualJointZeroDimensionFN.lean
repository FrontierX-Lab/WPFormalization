import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.ActualTotalFrickeOrbifoldMeasure

/-! On a genuine zero-dimensional pants fibre, a continuous family of
original marked representations gives the full joint physical FN chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set

namespace WP.V5.Local.BorderedSource

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.Joint WP.V5.Local.Statements

universe u v w

variable {Ψ : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc} {g n : ℕ} {hs : WP.Stable g n}
  {S : ClassicalWPTypeSource B g n hs}

private theorem subsingleton_zero_dimension_coordinates (hd : pantsDimension g n = 0) :
    Subsingleton (PositiveFNDomain g n) := by
  let : IsEmpty (Fin (pantsDimension g n)) := hd.symm ▸ (inferInstance : IsEmpty (Fin 0))
  refine ⟨fun x y => Subtype.ext (Prod.ext ?_ ?_)⟩ <;> funext i <;> exact isEmptyElim i

private theorem continuous_actual_totalMarkedLength {R : CofiniteSurfaceGroup} {n : ℕ}
    (P : PeripheralSystem R.val n) (Z : Set (Fin n)) :
    Continuous (totalMarkedLength P Z) := by
  apply continuous_quot_lift
  exact continuous_fst.comp continuous_subtype_val

/-- A continuous section through the original marked length projection
determines the exact chart in dimension zero, with no twist choices. -/
theorem exists_actual_joint_zero_dimension_physical_chart
    (D : ClassicalBorderedTypeSource S) (Z : Set (Fin n)) (hd : pantsDimension g n = 0)
    (s : LengthFace n Z → TotalMarkedClass S.referencePeripheral Z) (hs₀ : Continuous s)
    (hsLength : ∀ L, totalMarkedLength S.referencePeripheral Z (s L) = L) :
    ∃ chart : TotalMarkedClass S.referencePeripheral Z ≃ₜ LengthFace n Z × PositiveFNDomain g n,
      ∀ (L : LengthFace n Z) (x : BorderedWP.MarkedClass S.referencePeripheral L.val),
        chart (markedSlice S.referencePeripheral L x) =
          (L, (D.family.coordinates L.val L.nonnegative).chart x) := by
  let P := S.referencePeripheral
  let : Subsingleton (PositiveFNDomain g n) := subsingleton_zero_dimension_coordinates hd
  let z : PositiveFNDomain g n := ⟨(fun _ => 1, fun _ => 0), fun _ => zero_lt_one⟩
  have hInjective : Function.Injective (totalMarkedLength P Z) := by
    intro x y h
    obtain ⟨ρ, rfl⟩ := Quot.exists_rep x
    obtain ⟨τ, rfl⟩ := Quot.exists_rep y
    change ρ.val.1 = τ.val.1 at h
    let L := ρ.val.1
    let r : BorderedWP.MarkedRepresentation P L.val := ⟨ρ.val.2, ρ.property⟩
    have hLength : τ.val.1.val = L.val := congrArg Subtype.val h.symm
    let t : BorderedWP.MarkedRepresentation P L.val :=
      ⟨τ.val.2, hLength ▸ τ.property⟩
    have he : BorderedWP.toMarkedClass r = BorderedWP.toMarkedClass t :=
      (D.family.coordinates L.val L.nonnegative).chart.injective (Subsingleton.elim _ _)
    have hτ : (⟨(L, t.val), t.property⟩ : TotalRepresentation P Z) = τ :=
      Subtype.ext (Prod.ext h rfl)
    have hSlice := congrArg (markedSlice P L) he
    change Quot.mk _ ρ = Quot.mk _ (⟨(L, t.val), t.property⟩ : TotalRepresentation P Z) at hSlice
    simpa only [hτ] using hSlice
  let chart : TotalMarkedClass P Z ≃ₜ LengthFace n Z × PositiveFNDomain g n :=
    { toFun := fun x => (totalMarkedLength P Z x, z)
      invFun := fun p => s p.1
      left_inv := fun x => hInjective (hsLength (totalMarkedLength P Z x))
      right_inv := fun p => Prod.ext (hsLength p.1) (Subsingleton.elim _ _)
      continuous_toFun := (continuous_actual_totalMarkedLength P Z).prodMk continuous_const
      continuous_invFun := hs₀.comp continuous_fst }
  refine ⟨chart, fun L x => Prod.ext ?_ (Subsingleton.elim _ _)⟩
  obtain ⟨ρ, rfl⟩ := Quot.exists_rep x
  rfl

/-- The same original zero-dimensional fixed-slice WP measures assemble
jointly from a continuous literal marked section. -/
theorem exists_actual_joint_zero_dimension_bordered_source
    (D : ClassicalBorderedTypeSource S) (Z : Set (Fin n)) (hd : pantsDimension g n = 0)
    (s : LengthFace n Z → TotalMarkedClass S.referencePeripheral Z) (hs₀ : Continuous s)
    (hsLength : ∀ L, totalMarkedLength S.referencePeripheral Z (s L) = L) :
    Nonempty (JointBorderedTypeSource D Z) := by
  obtain ⟨chart, hChart⟩ := exists_actual_joint_zero_dimension_physical_chart D Z hd s hs₀ hsLength
  exact exists_actual_jointBorderedTypeSource_of_physical_homeomorph D Z chart hChart

end WP.V5.Local.BorderedSource
