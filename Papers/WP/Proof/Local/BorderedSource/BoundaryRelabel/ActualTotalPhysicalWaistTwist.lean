import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.OriginalMixedSlicePhysicalTwist
import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.ActualTotalMarkedFrickeGlobalSection

/-! Original physical waist twists are jointly continuous also in the
external boundary lengths on each actual total Fricke face. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal
universe u v w

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.Statements WP.V5.ActualCutFibre

/-- Literal mixed-slice admissibility yields a jointly continuous physical
twist on the same original varying-boundary marked quotient. -/
theorem original_total_physical_waist_twist_of_retained_admissibility
    {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (D : ReferencePants R P g) (i : Fin (pantsDimension g n)) (Z : Set (Fin n))
    (hKeep : ∀ L : LengthFace n Z, RetainsMixedSliceUnderPhysicalTwist (L := L.val) D i) :
    ∃ F : TotalMarkedClass P Z × ℝ → TotalMarkedClass P Z,
      Continuous F ∧
      ∀ (L : LengthFace n Z) (ρ σ : BorderedWP.MarkedRepresentation P L.val) (t : ℝ),
        BorderedWP.PhysicalTwistRelation D i ρ σ t →
        F (markedSlice P L (BorderedWP.toMarkedClass ρ),t) =
          markedSlice P L (BorderedWP.toMarkedClass σ) := by
  let X := TotalRepresentation P Z × ℝ
  let asMarked (ρ : TotalRepresentation P Z) : BorderedWP.MarkedRepresentation P ρ.val.1.val :=
    ⟨ρ.val.2,ρ.property⟩
  let x (u : X) := u.1.val.2
  have hx : Continuous x := continuous_snd.comp (continuous_subtype_val.comp continuous_fst)
  have hAx (u : X) := marked_reference_axis_is_axial (asMarked u.1) l (D.axis i)
  obtain ⟨raw,hRaw,hR⟩ := original_continuous_cuff_deformation (D.axis i) (D.sides i)
    (D.presentation i) x hx hAx (fun u : X => u.2) continuous_snd
  let keep (u : X) := hKeep u.1.val.1 (asMarked u.1) (raw u) u.2 (hR u)
  let move (u : X) : TotalRepresentation P Z := ⟨(u.1.val.1,raw u),keep u⟩
  have hMove : Continuous move :=
    ((continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).prodMk hRaw).subtype_mk _
  let q := totalMarkedProjection P Z
  have hConj (ρ σ : TotalRepresentation P Z) (t : ℝ) (h : TotalConjugate ρ σ) :
      q (move (ρ,t)) = q (move (σ,t)) := by
    rcases ρ with ⟨⟨L,r⟩,hr⟩
    rcases σ with ⟨⟨L',s⟩,hs⟩
    obtain ⟨hL,hEq⟩ := h
    change L = L' at hL
    subst L'
    let ρ : BorderedWP.MarkedRepresentation P L.val := ⟨r,hr⟩
    let σ : BorderedWP.MarkedRepresentation P L.val := ⟨s,hs⟩
    let u : X := (⟨(L,r),hr⟩,t)
    let v : X := (⟨(L,s),hs⟩,t)
    let a : BorderedWP.MarkedRepresentation P L.val := ⟨raw u,keep u⟩
    let b : BorderedWP.MarkedRepresentation P L.val := ⟨raw v,keep v⟩
    have hF := original_physicalTwistRelation_conjugate_class D i ρ a σ b t
      (Quot.sound hEq) (hR u) (hR v)
    exact congrArg (markedSlice P L) hF
  let f (t : ℝ) : TotalMarkedClass P Z → TotalMarkedClass P Z :=
    Quot.lift (fun ρ => q (move (ρ,t))) (fun ρ σ h => hConj ρ σ t h)
  let F (u : TotalMarkedClass P Z × ℝ) := f u.2 u.1
  obtain ⟨s,hs,hqs⟩ := exists_continuous_actual_totalMarkedFricke_section P Z
  have hQ : Continuous q := continuous_quot_mk
  have hF : Continuous F := by
    have he : F = fun u => q (move (s u.1,u.2)) := by
      funext u
      calc
        F u = F (q (s u.1),u.2) := by
          change F u = F (totalMarkedProjection P Z (s u.1),u.2)
          rw [hqs u.1]
        _ = q (move (s u.1,u.2)) := rfl
    rw [he]
    exact hQ.comp (hMove.comp ((hs.comp continuous_fst).prodMk continuous_snd))
  refine ⟨F,hF,fun L ρ σ t h => ?_⟩
  let a : X := (⟨(L,ρ.val),ρ.property⟩,t)
  let τ : BorderedWP.MarkedRepresentation P L.val := ⟨raw a,keep a⟩
  have hSame := original_bordered_physical_twist_unique i ρ τ σ t (hR a) h
  exact congrArg (markedSlice P L ∘ BorderedWP.toMarkedClass) hSame

/-- Actual physical deformation provides this joint original action on
every face, using the same physical time as the fixed-length construction. -/
theorem original_total_physical_waist_twist
    {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
    {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
    {hc : CompleteAmbient A} {SB : SourceBundle A hc} (W₀ : ClassicalWPSource SB)
    {g n : ℕ} (st : Stable g n)
    (l : SL2Lift (Deck (W₀.typeData g n st).reference.val))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (D : ReferencePants (W₀.typeData g n st).reference (W₀.typeData g n st).referencePeripheral g)
    (i : Fin (pantsDimension g n)) (Z : Set (Fin n)) :
    let P := (W₀.typeData g n st).referencePeripheral
    ∃ F : TotalMarkedClass P Z × ℝ → TotalMarkedClass P Z,
      Continuous F ∧
      ∀ (L : LengthFace n Z) (ρ σ : BorderedWP.MarkedRepresentation P L.val) (t : ℝ),
        BorderedWP.PhysicalTwistRelation D i ρ σ t →
        F (markedSlice P L (BorderedWP.toMarkedClass ρ),t) =
          markedSlice P L (BorderedWP.toMarkedClass σ) :=
  original_total_physical_waist_twist_of_retained_admissibility l D i Z
    (fun _ => original_mixed_slice_retains_raw_physical_twist_native W₀ st D i)

end WP.V5.BoundaryRelabelProposal
