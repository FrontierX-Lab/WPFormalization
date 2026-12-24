import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualTotalPhysicalWaistTwist
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.OriginalMarkedDisjointPhysicalTwists

/-! All original physical cuff actions commute with one another on the
same varying-length marked face and preserve its external lengths. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.Statements

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc} (W₀ : ClassicalWPSource SB)
  {g n : ℕ} (st : Stable g n)

local notation "Ref" => ((W₀.typeData g n st).reference)
local notation "P" => ((W₀.typeData g n st).referencePeripheral)
local notation "I" => Fin (pantsDimension g n)

/-- The original physical real actions exist on the whole varying-length
marked face, commute on distinct cuffs, and restrict to the literal
original physical waist relations at every fixed boundary vector. -/
theorem exists_original_total_physical_commuting_waist_actions
    (l : SL2Lift (Deck (Ref).val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (D : ReferencePants Ref P g) (Z : Set (Fin n)) :
    let X := TotalMarkedClass P Z
    ∃ F : I → X → ℝ → X,
      (∀ i, Continuous (fun z : X × ℝ => F i z.1 z.2)) ∧
      (∀ i x, F i x 0 = x) ∧
      (∀ i x s t, F i (F i x s) t = F i x (s+t)) ∧
      (∀ i j, i ≠ j → ∀ x s t, F j (F i x s) t = F i (F j x t) s) ∧
      (∀ i x t, totalMarkedLength P Z (F i x t) = totalMarkedLength P Z x) ∧
      ∀ (L : LengthFace n Z) (i : I) (ρ σ : BorderedWP.MarkedRepresentation P L.val) (t : ℝ),
        BorderedWP.PhysicalTwistRelation D i ρ σ t →
        F i (markedSlice P L (BorderedWP.toMarkedClass ρ)) t =
          markedSlice P L (BorderedWP.toMarkedClass σ) := by
  classical
  let X := TotalMarkedClass P Z
  have hActions (i : I) : ∃ F : X × ℝ → X, Continuous F ∧
      ∀ (L : LengthFace n Z) (ρ σ : BorderedWP.MarkedRepresentation P L.val) (t : ℝ),
        BorderedWP.PhysicalTwistRelation D i ρ σ t →
        F (markedSlice P L (BorderedWP.toMarkedClass ρ),t) =
          markedSlice P L (BorderedWP.toMarkedClass σ) :=
    original_total_physical_waist_twist W₀ st l D i Z
  choose F hCont hRead using hActions
  choose f hf hZero hAdd hExist hfRead using fun (L : LengthFace n Z) (i : I) =>
    original_bordered_joint_physical_waist_action_native W₀ st (L := L.val) D i l
  have hSlice (L : LengthFace n Z) (i : I) (x : BorderedWP.MarkedClass P L.val) (t : ℝ) :
      F i (markedSlice P L x,t) = markedSlice P L (f L i x t) := by
    obtain ⟨ρ,rfl⟩ := Quot.exists_rep x
    obtain ⟨σ,hRel,hσ⟩ := hExist L i ρ t
    exact (hRead i L ρ σ t hRel).trans (congrArg (markedSlice P L) hσ.symm)
  refine ⟨fun i x t => F i (x,t),hCont,?_,?_,?_,?_,fun L i ρ σ t h => hRead i L ρ σ t h⟩
  · intro i x
    obtain ⟨L,y,rfl⟩ := totalMarkedClass_exists_slice P Z x
    simp only [hSlice,hZero]
  · intro i x s t
    obtain ⟨L,y,rfl⟩ := totalMarkedClass_exists_slice P Z x
    simp only [hSlice,hAdd]
  · intro i j hij x s t
    obtain ⟨L,y,rfl⟩ := totalMarkedClass_exists_slice P Z x
    simp only [hSlice]
    exact congrArg (markedSlice P L)
      (original_marked_disjoint_physical_twists_commute_native W₀ st D (f L)
        (fun ρ i t => (hExist L i ρ t).imp (fun _ h => h.1))
        (fun ρ σ i t h => hfRead L i ρ σ t h) i j hij y s t)
  · intro i x t
    obtain ⟨L,y,rfl⟩ := totalMarkedClass_exists_slice P Z x
    have he (y : BorderedWP.MarkedClass P L.val) :
        totalMarkedLength P Z (markedSlice P L y) = L := by
      obtain ⟨ρ,rfl⟩ := Quot.exists_rep y
      rfl
    simp only [hSlice,he]

end WP.V5.BoundaryRelabelProposal
